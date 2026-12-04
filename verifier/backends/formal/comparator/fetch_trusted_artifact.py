#!/usr/bin/env python3
"""Fetch and pack trusted comparator artifacts from successful pushes to `main`.

Threat model (docs/proposals/comparator.md D1/D2):
- NEVER uses GitHub Actions cache (`actions/cache` is writable by pull requests).
- Fetches artifacts EXCLUSIVELY from workflow runs of `comparator.yml` whose REST payload
  satisfies all six trust invariants:
    1. run["event"] == "push"
    2. run["head_branch"] == "main"
    3. run["conclusion"] == "success"
    4. run["repository"]["full_name"] == <repo>
    5. (challenge mode) run["head_sha"] == <base_sha>
    6. Exact artifact name match and not expired.
- Challenge artifacts are verified byte-for-byte on `names.txt` before writing `challenge.ndjson`.
- Dependency artifacts are verified in a full read-only pass before writing any file: regular
  files and directories only (no symlinks/hardlinks/devices/fifos), no `..` or absolute paths,
  every member under `.lake/packages/<pkg>/.lake`, `<pkg>` not in {mathlib, batteries}, and
  `<out>/.lake/packages/<pkg>` already present as a real directory.
- On any miss, network/auth error, or rejected artifact, logs a message, writes `hit=false` to
  `--github-output` (if given), and exits 0 so CI falls back cleanly to a full build.
"""
from __future__ import annotations

import argparse
import contextlib
import hashlib
import json
import os
import re
import shutil
import stat
import subprocess
import sys
import tarfile
import tempfile
import urllib.error
import urllib.parse
import urllib.request
import zipfile
from pathlib import Path
from typing import Any, Iterator

DEFAULT_API_BASE = "https://api.github.com"
WORKFLOW_FILE = "comparator.yml"
PINNED_FILES = ("lean-toolchain", "lakefile.lean", "lake-manifest.json")
FORBIDDEN_PKGS = frozenset({"mathlib", "batteries"})
REPO_RE = re.compile(r"^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$")
HEX_SHA_RE = re.compile(r"^[0-9a-fA-F]{12,64}$")
HEX_KEY_RE = re.compile(r"^[0-9a-fA-F]{16,64}$")
DEPS_ARCHIVE_NAME_RE = re.compile(r"^[A-Za-z0-9._-]+\.tar\.(zst|gz)$")
DEPS_MEMBER_RE = re.compile(r"^\.lake/packages/([^/]+)/\.lake(/.*)?$")

ZSTD_MAGIC = b"\x28\xb5\x2f\xfd"
GZIP_MAGIC = b"\x1f\x8b"
HTTP_TIMEOUT_S = 60
DOWNLOAD_TIMEOUT_S = 300


class UnsafeArtifactError(Exception):
    """Raised when a downloaded artifact violates a security or integrity invariant."""


class MissingToolError(Exception):
    """Raised when an optional decompression tool (e.g. zstd) is unavailable."""


class _NoRedirectHandler(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


def _read_regular_file(path: Path) -> bytes:
    if path.is_symlink() or not path.is_file():
        raise ValueError(f"expected regular non-symlink file: {path}")
    return path.read_bytes()


def compute_deps_sha(trusted_dir: Path) -> str:
    """First 16 hex chars of SHA-256 over lean-toolchain \\0 lakefile.lean \\0 lake-manifest.json."""
    h = hashlib.sha256()
    for idx, name in enumerate(PINNED_FILES):
        if idx:
            h.update(b"\x00")
        h.update(_read_regular_file(trusted_dir / name))
    return h.hexdigest()[:16]


def compute_names_sha(names_path: Path) -> str:
    """First 16 hex chars of SHA-256 over names.txt raw bytes."""
    return hashlib.sha256(_read_regular_file(names_path)).hexdigest()[:16]


def _write_github_output(path: Path | None, pairs: dict[str, str]) -> None:
    if path is None:
        return
    with path.open("a", encoding="utf-8") as f:
        for k, v in pairs.items():
            if "\n" in v or "\r" in v:
                raise ValueError(f"newline in github output value for {k}")
            f.write(f"{k}={v}\n")


def _make_tarinfo(path: Path, arcname: str, st: os.stat_result) -> tarfile.TarInfo:
    ti = tarfile.TarInfo(name=arcname)
    ti.mtime = int(st.st_mtime)
    ti.mode = stat.S_IMODE(st.st_mode) & 0o777
    if stat.S_ISDIR(st.st_mode):
        ti.type = tarfile.DIRTYPE
        ti.size = 0
    elif stat.S_ISREG(st.st_mode):
        ti.type = tarfile.REGTYPE
        ti.size = st.st_size
    else:
        raise ValueError(f"unsupported file type: {path}")
    return ti


def _write_deps_tar(tf: tarfile.TarFile, project_dir: Path) -> tuple[int, int]:
    """Write `.lake/packages/<pkg>/.lake/...` for every non-mathlib/batteries package."""
    pkgs_dir = project_dir / ".lake" / "packages"
    if pkgs_dir.is_symlink() or not pkgs_dir.is_dir():
        raise ValueError(f"missing packages directory: {pkgs_dir}")

    pkg_count = 0
    file_count = 0
    for pkg_entry in sorted(pkgs_dir.iterdir(), key=lambda p: p.name):
        pkg = pkg_entry.name
        if pkg in FORBIDDEN_PKGS or pkg in (".", "..") or "/" in pkg:
            continue
        if pkg_entry.is_symlink() or not pkg_entry.is_dir():
            continue
        lake_dir = pkg_entry / ".lake"
        if lake_dir.is_symlink() or not lake_dir.is_dir():
            continue

        pkg_count += 1
        base_arc = f".lake/packages/{pkg}/.lake"
        tf.addfile(_make_tarinfo(lake_dir, base_arc, os.lstat(lake_dir)))

        for root, dirnames, filenames in os.walk(lake_dir, followlinks=False):
            root_path = Path(root)
            rel_root = root_path.relative_to(lake_dir).as_posix()

            kept_dirs: list[str] = []
            for dname in sorted(dirnames):
                dpath = root_path / dname
                dst = os.lstat(dpath)
                if stat.S_ISLNK(dst.st_mode) or not stat.S_ISDIR(dst.st_mode):
                    print(f"[WARN] skipping non-directory/symlink during pack: {dpath}")
                    continue
                kept_dirs.append(dname)
                arc = f"{base_arc}/{dname}" if rel_root == "." else f"{base_arc}/{rel_root}/{dname}"
                tf.addfile(_make_tarinfo(dpath, arc, dst))
            dirnames[:] = kept_dirs

            for fname in sorted(filenames):
                fpath = root_path / fname
                fst = os.lstat(fpath)
                if stat.S_ISLNK(fst.st_mode) or not stat.S_ISREG(fst.st_mode):
                    print(f"[WARN] skipping symlink/special file during pack: {fpath}")
                    continue
                arc = f"{base_arc}/{fname}" if rel_root == "." else f"{base_arc}/{rel_root}/{fname}"
                ti = _make_tarinfo(fpath, arc, fst)
                with fpath.open("rb") as fh:
                    tf.addfile(ti, fh)
                file_count += 1

    return pkg_count, file_count


def pack_deps(project_dir: Path, out_path: Path) -> Path:
    """Pack non-mathlib/batteries `.lake/packages/<pkg>/.lake` into zstd (or gzip fallback) tar."""
    project_dir = project_dir.resolve()
    out_path = out_path.resolve()
    out_path.parent.mkdir(parents=True, exist_ok=True)

    zstd_bin = shutil.which("zstd")
    want_gzip = out_path.name.endswith((".tar.gz", ".tgz")) or zstd_bin is None
    if want_gzip:
        if zstd_bin is None and out_path.name.endswith(".tar.zst"):
            actual_out = out_path.with_name(out_path.name[: -len(".tar.zst")] + ".tar.gz")
        else:
            actual_out = out_path
    else:
        actual_out = out_path

    fd, tmp_name = tempfile.mkstemp(prefix=".pack-deps-", dir=actual_out.parent)
    os.close(fd)
    tmp_path = Path(tmp_name)

    try:
        if want_gzip:
            with tarfile.open(tmp_path, mode="w:gz") as tf:
                pkg_count, file_count = _write_deps_tar(tf, project_dir)
        else:
            assert zstd_bin is not None
            proc = subprocess.Popen(
                [zstd_bin, "-q", "-T0", "-3", "-f", "-o", str(tmp_path)],
                stdin=subprocess.PIPE,
                stderr=subprocess.PIPE,
            )
            assert proc.stdin is not None and proc.stderr is not None
            try:
                with tarfile.open(fileobj=proc.stdin, mode="w|") as tf:
                    pkg_count, file_count = _write_deps_tar(tf, project_dir)
            except BaseException:
                try:
                    proc.stdin.close()
                except OSError:
                    pass
                proc.terminate()
                proc.wait(timeout=5)
                proc.stderr.close()
                raise
            proc.stdin.close()
            err = proc.stderr.read().decode("utf-8", errors="replace")
            proc.stderr.close()
            rc = proc.wait()
            if rc != 0:
                raise RuntimeError(f"zstd compression failed (exit {rc}): {err.strip()}")

        if pkg_count == 0 or file_count == 0:
            raise ValueError("no packable non-mathlib/batteries package .lake files found")

        os.replace(tmp_path, actual_out)
        size_mb = actual_out.stat().st_size / 1e6
        print(f"[OK] packed {pkg_count} packages ({file_count} files, {size_mb:.1f} MB) -> {actual_out}")
        return actual_out
    except BaseException:
        if tmp_path.exists():
            tmp_path.unlink()
        raise


def _validate_zip_members(zf: zipfile.ZipFile) -> list[zipfile.ZipInfo]:
    """Validate every zip member for path traversal, absolute paths, duplicates, and symlinks."""
    non_dirs: list[zipfile.ZipInfo] = []
    seen: set[str] = set()
    for zi in zf.infolist():
        name = zi.filename
        if not name or "\x00" in name or "\\" in name:
            raise UnsafeArtifactError(f"illegal zip member name: {name!r}")
        if name.startswith("/"):
            raise UnsafeArtifactError(f"absolute path in zip: {name!r}")

        is_dir = name.endswith("/")
        trimmed = name[:-1] if is_dir else name
        if trimmed in seen:
            raise UnsafeArtifactError(f"duplicate zip member: {name!r}")
        seen.add(trimmed)
        parts = trimmed.split("/")
        if not parts or any(p in ("", ".", "..") for p in parts):
            raise UnsafeArtifactError(f"unsafe path segment in zip: {name!r}")
        if ":" in parts[0]:
            raise UnsafeArtifactError(f"drive prefix in zip path: {name!r}")

        mode = stat.S_IFMT(zi.external_attr >> 16)
        if mode not in (0, stat.S_IFREG, stat.S_IFDIR):
            raise UnsafeArtifactError(f"non-regular/non-dir zip member {name!r} (mode {oct(mode)})")
        if is_dir:
            if mode not in (0, stat.S_IFDIR):
                raise UnsafeArtifactError(f"directory zip member has non-dir mode: {name!r}")
        else:
            if mode == stat.S_IFDIR:
                continue
            non_dirs.append(zi)
    return non_dirs


def _detect_compression(archive_path: Path) -> str:
    with archive_path.open("rb") as f:
        head = f.read(4)
    if head.startswith(ZSTD_MAGIC):
        return "zstd"
    if head.startswith(GZIP_MAGIC):
        return "gzip"
    raise UnsafeArtifactError(f"unrecognized tar compression magic: {head!r}")


@contextlib.contextmanager
def _open_tar_stream(archive_path: Path, compression: str) -> Iterator[tarfile.TarFile]:
    if compression == "zstd":
        zstd_bin = shutil.which("zstd")
        if not zstd_bin:
            raise MissingToolError("zstd binary not found on PATH")
        proc = subprocess.Popen(
            [zstd_bin, "-dc", str(archive_path)],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        )
        assert proc.stdout is not None and proc.stderr is not None
        completed = False
        try:
            with tarfile.open(fileobj=proc.stdout, mode="r|") as tf:
                yield tf
            while proc.stdout.read(65536):
                pass
            completed = True
        finally:
            try:
                proc.stdout.close()
            except OSError:
                pass
            if not completed:
                proc.terminate()
                try:
                    proc.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()
                proc.stderr.close()
            else:
                err = proc.stderr.read().decode("utf-8", errors="replace")
                proc.stderr.close()
                rc = proc.wait()
                if rc != 0:
                    raise UnsafeArtifactError(f"zstd decompression failed (exit {rc}): {err.strip()}")
    elif compression == "gzip":
        with tarfile.open(archive_path, mode="r|gz") as tf:
            yield tf
    else:
        raise UnsafeArtifactError(f"unsupported compression format: {compression}")


def _validate_tar_member(member: tarfile.TarInfo, out_root: Path, pkgs_root: Path) -> tuple[str, str]:
    """Validate a single tar member against all safety invariants. Returns (clean_name, pkg)."""
    if member.issym() or member.islnk() or member.isdev() or member.isfifo():
        raise UnsafeArtifactError(f"forbidden tar member type ({member.type!r}): {member.name!r}")
    if not (member.isfile() or member.isdir()):
        raise UnsafeArtifactError(f"unsupported tar member type ({member.type!r}): {member.name!r}")
    if member.linkname:
        raise UnsafeArtifactError(f"unexpected linkname on tar member: {member.name!r}")
    if member.isfile() and member.size < 0:
        raise UnsafeArtifactError(f"negative size on tar member: {member.name!r}")

    raw = member.name
    if not raw or "\x00" in raw or "\\" in raw:
        raise UnsafeArtifactError(f"illegal tar member name: {raw!r}")
    if raw.startswith("/") or raw.startswith("./"):
        raise UnsafeArtifactError(f"absolute or dot-prefixed tar member: {raw!r}")

    clean = raw[:-1] if (member.isdir() and raw.endswith("/")) else raw
    parts = clean.split("/")
    if any(p in ("", ".", "..") for p in parts):
        raise UnsafeArtifactError(f"unsafe path segment in tar member: {raw!r}")

    match = DEPS_MEMBER_RE.match(clean)
    if not match:
        raise UnsafeArtifactError(f"tar member outside .lake/packages/<pkg>/.lake: {raw!r}")

    pkg = match.group(1)
    if pkg in FORBIDDEN_PKGS or pkg in (".", ".."):
        raise UnsafeArtifactError(f"forbidden package in trusted deps: {pkg!r}")

    pkg_dir = pkgs_root / pkg
    if pkg_dir.is_symlink() or not pkg_dir.is_dir():
        raise UnsafeArtifactError(f"target package directory does not exist: {pkg_dir}")
    if pkg_dir.resolve().parent != pkgs_root:
        raise UnsafeArtifactError(f"target package directory resolves outside packages root: {pkg}")

    # Verify no existing symlink along the target path inside <pkg>/.lake.
    cur = pkg_dir
    for comp in parts[3:]:
        cur = cur / comp
        if cur.is_symlink():
            raise UnsafeArtifactError(f"existing symlink along extraction path: {cur}")

    return clean, pkg


def extract_deps_archive(archive_path: Path, out_dir: Path) -> int:
    """Two-pass strict validation and safe extraction of a trusted-deps tar archive."""
    out_root = out_dir.resolve()
    lake_root = out_root / ".lake"
    pkgs_root_raw = lake_root / "packages"
    if lake_root.is_symlink() or not lake_root.is_dir():
        raise UnsafeArtifactError(f"missing .lake directory in destination: {out_root}")
    if pkgs_root_raw.is_symlink() or not pkgs_root_raw.is_dir():
        raise UnsafeArtifactError(f"missing .lake/packages directory in destination: {out_root}")
    pkgs_root = pkgs_root_raw.resolve()

    compression = _detect_compression(archive_path)

    # Pass 1: validate EVERY member in the entire stream before touching disk.
    file_count = 0
    try:
        with _open_tar_stream(archive_path, compression) as tf:
            for member in tf:
                _validate_tar_member(member, out_root, pkgs_root)
                if member.isfile():
                    file_count += 1
    except (tarfile.TarError, EOFError, OSError) as exc:
        raise UnsafeArtifactError(f"corrupt or unreadable tar stream: {exc}") from exc

    if file_count == 0:
        raise UnsafeArtifactError("trusted-deps tar archive contains no files")

    # Pass 2: extract strictly regular files and directories (never via extractall).
    try:
        with _open_tar_stream(archive_path, compression) as tf:
            for member in tf:
                clean, pkg = _validate_tar_member(member, out_root, pkgs_root)
                dest = out_root / clean
                expected_lake = (pkgs_root / pkg / ".lake").resolve()

                if member.isdir():
                    dest.mkdir(parents=True, exist_ok=True)
                    if dest.is_symlink() or not dest.is_dir():
                        raise UnsafeArtifactError(f"destination dir conflict: {dest}")
                    resolved = dest.resolve()
                    if resolved != expected_lake and expected_lake not in resolved.parents:
                        raise UnsafeArtifactError(f"extracted dir escaped package .lake: {dest}")
                    os.chmod(dest, (member.mode & 0o777) | 0o700)
                elif member.isfile():
                    dest.parent.mkdir(parents=True, exist_ok=True)
                    if dest.parent.is_symlink() or not dest.parent.is_dir():
                        raise UnsafeArtifactError(f"destination parent conflict: {dest.parent}")
                    parent_resolved = dest.parent.resolve()
                    if parent_resolved != expected_lake and expected_lake not in parent_resolved.parents:
                        raise UnsafeArtifactError(f"extracted file parent escaped package .lake: {dest}")
                    if dest.is_symlink():
                        raise UnsafeArtifactError(f"refusing to overwrite symlink: {dest}")
                    if dest.exists() and not dest.is_file():
                        raise UnsafeArtifactError(f"refusing to overwrite non-file: {dest}")
                    if dest.exists():
                        os.chmod(dest, 0o600)
                    src = tf.extractfile(member)
                    if src is None:
                        raise UnsafeArtifactError(f"missing file payload for member: {clean}")
                    with src, dest.open("wb") as dst:
                        shutil.copyfileobj(src, dst, length=65536)
                    os.chmod(dest, (member.mode & 0o777) | 0o600)
                    if member.mtime > 0:
                        os.utime(dest, (member.mtime, member.mtime))
    except (tarfile.TarError, EOFError, OSError) as exc:
        raise UnsafeArtifactError(f"extraction failed: {exc}") from exc

    return file_count


def extract_challenge_zip(zip_path: Path, expected_names_path: Path, out_path: Path) -> int:
    """Validate challenge artifact zip, verify `names.txt` byte-for-byte, and write `challenge.ndjson`."""
    expected_names = _read_regular_file(expected_names_path)
    try:
        with zipfile.ZipFile(zip_path, "r") as zf:
            non_dirs = _validate_zip_members(zf)
            names_set = {zi.filename for zi in non_dirs}
            if names_set != {"challenge.ndjson", "names.txt"}:
                raise UnsafeArtifactError(f"unexpected challenge zip members: {sorted(names_set)}")

            artifact_names = zf.read("names.txt")
            if artifact_names != expected_names:
                raise UnsafeArtifactError("names.txt inside trusted challenge artifact does not match expected names.txt byte-for-byte")

            out_path = out_path.resolve()
            out_path.parent.mkdir(parents=True, exist_ok=True)
            fd, tmp_name = tempfile.mkstemp(prefix=".challenge-", dir=out_path.parent)
            os.close(fd)
            tmp_path = Path(tmp_name)
            try:
                written = 0
                with zf.open("challenge.ndjson", "r") as src, tmp_path.open("wb") as dst:
                    while True:
                        chunk = src.read(65536)
                        if not chunk:
                            break
                        dst.write(chunk)
                        written += len(chunk)
                if written == 0:
                    raise UnsafeArtifactError("challenge.ndjson inside trusted artifact is empty")
                os.replace(tmp_path, out_path)
                return written
            except BaseException:
                if tmp_path.exists():
                    tmp_path.unlink()
                raise
    except zipfile.BadZipFile as exc:
        raise UnsafeArtifactError(f"corrupt challenge zip: {exc}") from exc


def extract_deps_zip(zip_path: Path, out_dir: Path) -> int:
    """Validate deps artifact zip and safely extract its inner tar archive into `out_dir`."""
    try:
        with zipfile.ZipFile(zip_path, "r") as zf:
            non_dirs = _validate_zip_members(zf)
            if len(non_dirs) != 1 or not DEPS_ARCHIVE_NAME_RE.match(non_dirs[0].filename):
                raise UnsafeArtifactError(
                    f"unexpected deps zip members: {[zi.filename for zi in non_dirs]}"
                )
            inner_name = non_dirs[0].filename
            with tempfile.TemporaryDirectory(prefix="ot-trusted-deps-") as td:
                archive_path = Path(td) / inner_name
                with zf.open(non_dirs[0], "r") as src, archive_path.open("wb") as dst:
                    shutil.copyfileobj(src, dst, length=65536)
                return extract_deps_archive(archive_path, out_dir)
    except zipfile.BadZipFile as exc:
        raise UnsafeArtifactError(f"corrupt deps zip: {exc}") from exc


def is_trusted_run(
    run: dict[str, Any],
    *,
    repo: str,
    mode: str,
    base_sha: str,
) -> bool:
    """Enforce the strict 5-point run-level trust predicates (point 6 is artifact match)."""
    if not isinstance(run, dict):
        return False
    if run.get("event") != "push":
        return False
    if run.get("head_branch") != "main":
        return False
    if run.get("conclusion") != "success":
        return False
    if "status" in run and run.get("status") != "completed":
        return False
    repo_obj = run.get("repository")
    if not isinstance(repo_obj, dict) or repo_obj.get("full_name") != repo:
        return False
    head_repo = run.get("head_repository")
    if head_repo is not None:
        if not isinstance(head_repo, dict) or head_repo.get("full_name") != repo:
            return False
    if mode == "challenge":
        if run.get("head_sha") != base_sha:
            return False
    return True


def _api_headers(token: str) -> dict[str, str]:
    return {
        "Authorization": f"Bearer {token}",
        "Accept": "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28",
        "User-Agent": "opentheory-comparator-trusted-fetch",
    }


def _api_get_json(url: str, token: str) -> dict[str, Any]:
    req = urllib.request.Request(url, headers=_api_headers(token))
    with urllib.request.urlopen(req, timeout=HTTP_TIMEOUT_S) as resp:
        data = json.loads(resp.read().decode("utf-8"))
    if not isinstance(data, dict):
        raise ValueError("unexpected non-object JSON response from GitHub API")
    return data


def _download_artifact_zip(download_url: str, token: str, api_base: str, dest: Path) -> None:
    """Download artifact zip without ever leaking Authorization across a 302 redirect."""
    api_prefix = api_base.rstrip("/") + "/"
    if not download_url.startswith(api_prefix):
        raise UnsafeArtifactError(f"artifact download URL outside expected API origin: {download_url}")

    no_redirect = urllib.request.build_opener(_NoRedirectHandler())
    req = urllib.request.Request(download_url, headers=_api_headers(token))
    try:
        with no_redirect.open(req, timeout=DOWNLOAD_TIMEOUT_S) as resp:
            with dest.open("wb") as out:
                shutil.copyfileobj(resp, out, length=65536)
            return
    except urllib.error.HTTPError as exc:
        try:
            if exc.code not in (301, 302, 303, 307, 308):
                raise
            location = exc.headers.get("Location")
            if not location:
                raise
        finally:
            exc.close()
        if api_base.startswith("https://") and not location.startswith("https://"):
            raise UnsafeArtifactError(f"refusing non-HTTPS artifact redirect: {location}")
        redir_req = urllib.request.Request(
            location,
            headers={"User-Agent": "opentheory-comparator-trusted-fetch"},
        )
        with urllib.request.urlopen(redir_req, timeout=DOWNLOAD_TIMEOUT_S) as resp:
            with dest.open("wb") as out:
                shutil.copyfileobj(resp, out, length=65536)


def fetch_artifact(
    *,
    mode: str,
    repo: str,
    base_sha: str,
    deps_sha: str,
    names_path: Path | None,
    names_sha: str,
    out_path: Path,
    token: str,
    api_base: str = DEFAULT_API_BASE,
) -> bool:
    """Find, verify, download, and extract a trusted artifact. Returns True on verified hit."""
    if not token:
        print("[INFO] GITHUB_TOKEN is not set; falling back to full build")
        return False
    if not REPO_RE.match(repo):
        print(f"[INFO] invalid repo format {repo!r}; falling back to full build")
        return False

    base_sha = base_sha.lower()
    deps_sha = deps_sha.lower()
    names_sha = names_sha.lower()

    if mode == "challenge":
        if not HEX_SHA_RE.match(base_sha):
            print("[INFO] missing or invalid base_sha; falling back to full build")
            return False
        if names_path is None or not names_path.is_file() or names_path.is_symlink():
            print("[INFO] missing or invalid --names path; falling back to full build")
            return False
        computed_names_sha = compute_names_sha(names_path)
        if names_sha:
            if not HEX_KEY_RE.match(names_sha) or names_sha.lower()[:16] != computed_names_sha:
                print("[WARN] rejected unsafe trusted artifact: --names-sha does not match --names")
                return False
        else:
            names_sha = computed_names_sha
        expected_artifact = f"trusted-challenge-{base_sha[:12]}-{names_sha[:16]}"
    elif mode == "deps":
        if not HEX_KEY_RE.match(deps_sha):
            print("[INFO] missing or invalid deps_sha; falling back to full build")
            return False
        expected_artifact = f"trusted-deps-{deps_sha[:16]}"
    else:
        print(f"[INFO] unknown mode {mode!r}; falling back to full build")
        return False

    api_root = api_base.rstrip("/")
    runs_url = (
        f"{api_root}/repos/{repo}/actions/workflows/{WORKFLOW_FILE}/runs"
        "?event=push&branch=main&status=success&per_page=30"
    )
    try:
        runs_payload = _api_get_json(runs_url, token)
    except (urllib.error.URLError, TimeoutError, ValueError, OSError) as exc:
        print(f"[INFO] failed to query workflow runs ({exc}); falling back to full build")
        return False

    runs = runs_payload.get("workflow_runs")
    if not isinstance(runs, list):
        print("[INFO] unexpected workflow_runs response; falling back to full build")
        return False

    for run in runs:
        if not is_trusted_run(run, repo=repo, mode=mode, base_sha=base_sha):
            continue
        run_id = run.get("id")
        if not isinstance(run_id, int) or isinstance(run_id, bool):
            continue

        arts_url = f"{api_root}/repos/{repo}/actions/runs/{run_id}/artifacts?per_page=100"
        try:
            arts_payload = _api_get_json(arts_url, token)
        except (urllib.error.URLError, TimeoutError, ValueError, OSError) as exc:
            print(f"[INFO] failed to list artifacts for run {run_id} ({exc}); falling back to full build")
            return False

        artifacts = arts_payload.get("artifacts")
        if not isinstance(artifacts, list):
            continue

        match = None
        for art in artifacts:
            if not isinstance(art, dict):
                continue
            if art.get("name") != expected_artifact:
                continue
            if art.get("expired", False):
                continue
            url = art.get("archive_download_url")
            if isinstance(url, str) and url:
                match = art
                break

        if match is None:
            continue

        download_url = match["archive_download_url"]
        print(f"[INFO] found trusted artifact {expected_artifact} from push-to-main run {run_id}")
        with tempfile.TemporaryDirectory(prefix="ot-trusted-zip-") as td:
            zip_path = Path(td) / "artifact.zip"
            try:
                _download_artifact_zip(download_url, token, api_root, zip_path)
            except UnsafeArtifactError as exc:
                print(f"[WARN] rejected unsafe trusted artifact: {exc}")
                return False
            except (urllib.error.URLError, TimeoutError, OSError) as exc:
                print(f"[INFO] failed to download artifact {expected_artifact} ({exc}); falling back to full build")
                return False

            try:
                if mode == "challenge":
                    assert names_path is not None
                    nbytes = extract_challenge_zip(zip_path, names_path, out_path)
                    print(f"[OK] restored trusted challenge ({nbytes / 1e6:.1f} MB) -> {out_path}")
                else:
                    nfiles = extract_deps_zip(zip_path, out_path)
                    print(f"[OK] restored trusted deps ({nfiles} files) -> {out_path}")
                return True
            except MissingToolError as exc:
                print(f"[INFO] {exc}; falling back to full build")
                return False
            except UnsafeArtifactError as exc:
                print(f"[WARN] rejected unsafe trusted artifact: {exc}")
                return False

    print(f"[INFO] no matching trusted artifact {expected_artifact}; falling back to full build")
    return False


def _cmd_keys(args: argparse.Namespace) -> int:
    trusted = args.trusted.resolve()
    deps_sha = compute_deps_sha(trusted)
    print(f"DEPS_SHA={deps_sha}")
    outputs = {"deps_sha": deps_sha}
    if args.names is not None:
        names_sha = compute_names_sha(args.names.resolve())
        print(f"NAMES_SHA={names_sha}")
        outputs["names_sha"] = names_sha
    if args.base_sha:
        base_short = args.base_sha.lower()[:12]
        print(f"BASE_SHORT={base_short}")
        outputs["base_short"] = base_short
    _write_github_output(args.github_output, outputs)
    return 0


def _cmd_pack_deps(args: argparse.Namespace) -> int:
    pack_deps(args.project, args.out)
    return 0


def _cmd_fetch(args: argparse.Namespace) -> int:
    token = os.environ.get("GITHUB_TOKEN", "").strip()
    hit = fetch_artifact(
        mode=args.mode,
        repo=args.repo,
        base_sha=args.base_sha or "",
        deps_sha=args.deps_sha or "",
        names_path=args.names,
        names_sha=args.names_sha or "",
        out_path=args.out,
        token=token,
        api_base=args.api_base,
    )
    _write_github_output(args.github_output, {"hit": "true" if hit else "false"})
    return 0


def build_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(
        description=__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_keys = sub.add_parser("keys", help="Compute deterministic DEPS_SHA and optional NAMES_SHA")
    p_keys.add_argument("--trusted", type=Path, required=True)
    p_keys.add_argument("--names", type=Path, default=None)
    p_keys.add_argument("--base-sha", type=str, default="")
    p_keys.add_argument("--github-output", type=Path, default=None)
    p_keys.set_defaults(func=_cmd_keys)

    p_pack = sub.add_parser("pack-deps", help="Pack non-mathlib/batteries .lake/packages/<pkg>/.lake")
    p_pack.add_argument("--project", type=Path, required=True)
    p_pack.add_argument("--out", type=Path, required=True)
    p_pack.set_defaults(func=_cmd_pack_deps)

    p_fetch = sub.add_parser("fetch", help="Fetch and verify a trusted push-to-main artifact")
    p_fetch.add_argument("--mode", choices=["challenge", "deps"], required=True)
    p_fetch.add_argument("--repo", type=str, required=True)
    p_fetch.add_argument("--base-sha", type=str, default="")
    p_fetch.add_argument("--deps-sha", type=str, default="")
    p_fetch.add_argument("--names", type=Path, default=None)
    p_fetch.add_argument("--names-sha", type=str, default="")
    p_fetch.add_argument("--out", type=Path, required=True)
    p_fetch.add_argument("--github-output", type=Path, default=None)
    p_fetch.add_argument("--api-base", type=str, default=DEFAULT_API_BASE)
    p_fetch.set_defaults(func=_cmd_fetch)

    return ap


def main(argv: list[str] | None = None) -> int:
    ap = build_parser()
    args = ap.parse_args(argv)
    try:
        return args.func(args)
    except Exception as exc:
        if args.cmd == "fetch":
            print(f"[INFO] unexpected fetch error ({exc}); falling back to full build")
            _write_github_output(getattr(args, "github_output", None), {"hit": "false"})
            return 0
        print(f"[ERROR] {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
