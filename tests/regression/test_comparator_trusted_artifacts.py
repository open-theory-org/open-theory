"""Regression and adversarial tests for verifier/backends/formal/comparator/fetch_trusted_artifact.py.

Verifies key determinism, deps pack/extract round-trips, strict 6-point push-to-main trust checks,
byte-for-byte challenge names.txt verification, two-pass tar/zip attack rejection (zero partial
writes), and clean exit-0 fallback on misses or rejections.
"""
from __future__ import annotations

import hashlib
import importlib.util
import io
import json
import os
import shutil
import stat
import subprocess
import sys
import tarfile
import tempfile
import unittest
import urllib.error
import warnings
import zipfile
from email.message import Message
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "verifier/backends/formal/comparator/fetch_trusted_artifact.py"
COMPARATOR_YML = ROOT / ".github/workflows/comparator.yml"

_SPEC = importlib.util.spec_from_file_location("fetch_trusted_artifact", SCRIPT)
assert _SPEC is not None and _SPEC.loader is not None
fta = importlib.util.module_from_spec(_SPEC)
_SPEC.loader.exec_module(fta)


def _run_cli(*args: str, env: dict[str, str] | None = None) -> subprocess.CompletedProcess:
    run_env = os.environ.copy()
    if env is not None:
        run_env.update(env)
    return subprocess.run(
        [sys.executable, str(SCRIPT), *args],
        capture_output=True,
        text=True,
        env=run_env,
    )


def _make_trusted_dir(
    path: Path,
    toolchain: str = "leanprover/lean4:v4.35.0\n",
    lakefile: str = "import Lake\n",
    manifest: str = '{"version": "1.3.0"}\n',
) -> Path:
    path.mkdir(parents=True, exist_ok=True)
    (path / "lean-toolchain").write_text(toolchain, encoding="utf-8")
    (path / "lakefile.lean").write_text(lakefile, encoding="utf-8")
    (path / "lake-manifest.json").write_text(manifest, encoding="utf-8")
    return path


def _make_packages_tree(root: Path, *, with_lake: bool = True) -> Path:
    """Create a realistic `.lake/packages/` layout with mathlib, batteries, and third-party pkgs."""
    pkgs = root / ".lake" / "packages"
    for pkg in ("mathlib", "batteries", "hironaka", "TorchLean", "StatsMLlib"):
        pdir = pkgs / pkg
        pdir.mkdir(parents=True, exist_ok=True)
        (pdir / "lakefile.lean").write_text(f"-- {pkg} lakefile\n", encoding="utf-8")
        (pdir / f"{pkg}.lean").write_text(f"-- {pkg} source\n", encoding="utf-8")
        if with_lake:
            build = pdir / ".lake" / "build" / "lib" / "lean"
            build.mkdir(parents=True, exist_ok=True)
            (build / f"{pkg}.olean").write_bytes(f"olean-{pkg}".encode())
            (build / f"{pkg}.trace").write_text(f"trace-{pkg}\n", encoding="utf-8")
    return root


def _build_tar_gz_bytes(members: list[tuple[tarfile.TarInfo, bytes | None]]) -> bytes:
    buf = io.BytesIO()
    with tarfile.open(fileobj=buf, mode="w:gz") as tf:
        for ti, payload in members:
            if payload is not None:
                ti.size = len(payload)
                tf.addfile(ti, io.BytesIO(payload))
            else:
                tf.addfile(ti)
    return buf.getvalue()


def _build_zip_bytes(entries: list[tuple[str | zipfile.ZipInfo, bytes]]) -> bytes:
    buf = io.BytesIO()
    with warnings.catch_warnings():
        warnings.simplefilter("ignore", UserWarning)
        with zipfile.ZipFile(buf, "w", compression=zipfile.ZIP_DEFLATED) as zf:
            for name_or_info, data in entries:
                zf.writestr(name_or_info, data)
    return buf.getvalue()


class _FakeResponse(io.BytesIO):
    def __init__(self, body: bytes):
        super().__init__(body)

    def __enter__(self):
        return self

    def __exit__(self, *exc):
        self.close()
        return False


class _MockGitHubAPI:
    """In-memory mock for GitHub Actions REST endpoints and optional 302 artifact redirect."""

    def __init__(
        self,
        *,
        runs: list[dict],
        artifacts_by_run: dict[int, list[dict]],
        zips_by_url: dict[str, bytes],
        redirect_url: str | None = None,
    ):
        self.runs = runs
        self.artifacts_by_run = artifacts_by_run
        self.zips_by_url = zips_by_url
        self.redirect_url = redirect_url
        self.requests: list[tuple[str, dict[str, str]]] = []

    def _record(self, req) -> tuple[str, dict[str, str]]:
        url = req.full_url if hasattr(req, "full_url") else str(req)
        headers = {k.lower(): v for k, v in (req.header_items() if hasattr(req, "header_items") else [])}
        self.requests.append((url, headers))
        return url, headers

    def urlopen(self, req, timeout=None):
        url, _headers = self._record(req)
        if "/actions/workflows/comparator.yml/runs" in url:
            return _FakeResponse(json.dumps({"workflow_runs": self.runs}).encode())
        if "/actions/runs/" in url and "/artifacts" in url:
            run_id = int(url.split("/actions/runs/")[1].split("/artifacts")[0])
            arts = self.artifacts_by_run.get(run_id, [])
            return _FakeResponse(json.dumps({"artifacts": arts}).encode())
        if self.redirect_url and url == self.redirect_url:
            # Blob URL serves the single redirected zip.
            only_zip = next(iter(self.zips_by_url.values()))
            return _FakeResponse(only_zip)
        if url in self.zips_by_url:
            return _FakeResponse(self.zips_by_url[url])
        raise urllib.error.HTTPError(url, 404, "Not Found", Message(), None)

    def no_redirect_open(self, req, timeout=None):
        url, _headers = self._record(req)
        if url in self.zips_by_url:
            if self.redirect_url:
                hdrs = Message()
                hdrs["Location"] = self.redirect_url
                raise urllib.error.HTTPError(url, 302, "Found", hdrs, None)
            return _FakeResponse(self.zips_by_url[url])
        raise urllib.error.HTTPError(url, 404, "Not Found", Message(), None)

    def build_opener(self, *handlers):
        api = self

        class _Opener:
            def open(self, req, timeout=None):
                return api.no_redirect_open(req, timeout=timeout)

        return _Opener()


def _valid_run(
    *,
    run_id: int = 101,
    event: str = "push",
    head_branch: str = "main",
    conclusion: str = "success",
    status: str = "completed",
    repo: str = "open-theory-org/open-theory",
    head_repo: str | None = "open-theory-org/open-theory",
    head_sha: str = "a" * 40,
) -> dict:
    run = {
        "id": run_id,
        "event": event,
        "head_branch": head_branch,
        "conclusion": conclusion,
        "status": status,
        "head_sha": head_sha,
        "repository": {"full_name": repo},
    }
    if head_repo is not None:
        run["head_repository"] = {"full_name": head_repo}
    return run


class KeysTests(unittest.TestCase):
    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp(prefix="ot-trusted-keys-"))

    def tearDown(self):
        shutil.rmtree(self.tmp)

    def test_keys_deterministic_and_exact_formula(self):
        trusted = _make_trusted_dir(self.tmp / "trusted")
        names = self.tmp / "names.txt"
        names.write_text("OpenTheory.a\nOpenTheory.b\n", encoding="utf-8")
        gh_out = self.tmp / "gh_output.txt"

        expected_deps = hashlib.sha256(
            b"leanprover/lean4:v4.35.0\n\x00import Lake\n\x00{\"version\": \"1.3.0\"}\n"
        ).hexdigest()[:16]
        expected_names = hashlib.sha256(names.read_bytes()).hexdigest()[:16]

        res1 = _run_cli(
            "keys",
            "--trusted", str(trusted),
            "--names", str(names),
            "--base-sha", "0123456789abcdef" + "0" * 24,
            "--github-output", str(gh_out),
        )
        res2 = _run_cli("keys", "--trusted", str(trusted), "--names", str(names))

        self.assertEqual(res1.returncode, 0, res1.stderr)
        self.assertEqual(res2.returncode, 0, res2.stderr)
        self.assertIn(f"DEPS_SHA={expected_deps}", res1.stdout)
        self.assertIn(f"NAMES_SHA={expected_names}", res1.stdout)
        self.assertIn("BASE_SHORT=0123456789ab", res1.stdout)
        self.assertIn(f"DEPS_SHA={expected_deps}", res2.stdout)

        out_lines = dict(line.split("=", 1) for line in gh_out.read_text().splitlines())
        self.assertEqual(out_lines["deps_sha"], expected_deps)
        self.assertEqual(out_lines["names_sha"], expected_names)
        self.assertEqual(out_lines["base_short"], "0123456789ab")

    def test_keys_sensitive_to_every_pinned_input(self):
        base = _make_trusted_dir(self.tmp / "base")
        k0 = fta.compute_deps_sha(base)

        t1 = _make_trusted_dir(self.tmp / "t1", toolchain="leanprover/lean4:v4.36.0\n")
        t2 = _make_trusted_dir(self.tmp / "t2", lakefile="import Lake\n-- edit\n")
        t3 = _make_trusted_dir(self.tmp / "t3", manifest='{"version": "1.4.0"}\n')

        self.assertNotEqual(k0, fta.compute_deps_sha(t1))
        self.assertNotEqual(k0, fta.compute_deps_sha(t2))
        self.assertNotEqual(k0, fta.compute_deps_sha(t3))

        n1 = self.tmp / "n1.txt"
        n2 = self.tmp / "n2.txt"
        n1.write_text("OpenTheory.a\n")
        n2.write_text("OpenTheory.a\nOpenTheory.b\n")
        self.assertNotEqual(fta.compute_names_sha(n1), fta.compute_names_sha(n2))

    def test_keys_rejects_symlink(self):
        trusted = _make_trusted_dir(self.tmp / "trusted")
        other = self.tmp / "other.lean"
        other.write_text("import Lake\n")
        (trusted / "lakefile.lean").unlink()
        (trusted / "lakefile.lean").symlink_to(other)
        res = _run_cli("keys", "--trusted", str(trusted))
        self.assertEqual(res.returncode, 1)


class PackAndExtractRoundTripTests(unittest.TestCase):
    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp(prefix="ot-trusted-pack-"))

    def tearDown(self):
        shutil.rmtree(self.tmp)

    def _assert_round_trip(self, archive_name: str, env: dict[str, str] | None = None):
        src = _make_packages_tree(self.tmp / f"src-{archive_name}", with_lake=True)
        # Put a symlink inside a package .lake to confirm pack-deps safely skips symlinks.
        (src / ".lake/packages/hironaka/.lake/dangling").symlink_to("/etc/passwd")
        out_archive = self.tmp / archive_name

        res = _run_cli("pack-deps", "--project", str(src), "--out", str(out_archive), env=env)
        self.assertEqual(res.returncode, 0, res.stderr + res.stdout)

        actual_archive = out_archive
        if not actual_archive.exists() and archive_name.endswith(".tar.zst"):
            actual_archive = out_archive.with_name(archive_name[: -len(".tar.zst")] + ".tar.gz")
        self.assertTrue(actual_archive.is_file(), f"expected archive at {actual_archive}")

        # Inspect every member of the packed archive.
        compression = fta._detect_compression(actual_archive)
        member_names: list[str] = []
        with fta._open_tar_stream(actual_archive, compression) as tf:
            for m in tf:
                self.assertTrue(m.isfile() or m.isdir(), f"unexpected member type: {m.type}")
                self.assertFalse(m.name.startswith("/"))
                self.assertNotIn("..", m.name.split("/"))
                self.assertRegex(m.name, fta.DEPS_MEMBER_RE)
                self.assertNotIn(".lake/packages/mathlib/", m.name)
                self.assertNotIn(".lake/packages/batteries/", m.name)
                member_names.append(m.name)

        self.assertIn(".lake/packages/hironaka/.lake/build/lib/lean/hironaka.olean", member_names)
        self.assertIn(".lake/packages/TorchLean/.lake/build/lib/lean/TorchLean.olean", member_names)
        self.assertIn(".lake/packages/StatsMLlib/.lake/build/lib/lean/StatsMLlib.olean", member_names)
        self.assertNotIn(".lake/packages/hironaka/.lake/dangling", member_names)

        # Extract into a fresh destination that has package dirs (and mathlib/batteries .lake untouched).
        dst = _make_packages_tree(self.tmp / f"dst-{archive_name}", with_lake=False)
        mathlib_marker = dst / ".lake/packages/mathlib/.lake/keep.olean"
        mathlib_marker.parent.mkdir(parents=True)
        mathlib_marker.write_bytes(b"original-mathlib")

        nfiles = fta.extract_deps_archive(actual_archive, dst)
        self.assertEqual(nfiles, 6)  # 3 packages * (olean + trace)
        self.assertEqual(
            (dst / ".lake/packages/hironaka/.lake/build/lib/lean/hironaka.olean").read_bytes(),
            b"olean-hironaka",
        )
        self.assertEqual(
            (dst / ".lake/packages/TorchLean/.lake/build/lib/lean/TorchLean.olean").read_bytes(),
            b"olean-TorchLean",
        )
        self.assertEqual(
            (dst / ".lake/packages/StatsMLlib/.lake/build/lib/lean/StatsMLlib.olean").read_bytes(),
            b"olean-StatsMLlib",
        )
        self.assertEqual(mathlib_marker.read_bytes(), b"original-mathlib")

    def test_pack_and_extract_zstd_or_default(self):
        self._assert_round_trip("deps.tar.zst")

    def test_pack_and_extract_gzip(self):
        self._assert_round_trip("deps.tar.gz")

    def test_pack_falls_back_to_gzip_without_zstd_on_path(self):
        self._assert_round_trip("no-zstd.tar.zst", env={"PATH": ""})
        self.assertTrue((self.tmp / "no-zstd.tar.gz").is_file())


class TrustValidationTests(unittest.TestCase):
    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp(prefix="ot-trusted-fetch-"))
        self.repo = "open-theory-org/open-theory"
        self.base_sha = "a" * 40
        self.deps_sha = "1" * 16
        self.names_path = self.tmp / "names.txt"
        self.names_path.write_text("OpenTheory.done\n", encoding="utf-8")
        self.names_sha = fta.compute_names_sha(self.names_path)

    def tearDown(self):
        shutil.rmtree(self.tmp)

    def _run_fetch(self, api: _MockGitHubAPI, *, mode: str, out: Path, token: str = "tok") -> bool:
        with mock.patch.object(fta.urllib.request, "urlopen", side_effect=api.urlopen), \
             mock.patch.object(fta.urllib.request, "build_opener", side_effect=api.build_opener):
            return fta.fetch_artifact(
                mode=mode,
                repo=self.repo,
                base_sha=self.base_sha,
                deps_sha=self.deps_sha,
                names_path=self.names_path if mode == "challenge" else None,
                names_sha=self.names_sha if mode == "challenge" else "",
                out_path=out,
                token=token,
            )

    def _challenge_zip(self, names_bytes: bytes | None = None, challenge_bytes: bytes = b'{"ok":1}\n') -> bytes:
        nb = self.names_path.read_bytes() if names_bytes is None else names_bytes
        return _build_zip_bytes([("names.txt", nb), ("challenge.ndjson", challenge_bytes)])

    def test_challenge_hit_with_302_strips_auth_header(self):
        art_name = f"trusted-challenge-{self.base_sha[:12]}-{self.names_sha}"
        dl_url = f"https://api.github.com/repos/{self.repo}/actions/artifacts/77/zip"
        blob_url = "https://pipelines.actions.githubusercontent.com/sas-blob"
        api = _MockGitHubAPI(
            runs=[_valid_run(run_id=101, head_sha=self.base_sha)],
            artifacts_by_run={101: [{"name": art_name, "expired": False, "archive_download_url": dl_url}]},
            zips_by_url={dl_url: self._challenge_zip(challenge_bytes=b'{"decl":"OpenTheory.done"}\n')},
            redirect_url=blob_url,
        )
        out = self.tmp / "challenge.ndjson"
        hit = self._run_fetch(api, mode="challenge", out=out)
        self.assertTrue(hit)
        self.assertEqual(out.read_bytes(), b'{"decl":"OpenTheory.done"}\n')

        # Confirm Authorization header was sent to GitHub API and NOT leaked to blob redirect.
        api_reqs = [hdrs for url, hdrs in api.requests if url == dl_url]
        blob_reqs = [hdrs for url, hdrs in api.requests if url == blob_url]
        self.assertEqual(len(api_reqs), 1)
        self.assertIn("authorization", api_reqs[0])
        self.assertEqual(len(blob_reqs), 1)
        self.assertNotIn("authorization", blob_reqs[0])

    def test_rejects_non_https_redirect_from_https_api(self):
        art_name = f"trusted-challenge-{self.base_sha[:12]}-{self.names_sha}"
        dl_url = f"https://api.github.com/repos/{self.repo}/actions/artifacts/77/zip"
        api = _MockGitHubAPI(
            runs=[_valid_run(run_id=101, head_sha=self.base_sha)],
            artifacts_by_run={101: [{"name": art_name, "expired": False, "archive_download_url": dl_url}]},
            zips_by_url={dl_url: self._challenge_zip()},
            redirect_url="http://evil.example/artifact.zip",
        )
        out = self.tmp / "challenge.ndjson"
        self.assertFalse(self._run_fetch(api, mode="challenge", out=out))
        self.assertFalse(out.exists())

    def test_rejects_untrusted_runs_for_all_six_invariants(self):
        art_name = f"trusted-challenge-{self.base_sha[:12]}-{self.names_sha}"
        dl_url = f"https://api.github.com/repos/{self.repo}/actions/artifacts/77/zip"

        bad_cases = [
            ("event=pull_request", _valid_run(event="pull_request", head_sha=self.base_sha), art_name, False),
            ("event=workflow_dispatch", _valid_run(event="workflow_dispatch", head_sha=self.base_sha), art_name, False),
            ("branch!=main", _valid_run(head_branch="feat/evil", head_sha=self.base_sha), art_name, False),
            ("conclusion=failure", _valid_run(conclusion="failure", head_sha=self.base_sha), art_name, False),
            ("status=in_progress", _valid_run(status="in_progress", head_sha=self.base_sha), art_name, False),
            ("wrong repo", _valid_run(repo="attacker/open-theory", head_sha=self.base_sha), art_name, False),
            ("wrong head_repo", _valid_run(head_repo="attacker/open-theory", head_sha=self.base_sha), art_name, False),
            ("wrong head_sha", _valid_run(head_sha="b" * 40), art_name, False),
            ("wrong artifact name", _valid_run(head_sha=self.base_sha), art_name + "-extra", False),
            ("expired artifact", _valid_run(head_sha=self.base_sha), art_name, True),
        ]

        for label, bad_run, name, expired in bad_cases:
            with self.subTest(label):
                out = self.tmp / f"out-{label.replace(' ', '_')}.ndjson"
                api = _MockGitHubAPI(
                    runs=[bad_run],
                    artifacts_by_run={bad_run["id"]: [{"name": name, "expired": expired, "archive_download_url": dl_url}]},
                    zips_by_url={dl_url: self._challenge_zip()},
                )
                self.assertFalse(self._run_fetch(api, mode="challenge", out=out))
                self.assertFalse(out.exists())

    def test_deps_mode_reuses_older_push_to_main_with_matching_deps_sha(self):
        art_name = f"trusted-deps-{self.deps_sha}"
        dl_url = f"https://api.github.com/repos/{self.repo}/actions/artifacts/88/zip"

        ti = tarfile.TarInfo(name=".lake/packages/hironaka/.lake/build/H.olean")
        ti.type = tarfile.REGTYPE
        tar_bytes = _build_tar_gz_bytes([(ti, b"prebuilt-hironaka")])
        zip_bytes = _build_zip_bytes([("deps.tar.gz", tar_bytes)])

        # Run 202 is a PR (must be ignored), run 201 is push-to-main without the artifact,
        # run 200 is an older push-to-main (different head_sha) with the matching deps_sha.
        api = _MockGitHubAPI(
            runs=[
                _valid_run(run_id=202, event="pull_request", head_sha=self.base_sha),
                _valid_run(run_id=201, head_sha="c" * 40),
                _valid_run(run_id=200, head_sha="b" * 40),
            ],
            artifacts_by_run={
                202: [{"name": art_name, "expired": False, "archive_download_url": dl_url}],
                201: [{"name": "trusted-deps-deadbeefdeadbeef", "expired": False, "archive_download_url": dl_url}],
                200: [{"name": art_name, "expired": False, "archive_download_url": dl_url}],
            },
            zips_by_url={dl_url: zip_bytes},
        )
        dst = _make_packages_tree(self.tmp / "trusted-checkout", with_lake=False)
        hit = self._run_fetch(api, mode="deps", out=dst)
        self.assertTrue(hit)
        self.assertEqual(
            (dst / ".lake/packages/hironaka/.lake/build/H.olean").read_bytes(),
            b"prebuilt-hironaka",
        )

    def test_rejects_challenge_mismatched_names_bytes(self):
        art_name = f"trusted-challenge-{self.base_sha[:12]}-{self.names_sha}"
        dl_url = f"https://api.github.com/repos/{self.repo}/actions/artifacts/77/zip"
        api = _MockGitHubAPI(
            runs=[_valid_run(run_id=101, head_sha=self.base_sha)],
            artifacts_by_run={101: [{"name": art_name, "expired": False, "archive_download_url": dl_url}]},
            zips_by_url={dl_url: self._challenge_zip(names_bytes=b"OpenTheory.tampered\n")},
        )
        out = self.tmp / "challenge.ndjson"
        self.assertFalse(self._run_fetch(api, mode="challenge", out=out))
        self.assertFalse(out.exists())

    def test_clean_fallback_without_token_or_runs(self):
        gh_out = self.tmp / "gh_out.txt"
        res = _run_cli(
            "fetch",
            "--mode", "deps",
            "--repo", self.repo,
            "--base-sha", self.base_sha,
            "--deps-sha", self.deps_sha,
            "--out", str(self.tmp),
            "--github-output", str(gh_out),
            env={"GITHUB_TOKEN": ""},
        )
        self.assertEqual(res.returncode, 0, res.stderr + res.stdout)
        self.assertIn("falling back to full build", res.stdout)
        self.assertEqual(gh_out.read_text().strip(), "hit=false")

        # Empty workflow runs -> exit 0, hit=false
        api = _MockGitHubAPI(runs=[], artifacts_by_run={}, zips_by_url={})
        self.assertFalse(self._run_fetch(api, mode="deps", out=self.tmp))


class AdversarialArchiveTests(unittest.TestCase):
    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp(prefix="ot-trusted-adv-"))
        self.names_path = self.tmp / "names.txt"
        self.names_path.write_text("OpenTheory.done\n", encoding="utf-8")

    def tearDown(self):
        shutil.rmtree(self.tmp)

    def _write_zip(self, name: str, entries: list[tuple[str | zipfile.ZipInfo, bytes]]) -> Path:
        p = self.tmp / name
        p.write_bytes(_build_zip_bytes(entries))
        return p

    def test_challenge_zip_rejects_traversal_abs_symlink_extra_dup_empty(self):
        nb = self.names_path.read_bytes()

        sym_zi = zipfile.ZipInfo("challenge.ndjson")
        sym_zi.external_attr = (stat.S_IFLNK | 0o777) << 16

        cases: list[tuple[str, list[tuple[str | zipfile.ZipInfo, bytes]]]] = [
            ("path_traversal", [("names.txt", nb), ("../challenge.ndjson", b"x")]),
            ("absolute_path", [("names.txt", nb), ("/etc/passwd", b"x")]),
            ("zip_symlink", [("names.txt", nb), (sym_zi, b"/etc/passwd")]),
            ("extra_file", [("names.txt", nb), ("challenge.ndjson", b"x"), ("evil.sh", b"rm -rf /")]),
            ("duplicate_names", [("names.txt", nb), ("names.txt", b"evil"), ("challenge.ndjson", b"x")]),
            ("empty_challenge", [("names.txt", nb), ("challenge.ndjson", b"")]),
            ("backslash_path", [("names.txt", nb), ("..\\challenge.ndjson", b"x")]),
        ]
        for label, entries in cases:
            with self.subTest(label):
                zp = self._write_zip(f"{label}.zip", entries)
                out = self.tmp / f"{label}.ndjson"
                with self.assertRaises(fta.UnsafeArtifactError):
                    fta.extract_challenge_zip(zp, self.names_path, out)
                self.assertFalse(out.exists())

    def test_deps_tar_rejects_all_malicious_members_with_zero_partial_writes(self):
        def reg(name: str, payload: bytes = b"x") -> tuple[tarfile.TarInfo, bytes]:
            ti = tarfile.TarInfo(name=name)
            ti.type = tarfile.REGTYPE
            return ti, payload

        def sym(name: str, target: str) -> tuple[tarfile.TarInfo, None]:
            ti = tarfile.TarInfo(name=name)
            ti.type = tarfile.SYMTYPE
            ti.linkname = target
            return ti, None

        def hlink(name: str, target: str) -> tuple[tarfile.TarInfo, None]:
            ti = tarfile.TarInfo(name=name)
            ti.type = tarfile.LNKTYPE
            ti.linkname = target
            return ti, None

        def dev(name: str, kind: bytes) -> tuple[tarfile.TarInfo, None]:
            ti = tarfile.TarInfo(name=name)
            ti.type = kind
            return ti, None

        # Prepend a valid member to EVERY attack to prove Pass 1 aborts before writing ANYTHING!
        benign = reg(".lake/packages/hironaka/.lake/build/Benign.olean", b"should-not-be-written")

        attacks: list[tuple[str, list[tuple[tarfile.TarInfo, bytes | None]]]] = [
            ("traversal_root", [benign, reg("../lakefile.lean")]),
            ("traversal_nested", [benign, reg(".lake/packages/hironaka/.lake/../../evil.lean")]),
            ("absolute_path", [benign, reg("/tmp/evil")]),
            ("absolute_lake", [benign, reg("/.lake/packages/hironaka/.lake/x")]),
            ("dot_prefix", [benign, reg("./.lake/packages/hironaka/.lake/x")]),
            ("symlink", [benign, sym(".lake/packages/hironaka/.lake/evil_link", "/etc/passwd")]),
            ("hardlink", [benign, hlink(".lake/packages/hironaka/.lake/evil_hlink", "lakefile.lean")]),
            ("fifo", [benign, dev(".lake/packages/hironaka/.lake/evil_fifo", tarfile.FIFOTYPE)]),
            ("chrdev", [benign, dev(".lake/packages/hironaka/.lake/evil_dev", tarfile.CHRTYPE)]),
            ("outside_dotlake_source", [benign, reg(".lake/packages/hironaka/Hironaka.lean")]),
            ("outside_dotlake_lakefile", [benign, reg(".lake/packages/hironaka/lakefile.lean")]),
            ("outside_dotlake_prefix_trick", [benign, reg(".lake/packages/hironaka/.lake_evil/x")]),
            ("root_build_dir", [benign, reg(".lake/build/OpenTheory.olean")]),
            ("forbidden_mathlib", [benign, reg(".lake/packages/mathlib/.lake/build/Evil.olean")]),
            ("forbidden_batteries", [benign, reg(".lake/packages/batteries/.lake/build/Evil.olean")]),
            ("nonexistent_rogue_pkg", [benign, reg(".lake/packages/rogue_pkg/.lake/build/Evil.olean")]),
            ("reg_with_trailing_slash", [benign, reg(".lake/packages/hironaka/.lake/build/")]),
            ("backslash_name", [benign, reg(".lake/packages/hironaka/.lake\\evil")]),
        ]

        for label, members in attacks:
            with self.subTest(label):
                dst = _make_packages_tree(self.tmp / f"dst-{label}", with_lake=False)
                tar_bytes = _build_tar_gz_bytes(members)
                zp = self._write_zip(f"deps-{label}.zip", [("deps.tar.gz", tar_bytes)])
                with self.assertRaises(fta.UnsafeArtifactError):
                    fta.extract_deps_zip(zp, dst)
                # Confirm Pass 1 stopped before Pass 2 wrote even the benign file!
                self.assertFalse((dst / ".lake/packages/hironaka/.lake/build/Benign.olean").exists())

    def test_deps_rejects_preexisting_symlink_at_destination(self):
        dst = _make_packages_tree(self.tmp / "dst-symlink", with_lake=False)
        escape = self.tmp / "escape"
        escape.mkdir()
        (dst / ".lake/packages/hironaka/.lake").symlink_to(escape)

        ti = tarfile.TarInfo(name=".lake/packages/hironaka/.lake/pwn.olean")
        ti.type = tarfile.REGTYPE
        zp = self._write_zip("deps-symdst.zip", [("deps.tar.gz", _build_tar_gz_bytes([(ti, b"pwn")]))])
        with self.assertRaises(fta.UnsafeArtifactError):
            fta.extract_deps_zip(zp, dst)
        self.assertFalse((escape / "pwn.olean").exists())

    def test_deps_strips_setuid_bits_on_extract(self):
        dst = _make_packages_tree(self.tmp / "dst-suid", with_lake=False)
        ti = tarfile.TarInfo(name=".lake/packages/hironaka/.lake/build/run.bin")
        ti.type = tarfile.REGTYPE
        ti.mode = 0o4755
        zp = self._write_zip("deps-suid.zip", [("deps.tar.gz", _build_tar_gz_bytes([(ti, b"bin")]))])
        self.assertEqual(fta.extract_deps_zip(zp, dst), 1)
        extracted = dst / ".lake/packages/hironaka/.lake/build/run.bin"
        mode = stat.S_IMODE(extracted.stat().st_mode)
        self.assertEqual(mode & 0o7000, 0, f"special mode bits survived: {oct(mode)}")


class WorkflowInvariantsTests(unittest.TestCase):
    def test_comparator_workflow_has_zero_actions_cache_and_has_actions_read(self):
        text = COMPARATOR_YML.read_text(encoding="utf-8")
        self.assertNotIn("actions/cache", text)
        self.assertIn("actions: read", text)


if __name__ == "__main__":
    unittest.main()
