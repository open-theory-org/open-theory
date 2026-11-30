#!/usr/bin/env python3
"""Prepare a checkout for `lake comparator`, from the trusted checkout of the base commit.

    python3 prepare.py --trusted BASE_DIR --project DIR --root ROOT.lean

- Fails if the project changes the toolchain or the dependencies (`lean-toolchain`,
  `lakefile.lean`, `lake-manifest.json`), or makes any of them a symlink: a statement means
  something only relative to them, so such a change cannot be judged against the base; a
  maintainer reviews it by hand.
- Puts the trusted copies of those three files in place, removes any other Lake configuration and
  any committed `.lake`, and adds the `ComparatorRoot` library, whose root is ROOT.lean
  (`BaseRoot.lean` or `HeadRoot.lean` from claims.py).

Run it on the base checkout (challenge, `--project` = `--trusted`) and on the pull request
checkout (solution).
"""
from __future__ import annotations

import argparse
import shutil
import sys
from pathlib import Path

PINNED = ["lean-toolchain", "lakefile.lean", "lake-manifest.json"]
ROOT_DIR = ".comparator"
ROOT_LIB = f"""
-- Added by verifier/backends/formal/comparator/prepare.py: imports every module that declares a
-- claimed theorem.
lean_lib ComparatorRoot where
  srcDir := "{ROOT_DIR}"
"""


def remove(path: Path) -> None:
    if path.is_symlink() or path.is_file():
        path.unlink()
    elif path.is_dir():
        shutil.rmtree(path)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--trusted", type=Path, required=True)
    ap.add_argument("--project", type=Path, required=True)
    ap.add_argument("--root", type=Path, required=True)
    args = ap.parse_args()
    trusted, project = args.trusted.resolve(), args.project.resolve()
    same = trusted == project

    if "ComparatorRoot" in (trusted / "lakefile.lean").read_text(encoding="utf-8"):
        print("[ERROR] the trusted lakefile.lean already declares ComparatorRoot")
        return 1
    changed = [f for f in PINNED if not same and (
        (project / f).is_symlink() or not (project / f).is_file()
        or (project / f).read_bytes() != (trusted / f).read_bytes())]
    if changed:
        print(f"[ERROR] this change modifies {', '.join(changed)}. A statement means something only "
              "relative to the toolchain and the dependencies, so comparator cannot judge it against "
              "the base: a maintainer reviews toolchain and dependency changes by hand.")
        return 1

    lakefile = (trusted / "lakefile.lean").read_text(encoding="utf-8")
    for name in ("lakefile.toml", ".lake", ROOT_DIR):
        remove(project / name)
    if not same:
        for name in PINNED:
            remove(project / name)
            shutil.copyfile(trusted / name, project / name)
    (project / "lakefile.lean").write_text(lakefile + ROOT_LIB, encoding="utf-8")
    (project / ROOT_DIR).mkdir()
    shutil.copyfile(args.root, project / ROOT_DIR / "ComparatorRoot.lean")
    print(f"[OK] {project}: toolchain and dependencies of the base, ComparatorRoot from {args.root.name}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
