#!/usr/bin/env python3
"""Statements are locked: a pull request may prove things, not change what they say.

Every Lean declaration under formal/core/ at the base commit must still exist with the same
statement: a theorem's or lemma's text up to `:=` (its proof may change), any other declaration
in full. This is the rule the MCP tool commit_proof follows, applied to every pull request however
it was made. Adding declarations is fine. Exempt: the generated atlas primitives in
formal/core/Assumptions/Generated/. They are a pure function of Mathlib and TorchLean
(tools/atlas/generate.py) and follow them on every version bump; check_atlas.py fails if a
generated file differs from tools/atlas/enumeration.json, so they cannot be hand-edited to dodge
this lock.

A maintainer can approve a deliberate statement change by labelling the pull request
`statement-change`; CI then sets ALLOW_STATEMENT_CHANGES=1 and only reports. Contributors from
forks cannot add labels.

Usage:
  python3 tests/regression/check_statement_lock.py [--base REF]

REF defaults to origin/$GITHUB_BASE_REF, else origin/main. The working tree is compared with it,
uncommitted changes included. If REF does not exist (a fresh clone with no remote) the check is
skipped. Text only: no Lean needed.
"""
from __future__ import annotations

import argparse
import difflib
import os
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools/mcp"))
from opentheory_mcp import LEAN_ROOTS  # noqa: E402
from opentheory_mcp.lean_source import declarations, statement_text  # noqa: E402

ROOTS = [r.relative_to(ROOT).as_posix() for r in LEAN_ROOTS]
GENERATED = "formal/core/Assumptions/Generated/"


def git(*args: str) -> subprocess.CompletedProcess:
    return subprocess.run(["git", *args], cwd=ROOT, capture_output=True, text=True)


def statements(files: dict[str, str]) -> dict[str, tuple[str, str, int]]:
    """Lean name → (statement, file, line), over {relative path: source}. The first file in path
    order wins a duplicated name, as in the MCP server's index. Generated atlas primitives are
    skipped (see the module docstring)."""
    out: dict[str, tuple[str, str, int]] = {}
    for rel in sorted(files):
        if rel.startswith(GENERATED):
            continue
        text = files[rel]
        for d in declarations(Path(rel), text):
            out.setdefault(d.name, (statement_text(text[d.start:d.end], d.kind), rel, d.line))
    return out


def changed_statements(base: dict, head: dict) -> list[str]:
    problems = []
    for name, (old, path, line) in sorted(base.items()):
        if name not in head:
            problems.append(f"{path}:{line}: {name} was removed or renamed")
            continue
        new, new_path, new_line = head[name]
        if new != old:
            diff = "\n".join(f"    {l}" for l in difflib.unified_diff(
                old.splitlines(), new.splitlines(), "base", "this change", lineterm="", n=1))
            problems.append(f"{new_path}:{new_line}: the statement of {name} changed\n{diff}")
    return problems


def base_files(ref: str) -> dict[str, str]:
    listed = git("ls-tree", "-r", "--name-only", ref, "--", *ROOTS)
    if listed.returncode:
        raise SystemExit(f"[ERROR] git ls-tree {ref}: {listed.stderr.strip()}")
    files = {}
    for rel in listed.stdout.splitlines():
        if rel.endswith(".lean"):
            files[rel] = git("show", f"{ref}:{rel}").stdout
    return files


def head_files() -> dict[str, str]:
    return {p.relative_to(ROOT).as_posix(): p.read_text(encoding="utf-8")
            for r in LEAN_ROOTS for p in sorted(r.rglob("*.lean"))}


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    base_ref = os.environ.get("GITHUB_BASE_REF")
    ap.add_argument("--base", default=f"origin/{base_ref}" if base_ref else "origin/main")
    args = ap.parse_args()

    if git("rev-parse", "--verify", "--quiet", f"{args.base}^{{commit}}").returncode:
        print(f"[SKIP] no base commit {args.base}: nothing to compare against")
        return 0

    allowed = os.environ.get("ALLOW_STATEMENT_CHANGES") == "1"
    failed = False

    changes = changed_statements(statements(base_files(args.base)), statements(head_files()))
    if changes:
        tag = "[APPROVED]" if allowed else "[ERROR]"
        print(f"{tag} {len(changes)} Lean statement(s) differ from {args.base}:")
        for c in changes:
            print(f"  {c}")
        if allowed:
            print("Allowed: the pull request is labelled statement-change.")
        else:
            failed = True
            print("A proof may only replace the text after `:=`. If the statement itself must change, a "
                  "maintainer reviews it and labels the pull request statement-change.")

    if not failed:
        print(f"[OK] statements unchanged since {args.base}" + (" (changes approved)" if changes else ""))
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
