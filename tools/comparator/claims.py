#!/usr/bin/env python3
"""What the repository credits as proved, as input for `lake comparator`.

Runs from a trusted checkout of the base commit and reads both checkouts as data: it never imports
or runs their code.

    python3 claims.py --base BASE_DIR --head HEAD_DIR --out OUT_DIR

Claims are extracted directly from Lean sources under `formal/core/` (no blueprint required):
every public (non-`private`) `theorem` or `lemma` declared on the base outside
`formal/core/Assumptions/Generated/` is claimed whenever it is complete (no `sorry`/`admit`/
`native_decide`) on the base, or newly completed on the head. Generated atlas modules under
`formal/core/Assumptions/Generated/` are a pure function of Mathlib and `tools/atlas/generate.py`
and are built and axiom-audited by `verify.yml`, not judged by comparator. Whether a claimed name
is a theorem is decided by the base's sources, never by the pull request.

Fails (exit 1), before any Lean runs, when:
- a theorem proved on the base was removed on the head;
- a theorem proved on the base becomes incomplete (`sorry`/`admit`/`native_decide`) on the head;
- the head introduces new duplicate declarations for a claimed theorem name;
- nothing is claimed.

Writes to OUT_DIR: `comparator.json` (both sides `ComparatorRoot`, the three standard axioms),
`BaseRoot.lean` and `HeadRoot.lean` (the root module for each side: it imports every module that
declares a claimed theorem there; prepare.py installs it as `ComparatorRoot`), and `names.txt`.
"""
from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

TRUSTED = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(TRUSTED / "tools/mcp"))
from opentheory_mcp.lean_source import declarations, is_complete  # noqa: E402

PERMITTED_AXIOMS = ["propext", "Quot.sound", "Classical.choice"]
ROOT_MODULE = "ComparatorRoot"
THEOREM_KINDS = {"theorem", "lemma"}
CORE_PREFIX = "formal/core/"
GENERATED_PREFIX = "formal/core/Assumptions/Generated/"

# Source directories of the Lean libraries in lakefile.lean, longest first: a file's module name
# is its path below the first one that contains it.
SRC_DIRS = [
    "formal/vendors/StatLean",
    "formal/vendors/SLT",
    "formal/core",
    "formal",
]
LEAN_DIRS = ["formal"]

PRIVATE_RE = re.compile(
    r"^\s*(?:@\[[^\]\n]*\]\s*)*"
    r"(?:(?:protected|noncomputable|partial|unsafe|nonrec|public|scoped|local)\s+)*private\b"
)


def module_of(rel: str) -> str | None:
    """The module a file builds as, or None if no library contains it."""
    for src in SRC_DIRS:
        if rel.startswith(src + "/"):
            return rel[len(src) + 1:].removesuffix(".lean").replace("/", ".")
    return None


def is_private_decl(source: str) -> bool:
    first_line = source.splitlines()[0] if source else ""
    return bool(PRIVATE_RE.match(first_line))


def lean_index(root: Path, core_only: bool = False) -> dict[str, list[tuple[str, str, bool]]]:
    """Declared public non-generated name → list of (kind, module, complete). Symlinks skipped."""
    index: dict[str, list[tuple[str, str, bool]]] = {}
    for top in LEAN_DIRS:
        top_dir = root / top
        if not top_dir.is_dir():
            continue
        for path in sorted(top_dir.rglob("*.lean")):
            rel = path.relative_to(root).as_posix()
            if core_only and not rel.startswith(CORE_PREFIX):
                continue
            if rel.startswith(GENERATED_PREFIX):
                continue
            module = module_of(rel)
            if module is None or "/.lake/" in rel or path.is_symlink() or not path.is_file():
                continue
            try:
                text = path.read_text(encoding="utf-8")
            except (OSError, UnicodeDecodeError):
                continue
            for d in declarations(Path(rel), text):
                source = text[d.start:d.end]
                if is_private_decl(source):
                    continue
                index.setdefault(d.name, []).append((d.kind, module, is_complete(source)))
    return index


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--base", type=Path, required=True, help="checkout of the base commit (data)")
    ap.add_argument("--head", type=Path, required=True, help="checkout of the change (data)")
    ap.add_argument("--out", type=Path, required=True)
    args = ap.parse_args()

    errors: list[str] = []
    base_core = lean_index(args.base, core_only=True)
    head_all = lean_index(args.head, core_only=False)

    theorems: dict[str, tuple[set[str], set[str]]] = {}  # name → (base modules, head modules)
    for name, entries in sorted(base_core.items()):
        thm_entries = [e for e in entries if e[0] in THEOREM_KINDS]
        if not thm_entries:
            continue
        base_complete = all(complete for _, _, complete in thm_entries)
        base_mods = {mod for _, mod, _ in thm_entries}

        head_entries = head_all.get(name, [])
        head_thm_entries = [e for e in head_entries if e[0] in THEOREM_KINDS]
        head_complete = bool(head_thm_entries) and all(complete for _, _, complete in head_thm_entries)
        head_mods = {mod for _, mod, _ in head_entries}

        if base_complete:
            if not head_entries:
                errors.append(f"{name} was proved on the base and removed on the head")
                continue
            if head_thm_entries and not head_complete:
                errors.append(f"{name} was proved on the base and is incomplete on the head")
                continue
            if len(head_entries) > len(entries):
                errors.append(f"{name} gained extra duplicate declaration(s) on the head")
                continue
            theorems[name] = (base_mods, head_mods)
        elif head_complete:
            if len(head_entries) > len(entries):
                errors.append(f"{name} gained extra duplicate declaration(s) on the head")
                continue
            theorems[name] = (base_mods, head_mods)

    if not theorems:
        errors.append("nothing is claimed: there must be at least one proved theorem to judge")

    if errors:
        print(f"[ERROR] {len(errors)} problem(s) before any Lean runs:")
        for e in sorted(set(errors)):
            print(f"  {e}")
        return 1

    args.out.mkdir(parents=True, exist_ok=True)
    (args.out / "names.txt").write_text("".join(f"{n}\n" for n in sorted(theorems)))
    for side, i in (("Base", 0), ("Head", 1)):
        mods = sorted({m for pair in theorems.values() for m in pair[i]})
        (args.out / f"{side}Root.lean").write_text("".join(f"import {m}\n" for m in mods))
    (args.out / "comparator.json").write_text(json.dumps({
        "challenge_module": ROOT_MODULE,
        "solution_module": ROOT_MODULE,
        "theorem_names": sorted(theorems),
        "definition_names": [],
        "permitted_axioms": PERMITTED_AXIOMS,
    }, indent=2) + "\n")
    print(f"[OK] {len(theorems)} claimed theorems → {args.out}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
