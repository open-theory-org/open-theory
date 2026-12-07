#!/usr/bin/env python3
"""Lightweight source-level Lean declaration index for formal/core/.

Used by `check_atlas.py`, `check_generative.py`, `coverage_gate.py`, and regression/unit tests
to enumerate declared Lean names without launching Lean.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
LEAN_ROOTS = (ROOT / "formal" / "core",)

sys.path.insert(0, str(ROOT / "tools" / "mcp"))
from opentheory_mcp.lean_source import mask as mask_lean  # noqa: E402

DECL = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:protected|noncomputable|scoped|local|private)\s+)*"
    r"(?:theorem|lemma|def|structure|inductive|class|instance|abbrev)\s+"
    r"([^\s:({\[\n]+)",
    re.MULTILINE,
)


def declared_names() -> set[str]:
    names: set[str] = set()
    for path in (p for r in LEAN_ROOTS for p in r.rglob("*.lean")):
        text = mask_lean(path.read_text(encoding="utf-8"))
        # This is only a source index; audit_axioms.lean resolves references
        # against Lean itself. Track namespaces/sections/mutual blocks for qualified local names.
        scopes: list[str] = []
        scope_events = iter(re.finditer(
            r"^\s*(?:noncomputable\s+)?(namespace|section|mutual|end)\b(?:[ \t]+([A-Za-z0-9_'.]+))?",
            text, re.MULTILINE,
        ))
        event = next(scope_events, None)
        for match in DECL.finditer(text):
            while event is not None and event.start() < match.start():
                kind, name = event.groups()
                if kind == "end":
                    if scopes:
                        scopes.pop()
                else:
                    scopes.append((name or "") if kind == "namespace" else "")
                event = next(scope_events, None)
            raw = match.group(1)
            prefix = ".".join(scope for scope in scopes if scope)
            names.add(f"{prefix}.{raw}" if prefix else raw)
            short = raw.split(".")[-1]
            names.add(raw)
            names.add(short)
            names.add(f"OpenTheory.{short}")
            if raw.startswith("OpenTheory."):
                names.add(raw)
            else:
                names.add(f"OpenTheory.{raw}")
    return names


def main() -> int:
    declared = declared_names()
    print(f"[OK] Indexed {len(declared)} Lean declaration names in formal/core/")
    return 0


if __name__ == "__main__":
    sys.exit(main())
