#!/usr/bin/env python3
"""Enforce the bottom-up layering of formal/core (see formal/README.md).

A module in layer L may import only modules of L and of the layers before it:
Checks → Foundations → Models → Assumptions → Properties → Theory → Bridge → Scopes → Specs.

`Checks` holds the executable certificate checks. They must run in a kernel environment with
nothing but Lean's core, so they may import only `Init`, `Std` and other `Checks` modules.
"""
from __future__ import annotations

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
CORE = ROOT / "formal" / "core"
ROOT_MODULE = ROOT / "formal" / "OpenTheory.lean"
ORDER = ["Checks", "Foundations", "Models", "Assumptions", "Properties", "Theory", "Bridge", "Scopes", "Specs"]
CORE_ONLY = ("Init", "Std")

sys.path.insert(0, str(ROOT / "interfaces" / "mcp"))
from opentheory_mcp.lean_source import mask as mask_lean  # noqa: E402


def _imports_of(path: Path) -> list[str]:
    masked = mask_lean(path.read_text(encoding="utf-8"))
    return re.findall(r"^[ \t]*import[ \t]+([\w.]+)", masked, re.M)


def reachable_core_files() -> set[Path]:
    """Every file under formal/core/ transitively imported by formal/OpenTheory.lean."""
    seen: set[Path] = set()
    stack: list[Path] = [ROOT_MODULE]
    while stack:
        current = stack.pop()
        for mod in _imports_of(current):
            cand = CORE / (mod.replace(".", "/") + ".lean")
            if cand.exists() and cand not in seen:
                seen.add(cand)
                stack.append(cand)
    return seen


def main() -> int:
    errors = []
    all_core = sorted(CORE.rglob("*.lean"))
    for path in all_core:
        layer = path.relative_to(CORE).parts[0]
        if layer not in ORDER:
            errors.append(f"{path.relative_to(ROOT)}: not in a known layer {ORDER}")
            continue
        for mod in _imports_of(path):
            target = mod.split(".", 1)[0]
            if layer == "Checks" and target not in CORE_ONLY and target != "Checks":
                errors.append(f"{path.relative_to(ROOT)}: Checks imports {target} (core Lean only)")
            if target in ORDER and ORDER.index(target) > ORDER.index(layer):
                errors.append(f"{path.relative_to(ROOT)}: {layer} imports later layer {target}")
    reachable = reachable_core_files()
    for path in all_core:
        if path not in reachable:
            errors.append(
                f"{path.relative_to(ROOT)}: not transitively imported by formal/OpenTheory.lean "
                "(skipped by lake build and audit_axioms.lean)"
            )
    for e in errors:
        print(f"[ERROR] {e}")
    if errors:
        return 1
    print(f"[OK] formal/core ({len(all_core)} files, 100% reachable) respects {' → '.join(ORDER)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
