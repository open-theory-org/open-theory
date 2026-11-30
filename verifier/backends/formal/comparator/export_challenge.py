#!/usr/bin/env python3
"""Export the challenge for `lake comparator` from a trusted build.

    python3 export_challenge.py --names names.txt --out challenge.ndjson   (run inside the checkout)

Exports the closure of the claimed theorems plus the constants comparator always exports from the
solution, so that both exports cover the same names. `leanexport` is the toolchain's own exporter
(the export format must match the compiler that built the `.olean` files).
"""
from __future__ import annotations

import argparse
import subprocess
import sys
from pathlib import Path

ROOT_MODULE = "ComparatorRoot"

# Constants `lake comparator` (Lean v4.35.0) adds to every solution export: the kernel's built-in
# types, the standard axioms and the operations the kernel evaluates natively. Comparator prints the
# list it uses ("Exporting #[...]"); if a toolchain bump extends it, the challenge lacks a name and
# comparator rejects ("Const not found in challenge"): it fails closed.
KERNEL_CONSTANTS = [
    "Quot", "Quot.mk", "Quot.lift", "Quot.ind", "propext", "Quot.sound", "Classical.choice",
    "Nat.add", "Nat.sub", "Nat.mul", "Nat.pow", "Nat.gcd", "Nat.div", "Nat.mod", "Nat.beq",
    "Nat.ble", "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft", "Nat.shiftRight",
    "String.ofList", "Char.ofNat", "List", "eagerReduce", "Nat", "String", "String.mk", "Char",
    "optParam", "autoParam", "semiOutParam", "outParam",
]


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--names", type=Path, required=True)
    ap.add_argument("--out", type=Path, required=True)
    args = ap.parse_args()
    names = [n.strip() for n in args.names.read_text().splitlines() if n.strip()]
    with args.out.open("wb") as out:
        res = subprocess.run(["lake", "env", "leanexport", ROOT_MODULE, "--", *names, *KERNEL_CONSTANTS],
                             stdout=out, stderr=subprocess.PIPE)
    if res.returncode or b"PANIC" in res.stderr:
        sys.stderr.write(res.stderr.decode(errors="replace"))
        print(f"[ERROR] leanexport failed (exit {res.returncode})")
        return 1
    print(f"[OK] exported {len(names)} theorems and their closure: {args.out} "
          f"({args.out.stat().st_size / 1e6:.1f} MB)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
