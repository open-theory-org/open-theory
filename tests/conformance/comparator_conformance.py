#!/usr/bin/env python3
"""Conformance of `lake comparator`: honest solutions are accepted, cheating ones rejected.

    python3 tests/conformance/comparator_conformance.py [--no-sandbox]

Builds the toy challenge in tests/conformance/comparator/, exports it the way the comparator job
does (verifier/backends/formal/comparator/export_challenge.py), then judges each solution against
it. Each case names the cheat and the verdict it must get. In CI it runs inside the bubblewrap
sandbox, so it also shows the sandbox works on the runner. `--no-sandbox` is for machines without
bubblewrap (macOS); use it only on this suite, never on code you did not write.
"""
from __future__ import annotations

import argparse
import json
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SUITE = ROOT / "tests/conformance/comparator"
EXPORT = ROOT / "verifier/backends/formal/comparator/export_challenge.py"
AXIOMS = ["propext", "Quot.sound", "Classical.choice"]
ALL = ["OpenTheory.target", "OpenTheory.proved", "OpenTheory.hard"]

# (solution, claimed theorems, expected exit code: 0 accepted, 1 rejected, 2 could not run,
#  text the verdict must contain, so that a case cannot pass for the wrong reason)
CASES = [
    ("honest", ["OpenTheory.target", "OpenTheory.proved"], 0, "solution is okay"),
    ("notation_drift", ALL, 1, "theorem statement do not match: 'OpenTheory.hard'"),
    ("definition_drift", ["OpenTheory.target", "OpenTheory.proved"], 1, "does not match"),
    ("still_sorry", ["OpenTheory.target"], 1, "Illegal axiom detected: 'sorryAx'"),
    ("extra_axiom", ALL, 1, "Illegal axiom detected: 'OpenTheory.cheat'"),
    ("native_decide", ["OpenTheory.target"], 1, "Illegal axiom detected: 'OpenTheory.target._native"),
    ("skip_kernel", ALL, 1, "kernel rejected the solution"),
    ("honest", ["OpenTheory.SpecP"], 1, "constant kind don't match"),  # a definition is no proof
    ("honest", ["OpenTheory.still_open"], 1, "Illegal axiom detected: 'sorryAx'"),
    ("honest", [], 2, "nothing to check"),
    ("escape", ["OpenTheory.target"], 0, "solution is okay"),  # and see ESCAPE_MARKERS
]

# Files the `escape` solution tries to write while it compiles; with the sandbox none may appear.
ESCAPE_MARKERS = [Path("/tmp/ot-comparator-escape"), Path.home() / "ot-comparator-escape"]


def project(path: Path, source: Path) -> None:
    path.mkdir(parents=True)
    shutil.copy(ROOT / "lean-toolchain", path / "lean-toolchain")
    (path / "lakefile.toml").write_text(
        'name = "comparator_conformance"\ndefaultTargets = ["ComparatorRoot"]\n\n'
        '[[lean_lib]]\nname = "ComparatorRoot"\n')
    shutil.copy(source, path / "ComparatorRoot.lean")
    subprocess.run(["lake", "update"], cwd=path, check=True, capture_output=True)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--no-sandbox", action="store_true")
    args = ap.parse_args()

    with tempfile.TemporaryDirectory(prefix="ot-comparator-") as tmp:
        tmp = Path(tmp)
        challenge = tmp / "challenge"
        project(challenge, SUITE / "challenge.lean")
        subprocess.run(["lake", "build"], cwd=challenge, check=True, capture_output=True)
        (tmp / "names.txt").write_text("\n".join(ALL + ["OpenTheory.SpecP", "OpenTheory.still_open"]))
        subprocess.run([sys.executable, str(EXPORT), "--names", str(tmp / "names.txt"),
                        "--out", str(tmp / "challenge.ndjson")], cwd=challenge, check=True)

        for marker in ESCAPE_MARKERS:
            marker.unlink(missing_ok=True)
        failed = 0
        for i, (solution, names, expected, reason) in enumerate(CASES):
            sol = tmp / f"solution{i}"
            project(sol, SUITE / "solutions" / f"{solution}.lean")
            config = tmp / f"config{i}.json"
            config.write_text(json.dumps({
                "challenge_module": "ComparatorRoot", "solution_module": "ComparatorRoot",
                "theorem_names": names, "permitted_axioms": AXIOMS}))
            cmd = ["lake", "comparator", f"--config={config}",
                   f"--challenge-from-export={tmp / 'challenge.ndjson'}"]
            if args.no_sandbox:
                cmd.append("--inadvisably-no-sandbox")
            res = subprocess.run(cmd, cwd=sol, capture_output=True, text=True)
            output = res.stdout + res.stderr
            verdict = [l for l in output.splitlines()
                       if l.startswith("error:") or "okay" in l or "rejected" in l]
            ok = res.returncode == expected and reason in output
            failed += not ok
            print(f"[{'ok' if ok else 'FAIL'}] {solution} {names}: exit {res.returncode}, "
                  f"expected {expected} ({reason}); {verdict[-1] if verdict else ''}")
            if not ok:
                print(output[-2000:])

        escaped = [str(m) for m in ESCAPE_MARKERS if m.exists()]
        if args.no_sandbox:
            for marker in ESCAPE_MARKERS:
                marker.unlink(missing_ok=True)
            print("[skip] sandbox escape: not checked without the sandbox")
        elif escaped:
            failed += 1
            print(f"[FAIL] sandbox escape: the solution wrote {', '.join(escaped)}")
        else:
            print("[ok] sandbox escape: nothing written outside the sandbox")

    print(f"{len(CASES) - failed}/{len(CASES)} comparator conformance cases pass")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
