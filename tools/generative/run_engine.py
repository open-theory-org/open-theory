#!/usr/bin/env python3
"""Untrusted incremental .olean builder & runner for OpenTheory's Layer 2 Generative Atlas Engine.

ZERO Python in the TCB:
- Compiles `tools/generative/Engine/*.lean` incrementally into `tools/generative/.build/Engine/*.olean`
  using `lake env lean -R tools/generative -o ...` with ZERO modifications to root `lakefile.lean`.
- Invokes `SpecializeSig.lean`, `deduce.py`, `CertifyGraph.lean`, and `views.py` with
  `LEAN_PATH="tools/generative/.build:$LEAN_PATH"`.
- Never writes or mutates `atlas/graph.json`.
"""
from __future__ import annotations

import argparse
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
GEN_DIR = ROOT / "tools" / "generative"
ENGINE_DIR = GEN_DIR / "Engine"
BUILD_DIR = GEN_DIR / ".build"

# Strict topological order of the 10 modular Layer 2 Engine files.
ENGINE_MODULES: list[str] = [
    "Types",
    "KernelCert",
    "Canonicalize",
    "Isolation",
    "Discover",
    "Witness",
    "ComposeDAG",
    "BridgeClassify",
    "Frontier",
    "M1Cert",
]

IMPORT_RE = re.compile(r"^\s*import\s+Engine\.([A-Za-z0-9_]+)", re.MULTILINE)


def _engine_deps(mod: str) -> list[str]:
    src = (ENGINE_DIR / f"{mod}.lean").read_text(encoding="utf-8")
    return sorted(set(IMPORT_RE.findall(src)))


def _lake_env() -> dict[str, str]:
    env = os.environ.copy()
    existing = env.get("LEAN_PATH", "")
    build_str = str(BUILD_DIR)
    env["LEAN_PATH"] = f"{build_str}:{existing}" if existing else build_str
    return env


def _olean_path(mod: str) -> Path:
    return BUILD_DIR / "Engine" / f"{mod}.olean"


def _is_stale(mod: str, built_mtimes: dict[str, float]) -> bool:
    src = ENGINE_DIR / f"{mod}.lean"
    olean = _olean_path(mod)
    if not olean.exists():
        return True
    out_mtime = olean.stat().st_mtime
    if src.stat().st_mtime > out_mtime:
        return True
    # Also rebuild if AtlasMeta.olean, ClaimGrammar.olean, or ClaimAlgebra.olean was updated.
    for core_name in ("AtlasMeta.olean", "ClaimGrammar.olean", "ClaimAlgebra.olean"):
        core_olean = ROOT / ".lake" / "build" / "lib" / "lean" / "Foundations" / "Generative" / core_name
        if core_olean.exists() and core_olean.stat().st_mtime > out_mtime:
            return True
    for dep in _engine_deps(mod):
        dep_mtime = built_mtimes.get(dep, 0.0)
        if dep_mtime > out_mtime:
            return True
    return False


def build_engine(force: bool = False) -> None:
    (BUILD_DIR / "Engine").mkdir(parents=True, exist_ok=True)
    env = _lake_env()
    built_mtimes: dict[str, float] = {}
    rebuilt = 0
    for mod in ENGINE_MODULES:
        src = ENGINE_DIR / f"{mod}.lean"
        if not src.exists():
            raise FileNotFoundError(f"Missing engine module: {src}")
        olean = _olean_path(mod)
        if force or _is_stale(mod, built_mtimes):
            cmd = [
                "lake", "env", "lean",
                "-R", str(GEN_DIR),
                "-o", str(olean),
                str(src),
            ]
            print(f"[ENGINE BUILD] {mod}.lean -> {olean.relative_to(ROOT)}", flush=True)
            res = subprocess.run(cmd, cwd=ROOT, env=env)
            if res.returncode != 0:
                sys.exit(res.returncode)
            rebuilt += 1
        built_mtimes[mod] = olean.stat().st_mtime
    if rebuilt == 0:
        print("[ENGINE BUILD] All 10 Engine/*.olean modules up to date.", flush=True)


def run_lean_script(script: Path, extra_args: list[str]) -> None:
    env = _lake_env()
    cmd = ["lake", "env", "lean", "--run", str(script), *extra_args]
    res = subprocess.run(cmd, cwd=ROOT, env=env)
    if res.returncode != 0:
        sys.exit(res.returncode)


def run_python_script(script: Path, extra_args: list[str]) -> None:
    cmd = [sys.executable, str(script), *extra_args]
    res = subprocess.run(cmd, cwd=ROOT)
    if res.returncode != 0:
        sys.exit(res.returncode)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_build = sub.add_parser("build", help="Compile Engine/*.lean incrementally into tools/generative/.build/")
    p_build.add_argument("--force", action="store_true")

    p_spec = sub.add_parser("specialize", help="Build Engine and run SpecializeSig.lean")
    p_spec.add_argument("--force", action="store_true")
    p_spec.add_argument("--out", default=str(ROOT / "atlas" / "native_catalog.json"))

    p_cert = sub.add_parser("certify", help="Build Engine and run CertifyGraph.lean")
    p_cert.add_argument("--force", action="store_true")
    p_cert.add_argument("--out", default=str(ROOT / "atlas" / "graph.json"))
    p_cert.add_argument("--proposals", default=None)
    p_cert.add_argument("--no-proposals", action="store_true")

    p_pipe = sub.add_parser("pipeline", help="Run specialize -> deduce -> certify -> views")
    p_pipe.add_argument("--force", action="store_true")
    p_pipe.add_argument("--catalog", default=str(ROOT / "atlas" / "native_catalog.json"))
    p_pipe.add_argument("--proposals", default=str(ROOT / "atlas" / "proposals.json"))
    p_pipe.add_argument("--graph", default=str(ROOT / "atlas" / "graph.json"))
    p_pipe.add_argument("--skip-views", action="store_true")

    args = parser.parse_args(argv)
    build_engine(force=getattr(args, "force", False))

    if args.cmd == "build":
        return 0

    if args.cmd == "specialize":
        run_lean_script(GEN_DIR / "SpecializeSig.lean", [args.out])
        return 0

    if args.cmd == "certify":
        cargs = [args.out]
        if args.no_proposals:
            cargs.append("--no-proposals")
        elif args.proposals:
            cargs.extend(["--proposals", args.proposals])
        run_lean_script(GEN_DIR / "CertifyGraph.lean", cargs)
        return 0

    if args.cmd == "pipeline":
        run_lean_script(GEN_DIR / "SpecializeSig.lean", [args.catalog])
        deduce_py = GEN_DIR / "deduce.py"
        cert_args = [args.graph]
        if deduce_py.exists():
            run_python_script(
                deduce_py,
                ["--native-catalog", args.catalog, "--out-proposals", args.proposals, "--compose-dags"],
            )
            cert_args.extend(["--proposals", args.proposals])
        else:
            cert_args.append("--no-proposals")
        run_lean_script(GEN_DIR / "CertifyGraph.lean", cert_args)
        views_py = GEN_DIR / "views.py"
        if not args.skip_views and views_py.exists():
            run_python_script(views_py, [])
        proj6_py = GEN_DIR / "project_6axis.py"
        if not args.skip_views and proj6_py.exists():
            run_python_script(proj6_py, [])
        return 0

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
