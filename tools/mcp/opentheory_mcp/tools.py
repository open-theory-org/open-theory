"""The five MCP tools, as plain functions returning JSON-ready dicts.

Bad input (an unknown target) raises ValueError; a proof that fails is a normal result with ok=False.
"""
from __future__ import annotations

import json
import re
import sys
import tempfile
import threading
from datetime import datetime, timezone
from pathlib import Path

from . import ENV, LEAN_ROOTS, ROOT, run
from .lean_source import (PROOF_KINDS, Decl, Index, SpliceError, declarations, is_complete, splice_proof,
                          statement_text)


ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
GENERATED_PREFIX = "formal/core/Assumptions/Generated/"
OPEN_CLAIMS_PATH = ROOT / "atlas" / "views" / "open-claims.json"

INDEX = Index(LEAN_ROOTS)
DIAGNOSTIC = re.compile(r"^(?P<file>.+?):(?P<line>\d+):(?P<col>\d+): (?P<severity>error|warning|info)\b[^:]*: ",
                        re.MULTILINE)
AXIOMS = re.compile(r"'(?P<name>[^\n]+?)' (?:depends on axioms: \[(?P<list>[^\]]*)\]|does not depend on any axioms)")
_commit_lock = threading.Lock()


def _rel(path: Path) -> str:
    return path.relative_to(ROOT).as_posix()


# ---- targets ---------------------------------------------------------------------------------------

def _resolve(target: str) -> Decl:
    """A Lean declaration name (full, or a unique suffix) → Decl."""
    target = target.strip()
    decls = INDEX.all()
    decl = decls.get(target)
    if decl is not None:
        return decl
    hits = [d for name, d in decls.items() if name.endswith("." + target)]
    if len(hits) > 1:
        raise ValueError(f"'{target}' is ambiguous: {', '.join(sorted(d.name for d in hits)[:10])}")
    if not hits:
        raise ValueError(f"no Lean declaration '{target}' in formal/core/ (list_targets shows open targets)")
    return hits[0]


def _proof_target(target: str) -> Decl:
    decl = _resolve(target)
    if decl.kind not in PROOF_KINDS:
        raise ValueError(f"'{decl.name}' is a {decl.kind}, not a theorem or lemma to prove")
    return decl


def _lean_entry(decl: Decl, with_source: bool = False) -> dict:
    source = decl.source()
    entry = {"name": decl.name, "kind": decl.kind, "file": _rel(decl.path), "line": decl.line,
             "complete": is_complete(source)}
    if with_source:
        entry["source"] = source
        entry["statement"] = _statement_of(decl)
    return entry


def _statement_of(decl: Decl) -> str:
    """A theorem's statement (its text up to `:=`); a definition in full, since its body is the meaning."""
    text = statement_text(decl.source(), decl.kind)
    return text if len(text) <= 4000 else text[:4000] + "\n-- … (truncated)"


def _open_frontier_claims() -> list[dict]:
    if not OPEN_CLAIMS_PATH.is_file():
        return []
    try:
        data = json.loads(OPEN_CLAIMS_PATH.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return []
    return list(data.get("lean_open_frontiers", []))


def list_targets(include_verified: bool = False, kind: str | None = None) -> dict:
    """List Lean proof targets in formal/core/ (excluding Assumptions/Generated/).

    By default lists theorems/lemmas that still use `sorry`/`admit` (incomplete), plus any
    formal `OpenFrontier_*` entries reported by `atlas/views/open-claims.json`.
    """
    decls = INDEX.all()
    counts = {"complete": 0, "incomplete": 0}
    targets = []
    for name in sorted(decls):
        decl = decls[name]
        rel = _rel(decl.path)
        if rel.startswith(GENERATED_PREFIX):
            continue
        if kind is not None:
            if decl.kind != kind:
                continue
        elif decl.kind not in PROOF_KINDS:
            continue
        complete = is_complete(decl.source())
        counts["complete" if complete else "incomplete"] += 1
        if complete and not include_verified:
            continue
        targets.append({
            "name": decl.name,
            "kind": decl.kind,
            "file": rel,
            "line": decl.line,
            "complete": complete,
        })
    return {
        "counts": counts,
        "targets": targets,
        "open_frontiers": _open_frontier_claims(),
    }


def get_target(target: str) -> dict:
    decl = _resolve(target)
    return {
        "axiom_policy": {
            "allowed": sorted(ALLOWED_AXIOMS),
            "note": "check_proof rejects any other axiom, sorryAx included",
        },
        "lean": _lean_entry(decl, with_source=True),
    }


# ---- the kernel ------------------------------------------------------------------------------------

def _diagnostics(output: str, path: str) -> list[dict]:
    found = []
    matches = list(DIAGNOSTIC.finditer(output))
    for i, m in enumerate(matches):
        end = matches[i + 1].start() if i + 1 < len(matches) else len(output)
        found.append({"severity": m["severity"], "line": int(m["line"]), "column": int(m["col"]),
                      "in_checked_file": m["file"] == path, "message": output[m.end():end].strip()})
    return found


def _kernel_check(text: str, decl: Decl, timeout: float) -> dict:
    """Compile `text` as a copy of decl's file with `lake env lean`, then `#print axioms` the target."""
    with tempfile.TemporaryDirectory(prefix="ot-mcp-") as tmp:
        path = Path(tmp) / decl.path.name
        # Full names, since the file may `open Classical` and print `choice`.
        path.write_text(f"{text.rstrip()}\n\nset_option pp.fullNames true in\n#print axioms {decl.name}\n",
                        encoding="utf-8")
        res = run(["lake", "env", "lean", str(path)], timeout)
    diags = _diagnostics(AXIOMS.sub("", res.output), str(path))
    errors = [d for d in diags if d["severity"] == "error"]
    # Exactly one report, and for the target: anything else means the output was tampered with.
    reports = [r for r in AXIOMS.finditer(res.output) if r["name"] == decl.name]
    axioms = None
    if len(reports) == 1:
        axioms = [a.strip() for a in (reports[0]["list"] or "").replace("\n", " ").split(",") if a.strip()]
    disallowed = sorted(set(axioms or []) - ALLOWED_AXIOMS)
    result = {"ok": res.ok and not errors and axioms is not None and not disallowed,
              "target": decl.name, "file": _rel(decl.path), "seconds": round(res.seconds, 1),
              "axioms": axioms, "disallowed_axioms": disallowed, "errors": errors,
              "warnings": [d for d in diags if d["severity"] == "warning"][:20]}
    if not diags and not res.ok:
        result["output"] = res.tail()
    if "object file" in res.output and "does not exist" in res.output:
        result["hint"] = "the imports are not built: run `lake build` (or the audit_repository tool) first"
    if result["ok"]:
        result["summary"] = f"{decl.name} checked by the Lean kernel; axioms: {', '.join(axioms) or 'none'}"
    return result


def check_proof(target: str, proof: str | None = None, timeout_s: int = 900) -> dict:
    decl = _proof_target(target)
    text = decl.path.read_text(encoding="utf-8")
    if proof is not None:
        try:
            text = splice_proof(text, decl, proof)
        except SpliceError as e:
            return {"ok": False, "target": decl.name, "file": _rel(decl.path), "reason": str(e)}
    result = _kernel_check(text, decl, timeout_s)
    checked = next(d for d in declarations(decl.path, text) if d.name == decl.name)
    result["declaration"] = {"first_line": checked.line, "text": text[checked.start:checked.end]}
    return result


# ---- commits ---------------------------------------------------------------------------------------

def _git(*args: str, env: dict | None = None) -> str:
    res = run(["git", *args], 60, env=env)
    if not res.ok:
        raise RuntimeError(f"git {' '.join(args)}: {res.output}")
    return res.output


def commit_proof(target: str, proof: str, branch: str | None = None, message: str | None = None,
                 timeout_s: int = 900, agent: str | None = None) -> dict:
    """Check the proof, then commit it to a new branch off HEAD.

    The commit is built in a private index, so the checkout, its branch and any other
    uncommitted work are left exactly as they were.
    """
    with _commit_lock:
        decl = _proof_target(target)
        files = [decl.path]
        branch = branch or "proof/" + re.sub(r"[^A-Za-z0-9._-]+", "-", decl.name.removeprefix("OpenTheory."))
        refusal = _commit_refusal(files, branch)
        if refusal:
            return {"ok": False, "target": decl.name, "reason": refusal}

        try:
            text = splice_proof(decl.path.read_text(encoding="utf-8"), decl, proof)
        except SpliceError as e:
            return {"ok": False, "target": decl.name, "reason": str(e)}
        checked = _kernel_check(text, decl, timeout_s)
        if not checked["ok"]:
            return {**checked, "reason": "the proof did not check; nothing was committed"}

        originals = {p: p.read_bytes() for p in files}
        try:
            decl.path.write_text(text, encoding="utf-8")
            changed = [p for p in files if p.read_bytes() != originals[p]]
            subject = message or f"proof: {decl.name}"
            credit = _proved_by(agent)
            body = (
                f"Kernel-checked with `lake env lean` and `#print axioms`: {', '.join(checked['axioms']) or 'none'}.\n"
                f"Proved-By: {json.dumps(credit, ensure_ascii=False)}"
            )
            commit = _commit(changed, branch, f"{subject}\n\n{body}\n")
        finally:
            for path, data in originals.items():
                path.write_bytes(data)
        return {"ok": True, "target": decl.name, "branch": branch, "commit": commit,
                "files": [_rel(p) for p in changed], "axioms": checked["axioms"],
                "diffstat": _git("diff", "--stat", "HEAD", commit),
                "next": f"`git switch {branch}` to see it, or push it and open a pull request; "
                        "CI reruns lake build, the axiom audit, and lake comparator"}


def _commit_refusal(files: list[Path], branch: str) -> str | None:
    if not run(["git", "rev-parse", "--verify", "--quiet", "HEAD"], 30).ok:
        return "not a git checkout with a HEAD commit"
    if not run(["git", "check-ref-format", "--branch", branch], 30).ok:
        return f"invalid branch name '{branch}'"
    if run(["git", "rev-parse", "--verify", "--quiet", f"refs/heads/{branch}"], 30).ok:
        return f"branch '{branch}' already exists; pass another branch name"
    for path in files:
        rel = _rel(path)
        if not run(["git", "ls-files", "--error-unmatch", "--", rel], 30).ok:
            return f"{rel} is not tracked by git; commit it first"
        if run(["git", "status", "--porcelain", "--", rel], 30).output:
            return f"{rel} has uncommitted changes; commit or stash them so the proof commit holds only the proof"
    return None


def _proved_by(agent: str | None) -> dict:
    """Credit metadata recorded in the commit message."""
    def config(key: str) -> str:
        res = run(["git", "config", "--get", key], 30)
        return res.output.strip() if res.ok else ""

    credit = {"author": config("user.name") or "unknown"}
    if github := config("github.user"):
        credit["github"] = github
    if agent and agent.strip():
        credit["agent"] = agent.strip()
    credit["date"] = datetime.now(timezone.utc).date().isoformat()
    return credit


def _commit(changed: list[Path], branch: str, message: str) -> str:
    with tempfile.TemporaryDirectory(prefix="ot-mcp-git-") as tmp:
        env = {**ENV, "GIT_INDEX_FILE": str(Path(tmp) / "index")}
        _git("read-tree", "HEAD", env=env)
        _git("update-index", "--", *(_rel(p) for p in changed), env=env)
        tree = _git("write-tree", env=env)
    commit = _git("commit-tree", tree, "-p", "HEAD", "-m", message)
    _git("update-ref", f"refs/heads/{branch}", commit, "")
    return commit


# ---- whole-repository checks -----------------------------------------------------------------------

def audit_repository(build: bool = True, timeout_s: int = 3600) -> dict:
    py = sys.executable
    steps = [
        ("formal/core layering & reachability", [py, "tests/regression/check_layers.py"]),
        ("atlas registry", [py, "tests/regression/check_atlas.py"]),
        ("generative graph & views", [py, "tests/regression/check_generative.py"]),
        ("bibliography references", [py, "tests/regression/check_references.py"]),
        ("statements unchanged since origin/main", [py, "tests/regression/check_statement_lock.py"]),
    ]
    if build:
        steps.append(("lake build", ["lake", "build"]))
    steps.append(("axiom audit", ["lake", "env", "lean", "--run", "tools/audit_axioms.lean"]))
    results = []
    for name, cmd in steps:
        res = run(cmd, timeout_s)
        results.append({"step": name, "ok": res.ok, "seconds": round(res.seconds, 1), "output": res.tail()})
    return {"ok": all(r["ok"] for r in results), "steps": results}
