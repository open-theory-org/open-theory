#!/usr/bin/env python3
"""What the repository credits as proved, as input for `lake comparator`.

Runs from a trusted checkout of the base commit and reads both checkouts as data: it never imports
or runs their code.

    python3 claims.py --base BASE_DIR --head HEAD_DIR --out OUT_DIR

A claim is a Lean name behind a proved blueprint node (a non-definition whose proof contains
`\\leanok`, read exactly as blueprint/export_blueprint.py reads it, so anything the exporter credits
is judged) or behind a `verified` catalog entry (`lean.correctness` of a method, `lean.instances` of
a guarantee). Claims of the base and of the head are both judged. A generated atlas node (every
`\\lean{...}` name under `OpenTheory.Assumptions.Generated.`) is the generator's output, a pure
function of Mathlib and the generator, not a credited proof: it is not claimed (the Lean job builds
it and audits its axioms), and on both sides it may change its names or disappear. Whether a claimed name is a
theorem is decided by the base's sources, never by the pull request.

Fails (exit 1), before any Lean runs, when:
- a blueprint node of the base is removed, changes kind or `\\lean{...}` names, stops being proved,
  or has its `% proved-by:` line changed (unless it is a generated atlas node on both sides); a
  node has `% proved-by:` without being proved; a generated node has `% proved-by:` at all;
- a label is used twice, `\\proves` is used, or a theorem-like environment cannot be parsed;
- `blueprint/blueprint.json` of the head does not match its `content.tex`;
- a catalog manifest of the base is removed or changes its level or its `[lean]` table;
- a proved node or a verified catalog entry names no theorem declared on the base;
- a claimed name is not declared on the base, or is declared more than once there (a new
  statement lands first, with `sorry`; its proof comes in a later pull request);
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
import tomllib
from pathlib import Path

TRUSTED = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(TRUSTED / "interfaces/mcp"))
from opentheory_mcp.lean_source import declarations  # noqa: E402

PERMITTED_AXIOMS = ["propext", "Quot.sound", "Classical.choice"]
ROOT_MODULE = "ComparatorRoot"
CONTENT = "blueprint/src/content.tex"
BLUEPRINT_JSON = "blueprint/blueprint.json"
THEOREM_KINDS = {"theorem", "lemma"}
GENERATED = "OpenTheory.Assumptions.Generated."  # formal/core/Assumptions/Generated/, as in the statement lock

# Source directories of the Lean libraries in lakefile.lean, longest first: a file's module name
# is its path below the first one that contains it.
SRC_DIRS = [
    "formal/vendors/StatLean",
    "formal/vendors/FoML",
    "formal/certificates",
    "formal/vendors/SLT",
    "formal/core",
    "formal",
]
LEAN_DIRS = ["formal"]

# The same expressions as blueprint/export_blueprint.py.
ENVS = "theorem|lemma|definition|conjecture|proposition|corollary"
ENV_RE = re.compile(rf"\\begin\{{({ENVS})\}}(?:\[(.*?)\])?\s*\\label\{{(.*?)\}}(.*?)\\end\{{\1\}}", re.DOTALL)
ENV_OPEN_RE = re.compile(rf"\\begin\{{(?:{ENVS})\}}")
PROOF_RE = re.compile(r"^\s*\\begin\{proof\}(.*?)\\end\{proof\}", re.DOTALL)
PROVED_BY_RE = re.compile(r"^% proved-by: (\{.*\})\s*$", re.M)
LEAN_RE = re.compile(r"\\lean\{(.*?)\}", re.DOTALL)


def blueprint(root: Path, errors: list[str], side: str) -> dict[str, dict]:
    """label → {kind, lean, leanok (in the proof), proved, proved_by}."""
    text = (root / CONTENT).read_text(encoding="utf-8")
    if "\\proves" in text:
        errors.append(f"{side}: \\proves is not supported: put each proof right after its statement")
    matches = list(ENV_RE.finditer(text))
    if len(matches) != len(ENV_OPEN_RE.findall(text)):
        errors.append(f"{side}: {len(ENV_OPEN_RE.findall(text)) - len(matches)} theorem-like "
                      "environment(s) could not be parsed (each needs \\label right after \\begin)")
    nodes: dict[str, dict] = {}
    for m in matches:
        kind, _, label, body = m.groups()
        names = [n.strip() for raw in LEAN_RE.findall(body) for n in raw.split(",") if n.strip()]
        proof = PROOF_RE.match(text[m.end():])
        leanok = proof is not None and r"\leanok" in proof.group(1)
        credit = PROVED_BY_RE.search(body)
        if label in nodes:
            errors.append(f"{side}: label {label} is used twice")
        nodes[label] = {"kind": kind, "lean": names, "leanok": leanok,
                        "proved": leanok and kind != "definition",
                        "proved_by": credit.group(1) if credit else None}
    return nodes


def catalog(root: Path, errors: list[str], side: str) -> dict[str, dict]:
    """Manifest path → {level, lean, claims}."""
    out = {}
    for sub, field in (("methods", "correctness"), ("guarantees", "instances")):
        for path in sorted((root / "catalog" / sub).glob("*.toml")):
            where = path.relative_to(root).as_posix()
            entry = tomllib.loads(path.read_text(encoding="utf-8"))
            lean = entry.get("lean", {})
            names = lean.get(field, []) if entry.get("level") == "verified" else []
            if not (isinstance(names, list) and all(isinstance(n, str) for n in names)):
                errors.append(f"{side}: {where}: lean.{field} must be a list of names")
                names = []
            out[where] = {"level": entry.get("level"), "lean": lean, "claims": names}
    return out


def module_of(rel: str) -> str | None:
    """The module a file builds as, or None if no library contains it."""
    for src in SRC_DIRS:
        if rel.startswith(src + "/"):
            return rel[len(src) + 1:].removesuffix(".lean").replace("/", ".")
    return None


def lean_index(root: Path) -> dict[str, tuple[str, str] | None]:
    """Declared name → (kind, module); None if declared more than once. Symlinks are skipped."""
    index: dict[str, tuple[str, str] | None] = {}
    for top in LEAN_DIRS:
        for path in sorted((root / top).rglob("*.lean")):
            rel = path.relative_to(root).as_posix()
            module = module_of(rel)
            if module is None or "/.lake/" in rel or path.is_symlink() or not path.is_file():
                continue
            try:
                text = path.read_text(encoding="utf-8")
            except (OSError, UnicodeDecodeError):
                continue
            for d in declarations(Path(rel), text):
                index[d.name] = None if d.name in index else (d.kind, module)
    return index


def check_exported(head: Path, nodes: dict[str, dict], errors: list[str]) -> None:
    """blueprint.json is what the platform reads: it must say what content.tex says."""
    path = head / BLUEPRINT_JSON
    if not path.exists():
        return
    exported = {n["id"]: n for n in json.loads(path.read_text(encoding="utf-8")).get("nodes", [])}
    for label in sorted(set(exported) | set(nodes)):
        e, n = exported.get(label), nodes.get(label)
        if e is None or n is None:
            errors.append(f"{BLUEPRINT_JSON}: node {label} is {'missing' if e is None else 'not in content.tex'}")
        elif (e.get("kind"), e.get("leanNames"), e.get("proofFormalized")) != (n["kind"], n["lean"], n["leanok"]):
            errors.append(f"{BLUEPRINT_JSON}: node {label} does not match content.tex "
                          "(run python3 blueprint/export_blueprint.py)")
        elif e.get("isVerified") and n["kind"] != "definition" and not n["proved"]:
            errors.append(f"{BLUEPRINT_JSON}: node {label} is verified but its proof is not \\leanok")


def generated(node: dict) -> bool:
    """A generated atlas node: every Lean name it names lies in formal/core/Assumptions/Generated/."""
    return bool(node["lean"]) and all(n.startswith(GENERATED) for n in node["lean"])


def lock(base: dict, head: dict, base_cat: dict, head_cat: dict, errors: list[str]) -> None:
    for label, old in sorted(base.items()):
        new = head.get(label)
        if generated(old) and (new is None or generated(new)):
            continue  # regenerated: a Mathlib bump or a generator change renames and drops these
        if new is None:
            errors.append(f"blueprint node {label} was removed or relabelled")
            continue
        if new["kind"] != old["kind"]:
            errors.append(f"blueprint node {label} changed kind: {old['kind']} → {new['kind']}")
        if new["lean"] != old["lean"]:
            errors.append(f"blueprint node {label} changed its Lean names: {old['lean']} → {new['lean']}")
        if old["proved"] and not new["proved"]:
            errors.append(f"blueprint node {label} was proved and no longer is")
        if old["proved_by"] and new["proved_by"] != old["proved_by"]:
            errors.append(f"blueprint node {label}: its proved-by line changed")
    for label, node in sorted(head.items()):
        if node["proved_by"] and generated(node):
            errors.append(f"blueprint node {label} is generated: it is not judged, so it credits no one")
        if node["proved_by"] and not node["proved"]:
            errors.append(f"blueprint node {label} has a proved-by line but its proof is not \\leanok")
    for where, old in sorted(base_cat.items()):
        new = head_cat.get(where)
        if new is None:
            errors.append(f"{where} was removed")
        elif (new["level"], new["lean"]) != (old["level"], old["lean"]):
            errors.append(f"{where} changed its level or its [lean] table")


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--base", type=Path, required=True, help="checkout of the base commit (data)")
    ap.add_argument("--head", type=Path, required=True, help="checkout of the change (data)")
    ap.add_argument("--out", type=Path, required=True)
    args = ap.parse_args()

    errors: list[str] = []
    base, head = blueprint(args.base, [], "base"), blueprint(args.head, errors, "head")
    base_cat, head_cat = catalog(args.base, [], "base"), catalog(args.head, errors, "head")
    lock(base, head, base_cat, head_cat, errors)
    check_exported(args.head, head, errors)

    claimed: dict[str, list[str]] = {}  # where → names, for the "names a theorem" rule
    for side in (base, head):
        for label, node in side.items():
            if node["proved"] and not generated(node):
                claimed.setdefault(f"blueprint node {label}", []).extend(node["lean"])
    for side in (base_cat, head_cat):
        for where, entry in side.items():
            if entry["claims"] or entry["level"] == "verified":
                claimed.setdefault(where, []).extend(entry["claims"])

    base_index, head_index = lean_index(args.base), lean_index(args.head)

    def is_theorem(name: str) -> bool:
        found = base_index.get(name)
        return found is not None and found[0] in THEOREM_KINDS

    theorems: dict[str, tuple[str, str]] = {}  # name → (base module, head module)
    for where, names in sorted(claimed.items()):
        if not any(is_theorem(n) for n in names):
            errors.append(f"{where} is credited but names no theorem declared on the base")
        for name in names:
            if name in base_index and base_index[name] is None:
                errors.append(f"{name} ({where}) is declared more than once on the base")
            elif name not in base_index:
                errors.append(f"{name} ({where}) is not declared on the base: a new statement lands "
                              "first, with sorry; its proof comes in a later pull request")
            elif is_theorem(name):
                found = head_index.get(name)
                theorems[name] = (base_index[name][1], found[1] if found else base_index[name][1])
    if not theorems:
        errors.append("nothing is claimed: there must be at least one credited theorem to judge")

    if errors:
        print(f"[ERROR] {len(errors)} problem(s) before any Lean runs:")
        for e in sorted(set(errors)):
            print(f"  {e}")
        return 1

    args.out.mkdir(parents=True, exist_ok=True)
    (args.out / "names.txt").write_text("".join(f"{n}\n" for n in sorted(theorems)))
    for side, i in (("Base", 0), ("Head", 1)):
        (args.out / f"{side}Root.lean").write_text(
            "".join(f"import {m}\n" for m in sorted({mods[i] for mods in theorems.values()})))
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
