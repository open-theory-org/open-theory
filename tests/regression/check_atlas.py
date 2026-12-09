#!/usr/bin/env python3
"""Independent, untrusted auditor for OpenTheory's Lean-certified 3-zoom Atlas (`atlas/`).

Zero-Python TCB: `tools/atlas_engine/CertifyAtlas.lean` (`lake exe certify_atlas`) is the sole
kernel certifier. This script independently verifies the committed 3-zoom Atlas artifacts in < 1s:

  1. File completeness, compact size budget (< 10 MB total JSON), and absence of retired legacy bloat.
  2. Zero-Python TCB header (`schema_version == "atlas-v3"`, `certified_by`), 0 sorryAx / 0 nonstandard
     axioms, and byte-exact SHA-256 integrity of every Zoom 2 & Zoom 3 file against `strategic.json`.
  3. 100% coverage of `formal/core/Theorems/**/*.lean` in `atlas/formal-index.json`, `grounding_rate == 1.0`,
     and zero legacy module roots (`Theory`, `Bridge`, `Models`, `Foundations.Generative`, etc.).
  4. Live Lean declaration resolution via `tests/regression/check_lean_decls.py` for every declaration
     reference in Zoom 1 and Zoom 2.
  5. Dominance DAG consistency: unique IDs, `strictlyDominates` acyclicity, Pareto antichain invariant,
     and exact `dominance_max_depth`.
  6. Systematic Bridge Matrix completeness across all 7 axes, 6-element `AccessModel` poset consistency,
     mandatory `cert_decl` on non-`openGap` cells, and mandatory `residual_assumptions` on trained transfers.
  7. Task-agnostic engine guard: zero hardcoded task-instance identifiers in `tools/atlas_engine/`.

Usage:
  python3 tests/regression/check_atlas.py
  python3 tests/regression/check_atlas.py --atlas atlas --root .
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import re
import sys
from collections import defaultdict, deque
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[2]
SCHEMA_VERSION = "atlas-v3"
CERTIFIED_BY = "tools/atlas_engine/CertifyAtlas.lean"
MAX_TOTAL_JSON_BYTES = 10 * 1024 * 1024  # 10 MB hard budget (target ~1-2 MB)

ALLOWED_AXIOMS = frozenset({"Classical.choice", "Quot.sound", "propext"})

CANONICAL_FAMILIES = (
    "identifiability",
    "approximation",
    "landscape",
    "optimization",
    "representation",
    "generalization",
    "robustness",
    "limits",
    "bridge",
)

CANONICAL_AXES = frozenset({
    "population",
    "task",
    "sampling",
    "architecture",
    "optimizer",
    "objective",
    "joint",
})

CANONICAL_QUANTIFIERS = frozenset({
    "deterministic",
    "highProb",
    "expectation",
    "asymptotic",
    "minimax",
    "existential",
})

CANONICAL_ACCESS = frozenset({
    "fixedDesign",
    "samples",
    "twoSamples",
    "queries",
    "adaptive",
    "whiteBox",
})

CANONICAL_BRIDGE_STATUS = frozenset({
    "whiteBox",
    "testable",
    "untestable",
    "openGap",
})

TRAINED_TRANSFER_CHANNELS = frozenset({
    "trainedStability",
    "trainedPureDP",
    "datasetDistribution",
    "heldoutPosttrain",
})

CANONICAL_DOMINANCE_KINDS = frozenset({
    "dominates",
    "strictlyDominates",
    "dominatesVia",
    "domEquiv",
})

LEGACY_MODULE_PREFIXES = (
    "Theory.",
    "Bridge.",
    "Models.",
    "Properties.",
    "Scopes.",
    "Specs.",
    "Foundations.Generative.",
    "Assumptions.Generative.",
    "Assumptions.Setting",
    "Assumptions.Canonical",
    "Assumptions.Extensions",
    "Assumptions.Compat",
    "Assumptions.Instances.Relabelled",
    "Assumptions.Instances.Folded",
)

RETIRED_REPO_PATHS = (
    "tools/generative",
    "atlas/graph.json",
    "atlas/native_catalog.json",
    "atlas/proposals.json",
    "atlas/views",
    "atlas/atlas.json",
    "atlas/map.md",
    "atlas/unified-6axis.json",
    "atlas/gaps.toml",
    "atlas/assumptions",
    "atlas/bridge",
    "atlas/instances",
    "atlas/theorems",
    "tests/regression/check_generative.py",
    "tests/regression/test_generative_foundation.py",
    "tests/regression/test_milestone0_fixes.py",
    "tests/unit/test_generative_deduce.py",
    "tests/unit/test_project_6axis.py",
)

FORBIDDEN_ENGINE_TASK_TOKENS = (
    "ModArith",
    "SparseParity",
    "RelabelledModAdd",
    "FoldedModAdd",
    "Digits8x8",
)

# Exact 6-element simulation partial order matching `Problems.AccessModel.leBool` & `AtlasAccess.leBool`.
ACCESS_LE_PAIRS = frozenset({
    ("fixedDesign", "fixedDesign"),
    ("fixedDesign", "queries"),
    ("fixedDesign", "adaptive"),
    ("fixedDesign", "whiteBox"),
    ("samples", "samples"),
    ("samples", "twoSamples"),
    ("samples", "queries"),
    ("samples", "adaptive"),
    ("samples", "whiteBox"),
    ("twoSamples", "twoSamples"),
    ("twoSamples", "whiteBox"),
    ("queries", "queries"),
    ("queries", "adaptive"),
    ("queries", "whiteBox"),
    ("adaptive", "adaptive"),
    ("adaptive", "whiteBox"),
    ("whiteBox", "whiteBox"),
})

_KEY_ALIASES = {
    "high-prob": "highProb",
    "fixed-design": "fixedDesign",
    "two-samples": "twoSamples",
    "white-box": "whiteBox",
    "open-gap": "openGap",
    "strictly-dominates": "strictlyDominates",
    "dominates-via": "dominatesVia",
    "dom-equiv": "domEquiv",
    "fixed-param": "fixedParam",
    "trained-stability": "trainedStability",
    "trained-pure-dp": "trainedPureDP",
    "dataset-distribution": "datasetDistribution",
    "surrogate-calibration": "surrogateCalibration",
    "heldout-posttrain": "heldoutPosttrain",
    "held-out-posttrain": "heldoutPosttrain",
}


def norm_enum(value: Any) -> str:
    if not isinstance(value, str):
        return ""
    return _KEY_ALIASES.get(value, value)


def access_le(a1: str, a2: str) -> bool:
    """Return True iff access model `a1 <= a2` in the 6-element `AccessModel` simulation poset."""
    return (norm_enum(a1), norm_enum(a2)) in ACCESS_LE_PAIRS


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _load_check_lean_decls() -> set[str]:
    script = Path(__file__).resolve().parent / "check_lean_decls.py"
    spec = importlib.util.spec_from_file_location("check_lean_decls", script)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return set(mod.declared_names())


def _is_legacy_module(mod_name: str) -> bool:
    if mod_name in {"Theory", "Bridge", "Models", "Properties", "Scopes", "Specs"}:
        return True
    return any(mod_name.startswith(pref) for pref in LEGACY_MODULE_PREFIXES)


def _check_axioms(axioms: Any, where: str, errors: list[str]) -> None:
    if not isinstance(axioms, list) or any(not isinstance(a, str) for a in axioms):
        errors.append(f"{where}: axioms must be a list of strings")
        return
    bad = sorted(set(axioms) - ALLOWED_AXIOMS)
    if bad:
        errors.append(f"{where}: disallowed axiom(s): {', '.join(bad)}")


def _check_decl_ref(
    decl: Any,
    where: str,
    known_lean_decls: set[str] | None,
    errors: list[str],
    *,
    required: bool = True,
) -> None:
    if decl is None or decl == "":
        if required:
            errors.append(f"{where}: missing required Lean declaration reference")
        return
    if not isinstance(decl, str):
        errors.append(f"{where}: Lean declaration reference must be a string")
        return
    if known_lean_decls is not None and decl not in known_lean_decls:
        short = decl.removeprefix("OpenTheory.")
        if short not in known_lean_decls:
            errors.append(f"{where}: Lean declaration {decl!r} not found in formal/core/")


def _decode_formal_decl_axioms(entry: Any, axiom_table: list[str] | None) -> list[str] | None:
    """Decode axioms from either object (`{axioms|a}`) or compact list (`[n, k, r, a]`) format."""
    if isinstance(entry, dict):
        raw = entry.get("axioms", entry.get("a"))
    elif isinstance(entry, list) and len(entry) >= 4:
        raw = entry[3]
    else:
        return None
    if isinstance(raw, list) and all(isinstance(x, str) for x in raw):
        return raw
    if isinstance(raw, int) and axiom_table is not None:
        return [ax for i, ax in enumerate(axiom_table) if raw & (1 << i)]
    if isinstance(raw, list) and all(isinstance(x, int) for x in raw) and axiom_table is not None:
        if any(x < 0 or x >= len(axiom_table) for x in raw):
            return None
        return [axiom_table[x] for x in raw]
    return None


def _longest_dag_path(edges: list[tuple[str, str]]) -> tuple[bool, int]:
    """Check acyclicity via Kahn's algorithm and return `(is_dag, max_depth_in_edges)`."""
    if not edges:
        return True, 0
    nodes: set[str] = set()
    adj: dict[str, list[str]] = defaultdict(list)
    indeg: dict[str, int] = defaultdict(int)
    for u, v in edges:
        nodes.add(u)
        nodes.add(v)
        adj[u].append(v)
        indeg[v] += 1
        indeg.setdefault(u, 0)
    q = deque(sorted(n for n in nodes if indeg[n] == 0))
    depth: dict[str, int] = {n: 0 for n in nodes}
    visited = 0
    while q:
        u = q.popleft()
        visited += 1
        for v in adj[u]:
            if depth[u] + 1 > depth[v]:
                depth[v] = depth[u] + 1
            indeg[v] -= 1
            if indeg[v] == 0:
                q.append(v)
    if visited != len(nodes):
        return False, -1
    return True, max(depth.values(), default=0)


def check_task_agnostic_engine(repo_root: Path) -> list[str]:
    """Verify `tools/atlas_engine/**/*.lean` contains zero hardcoded task-instance identifiers."""
    errors: list[str] = []
    engine_dir = repo_root / "tools" / "atlas_engine"
    if not engine_dir.is_dir():
        return errors
    pattern = re.compile(r"\b(?:" + "|".join(FORBIDDEN_ENGINE_TASK_TOKENS) + r")\b")
    for path in sorted(engine_dir.rglob("*.lean")):
        text = path.read_text(encoding="utf-8")
        for lineno, line in enumerate(text.splitlines(), 1):
            stripped = line.strip()
            if stripped.startswith("--"):
                continue
            hit = pattern.search(line)
            if hit:
                rel = path.relative_to(repo_root).as_posix()
                errors.append(
                    f"{rel}:{lineno}: task-agnostic engine must not hardcode task identifier {hit.group(0)!r}"
                )
    return errors


def validate_atlas_dir(
    atlas_dir: Path,
    repo_root: Path,
    *,
    known_lean_decls: set[str] | None = None,
    min_open_claims: int = 11,
    check_retired_paths: bool = True,
    max_total_json_bytes: int = MAX_TOTAL_JSON_BYTES,
) -> tuple[list[str], dict[str, Any]]:
    """Validate a 3-zoom `atlas/` directory. Returns `(errors, summary)`."""
    errors: list[str] = []
    summary: dict[str, Any] = {}

    # 1. Retired legacy paths guard.
    if check_retired_paths:
        for rel in RETIRED_REPO_PATHS:
            if (repo_root / rel).exists():
                errors.append(f"retired legacy artifact still exists: {rel}")

    # 2. Required file presence & total JSON compactness budget.
    strategic_path = atlas_dir / "strategic.json"
    formal_index_path = atlas_dir / "formal-index.json"
    summary_md_path = atlas_dir / "summary.md"
    family_paths = {fam: atlas_dir / "families" / f"{fam}.json" for fam in CANONICAL_FAMILIES}

    required_files = [strategic_path, formal_index_path, summary_md_path, *family_paths.values()]
    missing = [p for p in required_files if not p.is_file()]
    if missing:
        for p in missing:
            try:
                label = p.relative_to(repo_root).as_posix()
            except ValueError:
                label = str(p)
            errors.append(f"missing required 3-zoom Atlas artifact: {label}")
        return errors, summary

    if not summary_md_path.read_text(encoding="utf-8").strip():
        errors.append("atlas/summary.md is empty")

    json_files = [strategic_path, formal_index_path, *family_paths.values()]
    total_json_bytes = sum(p.stat().st_size for p in json_files)
    summary["total_json_bytes"] = total_json_bytes
    if total_json_bytes >= max_total_json_bytes:
        errors.append(
            f"3-zoom Atlas JSON total size {total_json_bytes} bytes exceeds limit {max_total_json_bytes}"
        )

    def load_json(path: Path) -> dict[str, Any] | None:
        try:
            data = json.loads(path.read_text(encoding="utf-8"))
        except (OSError, ValueError) as exc:
            errors.append(f"{path.name}: invalid JSON ({exc})")
            return None
        if not isinstance(data, dict):
            errors.append(f"{path.name}: top-level JSON value must be an object")
            return None
        if data.get("schema_version") != SCHEMA_VERSION:
            errors.append(
                f"{path.name}: schema_version={data.get('schema_version')!r}, expected {SCHEMA_VERSION!r}"
            )
        if data.get("certified_by") != CERTIFIED_BY:
            errors.append(
                f"{path.name}: certified_by={data.get('certified_by')!r}, expected {CERTIFIED_BY!r}"
            )
        return data

    strategic = load_json(strategic_path)
    formal_index = load_json(formal_index_path)
    families_data = {fam: load_json(path) for fam, path in family_paths.items()}
    if strategic is None or formal_index is None or any(v is None for v in families_data.values()):
        return errors, summary

    # 3. Zoom 1 (`strategic.json`): zero-Python TCB, axioms, digests, open claims.
    if strategic.get("sorry_count") != 0:
        errors.append(f"strategic.json: sorry_count={strategic.get('sorry_count')!r}, must be 0")
    if strategic.get("nonstandard_axiom_count") != 0:
        errors.append(
            f"strategic.json: nonstandard_axiom_count={strategic.get('nonstandard_axiom_count')!r}, must be 0"
        )
    _check_axioms(strategic.get("axiom_policy"), "strategic.json.axiom_policy", errors)
    manifests = strategic.get("manifest_ids")
    if not isinstance(manifests, list) or not manifests or any(not isinstance(m, str) or not m for m in manifests):
        errors.append("strategic.json: manifest_ids must be a non-empty list of strings")

    digests = strategic.get("content_sha256")
    if not isinstance(digests, dict):
        errors.append("strategic.json: content_sha256 must be an object")
    else:
        expected_digest_targets = {
            f"atlas/families/{fam}.json": family_paths[fam] for fam in CANONICAL_FAMILIES
        }
        expected_digest_targets["atlas/formal-index.json"] = formal_index_path
        for key, target_path in expected_digest_targets.items():
            recorded = digests.get(key)
            actual = sha256_file(target_path)
            if recorded != actual:
                errors.append(
                    f"strategic.json.content_sha256[{key!r}]: digest mismatch (recorded={recorded!r}, actual={actual!r})"
                )

    totals = strategic.get("totals")
    if not isinstance(totals, dict):
        errors.append("strategic.json: totals must be an object")
        totals = {}
    else:
        if totals.get("grounding_rate") != 1.0:
            errors.append(f"strategic.json.totals.grounding_rate={totals.get('grounding_rate')!r}, must be 1.0")

    strategic_families = strategic.get("families")
    strategic_fam_map: dict[str, dict[str, Any]] = {}
    if not isinstance(strategic_families, list):
        errors.append("strategic.json: families must be a list")
    else:
        for card in strategic_families:
            if not isinstance(card, dict) or not isinstance(card.get("id"), str):
                errors.append("strategic.json.families: each entry must be an object with string id")
                continue
            fid = card["id"]
            if fid in strategic_fam_map:
                errors.append(f"strategic.json.families: duplicate family id {fid!r}")
            strategic_fam_map[fid] = card
        if set(strategic_fam_map) != set(CANONICAL_FAMILIES):
            missing_f = sorted(set(CANONICAL_FAMILIES) - set(strategic_fam_map))
            extra_f = sorted(set(strategic_fam_map) - set(CANONICAL_FAMILIES))
            errors.append(f"strategic.json.families mismatch: missing={missing_f}, extra={extra_f}")

    open_summary = strategic.get("open_frontiers_summary")
    open_claim_ids: set[str] = set()
    if not isinstance(open_summary, list):
        errors.append("strategic.json: open_frontiers_summary must be a list")
    else:
        if len(open_summary) < min_open_claims:
            errors.append(
                f"strategic.json.open_frontiers_summary: expected >= {min_open_claims} open claims, got {len(open_summary)}"
            )
        if isinstance(totals.get("open_claims_count"), int) and totals["open_claims_count"] != len(open_summary):
            errors.append(
                f"strategic.json: totals.open_claims_count ({totals['open_claims_count']}) != len(open_frontiers_summary) ({len(open_summary)})"
            )
        for item in open_summary:
            if not isinstance(item, dict):
                errors.append("strategic.json.open_frontiers_summary: entry must be an object")
                continue
            oid = item.get("id")
            if not isinstance(oid, str) or not oid:
                errors.append("strategic.json.open_frontiers_summary: entry missing string id")
            elif oid in open_claim_ids:
                errors.append(f"strategic.json.open_frontiers_summary: duplicate open claim id {oid!r}")
            else:
                open_claim_ids.add(oid)
            if item.get("family") not in CANONICAL_FAMILIES:
                errors.append(f"open_frontiers_summary[{oid}]: invalid family {item.get('family')!r}")
            if item.get("nonvacuous_verified") is not True:
                errors.append(f"open_frontiers_summary[{oid}]: nonvacuous_verified must be true")
            _check_axioms(item.get("axioms"), f"open_frontiers_summary[{oid}]", errors)
            _check_decl_ref(item.get("decl"), f"open_frontiers_summary[{oid}].decl", known_lean_decls, errors)
    summary["open_claims_count"] = len(open_claim_ids)

    # 4. Zoom 3 (`formal-index.json`): 100% `formal/core/Theorems/**/*.lean` coverage, 0 legacy, 0 bad axioms.
    theorems_dir = repo_root / "formal" / "core" / "Theorems"
    disk_theorem_modules: set[str] = set()
    if theorems_dir.is_dir():
        for lean_file in sorted(theorems_dir.rglob("*.lean")):
            rel = lean_file.relative_to(repo_root / "formal" / "core").with_suffix("")
            disk_theorem_modules.add(".".join(rel.parts))

    axiom_table = formal_index.get("axiom_table")
    if axiom_table is not None:
        if not isinstance(axiom_table, list) or any(not isinstance(a, str) for a in axiom_table):
            errors.append("formal-index.json: axiom_table must be a list of strings")
            axiom_table = None
        else:
            _check_axioms(axiom_table, "formal-index.json.axiom_table", errors)

    tax_forms = formal_index.get("taxonomy_claim_forms")
    if tax_forms is not None:
        if not isinstance(tax_forms, dict):
            errors.append("formal-index.json: taxonomy_claim_forms must be an object")
        else:
            t_tot = tax_forms.get("total_count")
            t_adm = tax_forms.get("admissible_count")
            t_inadm = tax_forms.get("inadmissible_count")
            rows = tax_forms.get("claim_forms")
            if t_tot != 882 or not isinstance(t_adm, int) or not isinstance(t_inadm, int) or (t_adm + t_inadm != 882):
                errors.append(
                    f"formal-index.json.taxonomy_claim_forms: invalid 882-cell partition "
                    f"(total={t_tot!r}, adm={t_adm!r}, inadm={t_inadm!r})"
                )
            if not isinstance(rows, list) or len(rows) != 882:
                errors.append("formal-index.json.taxonomy_claim_forms.claim_forms must have length 882")

    fi_modules = formal_index.get("modules")
    indexed_modules: set[str] = set()
    total_formal_decls = 0
    if not isinstance(fi_modules, list):
        errors.append("formal-index.json: modules must be a list")
    else:
        for mod_rec in fi_modules:
            if not isinstance(mod_rec, dict) or not isinstance(mod_rec.get("module"), str):
                errors.append("formal-index.json.modules: each entry must be an object with string module")
                continue
            mname = mod_rec["module"]
            if mname in indexed_modules:
                errors.append(f"formal-index.json.modules: duplicate module {mname!r}")
            indexed_modules.add(mname)
            if _is_legacy_module(mname):
                errors.append(f"formal-index.json.modules: forbidden legacy module {mname!r}")
            leg_imps = mod_rec.get("legacy_imports", [])
            if leg_imps != []:
                errors.append(f"formal-index.json[{mname}]: legacy_imports must be empty, got {leg_imps!r}")
            decls = mod_rec.get("decls", mod_rec.get("declarations", []))
            if not isinstance(decls, list):
                errors.append(f"formal-index.json[{mname}]: decls must be a list")
                continue
            total_formal_decls += len(decls)
            for idx, d in enumerate(decls):
                axs = _decode_formal_decl_axioms(d, axiom_table)
                if axs is None:
                    errors.append(f"formal-index.json[{mname}].decls[{idx}]: invalid axiom encoding")
                else:
                    _check_axioms(axs, f"formal-index.json[{mname}].decls[{idx}]", errors)

    missing_mods = sorted(disk_theorem_modules - indexed_modules)
    if missing_mods:
        errors.append(
            f"formal-index.json missing {len(missing_mods)} formal/core/Theorems module(s): {', '.join(missing_mods[:10])}"
        )
    summary["theorems_modules_disk"] = len(disk_theorem_modules)
    summary["theorems_modules_indexed"] = len(indexed_modules)
    summary["formal_index_decls"] = total_formal_decls

    # 5. Zoom 2 (`atlas/families/<family>.json` x 9): frontiers, dominance DAG, Pareto antichain, brackets, open frontiers.
    all_frontier_ids: dict[str, str] = {}  # id -> family
    all_pareto_ids_by_fam: dict[str, set[str]] = defaultdict(set)
    all_strict_edges: list[tuple[str, str]] = []
    all_dom_edges_for_resolution: list[tuple[str, str, str]] = []  # (edge_id, stronger_id, weaker_id)
    zoom2_open_claim_ids: set[str] = set()
    total_pareto = 0

    for fam in CANONICAL_FAMILIES:
        fdata = families_data[fam]
        assert fdata is not None
        where_fam = f"families/{fam}.json"
        if fdata.get("family") != fam:
            errors.append(f"{where_fam}: family={fdata.get('family')!r}, expected {fam!r}")

        # 5a. Pareto frontier grouped by quantifier.
        pf = fdata.get("pareto_frontier")
        by_q = pf.get("by_quantifier") if isinstance(pf, dict) else None
        fam_frontier_ids: set[str] = set()
        fam_pareto_count = 0
        if not isinstance(by_q, dict):
            errors.append(f"{where_fam}: pareto_frontier.by_quantifier must be an object")
        else:
            for qkey, entries in by_q.items():
                nq = norm_enum(qkey)
                if nq not in CANONICAL_QUANTIFIERS:
                    errors.append(f"{where_fam}: unknown quantifier key {qkey!r}")
                    continue
                if not isinstance(entries, list):
                    errors.append(f"{where_fam}.by_quantifier[{qkey}]: must be a list")
                    continue
                for ent in entries:
                    if not isinstance(ent, dict) or not isinstance(ent.get("id"), str) or not ent["id"]:
                        errors.append(f"{where_fam}.by_quantifier[{qkey}]: entry missing string id")
                        continue
                    eid = ent["id"]
                    if eid in all_frontier_ids:
                        errors.append(f"{where_fam}: duplicate frontier id {eid!r} (also in {all_frontier_ids[eid]})")
                    all_frontier_ids[eid] = fam
                    fam_frontier_ids.add(eid)
                    is_pareto = ent.get("pareto", True)
                    if is_pareto is True:
                        all_pareto_ids_by_fam[fam].add(eid)
                        fam_pareto_count += 1
                    if ent.get("verified") is not True:
                        errors.append(f"{where_fam}[{eid}]: verified must be true")
                    _check_axioms(ent.get("axioms"), f"{where_fam}[{eid}]", errors)
                    _check_decl_ref(ent.get("decl"), f"{where_fam}[{eid}].decl", known_lean_decls, errors)
                    _check_decl_ref(
                        ent.get("headline_decl"), f"{where_fam}[{eid}].headline_decl", known_lean_decls, errors, required=False
                    )
                    _check_decl_ref(
                        ent.get("witness_decl"), f"{where_fam}[{eid}].witness_decl", known_lean_decls, errors, required=False
                    )
                    cms = ent.get("countermodel_decls", [])
                    if not isinstance(cms, list):
                        errors.append(f"{where_fam}[{eid}].countermodel_decls must be a list")
                    else:
                        for j, cm in enumerate(cms):
                            _check_decl_ref(cm, f"{where_fam}[{eid}].countermodel_decls[{j}]", known_lean_decls, errors)
        total_pareto += fam_pareto_count

        if fam in strategic_fam_map:
            card_pf = strategic_fam_map[fam].get("pareto_frontier_count")
            if isinstance(card_pf, int) and card_pf != fam_pareto_count:
                errors.append(
                    f"{where_fam}: strategic.json pareto_frontier_count ({card_pf}) != Zoom 2 ({fam_pareto_count})"
                )

        # 5b. Dominance DAG & Pareto antichain.
        dag = fdata.get("dominance_dag")
        if not isinstance(dag, dict):
            errors.append(f"{where_fam}: dominance_dag must be an object")
        else:
            if dag.get("pareto_antichain_verified") is not True:
                errors.append(f"{where_fam}.dominance_dag: pareto_antichain_verified must be true")
            edges = dag.get("edges")
            if not isinstance(edges, list):
                errors.append(f"{where_fam}.dominance_dag: edges must be a list")
            else:
                fam_all_edges: list[tuple[str, str]] = []
                fam_strict_edges: list[tuple[str, str]] = []
                seen_edge_ids: set[str] = set()
                for ed in edges:
                    if not isinstance(ed, dict):
                        errors.append(f"{where_fam}.dominance_dag.edges: entry must be an object")
                        continue
                    ed_id = ed.get("id", "<unnamed>")
                    if ed_id in seen_edge_ids:
                        errors.append(f"{where_fam}.dominance_dag: duplicate edge id {ed_id!r}")
                    seen_edge_ids.add(ed_id)
                    kind = norm_enum(ed.get("kind"))
                    if kind not in CANONICAL_DOMINANCE_KINDS:
                        errors.append(f"{where_fam}.dominance_dag[{ed_id}]: invalid kind {ed.get('kind')!r}")
                    if ed.get("verified") is not True:
                        errors.append(f"{where_fam}.dominance_dag[{ed_id}]: verified must be true")
                    _check_axioms(ed.get("axioms"), f"{where_fam}.dominance_dag[{ed_id}]", errors)
                    _check_decl_ref(
                        ed.get("proof_decl"), f"{where_fam}.dominance_dag[{ed_id}].proof_decl", known_lean_decls, errors
                    )
                    s_id, w_id = ed.get("stronger_id"), ed.get("weaker_id")
                    if not isinstance(s_id, str) or not s_id or not isinstance(w_id, str) or not w_id:
                        errors.append(f"{where_fam}.dominance_dag[{ed_id}]: stronger_id and weaker_id must be non-empty strings")
                        continue
                    all_dom_edges_for_resolution.append((f"{where_fam}:{ed_id}", s_id, w_id))
                    fam_all_edges.append((s_id, w_id))
                    if kind == "strictlyDominates":
                        fam_strict_edges.append((s_id, w_id))
                        all_strict_edges.append((s_id, w_id))
                        if s_id in all_pareto_ids_by_fam[fam] and w_id in all_pareto_ids_by_fam[fam]:
                            errors.append(
                                f"{where_fam}.dominance_dag[{ed_id}]: Pareto antichain violation "
                                f"({s_id!r} strictlyDominates {w_id!r}, both pareto=true)"
                            )
                strict_ok, _ = _longest_dag_path(fam_strict_edges)
                if not strict_ok:
                    errors.append(f"{where_fam}.dominance_dag: cycle detected in strictlyDominates edges")
                dag_ok, computed_depth = _longest_dag_path(fam_all_edges)
                declared_depth = dag.get("max_depth")
                if not isinstance(declared_depth, int) or declared_depth < 0:
                    errors.append(f"{where_fam}.dominance_dag: max_depth must be a non-negative int")
                elif dag_ok and declared_depth != computed_depth:
                    errors.append(
                        f"{where_fam}.dominance_dag: max_depth={declared_depth}, computed longest path={computed_depth}"
                    )

        # 5c. Rate brackets.
        brackets = fdata.get("rate_brackets", [])
        if not isinstance(brackets, list):
            errors.append(f"{where_fam}: rate_brackets must be a list")
        else:
            for br in brackets:
                if not isinstance(br, dict):
                    errors.append(f"{where_fam}.rate_brackets: entry must be an object")
                    continue
                bid = br.get("id", "<unnamed>")
                _check_axioms(br.get("axioms", []), f"{where_fam}.rate_brackets[{bid}]", errors)
                _check_decl_ref(br.get("lower_decl"), f"{where_fam}.rate_brackets[{bid}].lower_decl", known_lean_decls, errors, required=False)
                _check_decl_ref(br.get("upper_decl"), f"{where_fam}.rate_brackets[{bid}].upper_decl", known_lean_decls, errors, required=False)
                if br.get("sharp") is True and (not br.get("lower_decl") or not br.get("upper_decl")):
                    errors.append(f"{where_fam}.rate_brackets[{bid}]: sharp bracket requires both lower_decl and upper_decl")

        # 5d. Open frontiers.
        of = fdata.get("open_frontiers")
        if not isinstance(of, dict):
            errors.append(f"{where_fam}: open_frontiers must be an object")
        else:
            for key in ("open_conjectures", "quantifier_gaps", "rate_bracket_gaps", "bridge_gaps"):
                if not isinstance(of.get(key), list):
                    errors.append(f"{where_fam}.open_frontiers.{key}: must be a list")
            for oc in of.get("open_conjectures", []) if isinstance(of.get("open_conjectures"), list) else []:
                if isinstance(oc, dict) and isinstance(oc.get("id"), str):
                    zoom2_open_claim_ids.add(oc["id"])
                    if oc.get("nonvacuous_verified") is not True:
                        errors.append(f"{where_fam}.open_conjectures[{oc['id']}]: nonvacuous_verified must be true")
                    _check_axioms(oc.get("axioms"), f"{where_fam}.open_conjectures[{oc['id']}]", errors)
                    _check_decl_ref(oc.get("decl"), f"{where_fam}.open_conjectures[{oc['id']}].decl", known_lean_decls, errors)

    # Global strict dominance acyclicity & edge endpoint resolution.
    global_strict_ok, _ = _longest_dag_path(all_strict_edges)
    if not global_strict_ok:
        errors.append("global dominance DAG: cycle detected in strictlyDominates edges across families")
    valid_node_ids = set(all_frontier_ids) | open_claim_ids
    for where_edge, s_id, w_id in all_dom_edges_for_resolution:
        if s_id not in valid_node_ids:
            errors.append(f"{where_edge}: stronger_id {s_id!r} not found in registered frontier/open-claim IDs")
        if w_id not in valid_node_ids:
            errors.append(f"{where_edge}: weaker_id {w_id!r} not found in registered frontier/open-claim IDs")
    if open_claim_ids and zoom2_open_claim_ids != open_claim_ids:
        errors.append(
            f"open_claims mismatch between strategic.json and Zoom 2 families: "
            f"only_in_strategic={sorted(open_claim_ids - zoom2_open_claim_ids)}, "
            f"only_in_zoom2={sorted(zoom2_open_claim_ids - open_claim_ids)}"
        )

    # 6. Systematic Bridge Matrix completeness, 6-element AccessModel poset consistency & residual honesty.
    bridge_data = families_data["bridge"]
    assert bridge_data is not None
    matrix = bridge_data.get("systematic_bridge_matrix")
    if not isinstance(matrix, list) or not matrix:
        errors.append("families/bridge.json: systematic_bridge_matrix must be a non-empty list")
    else:
        seen_axes: set[str] = set()
        by_key: dict[tuple[str, str, str], list[tuple[str, str, str]]] = defaultdict(list)
        seen_cell_ids: set[str] = set()
        for cell in matrix:
            if not isinstance(cell, dict):
                errors.append("systematic_bridge_matrix: entry must be an object")
                continue
            cid = cell.get("id", "<unnamed>")
            if cid in seen_cell_ids:
                errors.append(f"systematic_bridge_matrix: duplicate cell id {cid!r}")
            seen_cell_ids.add(cid)
            axis = cell.get("axis")
            if axis not in CANONICAL_AXES:
                errors.append(f"systematic_bridge_matrix[{cid}]: invalid axis {axis!r}")
            else:
                seen_axes.add(axis)
            access = norm_enum(cell.get("access"))
            if access not in CANONICAL_ACCESS:
                errors.append(f"systematic_bridge_matrix[{cid}]: invalid access {cell.get('access')!r}")
            status = norm_enum(cell.get("status"))
            if status not in CANONICAL_BRIDGE_STATUS:
                errors.append(f"systematic_bridge_matrix[{cid}]: invalid status {cell.get('status')!r}")
            prim = cell.get("primitive", "")
            metric = cell.get("metric", "")
            if not isinstance(prim, str) or not prim:
                errors.append(f"systematic_bridge_matrix[{cid}]: primitive must be a non-empty string")
            if status != "openGap":
                if cell.get("verified") is not True:
                    errors.append(f"systematic_bridge_matrix[{cid}]: non-openGap cell must have verified=true")
                _check_decl_ref(
                    cell.get("cert_decl"), f"systematic_bridge_matrix[{cid}].cert_decl", known_lean_decls, errors, required=True
                )
                _check_axioms(cell.get("axioms"), f"systematic_bridge_matrix[{cid}]", errors)
            else:
                _check_decl_ref(
                    cell.get("cert_decl"), f"systematic_bridge_matrix[{cid}].cert_decl", known_lean_decls, errors, required=False
                )
            _check_decl_ref(
                cell.get("transfer_decl"), f"systematic_bridge_matrix[{cid}].transfer_decl", known_lean_decls, errors, required=False
            )
            tchan = norm_enum(cell.get("transfer_channel"))
            if tchan in TRAINED_TRANSFER_CHANNELS:
                res = cell.get("residual_assumptions")
                if not isinstance(res, list) or not res or any(not isinstance(r, str) or not r.strip() for r in res):
                    errors.append(
                        f"systematic_bridge_matrix[{cid}]: trained transfer channel {tchan!r} requires non-empty residual_assumptions"
                    )
            if isinstance(axis, str) and isinstance(prim, str) and isinstance(metric, str):
                by_key[(axis, prim, metric)].append((cid, access, status))

        missing_axes = sorted(CANONICAL_AXES - seen_axes)
        if missing_axes:
            errors.append(
                f"systematic_bridge_matrix: missing coverage for axis/axes: {', '.join(missing_axes)}"
            )
        for (axis, prim, metric), entries in by_key.items():
            positives = [(cid, acc) for cid, acc, st in entries if st in ("whiteBox", "testable")]
            negatives = [(cid, acc) for cid, acc, st in entries if st == "untestable"]
            for p_id, a1 in positives:
                for n_id, a2 in negatives:
                    if access_le(a1, a2):
                        errors.append(
                            f"systematic_bridge_matrix poset contradiction on ({axis}, {prim}, {metric}): "
                            f"{p_id} positive at {a1!r} <= {n_id} untestable at {a2!r}"
                        )
        summary["bridge_matrix_cells"] = len(matrix)

    # 7. Task-agnostic engine guard.
    errors.extend(check_task_agnostic_engine(repo_root))

    summary["pareto_frontier_count"] = total_pareto
    summary["families_count"] = len(CANONICAL_FAMILIES)
    return errors, summary


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--root", type=Path, default=ROOT, help="Repository root path")
    ap.add_argument("--atlas", type=Path, default=None, help="Atlas directory (default: <root>/atlas)")
    ap.add_argument("--no-lean-decls", action="store_true", help="Skip live formal/core declaration scan")
    ap.add_argument("--json", action="store_true", help="Print machine-readable summary JSON")
    args = ap.parse_args(argv)

    repo_root = args.root.resolve()
    atlas_dir = (args.atlas or (repo_root / "atlas")).resolve()
    known = None if args.no_lean_decls else _load_check_lean_decls()
    errors, summary = validate_atlas_dir(atlas_dir, repo_root, known_lean_decls=known)

    if args.json:
        print(json.dumps({"ok": not errors, "errors": errors, "summary": summary}, indent=2))
    else:
        for err in errors:
            print(f"[ERROR] {err}")
        if not errors:
            mb = summary.get("total_json_bytes", 0) / (1024 * 1024)
            print(
                f"[OK] 3-zoom Lean-certified Atlas verified: "
                f"{summary.get('families_count', 0)} families, "
                f"{summary.get('pareto_frontier_count', 0)} Pareto frontier entries, "
                f"{summary.get('open_claims_count', 0)} OpenClaims, "
                f"{summary.get('bridge_matrix_cells', 0)} Bridge cells, "
                f"{summary.get('theorems_modules_indexed', 0)}/{summary.get('theorems_modules_disk', 0)} Theorems modules "
                f"({mb:.2f} MB JSON)"
            )
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
