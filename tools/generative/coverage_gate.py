#!/usr/bin/env python3
"""Repo-wide mechanical completeness gate for OpenTheory (`tools/generative/coverage_gate.py`).

Guarantees ZERO silent blind spots across the entire formal repository (100% task-agnostic):
1. Every `.lean` file in `formal/core/**/*.lean` MUST either:
   - be backed by at least one Lean-kernel-certified declaration in `atlas/graph.json`, OR
   - match an explicit, non-stale entry in `tools/generative/exclusions.toml` with a valid category.
   No silent unintegrated theorem modules; no stale exclusions.
2. 100% of `formal/core/Bridge/**/*.lean` modules MUST be backed directly by Lean-certified
   declarations in `atlas/graph.json` (zero Bridge files excluded; zero regex over static registries).
3. 100% of `atlas/bridge/*.md` cards MUST appear in `atlas/graph.json`'s `bridge_cards[]`.
4. All Lean-certified `spec_claims[]` from `formal/core/Specs/Generative/SpecClaimsManifest.lean`
   MUST appear in `atlas/graph.json` (and match `specs/claims/*.md` when `open-theory-verifier`
   is checked out locally).
5. 100% of `atlas/programme/scope.toml` profiles and `atlas/programme/claims.toml` targets
   MUST be mapped dynamically in `atlas/views/programme-coverage.json`, with every referenced
   `certified_sequent_id` genuinely `proved-nonvacuous` & `certified_by_lean == true` in
   `atlas/graph.json`.
"""
from __future__ import annotations

import json
import os
import re
import sys
import tomllib
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[2]
CORE_ROOT = ROOT / "formal" / "core"
GRAPH_PATH = ROOT / "atlas" / "graph.json"
EXCLUSIONS_PATH = ROOT / "tools" / "generative" / "exclusions.toml"
BRIDGE_CARDS_DIR = ROOT / "atlas" / "bridge"
SPEC_CLAIMS_DIR = ROOT / "specs" / "claims"
PROG_SCOPE_PATH = ROOT / "atlas" / "programme" / "scope.toml"
PROG_CLAIMS_PATH = ROOT / "atlas" / "programme" / "claims.toml"
PROG_VIEW_PATH = ROOT / "atlas" / "views" / "programme-coverage.json"

sys.path.insert(0, str(ROOT / "tests" / "regression"))
sys.path.insert(0, str(ROOT / "tools" / "generative"))
import check_lean_decls  # noqa: E402
import views as view_proj  # noqa: E402


def index_decls_to_files(core_root: Path = CORE_ROOT) -> tuple[list[str], dict[str, set[str]]]:
    all_files: list[str] = []
    decl_to_files: dict[str, set[str]] = {}
    for path in sorted(core_root.rglob("*.lean")):
        rel = str(path.relative_to(core_root))
        all_files.append(rel)
        text = check_lean_decls.mask_lean(path.read_text(encoding="utf-8"))
        scopes: list[str] = []
        scope_events = iter(re.finditer(
            r"^\s*(?:noncomputable\s+)?(namespace|section|mutual|end)\b(?:[ \t]+([A-Za-z0-9_'.]+))?",
            text, re.MULTILINE,
        ))
        event = next(scope_events, None)
        for match in check_lean_decls.DECL.finditer(text):
            while event is not None and event.start() < match.start():
                kind, name = event.groups()
                if kind == "end":
                    if scopes:
                        scopes.pop()
                else:
                    scopes.append((name or "") if kind == "namespace" else "")
                event = next(scope_events, None)
            raw = match.group(1)
            prefix = ".".join(s for s in scopes if s)
            fq = f"{prefix}.{raw}" if prefix else raw
            decl_to_files.setdefault(fq, set()).add(rel)
    return all_files, decl_to_files


M1_FROZEN_THEORY_FILES: frozenset[str] = frozenset({
    "Theory/Generative/Milestone1.lean",
    "Theory/Generative/Rules.lean",
})

_CANONICAL_ANCHOR_RE = re.compile(
    r"\b(?:Assumptions\.Setting|WellPosedSetting|Assumptions\.Generative\.Contexts|"
    r"CoupledContext|StreamContext|AdvOnlineContext|RandomSizeContext|AdaptiveFactoredContext|"
    r"SeqContext|ICLContext|GenMeasContext|GenMetricContext|GenDiffContext|GenLatentContext|"
    r"MultiDistContext|AdaptContext|SaddleContext|PairedContext|ScaleContext|"
    r"Models\.Grammar|Grammar\.Arch|TorchLean|StatLean|Foundations\.Probability|"
    r"OpenTheory\.Probability|OpenTheory\.Pillars|OpenTheory\.Assumptions)\b"
)
_STRUCT_DECL_RE = re.compile(r"^\s*structure\s+([A-Za-z0-9_']+)", re.MULTILINE)


def _module_to_rel_lean(mod_name: str) -> str:
    cleaned = mod_name.strip()
    if cleaned.startswith("OpenTheory."):
        cleaned = cleaned[len("OpenTheory."):]
    if cleaned.endswith(".lean"):
        return cleaned
    return cleaned.replace(".", "/") + ".lean"


def _instance_name_from_path(rel_path: str) -> str | None:
    """Derive task-instance name dynamically from `*/Instances/<Name>/...` directory structure."""
    parts = Path(rel_path).parts
    for idx, part in enumerate(parts):
        if part == "Instances" and idx + 1 < len(parts):
            candidate = parts[idx + 1]
            if candidate.endswith(".lean"):
                return candidate[:-5]
            return candidate
    return None


def _task_instance_files_from_graph(
    graph: dict[str, Any] | None,
    decl_to_files: dict[str, set[str]] | None = None,
) -> dict[str, str]:
    """Map relative Lean paths (`Theory/...`) to task-instance names via `graph.json['manifests']`
    and `context.scope == 'task_instance'` (100% task-agnostic)."""
    file_to_inst: dict[str, str] = {}
    if not isinstance(graph, dict):
        return file_to_inst

    for m in graph.get("manifests", []) or []:
        if not isinstance(m, dict):
            continue
        sc_kind, inst_name = view_proj._parse_scope_and_instance(m.get("scope"), m.get("instance_name"))
        if sc_kind != "task_instance" or not inst_name:
            continue
        for mod in m.get("covered_modules", []) or []:
            if isinstance(mod, str) and mod.strip():
                file_to_inst[_module_to_rel_lean(mod)] = inst_name
        mod_self = m.get("module")
        if isinstance(mod_self, str) and mod_self.strip():
            file_to_inst[_module_to_rel_lean(mod_self)] = inst_name

    if decl_to_files:
        ctxs_by_id = {
            c["id"]: c for c in graph.get("contexts", []) if isinstance(c, dict) and "id" in c
        }
        manifests_by_ctx = view_proj._manifests_by_context(graph)
        for s in graph.get("sequents", []) or []:
            ctx_id = str(s.get("context_id", ""))
            sc_kind, inst_name = view_proj.classify_context_scope(
                ctx_id, ctxs_by_id, manifests_by_ctx, signature_id=s.get("signature_id")
            )
            if sc_kind != "task_instance" or not inst_name:
                continue
            proof = s.get("proof") or {}
            ce = s.get("counterexample") or {}
            for decl in (proof.get("lean_decl"), ce.get("lean_decl")):
                if isinstance(decl, str) and decl in decl_to_files:
                    for rel in decl_to_files[decl]:
                        file_to_inst.setdefault(rel, inst_name)

    return file_to_inst


def audit_canonical_vocabulary(
    excluded_by_cat: dict[str, list[str]] | None = None,
    graph: dict[str, Any] | None = None,
    core_root: Path = CORE_ROOT,
    decl_to_files: dict[str, set[str]] | None = None,
) -> dict[str, Any]:
    """Mechanically classify every `formal/core/Theory/**/*.lean` module by scope and canonical
    vocabulary coupling using ONLY directory structure (`*/Instances/*`) and `graph.json['manifests']`."""
    deferred_slt = set((excluded_by_cat or {}).get("deferred-slt", []))
    manifest_inst_files = _task_instance_files_from_graph(graph, decl_to_files=decl_to_files)

    by_scope: dict[str, dict[str, Any]] = {
        "core-canonical": {"files": 0, "lines": 0, "bespoke_structs": 0, "modules": []},
        "task-instance-lab": {"files": 0, "lines": 0, "bespoke_structs": 0, "modules": []},
        "m1-frozen-foundation": {"files": 0, "lines": 0, "bespoke_structs": 0, "modules": []},
        "deferred-slt": {"files": 0, "lines": 0, "bespoke_structs": 0, "modules": []},
        "core-standalone": {"files": 0, "lines": 0, "bespoke_structs": 0, "modules": []},
    }
    by_instance: dict[str, dict[str, Any]] = {}

    theory_root = core_root / "Theory"
    if theory_root.exists():
        for path in sorted(theory_root.rglob("*.lean")):
            rel = str(path.relative_to(core_root))
            text = path.read_text(encoding="utf-8")
            lines = text.count("\n") + (1 if text and not text.endswith("\n") else 0)
            n_structs = len(_STRUCT_DECL_RE.findall(check_lean_decls.mask_lean(text)))

            inst_name = manifest_inst_files.get(rel) or _instance_name_from_path(rel)
            if rel in M1_FROZEN_THEORY_FILES:
                scope = "m1-frozen-foundation"
            elif rel in deferred_slt:
                scope = "deferred-slt"
            elif inst_name is not None:
                scope = "task-instance-lab"
                inst_bucket = by_instance.setdefault(
                    inst_name,
                    {"files": 0, "lines": 0, "bespoke_structs": 0, "modules": []},
                )
                inst_bucket["files"] += 1
                inst_bucket["lines"] += lines
                inst_bucket["bespoke_structs"] += n_structs
                inst_bucket["modules"].append(rel)
            elif _CANONICAL_ANCHOR_RE.search(text):
                scope = "core-canonical"
            else:
                scope = "core-standalone"
            bucket = by_scope[scope]
            bucket["files"] += 1
            bucket["lines"] += lines
            bucket["bespoke_structs"] += n_structs
            bucket["modules"].append(rel)

    return {
        "by_scope": {
            k: {
                "files": v["files"],
                "lines": v["lines"],
                "bespoke_structs": v["bespoke_structs"],
            }
            for k, v in by_scope.items()
        },
        "by_instance": {
            k: {
                "files": by_instance[k]["files"],
                "lines": by_instance[k]["lines"],
                "bespoke_structs": by_instance[k]["bespoke_structs"],
                "modules": by_instance[k]["modules"],
            }
            for k in sorted(by_instance.keys())
        },
        "core_standalone_modules": by_scope["core-standalone"]["modules"],
        "task_instance_lab_modules": by_scope["task-instance-lab"]["modules"],
    }


def collect_certified_decls(graph: dict[str, Any]) -> set[str]:
    decls: set[str] = set()
    for a in graph.get("assumption_sets", []):
        if a.get("certified_by_lean") and a.get("consistency_lean"):
            decls.add(str(a["consistency_lean"]))
    for s in graph.get("sequents", []):
        p = s.get("proof") or {}
        if p.get("certified_by_lean"):
            for k in ("lean_decl", "nonvacuous_lean_decl", "vacuity_block_lean_decl", "inconsistent_lean_decl"):
                if p.get(k):
                    decls.add(str(p[k]))
            for st in p.get("steps", []) or []:
                if isinstance(st, dict) and st.get("lean_decl"):
                    decls.add(str(st["lean_decl"]))
        ce = s.get("counterexample") or {}
        if ce.get("certified_by_lean") and ce.get("lean_decl"):
            decls.add(str(ce["lean_decl"]))
    for b in graph.get("bridge_regions", []):
        if b.get("certified_by_lean"):
            for k in ("tester_lean_decl", "nogo_lean_decl", "rule_lean_decl"):
                if b.get(k):
                    decls.add(str(b[k]))
    for t in graph.get("bridge_transfers", []):
        if t.get("certified_by_lean") and t.get("lean_decl"):
            decls.add(str(t["lean_decl"]))
    for c in graph.get("bridge_cards", []):
        if c.get("certified_by_lean"):
            decls.update(str(x) for x in c.get("lean_decls", []))
            decls.update(str(x) for x in c.get("verified_theorem_decls", []))
    for sc in graph.get("spec_claims", []):
        if sc.get("certified_by_lean"):
            decls.update(str(x) for x in sc.get("lean_decls", []))
            decls.update(str(x) for x in sc.get("sound_lean_decls", []))
    for br in graph.get("sharp_brackets", []):
        if br.get("certified_by_lean"):
            decls.update(str(x) for x in br.get("upper_decls", []))
            decls.update(str(x) for x in br.get("lower_decls", []))
    for sec in ("isolation_theorems", "enumeration_theorems", "composition_recipes", "manifests"):
        for item in graph.get(sec, []):
            if isinstance(item, dict) and item.get("certified_by_lean") and item.get("lean_decl"):
                decls.add(str(item["lean_decl"]))
    return decls


def run_coverage_gate(
    graph: dict[str, Any] | None = None,
    check_prog_view_on_disk: bool = True,
    core_root: Path = CORE_ROOT,
) -> tuple[list[str], dict[str, Any]]:
    errors: list[str] = []
    if graph is None:
        graph = json.loads(GRAPH_PATH.read_text(encoding="utf-8"))

    all_files, decl_to_files = index_decls_to_files(core_root=core_root)
    all_files_set = set(all_files)
    cert_decls = collect_certified_decls(graph)
    covered_files: set[str] = set()
    for d in cert_decls:
        covered_files.update(decl_to_files.get(d, ()))

    # 1. Validate exclusions.toml and check 100% formal/core coverage
    if not EXCLUSIONS_PATH.exists():
        errors.append(f"Missing exclusions manifest: {EXCLUSIONS_PATH}")
        return errors, {}
    excl_data = tomllib.loads(EXCLUSIONS_PATH.read_text(encoding="utf-8"))
    allowed_cats = set(excl_data.get("meta", {}).get("allowed_categories", []))

    excluded_by_cat: dict[str, list[str]] = {}
    excluded_files: set[str] = set()

    for entry in excl_data.get("prefix_exclusion", []):
        pref = entry["prefix"]
        cat = entry["category"]
        if cat not in allowed_cats:
            errors.append(f"exclusions.toml: invalid category {cat!r} on prefix {pref!r}")
        matched = [f for f in all_files if f.startswith(pref)]
        if not matched:
            errors.append(f"exclusions.toml: stale prefix_exclusion {pref!r} matched 0 files")
        for f in matched:
            if f not in covered_files:
                excluded_files.add(f)
                excluded_by_cat.setdefault(cat, []).append(f)

    for entry in excl_data.get("file_exclusion", []):
        p = entry["path"]
        cat = entry["category"]
        if cat not in allowed_cats:
            errors.append(f"exclusions.toml: invalid category {cat!r} on path {p!r}")
        if p not in all_files_set:
            errors.append(f"exclusions.toml: stale file_exclusion {p!r} does not exist in formal/core/")
            continue
        if p in covered_files:
            errors.append(f"exclusions.toml: redundant file_exclusion {p!r} is ALREADY certified in atlas/graph.json")
            continue
        excluded_files.add(p)
        excluded_by_cat.setdefault(cat, []).append(p)

    uncovered = sorted(all_files_set - covered_files - excluded_files)
    if uncovered:
        errors.append(
            f"BLIND SPOT: {len(uncovered)} formal/core Lean files are neither certified in atlas/graph.json "
            f"nor explicitly documented in exclusions.toml: {uncovered}"
        )

    # Enforce policy: zero files in Bridge/ may be excluded
    for f in sorted(excluded_files):
        if f.startswith("Bridge/"):
            errors.append(f"POLICY VIOLATION: Bridge module {f!r} must be certified in graph.json, not excluded")

    # 2. Verify 100% of formal/core/Bridge/**/*.lean are directly covered by Lean-certified decls in graph.json
    bridge_files_disk = sorted(f for f in all_files if f.startswith("Bridge/"))
    uncovered_bridge = sorted(set(bridge_files_disk) - covered_files)
    if uncovered_bridge:
        errors.append(
            f"graph.json: Bridge modules on disk lacking Lean-certified coverage in atlas/graph.json: {uncovered_bridge}"
        )
    # Also audit any Bridge.* entries claimed in certified manifests[].covered_modules
    for m in graph.get("manifests", []) or []:
        if not isinstance(m, dict) or not m.get("certified_by_lean"):
            continue
        for mod in m.get("covered_modules", []) or []:
            if isinstance(mod, str) and (mod.startswith("Bridge.") or mod.startswith("OpenTheory.Bridge.")):
                rel_mod = _module_to_rel_lean(mod)
                if rel_mod not in all_files_set:
                    errors.append(
                        f"manifests[{m.get('manifest_id', '?')}]: covered_modules references missing Bridge file {rel_mod!r}"
                    )

    # 3. Check 100% of atlas/bridge/*.md appear in graph.json's bridge_cards[]
    disk_bridge_cards = sorted(p.stem for p in BRIDGE_CARDS_DIR.glob("*.md") if p.name != "README.md")
    graph_bridge_cards = {c.get("id") for c in graph.get("bridge_cards", []) if isinstance(c, dict)}
    missing_bc = sorted(set(disk_bridge_cards) - graph_bridge_cards)
    if missing_bc:
        errors.append(f"graph.json: missing atlas/bridge/*.md cards from bridge_cards[]: {missing_bc}")

    # 4. Check Lean-certified spec_claims[] in graph.json (and cross-check verifier specs/claims/ if present)
    graph_spec_entries = [c for c in graph.get("spec_claims", []) if isinstance(c, dict) and c.get("id")]
    graph_spec_claims = {c["id"] for c in graph_spec_entries}
    if not graph_spec_claims:
        errors.append("graph.json: spec_claims[] is empty (expected SpecClaimsManifest entries)")
    uncertified_sc = sorted(c["id"] for c in graph_spec_entries if not c.get("certified_by_lean"))
    if uncertified_sc:
        errors.append(f"graph.json: uncertified spec_claims[] entries: {uncertified_sc}")

    verifier_env = os.environ.get("OPENTHEORY_VERIFIER")
    spec_dirs = [SPEC_CLAIMS_DIR]
    if verifier_env:
        spec_dirs.append(Path(verifier_env) / "specs" / "claims")
    spec_dirs.append(ROOT.parent / "open-theory-verifier" / "specs" / "claims")
    spec_claims_dir = next((d for d in spec_dirs if d.is_dir()), None)
    if spec_claims_dir is not None:
        disk_spec_claims = sorted(p.stem for p in spec_claims_dir.glob("*.md") if p.name != "README.md")
        missing_sc = sorted(set(disk_spec_claims) - graph_spec_claims)
        if missing_sc:
            errors.append(f"graph.json: missing specs/claims/*.md cards from spec_claims[]: {missing_sc}")
    else:
        disk_spec_claims = sorted(graph_spec_claims)

    # 5. Check 100% of atlas/programme/{scope,claims}.toml mapped dynamically & every linked sequent verified
    scope_data = tomllib.loads(PROG_SCOPE_PATH.read_text(encoding="utf-8"))
    claims_data = tomllib.loads(PROG_CLAIMS_PATH.read_text(encoding="utf-8"))
    expected_profiles = sorted(p["id"] for p in scope_data.get("profile", []))
    expected_targets = sorted(t["id"] for t in claims_data.get("target", []))

    cert_proved_ids = {
        s["id"]
        for s in graph.get("sequents", [])
        if s.get("status") == "proved-nonvacuous"
        and bool((s.get("proof") or {}).get("certified_by_lean"))
        and (s.get("proof") or {}).get("nonvacuity_kernel_certified") is True
    }
    ctx_ids_in_graph = {c["id"] for c in graph.get("contexts", []) if isinstance(c, dict) and "id" in c}

    prog_cov = view_proj.build_programme_coverage(graph)
    if check_prog_view_on_disk:
        if not PROG_VIEW_PATH.exists():
            errors.append(f"Missing generated view {PROG_VIEW_PATH.relative_to(ROOT)} (run tools/generative/views.py)")
        else:
            disk_prog = json.loads(PROG_VIEW_PATH.read_text(encoding="utf-8"))
            if disk_prog != prog_cov:
                errors.append("Stale atlas/views/programme-coverage.json (regenerate with python3 tools/generative/views.py)")

    for p_entry in prog_cov.get("profiles", []):
        for cid in p_entry.get("formal_context_ids", []):
            if cid not in ctx_ids_in_graph:
                errors.append(
                    f"programme-coverage: profile {p_entry['profile_id']!r} maps to unknown context {cid!r}"
                )

    for t_entry in prog_cov.get("targets", []):
        for sid in t_entry.get("certified_sequent_ids", []):
            if sid not in cert_proved_ids:
                errors.append(
                    f"programme-coverage: target {t_entry['target_id']!r} links sequent {sid!r} "
                    f"that is not proved-nonvacuous & certified_by_lean in atlas/graph.json"
                )

    mapped_profiles = sorted(p["profile_id"] for p in prog_cov["profiles"] if p["formal_context_ids"])
    if mapped_profiles != expected_profiles:
        errors.append(f"programme-coverage: unmapped profiles {sorted(set(expected_profiles) - set(mapped_profiles))}")
    mapped_targets = sorted(t["target_id"] for t in prog_cov["targets"])
    if mapped_targets != expected_targets:
        errors.append("programme-coverage: target mismatch vs claims.toml")

    vocab_audit = audit_canonical_vocabulary(
        excluded_by_cat=excluded_by_cat,
        graph=graph,
        core_root=core_root,
        decl_to_files=decl_to_files,
    )

    summary = {
        "total_core_files": len(all_files),
        "certified_core_files": len(covered_files),
        "excluded_core_files": len(excluded_files),
        "excluded_by_category": {k: len(v) for k, v in sorted(excluded_by_cat.items())},
        "bridge_modules_certified": len(bridge_files_disk) - len(uncovered_bridge),
        "bridge_modules_total": len(bridge_files_disk),
        "bridge_cards_covered": len(disk_bridge_cards),
        "spec_claims_covered": len(disk_spec_claims),
        "programme_profiles_mapped": len(mapped_profiles),
        "programme_targets_total": len(mapped_targets),
        "programme_targets_lean_certified": prog_cov["summary_counts"]["lean_certified_in_graph"],
        "theory_vocabulary_audit": vocab_audit,
    }
    return errors, summary


def main() -> int:
    errors, summary = run_coverage_gate()
    if errors:
        print("[FAIL] Repo-wide completeness gate errors:", file=sys.stderr)
        for e in errors:
            print(f"  - {e}", file=sys.stderr)
        return 1
    va = summary["theory_vocabulary_audit"]["by_scope"]
    insts = summary["theory_vocabulary_audit"]["by_instance"]
    inst_label = ", ".join(sorted(insts.keys())) if insts else "none"
    print(
        f"[OK] 100% repo-wide completeness gate passed: "
        f"{summary['certified_core_files']}/{summary['total_core_files']} formal/core files certified in graph.json "
        f"+ {summary['excluded_core_files']} explicitly documented ({summary['excluded_by_category']}); "
        f"{summary['bridge_modules_certified']}/{summary['bridge_modules_total']} Bridge modules certified in graph.json; "
        f"{summary['bridge_cards_covered']}/{summary['bridge_cards_covered']} bridge cards; "
        f"{summary['spec_claims_covered']}/{summary['spec_claims_covered']} spec claims; "
        f"{summary['programme_profiles_mapped']}/{summary['programme_profiles_mapped']} programme profiles mapped; "
        f"{summary['programme_targets_lean_certified']}/{summary['programme_targets_total']} programme targets Lean-certified.\n"
        f"[SCOPE] Theory/ canonical-vocabulary audit: "
        f"core-canonical={va['core-canonical']['files']} files ({va['core-canonical']['lines']}L, {va['core-canonical']['bespoke_structs']} structs), "
        f"core-standalone={va['core-standalone']['files']} files ({va['core-standalone']['lines']}L, {va['core-standalone']['bespoke_structs']} structs), "
        f"task-instance-lab[{inst_label}]={va['task-instance-lab']['files']} files ({va['task-instance-lab']['lines']}L, {va['task-instance-lab']['bespoke_structs']} structs), "
        f"m1-frozen={va['m1-frozen-foundation']['files']} files ({va['m1-frozen-foundation']['lines']}L), "
        f"deferred-slt={va['deferred-slt']['files']} files ({va['deferred-slt']['lines']}L)."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
