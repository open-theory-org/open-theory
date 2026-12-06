#!/usr/bin/env python3
"""Regression gate for OpenTheory's systematic generative foundations (SPEC.md §5–§8).

Verifies:
1. `atlas/graph.json` schema v1 validity and zero-Python-TCB Lean certification attestation
   (every certified entry has `certified_by_lean == true`, only `{propext, Classical.choice,
   Quot.sound}` axioms, AND every referenced Lean declaration name genuinely exists in
   `formal/core/` or `formal/certificates/`).
2. Canonical SHA-256 proposition IDs match exact `hashlib.sha256` on canonical AST strings,
   and at least one canonical `prop_id` appears BOTH as a proved conclusion AND as a premise
   of a downstream proved sequent (shared proposition space!).
3. Zero contradictions & sound monotonic propagation invariants (`SPEC.md §5.2`):
   - `witnessed` is upward-closed under Moore-closure inclusion;
   - `refuted-inconsistent` is downward-closed under Moore-closure inclusion;
   - no assumption set or closure class is both `witnessed` and `refuted-inconsistent`;
   - no sequent key is both `proved-*` and `disproved`.
4. All required Milestone 1 statuses (`proved-nonvacuous`, `proved-antecedent-vacuous`,
   `proved-vacuous`, `disproved`, `unresolved` with `search_budget`, `uninvestigated`),
   vacuous sequents excluded from minimality claims, `proved_subset_minimal == true` backed by
   formal drop-premise `disproved` sequents, and acyclic valid `used_sequent_ids`.
5. Complete Bridge coverage across all closure classes (`bridge_regions[]` covers 100% of
   closure classes, with valid foreign keys and Lean attestation on certified regions/transfers).
6. Single-occurrence treemap invariants on `atlas/views/assumptions-treemap.json` and
   `atlas/views/theorems-treemap.json` (`treemap_leaf_count == |sequents|`, every leaf tagged
   with `view_layer ∈ {substantive, audit}`), parent value monotonicity, and exact match
   against committed views (all 15 views including `frontier-brackets`, `composition-recipes`,
   and `audit-view`).
7. Frontier soundness (no consistent class in both `true_ceiling` and `false_floor`, monotonic
   separation `Cl(u) ⊄ Cl(v)` between ceiling and floor, antichain discipline) and `[L_R, U_R]`
   sharp-bracket monotonicity (upper bounds propagate downward, lower bounds propagate upward).
8. **Mandatory Tag-Stripping Invariance (`SPEC.md §7.2`):** Stripping ALL optional tags
   (`T1`–`T6` / `T1`–`T4`) leaves all 15 views structurally 100% identical.
"""
from __future__ import annotations

import hashlib
import json
import re
import sys
from collections import defaultdict
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[2]
GRAPH_PATH = ROOT / "atlas" / "graph.json"
PROPOSALS_PATH = ROOT / "atlas" / "proposals.json"
VIEWS_DIR = ROOT / "atlas" / "views"
TOOLS_GEN_DIR = ROOT / "tools" / "generative"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
ALLOWED_PROOF_KINDS = {"direct-lean", "reflective-deriv", "native-composed"}
ALLOWED_BRACKET_STATUSES = {"sealed", "open-gap", "upper-only", "lower-only", "open"}
ALLOWED_OPEN_GRID_STATUSES = {"n/a", "proved-direct", "disproved", "formal-open", "unexplored-open"}
MIN_CORE_ASSUMPTIONS_GROUNDING_PCT = 10.0
FORBIDDEN_BRACKET_PLUMBING_HEADS = frozenset({
    "Norm.norm", "Inner.inner", "Singleton.singleton", "Measurable", "Real.cos", "Real.sin",
    "HSMul.hSMul", "Finsupp.prod", "HMul.hMul", "HAdd.hAdd", "HSub.hSub", "HDiv.hDiv",
    "HPow.hPow", "OfNat.ofNat", "Finset.sum", "Finset.card", "Set.mem", "Membership.mem",
    "And", "Or", "Not", "Eq", "Iff", "Exists",
})
ALLOWED_GRID_CELL_STATUSES = {
    "covered-proved",
    "inherited-proved",
    "covered-disproved",
    "inherited-disproved",
    "covered-mixed",
    "open-frontier",
}
ALLOWED_VIEW_LAYERS = {"substantive", "audit"}
TRIVIAL_INIT_LOGICAL_DECLS = frozenset({
    "And.left", "And.right", "id", "Iff.mp", "Iff.mpr",
    "Or.inl", "Or.inr", "Eq.refl", "Eq.symm", "Eq.trans",
    "Not.elim", "False.elim", "False.rec", "True.intro", "absurd",
})
TASK_AGNOSTIC_FORBIDDEN_RE = re.compile(
    r"modarith|foldedmod|relabelmod|sparseparity|telgarsky|sota_twelve|task1|task2|m3_modarith",
    re.IGNORECASE,
)
MOD_ROLE_TAG_RE = re.compile(r":Mod\b")
REQUIRED_VIEWS = {
    "assumptions-treemap.json",
    "assumptions-treemap.md",
    "theorems-treemap.json",
    "theorems-treemap.md",
    "assumption-lattice-dag.json",
    "proof-dag.json",
    "bridge-overlay.json",
    "bridge-overlay.md",
    "frontier-brackets.json",
    "frontier-brackets.md",
    "composition-recipes.json",
    "composition-recipes.md",
    "audit-view.json",
    "audit-view.md",
    "programme-coverage.json",
    "programme-coverage.md",
    "open-claims.json",
    "open-claims.md",
    "summary.md",
}

sys.path.insert(0, str(ROOT / "tools" / "generative"))
sys.path.insert(0, str(ROOT / "tests" / "regression"))
import views as view_proj  # noqa: E402
import check_lean_decls  # noqa: E402
import coverage_gate  # noqa: E402


def count_nodes_by_kind(node: dict[str, Any]) -> dict[str, int]:
    counts: dict[str, int] = {}
    kind = node.get("kind", "")
    counts[kind] = counts.get(kind, 0) + 1
    for ch in node.get("children", []):
        sub = count_nodes_by_kind(ch)
        for k, v in sub.items():
            counts[k] = counts.get(k, 0) + v
    return counts


def collect_ids_by_kind(node: dict[str, Any], target_kind: str) -> list[str]:
    out = [node["id"]] if node.get("kind") == target_kind else []
    for ch in node.get("children", []):
        out.extend(collect_ids_by_kind(ch, target_kind))
    return out


def collect_nodes_by_kind(node: dict[str, Any], target_kind: str) -> list[dict[str, Any]]:
    out = [node] if node.get("kind") == target_kind else []
    for ch in node.get("children", []):
        out.extend(collect_nodes_by_kind(ch, target_kind))
    return out


def structural_skeleton(node: dict[str, Any]) -> dict[str, Any]:
    """Strip ONLY `tags` metadata from a treemap node to verify 100% tag-invariance."""
    skel: dict[str, Any] = {
        "id": node.get("id"),
        "kind": node.get("kind"),
        "label": node.get("label"),
        "value": node.get("value"),
        "children": [structural_skeleton(c) for c in node.get("children", [])],
    }
    if "view_layer" in node:
        skel["view_layer"] = node["view_layer"]
    if "frontier_role" in node:
        skel["frontier_role"] = node["frontier_role"]
    return skel


def _check_parent_values_ge_children(node: dict[str, Any], errors: list[str], where: str) -> None:
    children = node.get("children", [])
    if "value" in node and children:
        child_sum = sum(c.get("value", 0) for c in children)
        if node["value"] < child_sum:
            errors.append(
                f"{where}: node {node.get('id')} has value {node['value']} < sum(children.value)={child_sum}"
            )
    for ch in children:
        _check_parent_values_ge_children(ch, errors, where)


def _check_acyclic(edges: dict[str, list[str]], errors: list[str]) -> None:
    state: dict[str, int] = {}

    def dfs(u: str) -> None:
        state[u] = 1
        for v in edges.get(u, []):
            if state.get(v) == 1:
                errors.append(f"proof DAG cycle detected involving {u} -> {v}")
            elif state.get(v, 0) == 0:
                dfs(v)
        state[u] = 2

    for node in sorted(edges.keys()):
        if state.get(node, 0) == 0:
            dfs(node)


def check_task_agnostic_tools(tools_dir: Path = TOOLS_GEN_DIR) -> list[str]:
    """Enforce 100% task-agnostic Layer 2 engine across ALL of `tools/generative/`.

    Confirms ZERO occurrences of task-specific identifiers across every `.lean`, `.py`, and `.toml`
    file under `tools_dir` (excluding `.build/` and `__pycache__/`).
    """
    errors: list[str] = []
    if not tools_dir.exists():
        errors.append(f"TASK-AGNOSTIC GATE: tools directory not found: {tools_dir}")
        return errors
    skip_dirs = {".build", "__pycache__"}
    for path in sorted(tools_dir.rglob("*")):
        if not path.is_file():
            continue
        if any(part in skip_dirs for part in path.parts):
            continue
        if path.suffix not in (".lean", ".py", ".toml"):
            continue
        rel = str(path.relative_to(tools_dir))
        try:
            text = path.read_text(encoding="utf-8")
        except UnicodeDecodeError:
            continue
        for lineno, line in enumerate(text.splitlines(), start=1):
            m = TASK_AGNOSTIC_FORBIDDEN_RE.search(line)
            if m:
                errors.append(
                    f"TASK-AGNOSTIC VIOLATION: {rel}:{lineno} contains forbidden task-specific token "
                    f"{m.group(0)!r}"
                )
    return errors


def validate_graph(
    graph: dict[str, Any],
    known_lean_decls: set[str] | None = None,
    check_views_on_disk: bool = False,
    views_dir: Path = VIEWS_DIR,
    check_task_agnostic_dir: Path | None = None,
) -> tuple[list[str], dict[str, Any]]:
    """Validate `graph` dict against all SPEC.md §5–§8 and PR 4 universal soundness invariants."""
    errors: list[str] = []
    if check_task_agnostic_dir is not None:
        errors.extend(check_task_agnostic_tools(check_task_agnostic_dir))
    if known_lean_decls is None:
        known_lean_decls = check_lean_decls.declared_names()

    def check_lean_name(decl: str | None, context_label: str) -> None:
        if not decl:
            errors.append(f"{context_label}: missing Lean declaration name")
            return
        if decl not in known_lean_decls:
            errors.append(f"{context_label}: Lean declaration {decl!r} not found in formal/core/ or formal/certificates/")

    # 1. Basic schema & Lean certifier stamp
    if graph.get("schema_version") != "1.0":
        errors.append(f"graph.json: expected schema_version '1.0', got {graph.get('schema_version')!r}")
    if not graph.get("certified_by_lean"):
        errors.append("graph.json: top-level certified_by_lean must be true")
    cert_meta = graph.get("certifier", {})
    if cert_meta.get("tool") != "tools/generative/CertifyGraph.lean":
        errors.append(f"graph.json: unexpected certifier tool {cert_meta.get('tool')!r}")

    # 2. Signatures & contexts
    sigs = graph.get("signatures", [])
    ctxs = graph.get("contexts", [])
    if not sigs:
        errors.append("graph.json: signatures[] is empty")
    sig_ids = {s["id"] for s in sigs if isinstance(s, dict) and "id" in s}
    ctxs_by_id = {c["id"]: c for c in ctxs}
    ctx_ids = set(ctxs_by_id.keys())
    for req_ctx in ("ctx_bare", "ctx_top", "ctx_metric", "ctx_meas", "ctx_prob", "ctx_cost", "ctx_borel_prob", "ctx_full"):
        if req_ctx not in ctx_ids:
            errors.append(f"graph.json: missing structural extension DAG context {req_ctx!r}")
    if not any(len(c.get("parent_ids", [])) >= 2 for c in ctxs):
        errors.append("graph.json: contexts[] must form a non-linear DAG with at least one join context")
    for c in ctxs:
        csig = c.get("signature_id")
        if csig is not None and csig not in sig_ids:
            errors.append(f"context {c['id']}: unknown signature_id {csig!r}")
        for par in c.get("parent_ids", []):
            if par not in ctx_ids:
                errors.append(f"context {c['id']}: unknown parent_id {par!r}")

    # 3. Propositions & exact SHA-256 canonical IDs
    props = graph.get("propositions", [])
    props_by_id: dict[str, dict[str, Any]] = {}
    for p in props:
        pid = p["id"]
        if pid in props_by_id:
            errors.append(f"graph.json: duplicate proposition id {pid}")
        props_by_id[pid] = p
        canon = p.get("canonical_ast")
        if canon is None:
            errors.append(f"proposition {pid}: missing canonical_ast")
        else:
            expected_hash = hashlib.sha256(canon.encode("utf-8")).hexdigest()
            expected_id = f"prop:{p['min_signature_id']}:{p['min_context_id']}:{expected_hash}"
            if pid != expected_id:
                errors.append(f"proposition {pid}: SHA-256 canonical ID mismatch (expected {expected_id})")
        ast = p.get("ast") or {}
        if ast.get("kind") == "native" or p.get("min_signature_id") == "sig_native_ml":
            if ast.get("kind") != "native":
                errors.append(f"proposition {pid}: sig_native_ml proposition must have ast.kind == 'native'")
            elif not ast.get("template") and not ast.get("head"):
                errors.append(f"proposition {pid}: native proposition must set ast.template or ast.head")
            req_tcs = ast.get("req_typeclasses", [])
            if not isinstance(req_tcs, list):
                errors.append(f"proposition {pid}: native ast.req_typeclasses must be a list")
            elif p.get("min_context_id") in ctxs_by_id:
                min_ctx_structs = set(ctxs_by_id[p["min_context_id"]].get("active_structs", []))
                missing_prop_tcs = sorted(set(req_tcs) - min_ctx_structs)
                if missing_prop_tcs:
                    errors.append(
                        f"proposition {pid}: native ast.req_typeclasses {missing_prop_tcs} "
                        f"not active in min_context_id {p['min_context_id']!r}"
                    )

    # 4. Assumption sets & consistency certification + lossless closure reconstruction + monotonic propagation (SPEC.md §5.2)
    asets = graph.get("assumption_sets", [])
    asets_by_id: dict[str, dict[str, Any]] = {}
    full_by_aset, _, closure_errors = view_proj.reconstruct_assumption_closures(graph)
    errors.extend(closure_errors)
    class_info: dict[tuple[str, str], tuple[frozenset[str], str]] = {}
    for a in asets:
        asets_by_id[a["id"]] = a
        st = a["consistency_status"]
        if st in ("witnessed", "refuted-inconsistent"):
            if not a.get("certified_by_lean"):
                errors.append(f"assumption_set {a['id']}: status={st} without certified_by_lean=true")
            check_lean_name(a.get("consistency_lean"), f"assumption_set {a['id']}")
            bad_ax = set(a.get("axioms", [])) - ALLOWED_AXIOMS
            if bad_ax:
                errors.append(f"assumption_set {a['id']}: unauthorized axioms {sorted(bad_ax)}")
        key = (a["context_id"], a["closure_class_id"])
        cl_set = full_by_aset.get(a["id"], frozenset(a.get("closure_prop_ids", a.get("prop_ids", []))))
        base_set = frozenset(a.get("prop_ids", []))
        if not base_set <= cl_set:
            errors.append(
                f"CLOSURE RECONSTRUCTION VIOLATION: assumption_set {a['id']} prop_ids not subset of reconstructed closure"
            )
        if key in class_info:
            prev_cl, prev_st = class_info[key]
            if {prev_st, st} == {"witnessed", "refuted-inconsistent"}:
                errors.append(f"CONTRADICTION: closure class {key[1]} has both witnessed and refuted-inconsistent members")
            merged_st = st if prev_st == "unknown" else prev_st
            class_info[key] = (prev_cl | cl_set, merged_st)
        else:
            class_info[key] = (cl_set, st)

    # SPEC.md §5.2.2: witnessed upward-closed, refuted-inconsistent downward-closed
    class_items = list(class_info.items())
    for (ctx_u, cid_u), (cl_u, st_u) in class_items:
        for (ctx_v, cid_v), (cl_v, st_v) in class_items:
            if ctx_u == ctx_v and cid_u != cid_v and cl_u < cl_v:
                if st_v == "witnessed" and st_u != "witnessed":
                    errors.append(
                        f"PROPAGATION VIOLATION: stronger class {cid_v} is witnessed, "
                        f"but weaker class {cid_u} is {st_u!r}"
                    )
                if st_u == "refuted-inconsistent" and st_v != "refuted-inconsistent":
                    errors.append(
                        f"PROPAGATION VIOLATION: weaker class {cid_u} is refuted-inconsistent, "
                        f"but stronger class {cid_v} is {st_v!r}"
                    )

    # 5. Sequents: certification, axioms, shared proposition reuse, statuses, minimality, acyclicity
    seqs = graph.get("sequents", [])
    seqs_by_id = {s["id"]: s for s in seqs}
    proved_concls: set[str] = set()
    proved_prems: set[str] = set()
    statuses_seen: set[str] = set()
    proved_key_map: dict[tuple[str, tuple[str, ...], str], dict[str, Any]] = {}
    disproved_key_set: set[tuple[str, tuple[str, ...], str]] = set()
    proof_edges: dict[str, list[str]] = {}

    for s in seqs:
        sid = s["id"]
        st = s["status"]
        statuses_seen.add(st)
        key = (s["context_id"], tuple(sorted(s["premise_ids"])), s["conclusion_id"])

        for pid in list(s["premise_ids"]) + [s["conclusion_id"]]:
            if pid not in props_by_id:
                errors.append(f"sequent {sid}: unknown proposition id {pid}")

        ctx_obj = ctxs_by_id.get(s["context_id"])
        ctx_structs = set(ctx_obj.get("active_structs", [])) if ctx_obj else set()
        seq_req_tc_raw = s.get("req_typeclasses")
        seq_req_st_raw = s.get("req_structs")
        seq_req_tc = set(seq_req_tc_raw) if isinstance(seq_req_tc_raw, list) else set()
        seq_req_st = set(seq_req_st_raw) if isinstance(seq_req_st_raw, list) else set()
        seq_req_all = seq_req_tc | seq_req_st

        prop_req_tc: set[str] = set()
        for pid in list(s["premise_ids"]) + [s["conclusion_id"]]:
            p_obj = props_by_id.get(pid)
            if p_obj:
                p_ast = p_obj.get("ast") or {}
                if isinstance(p_ast.get("req_typeclasses"), list):
                    prop_req_tc.update(p_ast["req_typeclasses"])
        if ctx_obj and prop_req_tc:
            missing_ptc = sorted(prop_req_tc - ctx_structs)
            if missing_ptc:
                errors.append(
                    f"sequent {sid}: propositions require typeclasses {missing_ptc} "
                    f"not active in context {s['context_id']!r}"
                )

        proof = s.get("proof") or {}
        step_req_tc: set[str] = set()

        if st.startswith("proved"):
            proved_key_map[key] = s
            proof_kind = proof.get("kind")
            if proof_kind not in ALLOWED_PROOF_KINDS:
                errors.append(
                    f"sequent {sid}: invalid or missing proof.kind {proof_kind!r} "
                    f"(allowed: {sorted(ALLOWED_PROOF_KINDS)})"
                )
            if not proof.get("certified_by_lean"):
                errors.append(f"sequent {sid}: status={st} lacks certified_by_lean=true")
            if proof.get("lean_decl"):
                decl_name = proof["lean_decl"]
                used_lib_direct = set(proof.get("used_library_decls", []))
                if (
                    proof_kind == "direct-lean"
                    and s.get("signature_id") == "sig_native_ml"
                    and not str(decl_name).startswith("OpenTheory.")
                ):
                    if decl_name not in known_lean_decls and decl_name not in used_lib_direct:
                        errors.append(
                            f"sequent {sid}.proof.lean_decl: external Lean declaration {decl_name!r} "
                            f"not in used_library_decls or known_lean_decls"
                        )
                else:
                    check_lean_name(decl_name, f"sequent {sid}.proof.lean_decl")

            if ctx_obj and seq_req_all:
                missing_ctx_req = sorted(seq_req_all - ctx_structs)
                if missing_ctx_req:
                    errors.append(
                        f"sequent {sid}: requires typeclasses/structs {missing_ctx_req} "
                        f"not active in context {s['context_id']!r}"
                    )

            if proof_kind == "native-composed":
                steps = proof.get("steps")
                if not isinstance(steps, list) or len(steps) < 2:
                    errors.append(
                        f"sequent {sid}: native-composed proof must contain non-empty steps[] (>= 2 steps, "
                        f"got {len(steps) if isinstance(steps, list) else type(steps).__name__})"
                    )
                else:
                    used_lib = set(proof.get("used_library_decls", []))
                    step_decls_seen: list[str] = []
                    for idx, step in enumerate(steps):
                        if not isinstance(step, dict):
                            errors.append(f"sequent {sid}: native-composed step[{idx}] must be an object")
                            continue
                        step_decl = step.get("lean_decl")
                        if not step_decl or not isinstance(step_decl, str):
                            errors.append(f"sequent {sid}: native-composed step[{idx}] missing lean_decl")
                        else:
                            step_decls_seen.append(step_decl)
                            if step_decl.startswith("OpenTheory."):
                                if step_decl not in known_lean_decls:
                                    errors.append(
                                        f"sequent {sid}: native-composed step[{idx}] lean_decl {step_decl!r} "
                                        f"not found in formal/core/ or formal/certificates/"
                                    )
                            elif step_decl not in used_lib and step_decl not in known_lean_decls:
                                errors.append(
                                    f"sequent {sid}: native-composed step[{idx}] lean_decl {step_decl!r} "
                                    f"not in used_library_decls or known_lean_decls"
                                )
                        step_prems = set(step.get("premise_ids", []))
                        for sc in step.get("side_conditions", []):
                            if isinstance(sc, str) and sc.strip() and sc not in step_prems:
                                errors.append(
                                    f"sequent {sid}: native-composed step[{idx}] has collapsed "
                                    f"side_condition {sc!r} missing from premise_ids"
                                )
                        if isinstance(step.get("req_typeclasses"), list):
                            step_req_tc.update(step["req_typeclasses"])
                    if len(step_decls_seen) != len(set(step_decls_seen)):
                        errors.append(
                            f"sequent {sid}: native-composed proof contains duplicate step lean_decls {step_decls_seen}"
                        )
                    trivial_taut_steps = [
                        d for d in step_decls_seen
                        if d.startswith("OpenTheory.Assumptions.Holds.")
                        or d in TRIVIAL_INIT_LOGICAL_DECLS
                    ]
                    if trivial_taut_steps:
                        errors.append(
                            f"sequent {sid}: native-composed proof uses trivial propositional/equivalence "
                            f"tautology step(s) {trivial_taut_steps}"
                        )
                    tier1_steps = [
                        st.get("lean_decl") for st in steps
                        if isinstance(st, dict) and st.get("tier") == "tier1-logical"
                    ]
                    if tier1_steps:
                        errors.append(
                            f"sequent {sid}: native-composed proof uses tier1-logical step(s) {tier1_steps}"
                        )
                    if s.get("tier") != "tier2-substantive":
                        errors.append(
                            f"sequent {sid}: native-composed proof must be tier2-substantive (got {s.get('tier')!r})"
                        )
                    if s["conclusion_id"] in set(s.get("premise_ids", [])):
                        errors.append(
                            f"sequent {sid}: native-composed proof is a reflexive tautology (conclusion in premise_ids)"
                        )
                    if ctx_obj and step_req_tc:
                        missing_step_ctx = sorted(step_req_tc - ctx_structs)
                        if missing_step_ctx:
                            errors.append(
                                f"sequent {sid}: native-composed steps require typeclasses "
                                f"{missing_step_ctx} not active in context {s['context_id']!r}"
                            )
                    dropped_step_tc = sorted(step_req_tc - seq_req_all)
                    if dropped_step_tc:
                        errors.append(
                            f"sequent {sid}: native-composed steps require typeclasses "
                            f"{dropped_step_tc} hidden/dropped from sequent req_typeclasses/req_structs"
                        )

            if st in ("proved-nonvacuous", "proved-unwitnessed") and s.get("tier") == "tier2-substantive":
                if s["conclusion_id"] in set(s.get("premise_ids", [])):
                    errors.append(
                        f"sequent {sid}: ALPHA-COLLISION / REFLEXIVE TAUTOLOGY on tier2-substantive sequent "
                        f"(conclusion_id appears inside premise_ids)"
                    )

            if st == "proved-nonvacuous":
                if proof.get("nonvacuity_kernel_certified") is not True:
                    errors.append(
                        f"NON-VACUITY CERTIFICATION VIOLATION: sequent {sid} is proved-nonvacuous "
                        f"but proof.nonvacuity_kernel_certified={proof.get('nonvacuity_kernel_certified')!r} "
                        f"(Tier-A env.addDeclCore instantiation is the sole path to proved-nonvacuous)"
                    )
                check_lean_name(proof.get("nonvacuous_lean_decl"), f"sequent {sid}.proof.nonvacuous_lean_decl")
                aset = asets_by_id.get(s.get("assumption_set_id", ""))
                if aset and aset["consistency_status"] == "refuted-inconsistent":
                    errors.append(f"CONTRADICTION: sequent {sid} is proved-nonvacuous on refuted-inconsistent premises")
                proved_concls.add(s["conclusion_id"])
                proved_prems.update(s["premise_ids"])
            elif st == "proved-unwitnessed":
                if proof.get("nonvacuity_kernel_certified") is True:
                    errors.append(
                        f"NON-VACUITY CERTIFICATION VIOLATION: sequent {sid} is proved-unwitnessed "
                        f"but forged proof.nonvacuity_kernel_certified=true"
                    )
            elif st == "proved-antecedent-vacuous":
                if proof.get("nonvacuity_kernel_certified") is True:
                    errors.append(
                        f"NON-VACUITY CERTIFICATION VIOLATION: sequent {sid} is proved-antecedent-vacuous "
                        f"but forged proof.nonvacuity_kernel_certified=true"
                    )
                check_lean_name(proof.get("vacuity_block_lean_decl"), f"sequent {sid}.proof.vacuity_block_lean_decl")
            elif st == "proved-vacuous":
                if proof.get("nonvacuity_kernel_certified") is True:
                    errors.append(
                        f"NON-VACUITY CERTIFICATION VIOLATION: sequent {sid} is proved-vacuous "
                        f"but forged proof.nonvacuity_kernel_certified=true"
                    )
                check_lean_name(proof.get("inconsistent_lean_decl"), f"sequent {sid}.proof.inconsistent_lean_decl")

            if st in ("proved-vacuous", "proved-antecedent-vacuous"):
                if s.get("currently_subset_minimal_in_R") or s.get("currently_weakest_class_in_R") or s.get("proved_subset_minimal"):
                    errors.append(f"sequent {sid}: vacuous status={st} must not claim minimality")

            bad_ax = set(proof.get("axioms", [])) - ALLOWED_AXIOMS
            if bad_ax:
                errors.append(f"sequent {sid}: unauthorized proof axioms {sorted(bad_ax)}")
            deps = list(proof.get("used_sequent_ids", []))
            for dep in deps:
                if dep not in seqs_by_id:
                    errors.append(f"sequent {sid}: unknown used_sequent_id {dep!r}")
            proof_edges[sid] = deps

        elif st == "disproved":
            disproved_key_set.add(key)
            ce = s.get("counterexample") or {}
            if not ce.get("certified_by_lean") or ce.get("kind") != "formal":
                errors.append(f"sequent {sid}: status=disproved lacks Lean-certified formal counterexample")
            check_lean_name(ce.get("lean_decl"), f"sequent {sid}.counterexample.lean_decl")
            bad_ax = set(ce.get("axioms", [])) - ALLOWED_AXIOMS
            if bad_ax:
                errors.append(f"sequent {sid}: unauthorized counterexample axioms {sorted(bad_ax)}")
            if s.get("proved_subset_minimal"):
                errors.append(f"sequent {sid}: non-proved sequent cannot set proved_subset_minimal=true")
        elif st == "unresolved":
            sb = s.get("search_budget")
            is_native_seq = s.get("signature_id") == "sig_native_ml"
            has_m1_budget = bool(sb) and all(
                k in sb for k in ("calculus_id", "max_size_k", "max_bool_depth_b", "max_steps")
            )
            has_native_budget = bool(sb) and all(
                k in sb for k in ("calculus_id", "max_premise_size", "max_steps")
            )
            if not (has_m1_budget or (is_native_seq and has_native_budget)):
                errors.append(f"sequent {sid}: status=unresolved must record full search_budget")

        # Universal variable-scope invariants across ALL native tier2-substantive sequents
        if s.get("signature_id") == "sig_native_ml":
            prem_list = list(s.get("premise_ids", []))
            if len(prem_list) != len(set(prem_list)):
                errors.append(
                    f"VARIABLE-SCOPE REGRESSION: native sequent {sid} contains duplicate premise_ids"
                )
            expected_prem_cnt = s.get("distinct_non_defeq_prop_premise_count")
            if expected_prem_cnt is None and s.get("tier") == "tier2-substantive" and st.startswith("proved"):
                errors.append(
                    f"VARIABLE-SCOPE REGRESSION: native tier2-substantive proved sequent {sid} "
                    f"missing distinct_non_defeq_prop_premise_count"
                )
            elif expected_prem_cnt is not None:
                unique_prem_cnt = len(set(prem_list))
                if not isinstance(expected_prem_cnt, int) or unique_prem_cnt != expected_prem_cnt:
                    errors.append(
                        f"VARIABLE-SCOPE REGRESSION: native sequent {sid} has "
                        f"unique_premise_id_count={unique_prem_cnt} != "
                        f"distinct_non_defeq_prop_premise_count={expected_prem_cnt} (spurious premise collapse)"
                    )
            if s.get("tier") == "tier2-substantive":
                if s["conclusion_id"] in set(prem_list):
                    errors.append(
                        f"VARIABLE-SCOPE REGRESSION: ALPHA-COLLISION / REFLEXIVE TAUTOLOGY on native "
                        f"tier2-substantive sequent {sid} (conclusion_id in premise_ids)"
                    )
                ce_obj = s.get("counterexample") or {}
                lt_str = f"{proof.get('lean_type') or ''} {ce_obj.get('lean_type') or ''}"
                ul_list = [str(x) for x in (proof.get("used_library_decls") or [])]
                all_pids = prem_list + [s["conclusion_id"]]
                all_casts = [str((props_by_id.get(pid) or {}).get("canonical_ast", "")) for pid in all_pids]
                all_lprops = [str((props_by_id.get(pid) or {}).get("lean_prop", "")) for pid in all_pids]
                all_tcs = [str(x) for x in (seq_req_tc | seq_req_st)]
                uses_zmod = (
                    ("ZMod" in lt_str)
                    or any("ZMod" in d for d in ul_list)
                    or any("ZMod" in c for c in all_casts)
                    or any("ZMod" in lp for lp in all_lprops)
                    or any("ZMod" in tc for tc in all_tcs)
                )
                if not uses_zmod:
                    for pid, cast in zip(all_pids, all_casts):
                        if MOD_ROLE_TAG_RE.search(cast):
                            errors.append(
                                f"VARIABLE-SCOPE REGRESSION: non-ZMod native sequent {sid} "
                                f"({proof.get('lean_decl')}) leaked :Mod role tag in proposition {pid}: {cast!r}"
                            )

        # Strict conditional & typeclass guard preservation (fixes B1 permanently)
        if s.get("is_conditional") is True:
            prem_set = set(s.get("premise_ids", []))
            side_conds = [
                sc for sc in (s.get("side_conditions") or [])
                if isinstance(sc, str) and sc.strip()
            ]
            missing_scs = sorted({sc for sc in side_conds if sc not in prem_set})
            if missing_scs:
                errors.append(
                    f"sequent {sid}: is_conditional=true has collapsed side_conditions "
                    f"{missing_scs} missing from premise_ids"
                )
            if not prem_set:
                errors.append(
                    f"sequent {sid}: is_conditional=true cannot have empty premise_ids (hidden condition drop)"
                )
            if seq_req_tc_raw is None and seq_req_st_raw is None:
                errors.append(
                    f"sequent {sid}: is_conditional=true must explicitly declare req_typeclasses or req_structs"
                )
            expected_tc = set(prop_req_tc) | set(step_req_tc)
            if isinstance(proof, dict) and isinstance(proof.get("req_typeclasses"), list):
                expected_tc.update(proof["req_typeclasses"])
            dropped_tc = sorted(expected_tc - seq_req_all)
            if dropped_tc:
                errors.append(
                    f"sequent {sid}: is_conditional=true hides/drops required typeclasses "
                    f"{dropped_tc} from req_typeclasses/req_structs"
                )
            if seq_req_tc_raw is not None and seq_req_st_raw is not None:
                dropped_from_structs = sorted(seq_req_tc - seq_req_st)
                if dropped_from_structs:
                    errors.append(
                        f"sequent {sid}: is_conditional=true drops req_typeclasses "
                        f"{dropped_from_structs} from req_structs"
                    )

    _check_acyclic(proof_edges, errors)

    # Zero contradiction between proved and disproved
    for key in set(proved_key_map.keys()) & disproved_key_set:
        errors.append(f"CONTRADICTION: sequent key {key} is both proved and formally disproved")

    # Verify permanent minimality claims are backed by formal disproved drop-premise sequents
    for s in seqs:
        if s.get("proved_subset_minimal"):
            if s["status"] not in ("proved-nonvacuous", "proved-unwitnessed"):
                errors.append(f"sequent {s['id']}: proved_subset_minimal=true invalid for status={s['status']!r}")
                continue
            prems = list(s["premise_ids"])
            if not prems:
                errors.append(f"sequent {s['id']}: proved_subset_minimal=true invalid on empty premise set")
                continue
            for p in prems:
                dropped = tuple(sorted(q for q in prems if q != p))
                if (s["context_id"], dropped, s["conclusion_id"]) not in disproved_key_set:
                    errors.append(
                        f"sequent {s['id']}: proved_subset_minimal=true but drop-premise sequent "
                        f"without {p} is not formally disproved"
                    )

    # Required Milestone 1 statuses & shared proposition reuse
    for req_status in (
        "proved-nonvacuous",
        "proved-antecedent-vacuous",
        "proved-vacuous",
        "disproved",
        "unresolved",
        "uninvestigated",
    ):
        if req_status not in statuses_seen:
            errors.append(f"graph.json: missing Milestone 1 required status {req_status!r}")

    shared_props = proved_concls & proved_prems
    if not shared_props:
        errors.append(
            "graph.json: no canonical prop_id appears both as conclusion of a proved sequent "
            "and as premise of a downstream proved sequent"
        )

    # 6. Audit isolation, enumeration, and Bridge sections
    all_class_ids = {cid for _, cid in class_info.keys()}
    bridge_regions = graph.get("bridge_regions", [])
    if not bridge_regions:
        errors.append("graph.json: bridge_regions[] is empty")
    covered_bridge_cids: set[str] = set()
    for br in bridge_regions:
        cid = br.get("closure_class_id", "")
        if cid not in all_class_ids:
            errors.append(f"bridge_regions: unknown closure_class_id {cid!r}")
        covered_bridge_cids.add(cid)
        if br.get("bridge_status") != "bridge-open":
            if not br.get("certified_by_lean"):
                errors.append(f"bridge_regions: non-open status {br.get('bridge_status')!r} on {cid} lacks certified_by_lean=true")
            decl = br.get("tester_lean_decl") or br.get("nogo_lean_decl")
            check_lean_name(decl, f"bridge_regions[{cid}]")
            bad_ax = set(br.get("axioms", [])) - ALLOWED_AXIOMS
            if bad_ax:
                errors.append(f"bridge_regions[{cid}]: unauthorized axioms {sorted(bad_ax)}")
    missing_bridge = sorted(all_class_ids - covered_bridge_cids)
    if missing_bridge:
        errors.append(f"bridge_regions: missing systematic coverage for closure classes {missing_bridge}")

    for section in ("bridge_transfers", "isolation_theorems", "enumeration_theorems"):
        items = graph.get(section, [])
        if not items:
            errors.append(f"graph.json: {section}[] is empty")
        for item in items:
            if not item.get("certified_by_lean"):
                errors.append(f"graph.json: {section} entry {item.get('id', item)} is not certified_by_lean")
            check_lean_name(item.get("lean_decl"), f"{section}[{item.get('id', '?')}]")
            bad_ax = set(item.get("axioms", [])) - ALLOWED_AXIOMS
            if bad_ax:
                errors.append(f"graph.json: {section} entry has unauthorized axioms {sorted(bad_ax)}")
            if section == "bridge_transfers" and item.get("sequent_id") is not None:
                if item["sequent_id"] not in seqs_by_id:
                    errors.append(f"bridge_transfers[{item.get('id')}]: unknown sequent_id {item['sequent_id']!r}")

    # 6a. Validate Lean-certified automated proposals (`proposals_accepted >= 10`), manifests[], bridge_cards[], spec_claims[]
    native_composed_seqs = [
        s for s in seqs if (s.get("proof") or {}).get("kind") == "native-composed"
    ]
    if check_views_on_disk:
        accepted_cnt = cert_meta.get("proposals_accepted", 0)
        downgraded_cnt = cert_meta.get("witness_mismatches_downgraded", -1)
        if not isinstance(accepted_cnt, int) or accepted_cnt < 10:
            errors.append(
                f"graph.json: certifier.proposals_accepted={accepted_cnt!r} < 10 "
                f"(run CertifyGraph.lean --proposals atlas/proposals.json)"
            )
        if downgraded_cnt != 0:
            errors.append(
                f"graph.json: certifier.witness_mismatches_downgraded={downgraded_cnt!r} != 0"
            )
        if len(native_composed_seqs) != accepted_cnt:
            errors.append(
                f"graph.json: native-composed sequent count {len(native_composed_seqs)} "
                f"!= certifier.proposals_accepted ({accepted_cnt})"
            )
        for ns in native_composed_seqs:
            if ns.get("status") != "proved-nonvacuous":
                errors.append(
                    f"sequent {ns['id']}: accepted native-composed proposal must be proved-nonvacuous "
                    f"(got {ns.get('status')!r})"
                )

        # 6a-bis. PR-4-alone floor scaling naturally to PR 5/6 without hardcoding PR 5/6 IDs
        native_min_count = sum(
            1 for s in seqs
            if s.get("signature_id") == "sig_native_ml" and s.get("proved_subset_minimal")
        )
        if native_min_count < 1:
            errors.append(
                f"graph.json: native proved_subset_minimal count {native_min_count} < 1 "
                f"(at least one native drop-one countermodel must seal minimality)"
            )
        if not PROPOSALS_PATH.exists():
            errors.append(f"Missing untrusted proposal artifact {PROPOSALS_PATH.relative_to(ROOT)}")
        else:
            prop_doc = json.loads(PROPOSALS_PATH.read_text(encoding="utf-8"))
            if prop_doc.get("trusted") is not False or prop_doc.get("certified_by_lean") is not False:
                errors.append("ZERO-TCB VIOLATION: atlas/proposals.json must stamp trusted=false and certified_by_lean=false")
            def _scan_proposals_zero_tcb(obj: Any, where: str) -> None:
                if isinstance(obj, dict):
                    if obj.get("certified_by_lean") is True:
                        errors.append(f"ZERO-TCB VIOLATION: atlas/proposals.json stamps certified_by_lean=true at {where}")
                    for forbidden in ("axioms", "nonvacuous_lean_decl", "tier", "status"):
                        if forbidden in obj:
                            errors.append(f"ZERO-TCB VIOLATION: atlas/proposals.json stamps {forbidden!r} at {where}")
                    for k, v in obj.items():
                        _scan_proposals_zero_tcb(v, f"{where}.{k}")
                elif isinstance(obj, list):
                    for idx_i, item_i in enumerate(obj):
                        _scan_proposals_zero_tcb(item_i, f"{where}[{idx_i}]")
            _scan_proposals_zero_tcb(prop_doc, "$")
            if (
                prop_doc.get("selected_count", -1) + prop_doc.get("unselected_count", -1)
                != prop_doc.get("total_dags_discovered", -2)
            ):
                errors.append("atlas/proposals.json: selected_count + unselected_count != total_dags_discovered")

    # 6a-ter. Validate decentralized pure-Lean manifests[] (when present)
    raw_manifests = graph.get("manifests")
    if raw_manifests is not None:
        if not isinstance(raw_manifests, list):
            errors.append("graph.json: manifests must be a list when present")
        else:
            seen_manifest_ids: set[str] = set()
            for idx, man in enumerate(raw_manifests):
                if not isinstance(man, dict):
                    errors.append(f"manifests[{idx}]: must be an object")
                    continue
                mid = str(man.get("manifest_id") or f"idx_{idx}")
                if mid in seen_manifest_ids:
                    errors.append(f"manifests[{idx}]: duplicate manifest_id {mid!r}")
                seen_manifest_ids.add(mid)
                if not man.get("certified_by_lean"):
                    errors.append(f"manifests[{mid}]: missing certified_by_lean=true")
                check_lean_name(man.get("lean_decl"), f"manifests[{mid}].lean_decl")
                bad_ax = set(man.get("axioms", [])) - ALLOWED_AXIOMS
                if bad_ax:
                    errors.append(f"manifests[{mid}]: unauthorized axioms {sorted(bad_ax)}")
                sc_kind, inst_name = view_proj._parse_scope_and_instance(man.get("scope"), man.get("instance_name"))
                if sc_kind is None:
                    errors.append(f"manifests[{mid}]: invalid scope {man.get('scope')!r}")
                elif sc_kind == "task_instance" and (not inst_name or inst_name == "unnamed"):
                    errors.append(f"manifests[{mid}]: task_instance scope requires non-empty instance_name")
                for cid in man.get("context_ids", []) or []:
                    if cid not in ctx_ids:
                        errors.append(f"manifests[{mid}]: unknown context_id {cid!r}")

    bridge_cards = graph.get("bridge_cards", [])
    spec_claims = graph.get("spec_claims", [])
    if check_views_on_disk:
        if not bridge_cards:
            errors.append("graph.json: bridge_cards[] must be populated from Bridge manifests")
        if not spec_claims:
            errors.append("graph.json: spec_claims[] must be populated from Specs manifests")
    for idx, bc in enumerate(bridge_cards):
        if not isinstance(bc, dict):
            errors.append(f"bridge_cards[{idx}]: must be an object")
            continue
        if not bc.get("certified_by_lean"):
            errors.append(f"bridge_cards[{bc.get('id', idx)}]: missing certified_by_lean=true")
        bad_ax = set(bc.get("axioms", [])) - ALLOWED_AXIOMS
        if bad_ax:
            errors.append(f"bridge_cards[{bc.get('id', idx)}]: unauthorized axioms {sorted(bad_ax)}")
        for d in bc.get("lean_decls", []):
            check_lean_name(d, f"bridge_cards[{bc.get('id', idx)}].lean_decls")
        for d in bc.get("verified_theorem_decls", []):
            check_lean_name(d, f"bridge_cards[{bc.get('id', idx)}].verified_theorem_decls")
    for idx, sc in enumerate(spec_claims):
        if not isinstance(sc, dict):
            errors.append(f"spec_claims[{idx}]: must be an object")
            continue
        if not sc.get("certified_by_lean"):
            errors.append(f"spec_claims[{sc.get('id', idx)}]: missing certified_by_lean=true")
        bad_ax = set(sc.get("axioms", [])) - ALLOWED_AXIOMS
        if bad_ax:
            errors.append(f"spec_claims[{sc.get('id', idx)}]: unauthorized axioms {sorted(bad_ax)}")
        for d in sc.get("lean_decls", []):
            check_lean_name(d, f"spec_claims[{sc.get('id', idx)}].lean_decls")
        for d in sc.get("sound_lean_decls", []):
            check_lean_name(d, f"spec_claims[{sc.get('id', idx)}].sound_lean_decls")
        for sid in sc.get("sequent_ids", []):
            if sid not in seqs_by_id:
                errors.append(f"spec_claims[{sc.get('id', idx)}]: unknown sequent_id {sid!r}")
        if check_views_on_disk and sc.get("assurance_level") == "verified":
            if sc.get("region_lean") != "statement":
                errors.append(
                    f"spec_claims[{sc.get('id', idx)}]: verified spec claim must have region_lean='statement' "
                    f"(got {sc.get('region_lean')!r})"
                )
            if not sc.get("sound_lean_decls"):
                errors.append(
                    f"spec_claims[{sc.get('id', idx)}]: verified spec claim must have non-empty sound_lean_decls"
                )

    # 6a-quater. Validate closed algebraic ClaimGrammar & a priori systematic_open_grid (when present / on disk)
    raw_cg = graph.get("claim_grammar")
    if raw_cg is None:
        if check_views_on_disk:
            errors.append("graph.json: missing Lean-certified claim_grammar section")
    elif not isinstance(raw_cg, dict):
        errors.append("graph.json: claim_grammar must be an object")
    else:
        tot_f = raw_cg.get("total_forms")
        adm_f = raw_cg.get("admissible_forms")
        inadm_f = raw_cg.get("inadmissible_forms")
        if tot_f != 468:
            errors.append(f"claim_grammar: expected total_forms=468 (6×13×6), got {tot_f!r}")
        if not isinstance(adm_f, int) or not isinstance(inadm_f, int) or adm_f + inadm_f != tot_f:
            errors.append(
                f"claim_grammar: partition mismatch admissible ({adm_f!r}) + inadmissible ({inadm_f!r}) != total ({tot_f!r})"
            )
        if raw_cg.get("partition_theorem"):
            check_lean_name(raw_cg.get("partition_theorem"), "claim_grammar.partition_theorem")
        inadm_cat = raw_cg.get("inadmissible_catalog", [])
        if len(inadm_cat) != inadm_f:
            errors.append(
                f"claim_grammar: inadmissible_catalog length {len(inadm_cat)} != inadmissible_forms {inadm_f!r}"
            )
        for idx, row in enumerate(inadm_cat):
            if not isinstance(row, dict) or not str(row.get("na_reason") or "").strip():
                errors.append(f"claim_grammar.inadmissible_catalog[{idx}]: missing non-empty na_reason")

    raw_sog = graph.get("systematic_open_grid")
    if raw_sog is None:
        if check_views_on_disk:
            errors.append("graph.json: missing Lean-certified systematic_open_grid section")
    elif not isinstance(raw_sog, dict):
        errors.append("graph.json: systematic_open_grid must be an object")
    else:
        sog_regions = raw_sog.get("regions", [])
        sog_cells = raw_sog.get("cells", [])
        sog_sum = raw_sog.get("summary", {})
        expected_cells = len(sog_regions) * 78
        if len(sog_cells) != expected_cells or sog_sum.get("total_cells") != expected_cells:
            errors.append(
                f"systematic_open_grid: expected {expected_cells} cells ({len(sog_regions)}×78), "
                f"got len={len(sog_cells)} summary.total_cells={sog_sum.get('total_cells')!r}"
            )
        na_c = sog_sum.get("na_cells", -1)
        adm_c = sog_sum.get("admissible_cells", -1)
        if na_c + adm_c != expected_cells:
            errors.append(
                f"systematic_open_grid: na_cells ({na_c}) + admissible_cells ({adm_c}) != {expected_cells}"
            )
        status_sum = (
            sog_sum.get("proved_direct", 0)
            + sog_sum.get("disproved", 0)
            + sog_sum.get("formal_open", 0)
            + sog_sum.get("unexplored_open", 0)
        )
        if status_sum != adm_c:
            errors.append(
                f"systematic_open_grid: status sum ({status_sum}) != admissible_cells ({adm_c})"
            )
        seen_reg_ctxs: dict[str, str] = {}
        for reg in sog_regions:
            if isinstance(reg, dict):
                rid = str(reg.get("id", ""))
                for rcid in reg.get("context_ids", []) or []:
                    rcid_s = str(rcid)
                    if rcid_s in seen_reg_ctxs:
                        errors.append(
                            f"systematic_open_grid: fallback context_id {rcid_s!r} shared by "
                            f"{seen_reg_ctxs[rcid_s]!r} and {rid!r} (causes cross-region leakage)"
                        )
                    else:
                        seen_reg_ctxs[rcid_s] = rid
        for idx, cell in enumerate(sog_cells):
            if not isinstance(cell, dict):
                errors.append(f"systematic_open_grid.cells[{idx}]: must be an object")
                continue
            cst = cell.get("status")
            if cst not in ALLOWED_OPEN_GRID_STATUSES:
                errors.append(f"systematic_open_grid.cells[{idx}]: invalid status {cst!r}")
            if cst == "n/a" and not str(cell.get("na_reason") or "").strip():
                errors.append(f"systematic_open_grid.cells[{idx}]: n/a cell missing na_reason")
            for fdecl in cell.get("formal_open_decls", []) or []:
                check_lean_name(fdecl, f"systematic_open_grid.cells[{idx}].formal_open_decls")

    # 6a-quinquies. Validate 4-stage × 5-operator ClaimAlgebra v2 & systematic_open_grid_v2
    raw_ca2 = graph.get("claim_algebra_v2")
    if raw_ca2 is None:
        if check_views_on_disk:
            errors.append("graph.json: missing Lean-certified claim_algebra_v2 section")
    elif not isinstance(raw_ca2, dict):
        errors.append("graph.json: claim_algebra_v2 must be an object")
    else:
        tot2 = raw_ca2.get("total_forms")
        adm2 = raw_ca2.get("admissible_forms")
        inadm2 = raw_ca2.get("inadmissible_forms")
        if tot2 != 756:
            errors.append(f"claim_algebra_v2: expected total_forms=756 (6×21×6), got {tot2!r}")
        if not isinstance(adm2, int) or not isinstance(inadm2, int) or adm2 + inadm2 != tot2:
            errors.append(
                f"claim_algebra_v2: partition mismatch admissible ({adm2!r}) + inadmissible ({inadm2!r}) != total ({tot2!r})"
            )
        if raw_ca2.get("partition_theorem"):
            check_lean_name(raw_ca2.get("partition_theorem"), "claim_algebra_v2.partition_theorem")
        if len(raw_ca2.get("stages") or []) != 4:
            errors.append(f"claim_algebra_v2: expected 4 lifecycle stages, got {len(raw_ca2.get('stages') or [])}")
        if len(raw_ca2.get("operators") or []) != 5:
            errors.append(f"claim_algebra_v2: expected 5 claim operators, got {len(raw_ca2.get('operators') or [])}")
        if len(raw_ca2.get("observables") or []) != 21:
            errors.append(f"claim_algebra_v2: expected 21 lifecycle observables, got {len(raw_ca2.get('observables') or [])}")

    raw_sog2 = graph.get("systematic_open_grid_v2")
    if raw_sog2 is None:
        if check_views_on_disk:
            errors.append("graph.json: missing Lean-certified systematic_open_grid_v2 section")
    elif not isinstance(raw_sog2, dict):
        errors.append("graph.json: systematic_open_grid_v2 must be an object")
    else:
        sog2_sum = raw_sog2.get("summary") or {}
        exp_c2 = int(raw_sog2.get("regions_count", 0)) * int(raw_sog2.get("observables_count", 0)) * 6
        if sog2_sum.get("total_cells") != exp_c2 or exp_c2 <= 0:
            errors.append(
                f"systematic_open_grid_v2: expected {exp_c2} cells, got {sog2_sum.get('total_cells')!r}"
            )
        na2 = sog2_sum.get("na_cells", -1)
        adm2_c = sog2_sum.get("admissible_cells", -1)
        if na2 + adm2_c != exp_c2:
            errors.append(f"systematic_open_grid_v2: na_cells ({na2}) + admissible_cells ({adm2_c}) != {exp_c2}")
        st2_sum = (
            sog2_sum.get("proved_direct", 0)
            + sog2_sum.get("disproved", 0)
            + sog2_sum.get("formal_open", 0)
            + sog2_sum.get("unexplored_open", 0)
        )
        if st2_sum != adm2_c:
            errors.append(f"systematic_open_grid_v2: status sum ({st2_sum}) != admissible_cells ({adm2_c})")
        if len(raw_sog2.get("stage_summary") or []) != 4:
            errors.append("systematic_open_grid_v2: expected 4 entries in stage_summary")
        if len(raw_sog2.get("observable_summary") or []) != 21:
            errors.append("systematic_open_grid_v2: expected 21 entries in observable_summary")

    # 6b. Optional Lean-supplied frontiers, sharp_brackets, and composition_recipes sections (when present)
    for opt_name in ("frontiers", "sharp_brackets", "composition_recipes"):
        opt_items = graph.get(opt_name)
        if opt_items is None:
            continue
        if not isinstance(opt_items, list):
            errors.append(f"graph.json: {opt_name} must be a list when present")
            continue
        for idx, item in enumerate(opt_items):
            if not isinstance(item, dict):
                errors.append(f"graph.json: {opt_name}[{idx}] must be an object")
                continue
            item_ctx = item.get("context_id")
            if item_ctx is not None and item_ctx not in ctx_ids:
                errors.append(f"{opt_name}[{idx}]: unknown context_id {item_ctx!r}")
            if opt_name == "sharp_brackets":
                b_cid = item.get("closure_class_id") or item.get("assumption_class_id")
                if b_cid and b_cid not in all_class_ids:
                    errors.append(f"sharp_brackets[{idx}]: unknown closure_class_id {b_cid!r}")
                b_st = item.get("bracket_status") or item.get("status")
                if b_st is not None and b_st not in ALLOWED_BRACKET_STATUSES:
                    errors.append(f"sharp_brackets[{idx}]: invalid bracket_status {b_st!r}")
            if item.get("certified_by_lean"):
                bad_ax = set(item.get("axioms", [])) - ALLOWED_AXIOMS
                if bad_ax:
                    errors.append(f"{opt_name}[{idx}]: unauthorized axioms {sorted(bad_ax)}")
                if item.get("lean_decl"):
                    check_lean_name(item["lean_decl"], f"{opt_name}[{idx}].lean_decl")

    # 7. Derived views projection, single-occurrence invariants, parent value monotonicity, disk sync
    try:
        fresh_views = view_proj.project_all(graph, strip_tags=False)
        stripped_views = view_proj.project_all(graph, strip_tags=True)
    except Exception as exc:
        errors.append(f"views.py projection failed: {exc}")
        return errors, {}

    missing_view_keys = sorted(REQUIRED_VIEWS - set(fresh_views.keys()))
    if missing_view_keys:
        errors.append(f"views.py missing required derived views: {missing_view_keys}")

    if check_views_on_disk:
        for fname, expected_payload in fresh_views.items():
            vpath = views_dir / fname
            if not vpath.exists():
                errors.append(f"Missing generated view {vpath.relative_to(ROOT)} (run tools/generative/views.py)")
                continue
            actual_text = vpath.read_text(encoding="utf-8")
            expected_text = (
                view_proj.dump_view_json(expected_payload)
                if fname.endswith(".json")
                else str(expected_payload)
            )
            if actual_text != expected_text:
                errors.append(f"Stale view {vpath.relative_to(ROOT)} (regenerate with python3 tools/generative/views.py)")

    atm = fresh_views["assumptions-treemap.json"]
    ttm = fresh_views["theorems-treemap.json"]

    class_ids = collect_ids_by_kind(atm["root"], "closure_class")
    if len(class_ids) != len(set(class_ids)):
        errors.append("assumptions-treemap.json: duplicate closure_class node (violates single-occurrence invariant)")
    if len(class_ids) != atm["total_closure_classes"]:
        errors.append(
            f"assumptions-treemap.json: rendered {len(class_ids)} closure classes != total {atm['total_closure_classes']}"
        )
    _check_parent_values_ge_children(atm["root"], errors, "assumptions-treemap.json")

    leaf_nodes = collect_nodes_by_kind(ttm["root"], "sequent_leaf")
    leaf_ids = [n["id"] for n in leaf_nodes]
    if len(leaf_ids) != len(set(leaf_ids)):
        errors.append("theorems-treemap.json: duplicate sequent_leaf node (violates single-occurrence invariant)")
    if len(leaf_ids) != len(seqs):
        errors.append(f"theorems-treemap.json: leaf count {len(leaf_ids)} != |sequents| ({len(seqs)})")
    for lf in leaf_nodes:
        if lf.get("view_layer") not in ALLOWED_VIEW_LAYERS:
            errors.append(
                f"theorems-treemap.json: leaf {lf.get('id')} has invalid view_layer {lf.get('view_layer')!r}"
            )
    _check_parent_values_ge_children(ttm["root"], errors, "theorems-treemap.json")

    # 7b. Frontier Soundness, Multi-Polarity Frontier Grid & [L_R, U_R] Sharp Bracket Monotonicity
    fb = fresh_views.get("frontier-brackets.json", {})
    fb_frontiers = fb.get("frontiers", [])
    fb_grid = fb.get("frontier_grid", [])
    fb_brackets = fb.get("sharp_brackets", [])
    if fb.get("frontiers_source") == "untrusted-projection":
        for idx, f in enumerate(fb_frontiers):
            if f.get("certified_by_lean"):
                errors.append(f"ZERO-TCB VIOLATION: untrusted frontier[{idx}] stamped certified_by_lean=true")
            if "axioms" in f:
                errors.append(f"ZERO-TCB VIOLATION: untrusted frontier[{idx}] stamped axioms")
    # Precompute strict supersets & subsets over consistent classes for exact lossless Frontier verification
    consistent_by_ctx: dict[str, list[tuple[str, frozenset[str]]]] = defaultdict(list)
    for (c_ctx, c_cid), (c_cl, c_st) in class_info.items():
        if c_st != "refuted-inconsistent":
            consistent_by_ctx[c_ctx].append((c_cid, c_cl))
    strict_supersets: dict[tuple[str, str], set[str]] = {}
    strict_subsets: dict[tuple[str, str], set[str]] = {}
    for c_ctx, c_items in consistent_by_ctx.items():
        for u_cid, u_cl in c_items:
            strict_supersets[(c_ctx, u_cid)] = {w_cid for w_cid, w_cl in c_items if u_cl < w_cl}
            strict_subsets[(c_ctx, u_cid)] = {w_cid for w_cid, w_cl in c_items if w_cl < u_cl}

    frontiers_by_ctx_concl: dict[tuple[str, str], dict[str, Any]] = {}
    frontiers_by_ctx_tmpl: dict[tuple[str, str], list[dict[str, Any]]] = defaultdict(list)
    computed_inh_true: dict[tuple[str, str], set[str]] = {}
    computed_inh_false: dict[tuple[str, str], set[str]] = {}
    has_tmpl_frontiers = False
    for idx, f in enumerate(fb_frontiers):
        f_ctx = f.get("context_id", "")
        f_concl = f.get("conclusion_id", "")
        if f_concl:
            frontiers_by_ctx_concl[(f_ctx, f_concl)] = f
        if f.get("claim_template") is not None:
            has_tmpl_frontiers = True
            frontiers_by_ctx_tmpl[(f_ctx, str(f["claim_template"]))].append(f)
        tc = list(f.get("true_ceiling", []))
        ff = list(f.get("false_floor", []))
        op = set(f.get("open_frontier", []))
        tc_set = set(tc)
        ff_set = set(ff)
        expected_inh_t: set[str] = set()
        for u in tc:
            expected_inh_t.update(strict_supersets.get((f_ctx, u), ()))
        expected_inh_t -= tc_set
        expected_inh_f: set[str] = set()
        for v in ff:
            expected_inh_f.update(strict_subsets.get((f_ctx, v), ()))
        expected_inh_f -= ff_set

        raw_inh_t_list = f.get("inherited_true", [])
        raw_inh_f_list = f.get("inherited_false", [])
        if "inherited_true_count" in f:
            itc = f["inherited_true_count"]
            if not isinstance(itc, int) or itc != len(expected_inh_t):
                errors.append(
                    f"FRONTIER COMPRESSION COUNT VIOLATION: frontier ({f_ctx}, {f_concl!r}) declares "
                    f"inherited_true_count={itc!r} != exact upward closure count {len(expected_inh_t)}"
                )
        if "inherited_false_count" in f:
            ifc = f["inherited_false_count"]
            if not isinstance(ifc, int) or ifc != len(expected_inh_f):
                errors.append(
                    f"FRONTIER COMPRESSION COUNT VIOLATION: frontier ({f_ctx}, {f_concl!r}) declares "
                    f"inherited_false_count={ifc!r} != exact downward closure count {len(expected_inh_f)}"
                )
        inh_t = (
            {x["closure_class_id"] for x in raw_inh_t_list if isinstance(x, dict)}
            if raw_inh_t_list
            else expected_inh_t
        )
        inh_f = (
            {x["closure_class_id"] for x in raw_inh_f_list if isinstance(x, dict)}
            if raw_inh_f_list
            else expected_inh_f
        )
        if f_concl:
            computed_inh_true[(f_ctx, f_concl)] = inh_t
            computed_inh_false[(f_ctx, f_concl)] = inh_f

        # Vacuous / refuted-inconsistent classes must NEVER enter true_ceiling
        for cid in tc:
            st_c = class_info.get((f_ctx, cid), (frozenset(), "unknown"))[1]
            if st_c == "refuted-inconsistent":
                errors.append(
                    f"FRONTIER SOUNDNESS VIOLATION: refuted-inconsistent class {cid} appears in true_ceiling "
                    f"(context={f_ctx}, conclusion={f.get('conclusion_id')!r})"
                )
        # No consistent class may appear in BOTH positive (true_ceiling ∪ inherited_true) and negative (false_floor ∪ inherited_false)
        for cid in sorted((tc_set | inh_t) & (ff_set | inh_f)):
            st_c = class_info.get((f_ctx, cid), (frozenset(), "unknown"))[1]
            if st_c != "refuted-inconsistent":
                errors.append(
                    f"FRONTIER SOUNDNESS VIOLATION: consistent class {cid} appears in both positive and negative "
                    f"frontier partitions (context={f_ctx}, conclusion={f.get('conclusion_id')!r})"
                )
        # Monotonic separation: no consistent u in true_ceiling may be weaker than or equal to v in false_floor
        for u in tc:
            u_info = class_info.get((f_ctx, u))
            if u_info is None or u_info[1] == "refuted-inconsistent":
                continue
            for v in ff:
                v_info = class_info.get((f_ctx, v))
                if v_info is None or v_info[1] == "refuted-inconsistent":
                    continue
                if u_info[0] <= v_info[0]:
                    errors.append(
                        f"FRONTIER SOUNDNESS VIOLATION: true_ceiling {u} is weaker than or equal to false_floor {v} "
                        f"(context={f_ctx}, conclusion={f.get('conclusion_id')!r})"
                    )
        # Antichain invariants for true_ceiling and false_floor
        for u in tc:
            u_cl = class_info.get((f_ctx, u), (frozenset(), "unknown"))[0]
            for v in tc:
                if u != v and u_cl < class_info.get((f_ctx, v), (frozenset(), "unknown"))[0]:
                    errors.append(
                        f"FRONTIER COMPRESSION VIOLATION: true_ceiling contains redundant stronger class {v} below {u}"
                    )
        for u in ff:
            u_cl = class_info.get((f_ctx, u), (frozenset(), "unknown"))[0]
            for v in ff:
                if u != v and u_cl < class_info.get((f_ctx, v), (frozenset(), "unknown"))[0]:
                    errors.append(
                        f"FRONTIER COMPRESSION VIOLATION: false_floor contains redundant weaker class {u} above {v}"
                    )
        # open_frontier must be disjoint from covered true/false sets
        bad_open = sorted(op & (tc_set | inh_t | ff_set | inh_f))
        if bad_open:
            errors.append(
                f"FRONTIER PARTITION VIOLATION: open_frontier overlaps covered classes {bad_open} "
                f"(context={f_ctx}, conclusion={f.get('conclusion_id')!r})"
            )

    # 7b-bis. Multi-Polarity `(Region × Claim Template)` Frontier Grid consistency
    if "frontier_grid" in graph and not isinstance(graph["frontier_grid"], list):
        errors.append("graph.json: frontier_grid must be a list when present")
    if isinstance(graph.get("frontier_grid"), list):
        for idx, raw_cell in enumerate(graph["frontier_grid"]):
            if isinstance(raw_cell, dict) and raw_cell.get("certified_by_lean"):
                bad_ax = set(raw_cell.get("axioms", [])) - ALLOWED_AXIOMS
                if bad_ax:
                    errors.append(f"frontier_grid[{idx}]: unauthorized axioms {sorted(bad_ax)}")
    if fb.get("frontier_grid_source") == "untrusted-projection":
        for idx, cell in enumerate(fb_grid):
            if cell.get("certified_by_lean"):
                errors.append(f"ZERO-TCB VIOLATION: untrusted frontier_grid[{idx}] stamped certified_by_lean=true")
            if "axioms" in cell:
                errors.append(f"ZERO-TCB VIOLATION: untrusted frontier_grid[{idx}] stamped axioms")
    seen_grid_keys: set[tuple[str, str, str]] = set()
    for idx, cell in enumerate(fb_grid):
        g_ctx = str(cell.get("context_id", ""))
        g_cid = str(cell.get("closure_class_id", ""))
        g_tmpl = str(cell.get("claim_template", ""))
        g_st = cell.get("cell_status")
        if g_ctx not in ctx_ids:
            errors.append(f"frontier_grid[{idx}]: unknown context_id {g_ctx!r}")
        if g_cid not in all_class_ids:
            errors.append(f"frontier_grid[{idx}]: unknown closure_class_id {g_cid!r}")
        else:
            st_c = class_info.get((g_ctx, g_cid), (frozenset(), "unknown"))[1]
            if st_c == "refuted-inconsistent":
                errors.append(
                    f"FRONTIER GRID VIOLATION: refuted-inconsistent class {g_cid} appears in frontier_grid[{idx}]"
                )
        gkey = (g_ctx, g_cid, g_tmpl)
        if gkey in seen_grid_keys:
            errors.append(f"FRONTIER GRID VIOLATION: duplicate cell {gkey}")
        seen_grid_keys.add(gkey)
        if g_st not in ALLOWED_GRID_CELL_STATUSES:
            errors.append(f"FRONTIER GRID VIOLATION: cell {gkey} has invalid cell_status {g_st!r}")
        p_set = set(cell.get("proved_conclusions", []))
        raw_it_set = set(cell.get("inherited_true_conclusions", []))
        it_cnt = cell.get("inherited_true_count")
        d_set = set(cell.get("disproved_conclusions", []))
        if_set = set(cell.get("inherited_false_conclusions", []))
        op_set = set(cell.get("open_conjectures", []))
        unknown_grid_pids = sorted((p_set | raw_it_set | d_set | if_set | op_set) - set(props_by_id.keys()))
        if unknown_grid_pids:
            errors.append(
                f"FRONTIER GRID VIOLATION: cell {gkey} references unknown proposition id(s) {unknown_grid_pids}"
            )
        if raw_it_set:
            if it_cnt is not None and (not isinstance(it_cnt, int) or it_cnt != len(raw_it_set)):
                errors.append(
                    f"FRONTIER GRID COUNT VIOLATION: cell {gkey} declares inherited_true_count={it_cnt!r} "
                    f"!= len(inherited_true_conclusions)={len(raw_it_set)}"
                )
            it_set = raw_it_set
        elif it_cnt is not None:
            if not isinstance(it_cnt, int) or it_cnt < 0:
                errors.append(f"FRONTIER GRID COUNT VIOLATION: cell {gkey} invalid inherited_true_count={it_cnt!r}")
                it_set = set()
            elif has_tmpl_frontiers:
                reconstructed_it = {
                    f["conclusion_id"]
                    for f in frontiers_by_ctx_tmpl.get((g_ctx, g_tmpl), [])
                    if f.get("conclusion_id")
                    and g_cid in computed_inh_true.get((g_ctx, f["conclusion_id"]), set())
                }
                if it_cnt != len(reconstructed_it):
                    errors.append(
                        f"FRONTIER GRID COUNT VIOLATION: cell {gkey} declares inherited_true_count={it_cnt!r} "
                        f"!= reconstructed inherited_true count {len(reconstructed_it)}"
                    )
                it_set = reconstructed_it
            else:
                it_set = set()
        else:
            it_set = set()

        has_it = bool(it_set) or (isinstance(it_cnt, int) and it_cnt > 0 and not has_tmpl_frontiers)
        pos_set = p_set | it_set
        neg_set = d_set | if_set
        contradicted = sorted(pos_set & neg_set)
        if contradicted:
            errors.append(
                f"FRONTIER GRID CONTRADICTION: cell {gkey} places same conclusion(s) {contradicted} "
                f"in both positive (proved/inherited_true) and negative (disproved/inherited_false) polarities"
            )
        open_overlap = sorted(op_set & (pos_set | neg_set))
        if open_overlap:
            errors.append(
                f"FRONTIER GRID PARTITION VIOLATION: cell {gkey} has open_conjectures overlapping "
                f"covered conclusions {open_overlap}"
            )
        has_pos = bool(pos_set) or has_it
        if has_pos and neg_set:
            expected_g_st = "covered-mixed"
        elif p_set:
            expected_g_st = "covered-proved"
        elif has_it:
            expected_g_st = "inherited-proved"
        elif d_set:
            expected_g_st = "covered-disproved"
        elif if_set:
            expected_g_st = "inherited-disproved"
        else:
            expected_g_st = "open-frontier"
        if g_st != expected_g_st:
            errors.append(
                f"FRONTIER GRID STATUS VIOLATION: cell {gkey} has cell_status={g_st!r}, "
                f"expected {expected_g_st!r} from conclusion polarity sets"
            )
        # Cross-check against per-proposition frontiers[] (lossless even when inherited sets are compressed)
        for cid_p in pos_set:
            fp = frontiers_by_ctx_concl.get((g_ctx, cid_p))
            if fp is not None:
                f_neg = set(fp.get("false_floor", [])) | computed_inh_false.get((g_ctx, cid_p), set())
                if g_cid in f_neg:
                    errors.append(
                        f"FRONTIER GRID CONTRADICTION: cell {gkey} marks {cid_p!r} positive, "
                        f"but per-proposition frontier refutes it on {g_cid}"
                    )
        for cid_n in neg_set:
            fn = frontiers_by_ctx_concl.get((g_ctx, cid_n))
            if fn is not None:
                f_pos = set(fn.get("true_ceiling", [])) | computed_inh_true.get((g_ctx, cid_n), set())
                if g_cid in f_pos:
                    errors.append(
                        f"FRONTIER GRID CONTRADICTION: cell {gkey} marks {cid_n!r} negative, "
                        f"but per-proposition frontier proves it on {g_cid}"
                    )

    if fb.get("brackets_source") == "untrusted-projection":
        for idx, b in enumerate(fb_brackets):
            if b.get("certified_by_lean"):
                errors.append(f"ZERO-TCB VIOLATION: untrusted bracket[{idx}] stamped certified_by_lean=true")
            if "axioms" in b:
                errors.append(f"ZERO-TCB VIOLATION: untrusted bracket[{idx}] stamped axioms")

    brackets_by_ctx_obs: dict[tuple[str, str], list[dict[str, Any]]] = defaultdict(list)
    for idx, b in enumerate(fb_brackets):
        b_obs = str(b.get("observable_head") or "")
        if b_obs in FORBIDDEN_BRACKET_PLUMBING_HEADS:
            errors.append(
                f"BRACKET PLUMBING REGRESSION: sharp_brackets[{idx}] contains forbidden algebraic plumbing head {b_obs!r}"
            )
        b_st = b.get("bracket_status")
        if b_st not in ALLOWED_BRACKET_STATUSES:
            errors.append(f"frontier-brackets.json: bracket[{idx}] invalid status {b_st!r}")
        has_u = bool(b.get("upper_bounds"))
        has_l = bool(b.get("lower_bounds"))
        if b_st in ("sealed", "open-gap") and not (has_u and has_l):
            errors.append(f"frontier-brackets.json: bracket[{idx}] status={b_st!r} requires both upper & lower bounds")
        elif b_st == "upper-only" and not (has_u and not has_l):
            errors.append(f"frontier-brackets.json: bracket[{idx}] status='upper-only' mismatches bounds")
        elif b_st == "lower-only" and not (has_l and not has_u):
            errors.append(f"frontier-brackets.json: bracket[{idx}] status='lower-only' mismatches bounds")
        elif b_st == "open" and (has_u or has_l):
            errors.append(f"frontier-brackets.json: bracket[{idx}] status='open' cannot have upper/lower bounds")
        brackets_by_ctx_obs[(b.get("context_id", ""), b.get("observable_head", ""))].append(b)

    # Monotonicity check: Cl(U) < Cl(V) => U.upper ⊆ V.upper (downward) and V.lower ⊆ U.lower (upward)
    for (b_ctx, b_obs), blist in brackets_by_ctx_obs.items():
        for u in blist:
            u_cid = u["closure_class_id"]
            u_info = class_info.get((b_ctx, u_cid))
            if u_info is None or u_info[1] == "refuted-inconsistent":
                continue
            u_up = {x["sequent_id"] for x in u.get("upper_bounds", []) if x.get("sequent_id")}
            u_lo = {x["sequent_id"] for x in u.get("lower_bounds", []) if x.get("sequent_id")}
            for v in blist:
                v_cid = v["closure_class_id"]
                if u_cid == v_cid:
                    continue
                v_info = class_info.get((b_ctx, v_cid))
                if v_info is None or v_info[1] == "refuted-inconsistent":
                    continue
                if u_info[0] < v_info[0]:
                    v_up = {x["sequent_id"] for x in v.get("upper_bounds", []) if x.get("sequent_id")}
                    v_lo = {x["sequent_id"] for x in v.get("lower_bounds", []) if x.get("sequent_id")}
                    missing_down = sorted(u_up - v_up)
                    if missing_down:
                        errors.append(
                            f"BRACKET MONOTONICITY VIOLATION: upper bounds {missing_down} on weaker {u_cid} "
                            f"did not propagate downward to stronger {v_cid} ({b_ctx}, {b_obs})"
                        )
                    missing_up = sorted(v_lo - u_lo)
                    if missing_up:
                        errors.append(
                            f"BRACKET MONOTONICITY VIOLATION: lower bounds {missing_up} on stronger {v_cid} "
                            f"did not propagate upward to weaker {u_cid} ({b_ctx}, {b_obs})"
                        )

    # Non-bracket proved/disproved rows must not display misleading 'open' bracket status
    for idx, row in enumerate(fb.get("matrix_rows", [])):
        sb = row.get("sharp_bracket") or {}
        if not sb.get("has_bracket") and not row.get("open_frontier") and sb.get("bracket_status") == "open":
            errors.append(
                f"frontier-brackets.json: matrix_rows[{idx}] has no bracket record and no open_frontier "
                f"but stamped sharp_bracket.bracket_status='open'"
            )

    # 7c. Composition Recipes & 3-View Audit Lens verification
    cr = fresh_views.get("composition-recipes.json", {})
    comb_names = {c.get("combinator") for c in cr.get("combinator_catalog", [])}
    for req_comb in ("seq", "par", "scan", "reparam"):
        if req_comb not in comb_names:
            errors.append(f"composition-recipes.json: missing required structural combinator {req_comb!r}")
    if "logical_nesting_edges" not in cr or "structural_recipes" not in cr:
        errors.append("composition-recipes.json: must separate structural_recipes from logical_nesting_edges")
    cr_recipes = cr.get("structural_recipes", [])
    cr_sc = cr.get("summary_counts", {})
    by_cat = cr_sc.get("recipes_by_category")
    if not isinstance(by_cat, dict):
        errors.append("composition-recipes.json: summary_counts.recipes_by_category must be a dict")
    else:
        cat_sum = sum(v for v in by_cat.values() if isinstance(v, int))
        if cat_sum != len(cr_recipes):
            errors.append(
                f"composition-recipes.json: sum(recipes_by_category.values())={cat_sum} "
                f"!= len(structural_recipes)={len(cr_recipes)}"
            )
        expected_cats: dict[str, int] = defaultdict(int)
        for rec in cr_recipes:
            cat = str(rec.get("composition_axis") or rec.get("kind") or "unspecified")
            expected_cats[cat] += 1
        if by_cat != {k: expected_cats[k] for k in sorted(expected_cats.keys())}:
            errors.append(
                f"composition-recipes.json: recipes_by_category {by_cat!r} "
                f"!= actual recipe category counts {dict(sorted(expected_cats.items()))!r}"
            )
    if cr_sc.get("total_structural_recipes") != len(cr_recipes):
        errors.append(
            f"composition-recipes.json: total_structural_recipes={cr_sc.get('total_structural_recipes')} "
            f"!= len(structural_recipes)={len(cr_recipes)}"
        )
    # Verify rendered logical nesting edges in composition-recipes.md have zero outer == inner label collisions
    cr_md = str(fresh_views.get("composition-recipes.md", ""))
    in_nesting_table = False
    for line in cr_md.splitlines():
        if line.startswith("## 3. Logical Nesting"):
            in_nesting_table = True
            continue
        if in_nesting_table and line.startswith("| `"):
            cells = [c.strip() for c in line.strip().strip("|").split("|")]
            if len(cells) >= 3 and cells[1] == cells[2]:
                errors.append(
                    f"composition-recipes.md: logical nesting edge has colliding outer/inner region label {cells[1]!r}"
                )
    for idx, rec in enumerate(cr_recipes):
        if cr.get("recipes_source") == "derived-from-sequents" and rec.get("certified_by_lean"):
            errors.append(f"ZERO-TCB VIOLATION: derived composition recipe[{idx}] stamped certified_by_lean=true")
        r_ctx = ctxs_by_id.get(rec.get("context_id", ""))
        if r_ctx is not None:
            r_active = set(r_ctx.get("active_structs", []))
            missing_r_tc = sorted(set(rec.get("req_typeclasses", [])) - r_active)
            if missing_r_tc:
                errors.append(
                    f"composition-recipes.json: recipe[{idx}] requires typeclasses {missing_r_tc} "
                    f"not active in context {rec.get('context_id')!r}"
                )

    av = fresh_views.get("audit-view.json", {})
    ts = av.get("toggle_summary", {})
    if ts.get("substantive_count", -1) + ts.get("audit_only_count", -1) != len(seqs):
        errors.append(
            f"audit-view.json: substantive ({ts.get('substantive_count')}) + audit_only ({ts.get('audit_only_count')}) "
            f"!= |sequents| ({len(seqs)})"
        )
    if av.get("axiom_audit", {}).get("unauthorized_axioms"):
        errors.append(
            f"audit-view.json: unauthorized axioms surfaced: {av['axiom_audit']['unauthorized_axioms']}"
        )
    expected_tier1_ids = {s["id"] for s in seqs if s["tier"] == "tier1-logical"}
    actual_tier1_ids = {h["sequent_id"] for h in av.get("tier1_logical_helpers", [])}
    if expected_tier1_ids != actual_tier1_ids:
        errors.append(f"audit-view.json: tier1_logical_helpers mismatch ({actual_tier1_ids} != {expected_tier1_ids})")
    expected_vac_ids = {s["id"] for s in seqs if s["status"] in ("proved-vacuous", "proved-antecedent-vacuous")}
    actual_vac_ids = {v["sequent_id"] for v in av.get("vacuity_checks", [])}
    if expected_vac_ids != actual_vac_ids:
        errors.append(f"audit-view.json: vacuity_checks mismatch ({actual_vac_ids} != {expected_vac_ids})")

    # 7d. Missing Minimality Queue exactness (completeness + zero redundant entries) & Missing Witness Queue consistency
    proved_by_target: dict[tuple[str, str], list[frozenset[str]]] = defaultdict(list)
    for s in seqs:
        if s.get("status") in ("proved-nonvacuous", "proved-unwitnessed"):
            proved_by_target[(s["context_id"], s["conclusion_id"])].append(
                frozenset(s.get("premise_ids", []))
            )
    consistent_classes_by_ctx: dict[str, list[tuple[frozenset[str], frozenset[str]]]] = defaultdict(list)
    for a in asets:
        if a.get("consistency_status") != "refuted-inconsistent":
            consistent_classes_by_ctx[a["context_id"]].append((
                frozenset(a.get("prop_ids", [])),
                full_by_aset.get(a["id"], frozenset(a.get("closure_prop_ids", a.get("prop_ids", [])))),
            ))

    expected_min_pairs: set[tuple[str, str]] = set()
    for s in seqs:
        if s.get("status") != "proved-nonvacuous" or s.get("tier") != "tier2-substantive":
            continue
        prems = sorted(set(s.get("premise_ids", [])))
        if not prems:
            continue
        s_ctx = s["context_id"]
        s_concl = s["conclusion_id"]
        proved_sets = proved_by_target.get((s_ctx, s_concl), [])
        cls_pairs = consistent_classes_by_ctx.get(s_ctx, [])
        for a in prems:
            kept_list = [p for p in prems if p != a]
            kept_t = tuple(kept_list)
            kept_fs = frozenset(kept_list)
            is_red_seq = any(ps <= kept_fs for ps in proved_sets)
            is_red_cl = any(rep <= kept_fs and s_concl in cl for rep, cl in cls_pairs)
            is_dis = (s_ctx, kept_t, s_concl) in disproved_key_set
            if not is_red_seq and not is_red_cl and not is_dis:
                expected_min_pairs.add((s["id"], a))

    min_q_items = (
        graph["missing_minimality_queue"]
        if isinstance(graph.get("missing_minimality_queue"), list)
        else av.get("missing_minimality_queue", [])
    )
    if "missing_minimality_queue" in graph and not isinstance(graph["missing_minimality_queue"], list):
        errors.append("graph.json: missing_minimality_queue must be a list when present")
    actual_min_pairs: set[tuple[str, str]] = set()
    per_seq_min_counts: dict[str, int] = defaultdict(int)
    prev_rem = -1
    for idx, item in enumerate(min_q_items):
        if not isinstance(item, dict):
            errors.append(f"missing_minimality_queue[{idx}]: must be an object")
            continue
        q_sid = str(item.get("sequent_id", ""))
        q_drop = str(item.get("dropped_premise_id", ""))
        q_ctx = str(item.get("context_id", ""))
        q_concl = str(item.get("conclusion_id", ""))
        q_kept = sorted(str(x) for x in (item.get("kept_premise_ids") or []))
        q_rem = item.get("remaining_to_seal_minimality")
        pair = (q_sid, q_drop)
        if pair in actual_min_pairs:
            errors.append(f"MISSING MINIMALITY QUEUE VIOLATION: duplicate entry {pair}")
        actual_min_pairs.add(pair)
        per_seq_min_counts[q_sid] += 1
        seq_obj = seqs_by_id.get(q_sid)
        if seq_obj is None:
            errors.append(f"MISSING MINIMALITY QUEUE VIOLATION: unknown sequent_id {q_sid!r}")
            continue
        if seq_obj.get("status") != "proved-nonvacuous" or seq_obj.get("tier") != "tier2-substantive":
            errors.append(
                f"MISSING MINIMALITY QUEUE VIOLATION: sequent {q_sid!r} is not proved-nonvacuous tier2-substantive"
            )
        seq_prems = sorted(set(seq_obj.get("premise_ids", [])))
        if q_drop not in seq_prems:
            errors.append(
                f"MISSING MINIMALITY QUEUE VIOLATION: dropped_premise_id {q_drop!r} not in sequent {q_sid!r} premise_ids"
            )
        expected_kept = [p for p in seq_prems if p != q_drop]
        if q_kept != expected_kept:
            errors.append(
                f"MISSING MINIMALITY QUEUE VIOLATION: kept_premise_ids mismatch on {pair}"
            )
        if (q_ctx, tuple(q_kept), q_concl) in disproved_key_set:
            errors.append(
                f"MISSING MINIMALITY QUEUE VIOLATION: already formally disproved drop-premise {pair} still queued"
            )
        if not isinstance(q_rem, int) or q_rem < 1:
            errors.append(
                f"MISSING MINIMALITY QUEUE VIOLATION: invalid remaining_to_seal_minimality {q_rem!r} on {pair}"
            )
        elif q_rem < prev_rem:
            errors.append(
                f"MISSING MINIMALITY QUEUE VIOLATION: queue not sorted ascending by remaining_to_seal_minimality "
                f"({q_rem} < {prev_rem} at index {idx})"
            )
        else:
            prev_rem = q_rem

    for idx, item in enumerate(min_q_items):
        if isinstance(item, dict):
            q_sid = str(item.get("sequent_id", ""))
            q_rem = item.get("remaining_to_seal_minimality")
            if isinstance(q_rem, int) and q_rem != per_seq_min_counts[q_sid]:
                errors.append(
                    f"MISSING MINIMALITY QUEUE VIOLATION: sequent {q_sid!r} declares "
                    f"remaining_to_seal_minimality={q_rem} != queued count {per_seq_min_counts[q_sid]}"
                )

    missing_from_queue = sorted(expected_min_pairs - actual_min_pairs)
    if missing_from_queue:
        errors.append(
            f"MISSING MINIMALITY QUEUE INCOMPLETE: {len(missing_from_queue)} unsealed non-redundant "
            f"premise(s) omitted from missing_minimality_queue[]: {missing_from_queue[:10]}"
        )
    extra_in_queue = sorted(actual_min_pairs - expected_min_pairs)
    if extra_in_queue:
        errors.append(
            f"MISSING MINIMALITY QUEUE VIOLATION: {len(extra_in_queue)} proved-redundant or already-sealed "
            f"premise(s) erroneously queued in missing_minimality_queue[]: {extra_in_queue[:10]}"
        )

    wit_q_items = (
        graph["missing_witness_queue"]
        if isinstance(graph.get("missing_witness_queue"), list)
        else av.get("missing_witness_queue", [])
    )
    if "missing_witness_queue" in graph and not isinstance(graph["missing_witness_queue"], list):
        errors.append("graph.json: missing_witness_queue must be a list when present")
    expected_unwit_ids = {s["id"] for s in seqs if s.get("status") == "proved-unwitnessed"}
    actual_unwit_ids: set[str] = set()
    for idx, item in enumerate(wit_q_items):
        if not isinstance(item, dict):
            errors.append(f"missing_witness_queue[{idx}]: must be an object")
            continue
        w_sid = str(item.get("sequent_id", ""))
        if w_sid in actual_unwit_ids:
            errors.append(f"MISSING WITNESS QUEUE VIOLATION: duplicate sequent_id {w_sid!r}")
        actual_unwit_ids.add(w_sid)
        seq_obj = seqs_by_id.get(w_sid)
        if seq_obj is None:
            errors.append(f"MISSING WITNESS QUEUE VIOLATION: unknown sequent_id {w_sid!r}")
            continue
        if seq_obj.get("status") != "proved-unwitnessed":
            errors.append(
                f"MISSING WITNESS QUEUE VIOLATION: sequent {w_sid!r} has status={seq_obj.get('status')!r} "
                f"(only proved-unwitnessed sequents belong in missing_witness_queue[])"
            )
        if (seq_obj.get("proof") or {}).get("nonvacuity_kernel_certified") is True:
            errors.append(
                f"MISSING WITNESS QUEUE VIOLATION: sequent {w_sid!r} claims nonvacuity_kernel_certified=true"
            )
        for lf_key in ("unmet_carriers", "unmet_domain_preds", "unmet_nat_bounds"):
            if lf_key in item and not isinstance(item[lf_key], list):
                errors.append(f"MISSING WITNESS QUEUE VIOLATION: {w_sid!r}.{lf_key} must be a list")
    if actual_unwit_ids != expected_unwit_ids:
        errors.append(
            f"MISSING WITNESS QUEUE MISMATCH: queued={sorted(actual_unwit_ids)} != "
            f"proved-unwitnessed sequents={sorted(expected_unwit_ids)}"
        )

    # 7e. Open-Claims view Zero-TCB & formal OpenFrontier_* completeness check
    oc_view = fresh_views.get("open-claims.json", {})
    if oc_view.get("trusted") is not False:
        errors.append("ZERO-TCB VIOLATION: open-claims.json must stamp trusted=false")
    expected_open_decls = sorted({
        str((s.get("proof") or {}).get("open_frontier_decl")).strip()
        for s in seqs
        if s.get("status") == "uninvestigated"
        and isinstance((s.get("proof") or {}).get("open_frontier_decl"), str)
        and str((s.get("proof") or {}).get("open_frontier_decl")).strip()
    })
    actual_open_decls = sorted(str(x.get("lean_decl", "")) for x in oc_view.get("lean_open_frontiers", []))
    if actual_open_decls != expected_open_decls:
        errors.append(
            f"OPEN-CLAIMS COMPLETENESS MISMATCH: open-claims.json lists {len(actual_open_decls)} "
            f"OpenFrontier_* decls != {len(expected_open_decls)} in graph.json"
        )
    if check_views_on_disk:
        ga = oc_view.get("grounding_audit") or {}
        gpct = float(ga.get("core_general_assumptions_grounding_pct", 0.0))
        if gpct < MIN_CORE_ASSUMPTIONS_GROUNDING_PCT:
            errors.append(
                f"GROUNDING RATCHET REGRESSION: core_general_assumptions_grounding_pct={gpct}% "
                f"< floor {MIN_CORE_ASSUMPTIONS_GROUNDING_PCT}% (do not add ungrounded standalone Theory structs)"
            )

    # 8. Mandatory Tag-Stripping Invariance across ALL 15 views (SPEC.md §7.2 & §8.6)
    for fname in sorted(fresh_views.keys()):
        if fname == "theorems-treemap.json":
            if structural_skeleton(fresh_views[fname]["root"]) != structural_skeleton(stripped_views[fname]["root"]):
                errors.append(f"TAG INVARIANCE VIOLATION: stripping tags altered {fname} structure")
            if count_nodes_by_kind(fresh_views[fname]["root"]) != count_nodes_by_kind(stripped_views[fname]["root"]):
                errors.append(f"TAG INVARIANCE VIOLATION: stripping tags altered {fname} node counts")
            if fresh_views[fname].get("audit_toggle_summary") != stripped_views[fname].get("audit_toggle_summary"):
                errors.append(f"TAG INVARIANCE VIOLATION: stripping tags altered {fname} audit_toggle_summary")
        elif fresh_views[fname] != stripped_views[fname]:
            errors.append(f"TAG INVARIANCE VIOLATION: stripping tags altered {fname}")

    summary = {
        "contexts": len(ctxs),
        "propositions": len(props),
        "shared_props": len(shared_props),
        "sequents": len(seqs),
        "leaves": len(leaf_ids),
        "bridge_regions": len(bridge_regions),
        "bridge_transfers": len(graph.get("bridge_transfers", [])),
        "bridge_cards": len(bridge_cards),
        "spec_claims": len(spec_claims),
        "frontiers": len(fb_frontiers),
        "frontier_grid_cells": len(fb_grid),
        "sharp_brackets": len(fb_brackets),
        "composition_recipes": len(cr.get("structural_recipes", [])),
        "missing_minimality_queue": len(min_q_items),
        "missing_witness_queue": len(wit_q_items),
        "manifests": len(graph.get("manifests", []) or []),
        "views_count": len(fresh_views),
    }
    return errors, summary


def main() -> int:
    if not GRAPH_PATH.exists():
        print(f"[ERROR] Missing Lean-certified {GRAPH_PATH.relative_to(ROOT)}")
        return 1

    graph = json.loads(GRAPH_PATH.read_text(encoding="utf-8"))
    errors, summary = validate_graph(
        graph,
        check_views_on_disk=True,
        check_task_agnostic_dir=TOOLS_GEN_DIR,
    )
    cov_errors, cov_summary = coverage_gate.run_coverage_gate(graph, check_prog_view_on_disk=True)
    errors.extend(cov_errors)

    if errors:
        for e in errors:
            print(f"[ERROR] {e}")
        return 1

    print(
        f"[OK] Generative graph & {summary['views_count']} views verified: "
        f"{summary['contexts']} contexts, {summary['propositions']} propositions ({summary['shared_props']} shared concl/prem), "
        f"{summary['sequents']} sequents ({summary['leaves']} treemap leaves), "
        f"{summary['frontiers']} frontiers, {summary['frontier_grid_cells']} frontier_grid cells, "
        f"{summary['sharp_brackets']} sharp brackets, {summary['composition_recipes']} composition recipes, "
        f"{summary['missing_minimality_queue']} minimality queue / {summary['missing_witness_queue']} witness queue, "
        f"{summary['manifests']} manifests, "
        f"{summary['bridge_regions']} bridge regions, {summary['bridge_transfers']} bridge transfers, "
        f"{summary['bridge_cards']} bridge cards, {summary['spec_claims']} spec claims, "
        f"repo coverage {cov_summary['certified_core_files']}+{cov_summary['excluded_core_files']}/{cov_summary['total_core_files']} "
        f"({cov_summary['programme_targets_lean_certified']}/{cov_summary['programme_targets_total']} programme targets certified), "
        f"100% Lean-certified, task-agnostic & tag-invariant."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
