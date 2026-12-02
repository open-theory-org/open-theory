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
   `atlas/views/theorems-treemap.json` (`treemap_leaf_count == |sequents|`), parent value
   monotonicity, and exact match against committed views.
7. **Mandatory Tag-Stripping Invariance (`SPEC.md §7.2`):** Stripping ALL optional tags
   (`T1`–`T6` / `T1`–`T4`) leaves all 9 views structurally 100% identical.
"""
from __future__ import annotations

import hashlib
import json
import sys
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[2]
GRAPH_PATH = ROOT / "atlas" / "graph.json"
VIEWS_DIR = ROOT / "atlas" / "views"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

sys.path.insert(0, str(ROOT / "tools" / "generative"))
sys.path.insert(0, str(ROOT / "tests" / "regression"))
import views as view_proj  # noqa: E402
import check_lean_decls  # noqa: E402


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


def structural_skeleton(node: dict[str, Any]) -> dict[str, Any]:
    """Strip ONLY `tags` metadata from a treemap node to verify 100% tag-invariance."""
    return {
        "id": node.get("id"),
        "kind": node.get("kind"),
        "label": node.get("label"),
        "value": node.get("value"),
        "children": [structural_skeleton(c) for c in node.get("children", [])],
    }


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


def validate_graph(
    graph: dict[str, Any],
    known_lean_decls: set[str] | None = None,
    check_views_on_disk: bool = False,
    views_dir: Path = VIEWS_DIR,
) -> tuple[list[str], dict[str, Any]]:
    """Validate `graph` dict against all SPEC.md §5–§8 invariants. Returns `(errors, summary)`."""
    errors: list[str] = []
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
    ctx_ids = {c["id"] for c in ctxs}
    for req_ctx in ("ctx_bare", "ctx_top", "ctx_metric", "ctx_meas", "ctx_prob", "ctx_cost", "ctx_borel_prob", "ctx_full"):
        if req_ctx not in ctx_ids:
            errors.append(f"graph.json: missing structural extension DAG context {req_ctx!r}")
    if not any(len(c.get("parent_ids", [])) >= 2 for c in ctxs):
        errors.append("graph.json: contexts[] must form a non-linear DAG with at least one join context")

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

    # 4. Assumption sets & consistency certification + monotonic propagation (SPEC.md §5.2)
    asets = graph.get("assumption_sets", [])
    asets_by_id: dict[str, dict[str, Any]] = {}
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
        cl_set = frozenset(a.get("closure_prop_ids", a.get("prop_ids", [])))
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

        if st.startswith("proved"):
            proved_key_map[key] = s
            proof = s.get("proof") or {}
            if not proof.get("certified_by_lean"):
                errors.append(f"sequent {sid}: status={st} lacks certified_by_lean=true")
            if proof.get("lean_decl"):
                check_lean_name(proof.get("lean_decl"), f"sequent {sid}.proof.lean_decl")
            if st == "proved-nonvacuous":
                check_lean_name(proof.get("nonvacuous_lean_decl"), f"sequent {sid}.proof.nonvacuous_lean_decl")
                aset = asets_by_id.get(s.get("assumption_set_id", ""))
                if aset and aset["consistency_status"] == "refuted-inconsistent":
                    errors.append(f"CONTRADICTION: sequent {sid} is proved-nonvacuous on refuted-inconsistent premises")
                proved_concls.add(s["conclusion_id"])
                proved_prems.update(s["premise_ids"])
            elif st == "proved-antecedent-vacuous":
                check_lean_name(proof.get("vacuity_block_lean_decl"), f"sequent {sid}.proof.vacuity_block_lean_decl")
            elif st == "proved-vacuous":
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
            if not sb or not all(k in sb for k in ("calculus_id", "max_size_k", "max_bool_depth_b", "max_steps")):
                errors.append(f"sequent {sid}: status=unresolved must record full search_budget")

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

    # 7. Derived views projection, single-occurrence invariants, parent value monotonicity, disk sync
    try:
        fresh_views = view_proj.project_all(graph, strip_tags=False)
        stripped_views = view_proj.project_all(graph, strip_tags=True)
    except Exception as exc:
        errors.append(f"views.py projection failed: {exc}")
        return errors, {}

    if check_views_on_disk:
        for fname, expected_payload in fresh_views.items():
            vpath = views_dir / fname
            if not vpath.exists():
                errors.append(f"Missing generated view {vpath.relative_to(ROOT)} (run tools/generative/views.py)")
                continue
            actual_text = vpath.read_text(encoding="utf-8")
            expected_text = (
                json.dumps(expected_payload, indent=2, ensure_ascii=False) + "\n"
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

    leaf_ids = collect_ids_by_kind(ttm["root"], "sequent_leaf")
    if len(leaf_ids) != len(set(leaf_ids)):
        errors.append("theorems-treemap.json: duplicate sequent_leaf node (violates single-occurrence invariant)")
    if len(leaf_ids) != len(seqs):
        errors.append(f"theorems-treemap.json: leaf count {len(leaf_ids)} != |sequents| ({len(seqs)})")
    _check_parent_values_ge_children(ttm["root"], errors, "theorems-treemap.json")

    # 8. Mandatory Tag-Stripping Invariance across ALL 9 views (SPEC.md §7.2 & §8.6)
    for fname in sorted(fresh_views.keys()):
        if fname == "theorems-treemap.json":
            if structural_skeleton(fresh_views[fname]["root"]) != structural_skeleton(stripped_views[fname]["root"]):
                errors.append(f"TAG INVARIANCE VIOLATION: stripping tags altered {fname} structure")
            if count_nodes_by_kind(fresh_views[fname]["root"]) != count_nodes_by_kind(stripped_views[fname]["root"]):
                errors.append(f"TAG INVARIANCE VIOLATION: stripping tags altered {fname} node counts")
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
    }
    return errors, summary


def main() -> int:
    if not GRAPH_PATH.exists():
        print(f"[ERROR] Missing Lean-certified {GRAPH_PATH.relative_to(ROOT)}")
        return 1

    graph = json.loads(GRAPH_PATH.read_text(encoding="utf-8"))
    errors, summary = validate_graph(graph, check_views_on_disk=True)

    if errors:
        for e in errors:
            print(f"[ERROR] {e}")
        return 1

    print(
        f"[OK] Generative graph & views verified: "
        f"{summary['contexts']} contexts, {summary['propositions']} propositions ({summary['shared_props']} shared concl/prem), "
        f"{summary['sequents']} sequents ({summary['leaves']} treemap leaves), "
        f"{summary['bridge_regions']} bridge regions, {summary['bridge_transfers']} bridge transfers, "
        f"100% Lean-certified & tag-invariant."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
