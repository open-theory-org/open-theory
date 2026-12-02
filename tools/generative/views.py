#!/usr/bin/env python3
"""Deterministic single-source view projector for OpenTheory's generative graph.

UNTRUSTED VIEW LAYER (SPEC.md §6 & §7):
This script NEVER stamps verification statuses or axioms. It reads Lean-certified
`atlas/graph.json` and deterministically projects:
  - atlas/views/assumptions-treemap.json + .md (canonical Hasse-cover spanning tree)
  - atlas/views/theorems-treemap.json + .md (single-occurrence invariant: leaves == |sequents|)
  - atlas/views/assumption-lattice-dag.json (full Hasse covers + guarded Horn hyperedges)
  - atlas/views/proof-dag.json (sequent proof-dependency DAG)
  - atlas/views/bridge-overlay.json + .md (systematic quantitative Bridge layer projection)
  - atlas/views/summary.md (dashboard + anti-tautology progress metrics)

All structural grouping and ordering is strictly tag-independent (T1-T6 / T1-T4 are
optional visual metadata only and never alter hierarchy, membership, or node counts).
"""
from __future__ import annotations

import argparse
import copy
import json
import sys
from collections import defaultdict
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[2]
DEFAULT_GRAPH = ROOT / "atlas" / "graph.json"
DEFAULT_OUT_DIR = ROOT / "atlas" / "views"


def strip_all_tags(graph: dict[str, Any]) -> dict[str, Any]:
    """Return a deep copy of `graph` with all optional descriptive `tags` emptied."""
    g = copy.deepcopy(graph)
    for key in ("propositions", "sequents", "assumption_sets", "contexts", "bridge_regions", "bridge_transfers"):
        for item in g.get(key, []):
            if isinstance(item, dict) and "tags" in item:
                item["tags"] = []
    return g


def conclusion_head(prop: dict[str, Any]) -> str:
    """Tag-independent formal syntactic head of a proposition AST."""
    ast = prop.get("ast", {})
    kind = ast.get("kind", "unknown")
    if kind == "pred":
        return f"pred:{ast.get('pred_name', ast.get('pred_idx', '?'))}"
    if kind == "eq":
        return f"eq:{ast.get('ty', '?')}"
    if kind in ("all", "ex"):
        return f"{kind}:{ast.get('ty', '?')}"
    return str(kind)


def compute_hasse_by_context(graph: dict[str, Any]) -> tuple[dict[str, dict[str, Any]], list[dict[str, Any]]]:
    """Compute Moore-closure classes, Hasse upper covers, and canonical spanning-tree parents.

    Order convention (SPEC.md §7.1):
      - outward = weaker (smaller deductive closure `closure_prop_ids`)
      - inward  = stronger (larger deductive closure `closure_prop_ids`)
      - U is a strict upper bound (weaker ancestor) of V iff Cl(U) ⊂neq Cl(V).
      - U is an immediate upper cover of V iff there is no W with Cl(U) ⊂neq Cl(W) ⊂neq Cl(V).
      - Canonical tree parent of V = min(u_id for u in immediate_upper_covers(V)), or None if maximal.
    """
    classes_by_id: dict[str, dict[str, Any]] = {}
    classes_by_ctx: dict[str, list[dict[str, Any]]] = defaultdict(list)

    for aset in sorted(graph.get("assumption_sets", []), key=lambda a: a["id"]):
        cid = aset["closure_class_id"]
        ctx_id = aset["context_id"]
        st = aset["consistency_status"]
        lean_decl = aset.get("consistency_lean")
        if cid not in classes_by_id:
            cls = {
                "closure_class_id": cid,
                "context_id": ctx_id,
                "closure_prop_ids": sorted(set(aset.get("closure_prop_ids", aset.get("prop_ids", [])))),
                "representative_prop_ids": sorted(set(aset.get("prop_ids", []))),
                "member_assumption_set_ids": [aset["id"]],
                "consistency_status": st,
                "consistency_lean": lean_decl,
            }
            classes_by_id[cid] = cls
            classes_by_ctx[ctx_id].append(cls)
        else:
            cls = classes_by_id[cid]
            cls["member_assumption_set_ids"] = sorted(set(cls["member_assumption_set_ids"] + [aset["id"]]))
            # Keep smallest representative set deterministically
            cand = sorted(set(aset.get("prop_ids", [])))
            if (len(cand), cand) < (len(cls["representative_prop_ids"]), cls["representative_prop_ids"]):
                cls["representative_prop_ids"] = cand
            # Order-independent consistency merge with contradiction detection
            cur_st = cls["consistency_status"]
            if {cur_st, st} == {"witnessed", "refuted-inconsistent"}:
                raise ValueError(
                    f"CONTRADICTION: closure class {cid} has both witnessed and refuted-inconsistent members"
                )
            if cur_st == "unknown" and st in ("witnessed", "refuted-inconsistent"):
                cls["consistency_status"] = st
                cls["consistency_lean"] = lean_decl
            elif cur_st == st and lean_decl is not None:
                if cls["consistency_lean"] is None or lean_decl < cls["consistency_lean"]:
                    cls["consistency_lean"] = lean_decl

    hasse_edges: list[dict[str, Any]] = []
    for ctx_id in sorted(classes_by_ctx.keys()):
        clss = sorted(classes_by_ctx[ctx_id], key=lambda c: c["closure_class_id"])
        cl_sets = {c["closure_class_id"]: frozenset(c["closure_prop_ids"]) for c in clss}

        for v in clss:
            vid = v["closure_class_id"]
            vset = cl_sets[vid]
            # Strict weaker classes: Cl(u) ⊂neq Cl(v)
            weaker = [
                u["closure_class_id"]
                for u in clss
                if cl_sets[u["closure_class_id"]] < vset
            ]
            # Immediate upper covers: no w strictly between u and v
            covers = []
            for uid in weaker:
                uset = cl_sets[uid]
                if not any(uset < cl_sets[wid] < vset for wid in weaker):
                    covers.append(uid)
            covers.sort()
            canonical_parent = covers[0] if covers else None
            v["immediate_upper_covers"] = covers
            v["canonical_tree_parent"] = canonical_parent
            for uid in covers:
                hasse_edges.append({
                    "context_id": ctx_id,
                    "parent_class_id": uid,
                    "child_class_id": vid,
                    "is_tree_edge": uid == canonical_parent,
                })

    hasse_edges.sort(key=lambda e: (e["context_id"], e["parent_class_id"], e["child_class_id"]))
    return classes_by_id, hasse_edges


def build_assumptions_treemap(
    graph: dict[str, Any],
    classes_by_id: dict[str, dict[str, Any]],
) -> dict[str, Any]:
    """Project canonical single-occurrence Assumption-Space Treemap (Context -> Hasse Class tree)."""
    props_by_id = {p["id"]: p for p in graph.get("propositions", [])}
    bridge_by_class: dict[str, list[dict[str, Any]]] = defaultdict(list)
    for br in graph.get("bridge_regions", []):
        bridge_by_class[br["closure_class_id"]].append(br)

    aset_to_class = {a["id"]: a["closure_class_id"] for a in graph.get("assumption_sets", [])}
    seqs_by_ctx_class: dict[tuple[str, str], list[str]] = defaultdict(list)
    for seq in graph.get("sequents", []):
        cid = seq.get("closure_class_id") or aset_to_class.get(seq.get("assumption_set_id", ""), "")
        if cid:
            seqs_by_ctx_class[(seq["context_id"], cid)].append(seq["id"])

    classes_by_ctx: dict[str, list[dict[str, Any]]] = defaultdict(list)
    for cls in classes_by_id.values():
        classes_by_ctx[cls["context_id"]].append(cls)

    children_by_parent: dict[tuple[str, str | None], list[dict[str, Any]]] = defaultdict(list)
    for cls in sorted(classes_by_id.values(), key=lambda c: c["closure_class_id"]):
        children_by_parent[(cls["context_id"], cls["canonical_tree_parent"])].append(cls)

    def make_class_node(cls: dict[str, Any]) -> dict[str, Any]:
        cid = cls["closure_class_id"]
        ctx_id = cls["context_id"]
        sub_nodes = [make_class_node(ch) for ch in children_by_parent.get((ctx_id, cid), [])]
        rep_pretty = [props_by_id[pid]["pretty"] for pid in cls["representative_prop_ids"] if pid in props_by_id]
        label = " ∧ ".join(rep_pretty) if rep_pretty else "⊤ (empty assumptions)"
        br_summary = sorted(
            [
                {"access_model": b["access_model"], "bridge_status": b["bridge_status"]}
                for b in bridge_by_class.get(cid, [])
            ],
            key=lambda x: (x["access_model"], x["bridge_status"]),
        )
        own_val = max(1, len(cls["closure_prop_ids"]))
        return {
            "id": f"class:{cid}",
            "kind": "closure_class",
            "closure_class_id": cid,
            "context_id": ctx_id,
            "label": label,
            "representative_prop_ids": cls["representative_prop_ids"],
            "closure_size": len(cls["closure_prop_ids"]),
            "consistency_status": cls["consistency_status"],
            "consistency_lean": cls["consistency_lean"],
            "member_assumption_set_ids": cls["member_assumption_set_ids"],
            "sequent_ids": sorted(seqs_by_ctx_class.get((ctx_id, cid), [])),
            "bridge_status": br_summary,
            "value": own_val + sum(ch["value"] for ch in sub_nodes),
            "children": sub_nodes,
        }

    ctx_nodes = []
    for ctx in sorted(graph.get("contexts", []), key=lambda c: c["id"]):
        ctx_id = ctx["id"]
        roots = [make_class_node(c) for c in children_by_parent.get((ctx_id, None), [])]
        ctx_nodes.append({
            "id": f"ctx:{ctx_id}",
            "kind": "context",
            "context_id": ctx_id,
            "label": ctx_id,
            "parent_context_ids": ctx.get("parent_ids", []),
            "active_structs": ctx.get("active_structs", []),
            "enum_counts": ctx.get("enum_counts", {}),
            "value": max(1, sum(r["value"] for r in roots)),
            "children": roots,
        })

    return {
        "schema_version": "1.0",
        "kind": "assumptions-treemap",
        "source_graph_schema": graph.get("schema_version", "1.0"),
        "spanning_tree_rule": "lowest_canonical_closure_class_id_among_immediate_hasse_upper_covers",
        "total_contexts": len(ctx_nodes),
        "total_closure_classes": len(classes_by_id),
        "root": {
            "id": "root:assumptions",
            "kind": "root",
            "label": f"OpenTheory Assumption Space ({graph['signatures'][0]['id']})",
            "children": ctx_nodes,
        },
    }


def build_theorems_treemap(
    graph: dict[str, Any],
    classes_by_id: dict[str, dict[str, Any]],
) -> dict[str, Any]:
    """Project canonical single-occurrence Theorem-Space Treemap.

    Hierarchy: root -> Context -> Closure Class (Hasse tree) -> Conclusion Head -> Sequent Card.
    Invariant: total leaf count == len(graph['sequents']), strictly tag-independent!
    """
    props_by_id = {p["id"]: p for p in graph.get("propositions", [])}
    aset_to_class = {a["id"]: a["closure_class_id"] for a in graph.get("assumption_sets", [])}
    bridge_by_class: dict[str, list[dict[str, Any]]] = defaultdict(list)
    for br in graph.get("bridge_regions", []):
        bridge_by_class[br["closure_class_id"]].append(br)
    transfers_by_seq: dict[str, list[str]] = defaultdict(list)
    for tr in graph.get("bridge_transfers", []):
        if tr.get("sequent_id"):
            transfers_by_seq[tr["sequent_id"]].append(tr["id"])

    known_ctx_ids = {c["id"] for c in graph.get("contexts", [])}
    seqs_by_ctx_class: dict[tuple[str, str], list[dict[str, Any]]] = defaultdict(list)
    for seq in graph.get("sequents", []):
        ctx_id = seq["context_id"]
        cid = seq.get("closure_class_id") or aset_to_class.get(seq.get("assumption_set_id", ""), "")
        if ctx_id not in known_ctx_ids or cid not in classes_by_id:
            raise ValueError(
                f"Orphan sequent {seq['id']}: context={ctx_id!r}, closure_class={cid!r} not in assumption lattice"
            )
        seqs_by_ctx_class[(ctx_id, cid)].append(seq)

    children_by_parent: dict[tuple[str, str | None], list[dict[str, Any]]] = defaultdict(list)
    for cls in sorted(classes_by_id.values(), key=lambda c: c["closure_class_id"]):
        children_by_parent[(cls["context_id"], cls["canonical_tree_parent"])].append(cls)

    def make_sequent_leaf(seq: dict[str, Any]) -> dict[str, Any]:
        concl = props_by_id.get(seq["conclusion_id"], {})
        prem_pretty = [props_by_id[p]["pretty"] for p in seq["premise_ids"] if p in props_by_id]
        label = f"{', '.join(prem_pretty) if prem_pretty else '∅'} ⊢ {concl.get('pretty', seq['conclusion_id'])}"
        return {
            "id": f"seq:{seq['id']}",
            "kind": "sequent_leaf",
            "sequent_id": seq["id"],
            "label": label,
            "status": seq["status"],
            "tier": seq["tier"],
            "certified_by_lean": bool(
                (seq.get("proof") or {}).get("certified_by_lean", False)
                or (seq.get("counterexample") or {}).get("certified_by_lean", False)
            ),
            "currently_subset_minimal_in_R": seq.get("currently_subset_minimal_in_R", False),
            "currently_weakest_class_in_R": seq.get("currently_weakest_class_in_R", False),
            "proved_subset_minimal": seq.get("proved_subset_minimal", False),
            "bridge_transfer_ids": sorted(transfers_by_seq.get(seq["id"], [])),
            "tags": list(seq.get("tags", [])),
            "value": 1,
            "children": [],
        }

    def make_class_node(cls: dict[str, Any]) -> dict[str, Any] | None:
        cid = cls["closure_class_id"]
        ctx_id = cls["context_id"]
        seq_list = sorted(seqs_by_ctx_class.get((ctx_id, cid), []), key=lambda s: s["id"])
        head_groups: dict[str, list[dict[str, Any]]] = defaultdict(list)
        for s in seq_list:
            concl = props_by_id.get(s["conclusion_id"], {})
            head_groups[conclusion_head(concl)].append(s)

        head_nodes = []
        for head in sorted(head_groups.keys()):
            leaves = [make_sequent_leaf(s) for s in head_groups[head]]
            head_nodes.append({
                "id": f"head:{ctx_id}:{cid}:{head}",
                "kind": "conclusion_head",
                "head": head,
                "label": head,
                "value": len(leaves),
                "children": leaves,
            })

        sub_class_nodes = []
        for ch in children_by_parent.get((ctx_id, cid), []):
            n = make_class_node(ch)
            if n is not None:
                sub_class_nodes.append(n)

        all_children = head_nodes + sub_class_nodes
        if not all_children:
            return None

        rep_pretty = [props_by_id[pid]["pretty"] for pid in cls["representative_prop_ids"] if pid in props_by_id]
        label = " ∧ ".join(rep_pretty) if rep_pretty else "⊤ (empty assumptions)"
        br_summary = sorted(
            [
                {"access_model": b["access_model"], "bridge_status": b["bridge_status"]}
                for b in bridge_by_class.get(cid, [])
            ],
            key=lambda x: (x["access_model"], x["bridge_status"]),
        )
        return {
            "id": f"region:{cid}",
            "kind": "assumption_region",
            "closure_class_id": cid,
            "context_id": ctx_id,
            "label": label,
            "consistency_status": cls["consistency_status"],
            "bridge_status": br_summary,
            "value": sum(c["value"] for c in all_children),
            "children": all_children,
        }

    ctx_nodes = []
    for ctx in sorted(graph.get("contexts", []), key=lambda c: c["id"]):
        ctx_id = ctx["id"]
        region_nodes = []
        for c in children_by_parent.get((ctx_id, None), []):
            n = make_class_node(c)
            if n is not None:
                region_nodes.append(n)
        if region_nodes:
            ctx_nodes.append({
                "id": f"ctx:{ctx_id}",
                "kind": "context",
                "context_id": ctx_id,
                "label": ctx_id,
                "value": sum(r["value"] for r in region_nodes),
                "children": region_nodes,
            })

    return {
        "schema_version": "1.0",
        "kind": "theorems-treemap",
        "source_graph_schema": graph.get("schema_version", "1.0"),
        "single_occurrence_invariant": True,
        "total_sequents": len(graph.get("sequents", [])),
        "root": {
            "id": "root:theorems",
            "kind": "root",
            "label": f"OpenTheory Theorem Space ({graph['signatures'][0]['id']})",
            "children": ctx_nodes,
        },
    }


def build_lattice_dag(
    graph: dict[str, Any],
    classes_by_id: dict[str, dict[str, Any]],
    hasse_edges: list[dict[str, Any]],
) -> dict[str, Any]:
    """Export complete Moore-closure lattice DAG + non-vacuous guarded proved Horn hyperedges."""
    ctxs = {c["id"]: c for c in graph.get("contexts", [])}
    hyperedges = []
    for seq in sorted(graph.get("sequents", []), key=lambda s: s["id"]):
        if seq["status"] in ("proved-nonvacuous", "proved-unwitnessed"):
            req = seq.get("req_structs")
            if req is None:
                req = ctxs.get(seq["context_id"], {}).get("active_structs", [])
            hyperedges.append({
                "sequent_id": seq["id"],
                "context_id": seq["context_id"],
                "req_structs": req,
                "premise_ids": seq["premise_ids"],
                "conclusion_id": seq["conclusion_id"],
                "status": seq["status"],
                "tier": seq["tier"],
                "certified_by_lean": bool((seq.get("proof") or {}).get("certified_by_lean", False)),
            })
    return {
        "schema_version": "1.0",
        "kind": "assumption-lattice-dag",
        "nodes": [classes_by_id[k] for k in sorted(classes_by_id.keys())],
        "hasse_edges": hasse_edges,
        "guarded_hyperedges": hyperedges,
    }


def build_proof_dag(graph: dict[str, Any]) -> dict[str, Any]:
    """Export theorem proof-dependency DAG (honestly reflecting both proofs and formal countermodels)."""
    nodes = []
    edges = []
    for seq in sorted(graph.get("sequents", []), key=lambda s: s["id"]):
        proof = seq.get("proof") or {}
        ce = seq.get("counterexample") or {}
        if seq["status"] == "disproved" and ce.get("certified_by_lean"):
            nodes.append({
                "sequent_id": seq["id"],
                "context_id": seq["context_id"],
                "status": seq["status"],
                "tier": seq["tier"],
                "proof_kind": "formal-countermodel",
                "rule_id": None,
                "lean_decl": ce.get("lean_decl"),
                "axioms": ce.get("axioms", []),
                "certified_by_lean": True,
                "used_library_decls": [],
            })
        else:
            nodes.append({
                "sequent_id": seq["id"],
                "context_id": seq["context_id"],
                "status": seq["status"],
                "tier": seq["tier"],
                "proof_kind": proof.get("kind"),
                "rule_id": proof.get("rule_id"),
                "lean_decl": proof.get("lean_decl"),
                "axioms": proof.get("axioms", []),
                "certified_by_lean": bool(proof.get("certified_by_lean", False)),
                "used_library_decls": proof.get("used_library_decls", []),
            })
        for dep in proof.get("used_sequent_ids", []):
            edges.append({"from_sequent_id": dep, "to_sequent_id": seq["id"]})
    return {
        "schema_version": "1.0",
        "kind": "proof-dag",
        "nodes": nodes,
        "edges": sorted(edges, key=lambda e: (e["from_sequent_id"], e["to_sequent_id"])),
    }


def build_bridge_overlay(graph: dict[str, Any]) -> dict[str, Any]:
    """Project Systematic Quantitative Bridge Layer (`bridge_regions`, `bridge_transfers`)."""
    regions = sorted(
        graph.get("bridge_regions", []),
        key=lambda b: (b["closure_class_id"], b["access_model"], b.get("distance_metric", "")),
    )
    transfers = sorted(graph.get("bridge_transfers", []), key=lambda t: t["id"])
    return {
        "schema_version": "1.0",
        "kind": "bridge-overlay",
        "bridge_regions": regions,
        "bridge_transfers": transfers,
        "summary_counts": {
            "white_box_checkable": sum(1 for b in regions if b["bridge_status"] == "white-box-checkable"),
            "black_box_testable": sum(1 for b in regions if b["bridge_status"] == "black-box-testable"),
            "provably_untestable": sum(1 for b in regions if b["bridge_status"] == "provably-untestable"),
            "bridge_open": sum(1 for b in regions if b["bridge_status"] == "bridge-open"),
            "certified_transfers": sum(1 for t in transfers if t.get("certified_by_lean")),
        },
    }


def render_tree_markdown(title: str, root: dict[str, Any]) -> str:
    lines = [f"# {title}", "", "<!-- Generated deterministically from atlas/graph.json by tools/generative/views.py -->", ""]

    def walk(node: dict[str, Any], depth: int) -> None:
        indent = "  " * depth
        kind = node.get("kind", "")
        label = node.get("label", node.get("id", ""))
        extra = []
        if "status" in node:
            extra.append(f"status=`{node['status']}`")
        if "tier" in node:
            extra.append(f"tier=`{node['tier']}`")
        if "consistency_status" in node:
            extra.append(f"consistency=`{node['consistency_status']}`")
        if node.get("proved_subset_minimal"):
            extra.append("`proved_subset_minimal`")
        if node.get("certified_by_lean"):
            extra.append("`lean-certified`")
        suffix = f" ({', '.join(extra)})" if extra else ""
        lines.append(f"{indent}- **[{kind}]** {label}{suffix}")
        for ch in node.get("children", []):
            walk(ch, depth + 1)

    walk(root, 0)
    lines.append("")
    return "\n".join(lines)


def render_bridge_markdown(overlay: dict[str, Any]) -> str:
    lines = [
        "# Systematic Quantitative Bridge Layer Overlay",
        "",
        "<!-- Generated deterministically from atlas/graph.json by tools/generative/views.py -->",
        "",
        "## Bridge Region Classifications",
        "",
        "| Closure Class | Access Model | Status | Distance Metric | Lean Certificate |",
        "|---|---|---|---|---|",
    ]
    for br in overlay["bridge_regions"]:
        decl = br.get("tester_lean_decl") or br.get("nogo_lean_decl") or "—"
        lines.append(
            f"| `{br['closure_class_id']}` | `{br['access_model']}` | `{br['bridge_status']}` "
            f"| `{br['distance_metric']}` | `{decl}` |"
        )
    lines += [
        "",
        "## Bridge Guarantee Transfers",
        "",
        "| Transfer ID | Scope | Distance Metric | Penalty Formula | Lean Certificate |",
        "|---|---|---|---|---|",
    ]
    for tr in overlay["bridge_transfers"]:
        lines.append(
            f"| `{tr['id']}` | `{tr['transfer_scope']}` | `{tr['distance_metric']}` "
            f"| `{tr['penalty_formula']}` | `{tr['lean_decl']}` |"
        )
    lines.append("")
    return "\n".join(lines)


def render_summary_markdown(
    graph: dict[str, Any],
    assumptions_tm: dict[str, Any],
    theorems_tm: dict[str, Any],
    bridge_ov: dict[str, Any],
) -> str:
    seqs = graph.get("sequents", [])
    status_counts: dict[str, int] = defaultdict(int)
    tier_counts: dict[str, int] = defaultdict(int)
    for s in seqs:
        status_counts[s["status"]] += 1
        tier_counts[s["tier"]] += 1

    substantive_minimal = sum(
        1 for s in seqs
        if s["status"] == "proved-nonvacuous"
        and s["tier"] == "tier2-substantive"
        and s.get("currently_subset_minimal_in_R")
    )
    lines = [
        "# OpenTheory Generative Atlas Summary",
        "",
        "<!-- Generated deterministically from Lean-certified atlas/graph.json by tools/generative/views.py -->",
        "",
        "## Anti-Tautology & Progress Metrics",
        "",
        f"- **Signatures:** {len(graph.get('signatures', []))}",
        f"- **Structural Extension DAG Contexts:** {len(graph.get('contexts', []))}",
        f"- **Unified Propositions:** {len(graph.get('propositions', []))}",
        f"- **Moore-Closure Assumption Classes:** {assumptions_tm['total_closure_classes']}",
        f"- **Total Sequents:** {len(seqs)}",
        f"  - `proved-nonvacuous`: {status_counts['proved-nonvacuous']}",
        f"  - `proved-antecedent-vacuous`: {status_counts['proved-antecedent-vacuous']}",
        f"  - `proved-unwitnessed`: {status_counts['proved-unwitnessed']}",
        f"  - `proved-vacuous`: {status_counts['proved-vacuous']}",
        f"  - `disproved` (polymorphic countermodels): {status_counts['disproved']}",
        f"  - `counterexample-candidate`: {status_counts['counterexample-candidate']}",
        f"  - `unresolved` (budget-scoped): {status_counts['unresolved']}",
        f"  - `uninvestigated`: {status_counts['uninvestigated']}",
        f"  - `informal-target`: {status_counts['informal-target']}",
        f"- **Substantive Compositional Leverage (`DL-1`):** `tier2-substantive` nonvacuous minimal = {substantive_minimal} (total `tier2-substantive` = {tier_counts['tier2-substantive']}, `tier1-logical` = {tier_counts['tier1-logical']})",
        f"- **Permanently Subset-Minimal Sequents (`proved_subset_minimal = true`):** {sum(1 for s in seqs if s.get('proved_subset_minimal'))}",
        f"- **Bridge Region Classifications:** {len(bridge_ov['bridge_regions'])} (white-box={bridge_ov['summary_counts']['white_box_checkable']}, testable={bridge_ov['summary_counts']['black_box_testable']}, untestable={bridge_ov['summary_counts']['provably_untestable']}, bridge-open={bridge_ov['summary_counts']['bridge_open']})",
        f"- **Lean-Certified Bridge Transfers:** {bridge_ov['summary_counts']['certified_transfers']}",
        f"- **Lean-Certified Isolation Theorems:** {len(graph.get('isolation_theorems', []))}",
        f"- **Lean-Certified Enumeration & Soundness Theorems:** {len(graph.get('enumeration_theorems', []))}",
        "",
        "## Exact Lean-Computed Bounded Space Counts ($G_{k,b} = \\mathcal{P}_{k,b}$)",
        "",
        "| Context | Parents | Active Structures | Exact $G_{k,b}$ Counts |",
        "|---|---|---|---|",
    ]
    for ctx in graph.get("contexts", []):
        parents = ", ".join(ctx.get("parent_ids", [])) or "*(root)*"
        counts = ", ".join(f"`{k}`={v}" for k, v in sorted(ctx.get("enum_counts", {}).items()))
        lines.append(f"| `{ctx['id']}` | {parents} | {len(ctx.get('active_structs', []))} | {counts} |")
    lines.append("")
    return "\n".join(lines)


def project_all(graph: dict[str, Any], strip_tags: bool = False) -> dict[str, Any]:
    """Deterministically project all derived view objects from an in-memory `graph` dict."""
    g = strip_all_tags(graph) if strip_tags else graph
    classes_by_id, hasse_edges = compute_hasse_by_context(g)
    assumptions_tm = build_assumptions_treemap(g, classes_by_id)
    theorems_tm = build_theorems_treemap(g, classes_by_id)
    lattice_dag = build_lattice_dag(g, classes_by_id, hasse_edges)
    proof_dag = build_proof_dag(g)
    bridge_ov = build_bridge_overlay(g)
    return {
        "assumptions-treemap.json": assumptions_tm,
        "assumptions-treemap.md": render_tree_markdown("OpenTheory Assumption-Space Treemap", assumptions_tm["root"]),
        "theorems-treemap.json": theorems_tm,
        "theorems-treemap.md": render_tree_markdown("OpenTheory Theorem-Space Treemap", theorems_tm["root"]),
        "assumption-lattice-dag.json": lattice_dag,
        "proof-dag.json": proof_dag,
        "bridge-overlay.json": bridge_ov,
        "bridge-overlay.md": render_bridge_markdown(bridge_ov),
        "summary.md": render_summary_markdown(g, assumptions_tm, theorems_tm, bridge_ov),
    }


def write_views(graph_path: Path, out_dir: Path) -> None:
    graph = json.loads(graph_path.read_text(encoding="utf-8"))
    out_dir.mkdir(parents=True, exist_ok=True)
    views = project_all(graph, strip_tags=False)
    for filename, payload in views.items():
        target = out_dir / filename
        if filename.endswith(".json"):
            target.write_text(json.dumps(payload, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        else:
            target.write_text(str(payload), encoding="utf-8")


def main() -> int:
    parser = argparse.ArgumentParser(description="Project derived views from Lean-certified atlas/graph.json")
    parser.add_argument("--graph", type=Path, default=DEFAULT_GRAPH)
    parser.add_argument("--out", type=Path, default=DEFAULT_OUT_DIR)
    args = parser.parse_args()
    write_views(args.graph, args.out)
    print(f"[OK] Projected 9 derived views from {args.graph} to {args.out}")
    return 0


if __name__ == "__main__":
    sys.exit(main())

