#!/usr/bin/env python3
"""Deterministic single-source view projector for OpenTheory's generative graph.

UNTRUSTED VIEW LAYER (SPEC.md §6 & §7):
This script NEVER stamps verification statuses or axioms. It reads Lean-certified
`atlas/graph.json` and deterministically projects:
  - atlas/views/assumptions-treemap.json + .md (canonical Hasse-cover spanning tree)
  - atlas/views/theorems-treemap.json + .md (single-occurrence invariant: leaves == |sequents|,
    tagged per leaf with `view_layer: "substantive" | "audit"` for instantaneous Audit toggling)
  - atlas/views/assumption-lattice-dag.json (full Hasse covers + guarded Horn hyperedges)
  - atlas/views/proof-dag.json (sequent proof-dependency DAG)
  - atlas/views/bridge-overlay.json + .md (systematic quantitative Bridge layer projection)
  - atlas/views/frontier-brackets.json + .md (Nested Region × Mechanical Lean Target Observable
    table with Inherited Ceiling, `[L_R, U_R]` Sharp Brackets, Open Frontier, and Bridge status)
  - atlas/views/composition-recipes.json + .md (Structural composition `seq`/`par`/`scan`/`reparam`
    & task/rule preservation recipes separated strictly from logical nesting `R₂ ⊂ R₁`)
  - atlas/views/audit-view.json + .md (3-View Audit Toggle lens: `tier1-logical` helpers,
    `proved-vacuous` / `proved-antecedent-vacuous` checks, drop-one minimality countermodels,
    axioms, and `CertifyGraph` provenance)
  - atlas/views/summary.md (dashboard + anti-tautology, frontier, bracket & audit metrics)

All structural grouping and ordering is strictly tag-independent (T1-T6 / T1-T4 are
optional visual metadata only and never alter hierarchy, membership, or node counts).
"""
from __future__ import annotations

import argparse
import copy
import hashlib
import json
import sys
import tomllib
from collections import defaultdict
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[2]
_GEN_DIR = str(Path(__file__).resolve().parent)
if _GEN_DIR not in sys.path:
    sys.path.insert(0, _GEN_DIR)
import deduce  # noqa: E402

DEFAULT_GRAPH = ROOT / "atlas" / "graph.json"
DEFAULT_OUT_DIR = ROOT / "atlas" / "views"
ALLOWED_AXIOMS = ("Classical.choice", "Quot.sound", "propext")


def strip_all_tags(graph: dict[str, Any]) -> dict[str, Any]:
    """Return a deep copy of `graph` with all optional descriptive `tags` emptied."""
    g = copy.deepcopy(graph)
    for key in (
        "propositions",
        "sequents",
        "assumption_sets",
        "contexts",
        "bridge_regions",
        "bridge_transfers",
        "bridge_cards",
        "spec_claims",
        "claim_templates",
        "signatures",
        "frontiers",
        "sharp_brackets",
        "composition_recipes",
        "isolation_theorems",
        "enumeration_theorems",
    ):
        for item in g.get(key, []):
            if isinstance(item, dict) and "tags" in item:
                item["tags"] = []
    return g


def _signatures_label(graph: dict[str, Any]) -> str:
    """Deterministic tag-independent label covering single- and multi-signature graphs."""
    sigs = graph.get("signatures", [])
    if not sigs:
        return "unknown"
    if len(sigs) == 1:
        return str(sigs[0]["id"])
    return " + ".join(str(s["id"]) for s in sigs)


def conclusion_head(prop: dict[str, Any]) -> str:
    """Tag-independent formal syntactic head of a proposition AST.

    Groups native Lean propositions (`ast.kind == "native"`) by `template:<template>` when
    `ast.template` is non-null/non-empty, or `native:<head>` otherwise, while preserving exact
    Milestone 1 `pred:`/`eq:`/`all:`/`ex:` behavior.
    """
    ast = prop.get("ast", {})
    kind = ast.get("kind", "unknown")
    if kind == "native":
        tmpl = ast.get("template")
        if tmpl:
            return f"template:{tmpl}"
        head = ast.get("head")
        if head:
            return f"native:{head}"
        return "native:unknown"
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
            if cls["context_id"] != ctx_id:
                raise ValueError(
                    f"CONFLICT: closure class {cid} appears in multiple contexts ({cls['context_id']!r} vs {ctx_id!r})"
                )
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
            "label": f"OpenTheory Assumption Space ({_signatures_label(graph)})",
            "children": ctx_nodes,
        },
    }


def classify_view_layer(seq: dict[str, Any]) -> str:
    """Tag-independent 3-View Audit Toggle classifier: `"substantive"` vs `"audit"`."""
    if seq.get("tier") == "tier1-logical":
        return "audit"
    if seq.get("status") in ("proved-vacuous", "proved-antecedent-vacuous"):
        return "audit"
    return "substantive"


def _class_id_of_entry(item: Any) -> str:
    if isinstance(item, str):
        return item
    if isinstance(item, dict):
        return str(item.get("closure_class_id") or item.get("assumption_class_id") or item.get("id") or "")
    return ""


def resolve_frontiers(
    graph: dict[str, Any],
    classes_by_id: dict[str, dict[str, Any]],
) -> tuple[str, list[dict[str, Any]]]:
    """Use Lean-supplied `graph['frontiers']` when present; else derive untrusted projections cleanly."""
    props_by_id = {p["id"]: p for p in graph.get("propositions", [])}
    raw_frontiers = graph.get("frontiers")
    if isinstance(raw_frontiers, list) and raw_frontiers:
        classes_by_ctx: dict[str, list[dict[str, Any]]] = defaultdict(list)
        for cls in sorted(classes_by_id.values(), key=lambda c: (c["context_id"], c["closure_class_id"])):
            classes_by_ctx[cls["context_id"]].append(cls)

        normalized: list[dict[str, Any]] = []
        for f in raw_frontiers:
            ctx_id = str(f["context_id"])
            concl_id = str(f.get("conclusion_id") or f.get("target_id") or "")
            obs_head = str(
                f.get("observable_head")
                or f.get("observable")
                or (
                    deduce.observable_head_of_sequent({"conclusion_id": concl_id}, props_by_id)
                    if concl_id
                    else "unknown"
                )
            )
            true_ceiling = sorted({c for c in (_class_id_of_entry(x) for x in f.get("true_ceiling", [])) if c})
            false_floor = sorted({c for c in (_class_id_of_entry(x) for x in f.get("false_floor", [])) if c})
            open_frontier = sorted({c for c in (_class_id_of_entry(x) for x in f.get("open_frontier", [])) if c})

            ctx_classes = classes_by_ctx.get(ctx_id, [])
            cl_sets = {c["closure_class_id"]: frozenset(c["closure_prop_ids"]) for c in ctx_classes}
            consistent = {
                c["closure_class_id"]: c.get("consistency_status", "unknown") != "refuted-inconsistent"
                for c in ctx_classes
            }

            if "inherited_true" in f and isinstance(f["inherited_true"], list):
                inherited_true = [
                    {k: v for k, v in item.items() if k != "tags"}
                    if isinstance(item, dict)
                    else {"closure_class_id": str(item), "covered_by_ceiling_ids": [], "redundant_sequent_ids": []}
                    for item in f["inherited_true"]
                ]
            else:
                inherited_true = []
                for c in ctx_classes:
                    vid = c["closure_class_id"]
                    if not consistent.get(vid, True) or vid in true_ceiling:
                        continue
                    covering = [u for u in true_ceiling if u in cl_sets and cl_sets[u] < cl_sets[vid]]
                    if covering:
                        inherited_true.append({
                            "closure_class_id": vid,
                            "covered_by_ceiling_ids": sorted(covering),
                            "redundant_sequent_ids": [],
                        })

            if "inherited_false" in f and isinstance(f["inherited_false"], list):
                inherited_false = [
                    {k: v for k, v in item.items() if k != "tags"}
                    if isinstance(item, dict)
                    else {"closure_class_id": str(item), "refuted_by_floor_ids": [], "redundant_sequent_ids": []}
                    for item in f["inherited_false"]
                ]
            else:
                inherited_false = []
                for c in ctx_classes:
                    uid = c["closure_class_id"]
                    if not consistent.get(uid, True) or uid in false_floor:
                        continue
                    refuting = [v for v in false_floor if v in cl_sets and cl_sets[uid] < cl_sets[v]]
                    if refuting:
                        inherited_false.append({
                            "closure_class_id": uid,
                            "refuted_by_floor_ids": sorted(refuting),
                            "redundant_sequent_ids": [],
                        })

            normalized.append({
                "context_id": ctx_id,
                "conclusion_id": concl_id,
                "conclusion_pretty": str(
                    f.get("conclusion_pretty")
                    or props_by_id.get(concl_id, {}).get("pretty")
                    or concl_id
                    or obs_head
                ),
                "observable_head": obs_head,
                "true_ceiling": true_ceiling,
                "true_ceiling_sequents": dict(f.get("true_ceiling_sequents", {})),
                "inherited_true": sorted(inherited_true, key=lambda x: x["closure_class_id"]),
                "false_floor": false_floor,
                "false_floor_sequents": dict(f.get("false_floor_sequents", {})),
                "inherited_false": sorted(inherited_false, key=lambda x: x["closure_class_id"]),
                "open_frontier": open_frontier,
                "open_frontier_details": [
                    {k: v for k, v in item.items() if k != "tags"}
                    for item in f.get("open_frontier_details", [])
                    if isinstance(item, dict)
                ],
                "vacuous_classes": sorted(f.get("vacuous_classes", [])),
                "vacuous_sequents": dict(f.get("vacuous_sequents", {})),
                "inconsistent_classes": sorted(f.get("inconsistent_classes", [])),
                "certified_by_lean": bool(f.get("certified_by_lean", False)),
            })
        normalized.sort(key=lambda x: (x["context_id"], x["observable_head"], x["conclusion_id"]))
        return "lean-graph", normalized

    derived = deduce.compute_frontiers(classes_by_id, graph.get("sequents", []), props_by_id)
    return "untrusted-projection", derived


def _normalize_bound_list(raw: Any, default_class_id: str, default_kind: str) -> list[dict[str, Any]]:
    if not raw:
        return []
    items = raw if isinstance(raw, list) else [raw]
    out: list[dict[str, Any]] = []
    for item in items:
        if isinstance(item, str):
            out.append({
                "sequent_id": item,
                "conclusion_id": "",
                "bound_kind": default_kind,
                "rate_expr": item,
                "rate_order": None,
                "explicit_rate_order": False,
                "tight_with": [],
                "source_class_id": default_class_id,
                "inherited": False,
            })
        elif isinstance(item, dict):
            out.append({
                "sequent_id": str(item.get("sequent_id") or item.get("id") or ""),
                "conclusion_id": str(item.get("conclusion_id") or ""),
                "bound_kind": str(item.get("bound_kind") or default_kind),
                "rate_expr": str(item.get("rate_expr") or item.get("expr") or item.get("pretty") or item.get("sequent_id") or ""),
                "rate_order": item.get("rate_order"),
                "explicit_rate_order": bool(item.get("explicit_rate_order", bool(item.get("rate_order")))),
                "tight_with": sorted(str(x) for x in (item.get("tight_with") or []) if isinstance(x, str)),
                "source_class_id": str(item.get("source_class_id") or default_class_id),
                "inherited": bool(item.get("inherited", False)),
            })
    out.sort(key=lambda x: (x["inherited"], x["sequent_id"], x["source_class_id"]))
    return out


def resolve_sharp_brackets(
    graph: dict[str, Any],
    classes_by_id: dict[str, dict[str, Any]],
) -> tuple[str, list[dict[str, Any]]]:
    """Use Lean-supplied `graph['sharp_brackets']` when present; else derive untrusted projections cleanly."""
    props_by_id = {p["id"]: p for p in graph.get("propositions", [])}
    raw_brackets = graph.get("sharp_brackets")
    if isinstance(raw_brackets, list) and raw_brackets:
        normalized: list[dict[str, Any]] = []
        for b in raw_brackets:
            ctx_id = str(b["context_id"])
            cid = str(b.get("closure_class_id") or b.get("assumption_class_id") or "")
            obs = str(b.get("observable_head") or b.get("observable") or "unknown")
            upper = _normalize_bound_list(
                b.get("upper_bounds") if "upper_bounds" in b else b.get("upper_bound"),
                cid,
                "proved-upper-bound",
            )
            lower = _normalize_bound_list(
                b.get("lower_bounds") if "lower_bounds" in b else b.get("lower_bound"),
                cid,
                "proved-lower-bound",
            )
            status = str(b.get("bracket_status") or b.get("status") or "")
            if not status:
                if upper and lower:
                    status = "sealed" if b.get("sealed_rate") else "open-gap"
                elif upper:
                    status = "upper-only"
                elif lower:
                    status = "lower-only"
                else:
                    status = "open"
            open_seqs = [
                {k: v for k, v in item.items() if k != "tags"}
                for item in (b.get("open_sequents") or [])
                if isinstance(item, dict)
            ]
            normalized.append({
                "context_id": ctx_id,
                "closure_class_id": cid,
                "observable_head": obs,
                "bracket_status": status,
                "sealed_rate": b.get("sealed_rate"),
                "upper_bounds": upper,
                "lower_bounds": lower,
                "open_sequents": sorted(open_seqs, key=lambda x: str(x.get("sequent_id", ""))),
                "certified_by_lean": bool(b.get("certified_by_lean", False)),
            })
        normalized.sort(key=lambda x: (x["context_id"], x["observable_head"], x["closure_class_id"]))
        return "lean-graph", normalized

    derived = deduce.compute_sharp_brackets(classes_by_id, graph.get("sequents", []), props_by_id)
    return "untrusted-projection", derived


def _frontier_role_lookup(frontiers: list[dict[str, Any]]) -> dict[tuple[str, str, str], str]:
    """Map `(context_id, conclusion_id, closure_class_id)` -> frontier role."""
    roles: dict[tuple[str, str, str], str] = {}
    for f in frontiers:
        ctx_id = f["context_id"]
        concl_id = f["conclusion_id"]
        if not concl_id:
            continue
        for cid in f.get("true_ceiling", []):
            roles[(ctx_id, concl_id, cid)] = "true-ceiling"
        for item in f.get("inherited_true", []):
            roles[(ctx_id, concl_id, item["closure_class_id"])] = "inherited-true"
        for cid in f.get("false_floor", []):
            roles[(ctx_id, concl_id, cid)] = "false-floor"
        for item in f.get("inherited_false", []):
            roles[(ctx_id, concl_id, item["closure_class_id"])] = "inherited-false"
        for cid in f.get("open_frontier", []):
            roles.setdefault((ctx_id, concl_id, cid), "open-frontier")
        for cid in f.get("vacuous_classes", []):
            roles.setdefault((ctx_id, concl_id, cid), "vacuous-audit")
    return roles


def build_theorems_treemap(
    graph: dict[str, Any],
    classes_by_id: dict[str, dict[str, Any]],
    frontiers: list[dict[str, Any]] | None = None,
) -> dict[str, Any]:
    """Project canonical single-occurrence Theorem-Space Treemap.

    Hierarchy: root -> Context -> Closure Class (Hasse tree) -> Conclusion Head -> Sequent Card.
    Invariants:
      - total leaf count == len(graph['sequents']), strictly tag-independent!
      - every leaf is tagged with `view_layer: "substantive" | "audit"` and `frontier_role`
        so UIs and Markdown views can toggle Audit ON/OFF instantaneously!
    """
    if frontiers is None:
        _, frontiers = resolve_frontiers(graph, classes_by_id)
    role_map = _frontier_role_lookup(frontiers)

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

    toggle_counts = {
        "substantive_leaves": 0,
        "audit_leaves": 0,
        "true_ceiling_leaves": 0,
        "inherited_true_leaves": 0,
        "false_floor_leaves": 0,
        "open_frontier_leaves": 0,
        "vacuous_audit_leaves": 0,
    }

    def make_sequent_leaf(seq: dict[str, Any], cid: str) -> dict[str, Any]:
        concl = props_by_id.get(seq["conclusion_id"], {})
        prem_pretty = [props_by_id[p]["pretty"] for p in seq["premise_ids"] if p in props_by_id]
        label = f"{', '.join(prem_pretty) if prem_pretty else '∅'} ⊢ {concl.get('pretty', seq['conclusion_id'])}"
        view_layer = classify_view_layer(seq)
        if seq["status"] in ("proved-vacuous", "proved-antecedent-vacuous"):
            frontier_role = "vacuous-audit"
        else:
            frontier_role = role_map.get(
                (seq["context_id"], seq["conclusion_id"], cid),
                "true-ceiling" if seq["status"] == "proved-nonvacuous" else (
                    "false-floor" if seq["status"] == "disproved" else "open-frontier"
                ),
            )
        if view_layer == "substantive":
            toggle_counts["substantive_leaves"] += 1
        else:
            toggle_counts["audit_leaves"] += 1
        role_key = f"{frontier_role.replace('-', '_')}_leaves"
        if role_key in toggle_counts:
            toggle_counts[role_key] += 1

        return {
            "id": f"seq:{seq['id']}",
            "kind": "sequent_leaf",
            "sequent_id": seq["id"],
            "label": label,
            "status": seq["status"],
            "tier": seq["tier"],
            "view_layer": view_layer,
            "frontier_role": frontier_role,
            "observable_head": deduce.observable_head_of_sequent(seq, props_by_id),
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
            leaves = [make_sequent_leaf(s, cid) for s in head_groups[head]]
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
        "audit_toggle_summary": toggle_counts,
        "root": {
            "id": "root:theorems",
            "kind": "root",
            "label": f"OpenTheory Theorem Space ({_signatures_label(graph)})",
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
                req = seq.get("req_typeclasses")
            if req is None:
                req = ctxs.get(seq["context_id"], {}).get("active_structs", [])
            edge: dict[str, Any] = {
                "sequent_id": seq["id"],
                "context_id": seq["context_id"],
                "req_structs": req,
                "premise_ids": seq["premise_ids"],
                "conclusion_id": seq["conclusion_id"],
                "status": seq["status"],
                "tier": seq["tier"],
                "certified_by_lean": bool((seq.get("proof") or {}).get("certified_by_lean", False)),
            }
            if "req_typeclasses" in seq or seq.get("signature_id") == "sig_native_ml":
                edge["req_typeclasses"] = list(
                    seq.get("req_typeclasses")
                    if seq.get("req_typeclasses") is not None
                    else req
                )
            if "is_conditional" in seq:
                edge["is_conditional"] = bool(seq["is_conditional"])
            hyperedges.append(edge)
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
            node: dict[str, Any] = {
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
            }
            if proof.get("kind") == "native-composed" and "steps" in proof:
                node["steps"] = proof["steps"]
            nodes.append(node)
        for dep in proof.get("used_sequent_ids", []):
            edges.append({"from_sequent_id": dep, "to_sequent_id": seq["id"]})
    return {
        "schema_version": "1.0",
        "kind": "proof-dag",
        "nodes": nodes,
        "edges": sorted(edges, key=lambda e: (e["from_sequent_id"], e["to_sequent_id"])),
    }


def build_bridge_overlay(graph: dict[str, Any]) -> dict[str, Any]:
    """Project Systematic Quantitative Bridge Layer (`bridge_regions`, `bridge_transfers`, `bridge_cards`, `spec_claims`)."""
    regions = [
        {k: v for k, v in b.items() if k != "tags"}
        for b in sorted(
            graph.get("bridge_regions", []),
            key=lambda b: (b["closure_class_id"], b["access_model"], b.get("distance_metric", "")),
        )
    ]
    transfers = [
        {k: v for k, v in t.items() if k != "tags"}
        for t in sorted(graph.get("bridge_transfers", []), key=lambda t: t["id"])
    ]
    bridge_cards = [
        {k: v for k, v in c.items() if k != "tags"}
        for c in sorted(graph.get("bridge_cards", []), key=lambda c: c["id"])
    ]
    spec_claims = [
        {k: v for k, v in sc.items() if k != "tags"}
        for sc in sorted(graph.get("spec_claims", []), key=lambda sc: sc["id"])
    ]
    return {
        "schema_version": "1.0",
        "kind": "bridge-overlay",
        "bridge_regions": regions,
        "bridge_transfers": transfers,
        "bridge_cards": bridge_cards,
        "spec_claims": spec_claims,
        "summary_counts": {
            "white_box_checkable": sum(1 for b in regions if b["bridge_status"] == "white-box-checkable"),
            "black_box_testable": sum(1 for b in regions if b["bridge_status"] == "black-box-testable"),
            "provably_untestable": sum(1 for b in regions if b["bridge_status"] == "provably-untestable"),
            "bridge_open": sum(1 for b in regions if b["bridge_status"] == "bridge-open"),
            "certified_transfers": sum(1 for t in transfers if t.get("certified_by_lean")),
            "certified_bridge_cards": sum(1 for c in bridge_cards if c.get("certified_by_lean")),
            "certified_spec_claims": sum(1 for sc in spec_claims if sc.get("certified_by_lean")),
        },
    }


def _md_cell(text: Any, max_len: int = 96) -> str:
    s = " ".join(str(text).replace("|", "\\|").split())
    if len(s) > max_len:
        return s[: max_len - 1] + "…"
    return s


def _class_short_id(class_id: str, length: int = 6) -> str:
    tail = str(class_id).rsplit(":", 1)[-1]
    return tail[-length:] if len(tail) > length else tail


def _build_short_class_ids(class_ids: set[str], min_len: int = 6) -> dict[str, str]:
    """Assign deterministic concise class ID tags (6 chars by default, widening only on collision)."""
    if not class_ids:
        return {}
    tails = {cid: str(cid).rsplit(":", 1)[-1] for cid in class_ids}
    max_tail = max((len(t) for t in tails.values()), default=min_len)
    for length in range(min_len, max(min_len, max_tail) + 1):
        cand = {cid: (t[-length:] if len(t) > length else t) for cid, t in tails.items()}
        if len(set(cand.values())) == len(cand):
            return cand
    return {cid: str(cid) for cid in class_ids}


def _md_region_cell(
    label: Any,
    class_id: str,
    short_ids: dict[str, str],
    max_len: int = 56,
    force_tag: bool = False,
) -> str:
    s = " ".join(str(label).replace("|", "\\|").split())
    short_id = short_ids.get(class_id) or _class_short_id(class_id)
    tag = f" [{short_id}]"
    if len(s) <= max_len and not force_tag:
        return s
    if len(s) + len(tag) <= max_len:
        return s + tag
    keep = max(1, max_len - len(tag) - 1)
    return s[:keep].rstrip() + "…" + tag


def _region_label(cls: dict[str, Any], props_by_id: dict[str, dict[str, Any]]) -> str:
    rep_pretty = [props_by_id[pid]["pretty"] for pid in cls["representative_prop_ids"] if pid in props_by_id]
    return " ∧ ".join(rep_pretty) if rep_pretty else "⊤ (empty assumptions)"


def build_frontier_brackets(
    graph: dict[str, Any],
    classes_by_id: dict[str, dict[str, Any]],
    frontiers: list[dict[str, Any]],
    frontiers_source: str,
    sharp_brackets: list[dict[str, Any]],
    brackets_source: str,
) -> dict[str, Any]:
    """Project Nested Region × Mechanical Lean Target Observable frontier & `[L_R, U_R]` bracket view."""
    props_by_id = {p["id"]: p for p in graph.get("propositions", [])}
    bridge_by_class: dict[str, list[dict[str, Any]]] = defaultdict(list)
    for br in graph.get("bridge_regions", []):
        bridge_by_class[br["closure_class_id"]].append({
            "access_model": br["access_model"],
            "bridge_status": br["bridge_status"],
            "distance_metric": br.get("distance_metric", "unspecified"),
        })
    for cid in bridge_by_class:
        bridge_by_class[cid].sort(key=lambda x: (x["access_model"], x["bridge_status"], x["distance_metric"]))

    brackets_by_key: dict[tuple[str, str, str], dict[str, Any]] = {}
    obs_by_ctx_class: dict[tuple[str, str], set[str]] = defaultdict(set)
    for b in sharp_brackets:
        key = (b["context_id"], b["closure_class_id"], b["observable_head"])
        brackets_by_key[key] = b
        obs_by_ctx_class[(b["context_id"], b["closure_class_id"])].add(b["observable_head"])

    frontiers_by_ctx_obs: dict[tuple[str, str], list[dict[str, Any]]] = defaultdict(list)
    for f in frontiers:
        ctx_id = f["context_id"]
        obs = f["observable_head"]
        frontiers_by_ctx_obs[(ctx_id, obs)].append(f)
        for cid in f.get("true_ceiling", []):
            obs_by_ctx_class[(ctx_id, cid)].add(obs)
        for item in f.get("inherited_true", []):
            obs_by_ctx_class[(ctx_id, item["closure_class_id"])].add(obs)
        for cid in f.get("false_floor", []):
            obs_by_ctx_class[(ctx_id, cid)].add(obs)
        for cid in f.get("open_frontier", []):
            obs_by_ctx_class[(ctx_id, cid)].add(obs)

    children_by_parent: dict[tuple[str, str | None], list[dict[str, Any]]] = defaultdict(list)
    for cls in sorted(classes_by_id.values(), key=lambda c: c["closure_class_id"]):
        children_by_parent[(cls["context_id"], cls["canonical_tree_parent"])].append(cls)

    # Walk closure classes in canonical Hasse DFS nesting order per context
    ordered_regions: list[tuple[dict[str, Any], int]] = []

    def dfs_regions(ctx_id: str, parent_id: str | None, depth: int) -> None:
        for cls in children_by_parent.get((ctx_id, parent_id), []):
            ordered_regions.append((cls, depth))
            dfs_regions(ctx_id, cls["closure_class_id"], depth + 1)

    for ctx in sorted(graph.get("contexts", []), key=lambda c: c["id"]):
        dfs_regions(ctx["id"], None, 0)

    matrix_rows: list[dict[str, Any]] = []
    for cls, depth in ordered_regions:
        ctx_id = cls["context_id"]
        cid = cls["closure_class_id"]
        rlabel = _region_label(cls, props_by_id)
        obs_heads = sorted(obs_by_ctx_class.get((ctx_id, cid), set()))
        for obs in obs_heads:
            b = brackets_by_key.get((ctx_id, cid, obs))
            f_list = frontiers_by_ctx_obs.get((ctx_id, obs), [])

            ceiling_items: list[dict[str, Any]] = []
            open_items: list[dict[str, Any]] = []
            has_direct_ceiling = False
            has_inherited_ceiling = False
            has_false_floor = False
            has_inherited_false = False

            for f in f_list:
                concl_pretty = f["conclusion_pretty"]
                if cid in f.get("true_ceiling", []):
                    has_direct_ceiling = True
                    for sid in f.get("true_ceiling_sequents", {}).get(cid, [f["conclusion_id"]]):
                        ceiling_items.append({
                            "source_class_id": cid,
                            "sequent_id": sid,
                            "label": concl_pretty,
                            "inherited": False,
                        })
                for inh in f.get("inherited_true", []):
                    if inh["closure_class_id"] == cid:
                        has_inherited_ceiling = True
                        for src in inh.get("covered_by_ceiling_ids", []):
                            ceiling_items.append({
                                "source_class_id": src,
                                "sequent_id": (f.get("true_ceiling_sequents", {}).get(src) or [f["conclusion_id"]])[0],
                                "label": concl_pretty,
                                "inherited": True,
                            })
                if cid in f.get("false_floor", []):
                    has_false_floor = True
                if any(x["closure_class_id"] == cid for x in f.get("inherited_false", [])):
                    has_inherited_false = True
                if cid in f.get("open_frontier", []):
                    det = next(
                        (d for d in f.get("open_frontier_details", []) if d["closure_class_id"] == cid),
                        {"reasons": ["open-boundary"], "sequent_ids": []},
                    )
                    open_items.append({
                        "conclusion_id": f["conclusion_id"],
                        "label": concl_pretty,
                        "reasons": list(det.get("reasons", [])),
                        "sequent_ids": list(det.get("sequent_ids", [])),
                    })

            ceiling_items.sort(key=lambda x: (x["inherited"], x["source_class_id"], x["sequent_id"], x["label"]))
            open_items.sort(key=lambda x: (x["conclusion_id"], x["label"]))

            if has_direct_ceiling:
                ceiling_status = "direct-ceiling"
            elif has_inherited_ceiling:
                ceiling_status = "inherited-ceiling"
            elif has_false_floor:
                ceiling_status = "false-floor"
            elif has_inherited_false:
                ceiling_status = "inherited-false"
            elif open_items:
                ceiling_status = "open-frontier"
            else:
                ceiling_status = "none"

            if b is not None:
                upper_b = b["upper_bounds"]
                lower_b = b["lower_bounds"]
                upper_sum = upper_b[0]["rate_expr"] if upper_b else "∞ (none)"
                lower_sum = lower_b[0]["rate_expr"] if lower_b else "0 (none)"
                bracket_summary = {
                    "has_bracket": True,
                    "bracket_status": b["bracket_status"],
                    "sealed_rate": b.get("sealed_rate"),
                    "lower_bound_count": len(lower_b),
                    "upper_bound_count": len(upper_b),
                    "lower_summary": lower_sum,
                    "upper_summary": upper_sum,
                    "certified_by_lean": bool(b.get("certified_by_lean", False)),
                }
            else:
                bracket_summary = {
                    "has_bracket": False,
                    "bracket_status": "open" if open_items else "none",
                    "sealed_rate": None,
                    "lower_bound_count": 0,
                    "upper_bound_count": 0,
                    "lower_summary": "0 (none)",
                    "upper_summary": "∞ (none)",
                    "certified_by_lean": False,
                }

            matrix_rows.append({
                "context_id": ctx_id,
                "closure_class_id": cid,
                "canonical_tree_parent": cls.get("canonical_tree_parent"),
                "nesting_depth": depth,
                "region_label": rlabel,
                "consistency_status": cls["consistency_status"],
                "observable_head": obs,
                "ceiling_status": ceiling_status,
                "inherited_ceiling": ceiling_items,
                "sharp_bracket": bracket_summary,
                "open_frontier": open_items,
                "bridge_status": bridge_by_class.get(cid, []),
            })

    bracket_counts: dict[str, int] = defaultdict(int)
    for b in sharp_brackets:
        bracket_counts[b["bracket_status"]] += 1

    collapsed_audit_count = sum(
        1 for s in graph.get("sequents", []) if classify_view_layer(s) == "audit"
    )
    total_inherited_compressed = sum(len(f.get("inherited_true", [])) for f in frontiers)

    enriched_brackets = []
    for b in sharp_brackets:
        cls = classes_by_id.get(b["closure_class_id"])
        eb = dict(b)
        eb["region_label"] = _region_label(cls, props_by_id) if cls else b["closure_class_id"]
        eb["bridge_status"] = bridge_by_class.get(b["closure_class_id"], [])
        enriched_brackets.append(eb)

    return {
        "schema_version": "1.0",
        "kind": "frontier-brackets",
        "source_graph_schema": graph.get("schema_version", "1.0"),
        "frontiers_source": frontiers_source,
        "brackets_source": brackets_source,
        "summary_counts": {
            "total_frontiers": len(frontiers),
            "total_brackets": len(sharp_brackets),
            "sealed_brackets": bracket_counts["sealed"],
            "open_gap_brackets": bracket_counts["open-gap"],
            "upper_only_brackets": bracket_counts["upper-only"],
            "lower_only_brackets": bracket_counts["lower-only"],
            "open_brackets": bracket_counts["open"],
            "total_true_ceiling_entries": sum(len(f.get("true_ceiling", [])) for f in frontiers),
            "total_inherited_compressed_entries": total_inherited_compressed,
            "total_false_floor_entries": sum(len(f.get("false_floor", [])) for f in frontiers),
            "total_open_frontier_entries": sum(len(f.get("open_frontier", [])) for f in frontiers),
            "collapsed_audit_sequents": collapsed_audit_count,
        },
        "frontiers": frontiers,
        "sharp_brackets": enriched_brackets,
        "matrix_rows": matrix_rows,
    }


def render_frontier_brackets_markdown(fb: dict[str, Any]) -> str:
    sc = fb["summary_counts"]
    lines = [
        "# OpenTheory Frontier Compression & `[L_R, U_R]` Sharp-Rate Brackets",
        "",
        "<!-- Generated deterministically from atlas/graph.json by tools/generative/views.py -->",
        "",
        "## Substantive Frontier Summary (Audit Toggle: OFF)",
        "",
        f"- **Frontiers Source:** `{fb['frontiers_source']}` · **Brackets Source:** `{fb['brackets_source']}`",
        f"- **Top-Down Frontiers:** {sc['total_frontiers']} targets (`true_ceiling`={sc['total_true_ceiling_entries']}, collapsed `inherited_true`={sc['total_inherited_compressed_entries']}, `false_floor`={sc['total_false_floor_entries']}, `open_frontier`={sc['total_open_frontier_entries']})",
        f"- **`[L_R, U_R]` Sharp Brackets:** {sc['total_brackets']} cells (`sealed`={sc['sealed_brackets']}, `open-gap`={sc['open_gap_brackets']}, `upper-only`={sc['upper_only_brackets']}, `lower-only`={sc['lower_only_brackets']}, `open`={sc['open_brackets']})",
        f"- **Collapsed Audit Items (`tier1-logical` & vacuity checks):** {sc['collapsed_audit_sequents']} *(see `audit-view.md` for full Audit Toggle view)*",
        "",
        "## Nested Region × Mechanical Lean Target Observable Matrix",
        "",
        "| Context | Nested Region | Mechanical Observable | Inherited Ceiling | `[L_R, U_R]` Sharp Bracket | Open Frontier | Bridge |",
        "|---|---|---|---|---|---|---|",
    ]
    all_row_cids = {row["closure_class_id"] for row in fb["matrix_rows"]}
    row_short_ids = _build_short_class_ids(all_row_cids)
    row_cids_by_ctx_label: dict[tuple[str, str], set[str]] = defaultdict(set)
    for row in fb["matrix_rows"]:
        norm_lbl = " ".join(str(row["region_label"]).replace("|", "\\|").split())
        row_cids_by_ctx_label[(row["context_id"], norm_lbl)].add(row["closure_class_id"])

    for row in fb["matrix_rows"]:
        indent = "↳ " * min(row["nesting_depth"], 4)
        norm_lbl = " ".join(str(row["region_label"]).replace("|", "\\|").split())
        force_tag = len(row_cids_by_ctx_label[(row["context_id"], norm_lbl)]) > 1
        region_cell = (
            f"{indent}{_md_region_cell(row['region_label'], row['closure_class_id'], row_short_ids, max_len=56, force_tag=force_tag)}"
        )
        obs_cell = f"`{row['observable_head']}`"

        ceil_items = row["inherited_ceiling"]
        if ceil_items:
            direct_cnt = sum(1 for c in ceil_items if not c["inherited"])
            inh_cnt = sum(1 for c in ceil_items if c["inherited"])
            parts = []
            if direct_cnt:
                parts.append(f"direct ({direct_cnt})")
            if inh_cnt:
                srcs = sorted({c["source_class_id"][-8:] for c in ceil_items if c["inherited"]})
                parts.append(f"inherited ({inh_cnt} from {', '.join(srcs[:2])})")
            ceil_cell = "; ".join(parts)
        else:
            ceil_cell = f"`{row['ceiling_status']}`"

        sb = row["sharp_bracket"]
        has_bracket = bool(sb.get("has_bracket", False))
        if sb["bracket_status"] == "sealed":
            br_cell = f"**sealed** `{_md_cell(sb['sealed_rate'] or 'tight', 40)}` (L={sb['lower_bound_count']}, U={sb['upper_bound_count']})"
        elif sb["bracket_status"] == "open-gap":
            br_cell = f"`open-gap` (L={sb['lower_bound_count']}, U={sb['upper_bound_count']})"
        elif sb["bracket_status"] == "upper-only":
            br_cell = f"`upper-only` (U={sb['upper_bound_count']})"
        elif sb["bracket_status"] == "lower-only":
            br_cell = f"`lower-only` (L={sb['lower_bound_count']})"
        elif has_bracket or row["open_frontier"]:
            br_cell = "`open`"
        else:
            br_cell = "—"

        open_list = row["open_frontier"]
        if open_list:
            open_cell = f"{len(open_list)} open ({_md_cell(open_list[0]['label'], 42)})"
        else:
            open_cell = "—"

        br_statuses = row["bridge_status"]
        if br_statuses:
            bridge_cell = ", ".join(f"`{b['bridge_status']}` ({b['access_model']})" for b in br_statuses[:2])
        else:
            bridge_cell = "`bridge-open`"

        lines.append(
            f"| `{row['context_id']}` | {region_cell} | {obs_cell} | {ceil_cell} | {br_cell} | {open_cell} | {bridge_cell} |"
        )

    lines += [
        "",
        "## Top-Down Frontier Compression Summary",
        "",
        "| Context | Mechanical Observable | Target Claim | True Ceiling | Inherited (Collapsed) | False Floor | Open Frontier |",
        "|---|---|---|---|---|---|---|",
    ]
    for f in fb["frontiers"]:
        tc = ", ".join(f"`{c[-8:]}`" for c in f["true_ceiling"]) or "—"
        inh = str(len(f.get("inherited_true", [])))
        ff = ", ".join(f"`{c[-8:]}`" for c in f["false_floor"]) or "—"
        op = str(len(f.get("open_frontier", [])))
        lines.append(
            f"| `{f['context_id']}` | `{f['observable_head']}` | {_md_cell(f['conclusion_pretty'], 58)} | {tc} | {inh} | {ff} | {op} |"
        )
    lines.append("")
    return "\n".join(lines)


def _infer_combinators_and_axis(
    seq: dict[str, Any],
    props_by_id: dict[str, dict[str, Any]],
) -> tuple[str, list[str]]:
    """Deterministically infer `(composition_axis, combinators)` strictly from formal fields (ZERO tags!)."""
    proof = seq.get("proof") or {}
    rule_id = str(proof.get("rule_id") or "")
    lean_decl = str(proof.get("lean_decl") or "")
    used_libs = [str(x) for x in proof.get("used_library_decls", [])]
    steps = proof.get("steps") or []
    concl = props_by_id.get(seq.get("conclusion_id", ""), {})
    concl_ast = concl.get("ast") or {}
    concl_head = str(concl_ast.get("head") or concl_ast.get("pred_name") or "")
    concl_pretty = str(concl.get("pretty") or "")
    combined_symbols = " ".join([rule_id, lean_decl, concl_head] + used_libs)

    combinators: list[str] = []
    if any(tok in combined_symbols for tok in ("Grammar.Arch.seq", "Arch.seq", "transformerStackLip", "mlp", "MLP", "fourier_mlp", "numParams_append", "arch_numParams")):
        combinators.append("seq")
    if any(tok in combined_symbols for tok in ("Grammar.Arch.par", "Arch.par", "fork", "residual")):
        combinators.append("par")
    if any(tok in combined_symbols for tok in ("Grammar.Arch.scan", "Arch.scan", "Recurrent", "StateSpace", "trajectory")):
        combinators.append("scan")
    if any(tok in combined_symbols for tok in ("Grammar.Arch.reparam", "Arch.reparam", "ParamMap", "tie", "gauge_equivariance")):
        combinators.append("reparam")
    if any(tok in combined_symbols for tok in ("LipschitzWith.comp", "Continuous.comp", "ruleLipComp", "ruleContComp", "ruleCostComp", "compXYZ")):
        combinators.append("comp")
    if any(tok in combined_symbols for tok in ("measure_union_le", "ruleProbUnion", "coupled_union")):
        combinators.append("union")
    if any(tok in combined_symbols for tok in ("klDiv_comp", "klDiv_map", "Kernel.comp", "isProbabilityMeasure_law")):
        combinators.append("kernel-comp")
    if any(tok in combined_symbols for tok in ("Holds.near", "near_lipschitz", "near_risk_transfer", "dataset_tv_transfer")):
        combinators.append("product-coupling")
    if proof.get("kind") == "native-composed" or len(steps) >= 2 or len(proof.get("used_sequent_ids", [])) >= 1:
        combinators.append("chain")

    if any(c in combinators for c in ("seq", "par", "scan", "reparam")):
        axis = "architecture"
    elif "product-coupling" in combinators or str(seq.get("claim_template") or "").startswith("bridge_"):
        axis = "bridge-transfer"
    elif "comp" in combinators or "compXYZ" in concl_pretty:
        axis = "task-function"
    elif any(c in combinators for c in ("union", "kernel-comp")):
        axis = "probability-sampling"
    else:
        axis = "derivation-dag"

    return axis, sorted(set(combinators)) if combinators else ["chain"]


def _is_compositional_sequent(seq: dict[str, Any], props_by_id: dict[str, dict[str, Any]]) -> bool:
    if seq.get("status") != "proved-nonvacuous":
        return False
    proof = seq.get("proof") or {}
    if proof.get("kind") == "native-composed":
        return True
    if len(proof.get("steps") or []) >= 2 or len(proof.get("composed_step_decls") or []) >= 2:
        return True
    if len(proof.get("used_sequent_ids") or []) >= 1:
        return True
    rule_id = str(proof.get("rule_id") or "")
    lean_decl = str(proof.get("lean_decl") or "")
    if any(
        tok in f"{rule_id} {lean_decl}"
        for tok in (
            "Comp", "comp", "Union", "union", "Arch", "arch", "transformerStack",
            "fourier_mlp", "gauge_equivariance", "near_", "Holds.near", "coupled_union",
            "dataset_tv_transfer", "klDiv_comp", "klDiv_map",
        )
    ):
        return True
    return len(seq.get("premise_ids", [])) >= 2 and seq.get("tier") == "tier2-substantive"


def build_composition_recipes(
    graph: dict[str, Any],
    classes_by_id: dict[str, dict[str, Any]],
    hasse_edges: list[dict[str, Any]],
) -> dict[str, Any]:
    """Separate structural composition (`seq`/`par`/`scan`/`reparam` + preservation rules) from logical nesting (`R₂ ⊂ R₁`)."""
    props_by_id = {p["id"]: p for p in graph.get("propositions", [])}
    ctxs_by_id = {c["id"]: c for c in graph.get("contexts", [])}

    raw_recipes = graph.get("composition_recipes")
    recipes: list[dict[str, Any]] = []
    if isinstance(raw_recipes, list) and raw_recipes:
        recipes_source = "lean-graph"
        for idx, r in enumerate(raw_recipes):
            ctx_id = str(r.get("context_id") or "")
            req_tcs = sorted(set(r.get("req_typeclasses") or r.get("req_structs") or []))
            side_conds = sorted(str(x) for x in (r.get("side_conditions") or []) if isinstance(x, str) and x.strip())
            combs = sorted(set(r.get("combinators") or ["chain"]))
            recipes.append({
                "recipe_id": str(r.get("recipe_id") or r.get("id") or f"lean_recipe_{idx}"),
                "sequent_id": r.get("sequent_id"),
                "context_id": ctx_id,
                "closure_class_id": r.get("closure_class_id"),
                "composition_axis": str(r.get("composition_axis") or r.get("kind") or "architecture"),
                "combinators": combs,
                "atomic_inputs": [
                    {k: v for k, v in inp.items() if k != "tags"} if isinstance(inp, dict)
                    else {"prop_id": str(inp), "pretty": props_by_id.get(str(inp), {}).get("pretty", str(inp))}
                    for inp in r.get("atomic_inputs", r.get("premise_ids", []))
                ],
                "composed_output": (
                    {k: v for k, v in r["composed_output"].items() if k != "tags"}
                    if isinstance(r.get("composed_output"), dict)
                    else {
                        "prop_id": str(r.get("conclusion_id") or ""),
                        "pretty": props_by_id.get(str(r.get("conclusion_id") or ""), {}).get("pretty", str(r.get("conclusion_id") or "")),
                    }
                ),
                "preservation_steps": [
                    {k: v for k, v in st.items() if k != "tags"}
                    for st in r.get("preservation_steps", r.get("steps", []))
                    if isinstance(st, dict)
                ],
                "req_typeclasses": req_tcs,
                "side_conditions": side_conds,
                "lean_anchors": sorted(set(r.get("lean_anchors") or ([r["lean_decl"]] if r.get("lean_decl") else []))),
                "backing_sequent_certified": bool(r.get("certified_by_lean", False)),
                "certified_by_lean": bool(r.get("certified_by_lean", False)),
            })
    else:
        recipes_source = "derived-from-sequents"
        for seq in sorted(graph.get("sequents", []), key=lambda s: s["id"]):
            if not _is_compositional_sequent(seq, props_by_id):
                continue
            proof = seq.get("proof") or {}
            axis, combinators = _infer_combinators_and_axis(seq, props_by_id)
            req_tcs = sorted(set(seq.get("req_typeclasses") or seq.get("req_structs") or []))
            side_conds = sorted(
                str(x) for x in (seq.get("side_conditions") or []) if isinstance(x, str) and x.strip()
            )
            steps_raw = proof.get("steps") or []
            pres_steps: list[dict[str, Any]] = []
            if steps_raw:
                for i, st in enumerate(steps_raw):
                    pres_steps.append({
                        "step_idx": i,
                        "rule_id": str(st.get("rule_id") or st.get("lean_decl") or f"step_{i}"),
                        "lean_decl": str(st.get("lean_decl") or ""),
                        "req_typeclasses": sorted(set(st.get("req_typeclasses") or [])),
                    })
            elif proof.get("composed_step_decls"):
                for i, decl in enumerate(proof["composed_step_decls"]):
                    pres_steps.append({
                        "step_idx": i,
                        "rule_id": str(decl),
                        "lean_decl": str(decl),
                        "req_typeclasses": req_tcs,
                    })
            else:
                pres_steps.append({
                    "step_idx": 0,
                    "rule_id": str(proof.get("rule_id") or seq["id"]),
                    "lean_decl": str(proof.get("lean_decl") or ""),
                    "req_typeclasses": req_tcs,
                })

            anchors: set[str] = set()
            if proof.get("lean_decl"):
                anchors.add(str(proof["lean_decl"]))
            for st in pres_steps:
                if st["lean_decl"]:
                    anchors.add(st["lean_decl"])
            for dep in proof.get("used_sequent_ids", []):
                anchors.add(f"sequent:{dep}")

            rkey = f"{seq['context_id']}|{seq['id']}|{','.join(combinators)}"
            rid = f"crecipe:{hashlib.sha256(rkey.encode('utf-8')).hexdigest()[:16]}"
            concl = props_by_id.get(seq["conclusion_id"], {})
            recipes.append({
                "recipe_id": rid,
                "sequent_id": seq["id"],
                "context_id": seq["context_id"],
                "closure_class_id": seq.get("closure_class_id"),
                "composition_axis": axis,
                "combinators": combinators,
                "atomic_inputs": [
                    {"prop_id": pid, "pretty": props_by_id.get(pid, {}).get("pretty", pid)}
                    for pid in seq.get("premise_ids", [])
                ],
                "composed_output": {
                    "prop_id": seq["conclusion_id"],
                    "pretty": concl.get("pretty", seq["conclusion_id"]),
                },
                "preservation_steps": pres_steps,
                "req_typeclasses": req_tcs,
                "side_conditions": side_conds,
                "lean_anchors": sorted(anchors),
                "backing_sequent_certified": bool(proof.get("certified_by_lean", False)),
                # Zero-Python TCB: Python-synthesized recipes NEVER stamp certified_by_lean=True!
                "certified_by_lean": False,
            })

    recipes.sort(key=lambda r: (r["composition_axis"], r["context_id"], r["recipe_id"]))

    # Closed combinator reference catalog (strictly separate from logical nesting R₂ ⊂ R₁)
    combinator_specs = [
        ("seq", "Models.Grammar.Arch.seq", "Sequential layer/block composition (f₂ ∘ f₁ with concatenated parameter ABI `ps ++ qs`)"),
        ("par", "Models.Grammar.Arch.par", "Parallel branch/residual composition (`par`, `fork`, `residual`)"),
        ("scan", "Models.Grammar.Arch.scan", "Fixed-horizon unrolled recurrence / trajectory scan"),
        ("reparam", "Models.Grammar.Arch.reparam", "Closed parameter reindexing / weight tying / gauge reindexing (`ParamMap`)"),
        ("comp", "Function.comp", "Task / map functional composition (`g ∘ f` preserving Lipschitz, continuity, measurability, subadditive cost)"),
        ("union", "MeasureTheory.measure_union_le", "Shared-measure failure event union composition (`δ₁ + δ₂`)"),
        ("kernel-comp", "ProbabilityTheory.Kernel.comp", "Markov kernel / pushforward data-processing composition (`klDiv` / `dataLaw`)"),
        ("product-coupling", "OpenTheory.Bridge.Holds.near", "Quantitative Near-ball & coupled localization-plus-training transfer composition"),
    ]
    recipes_by_comb: dict[str, list[str]] = defaultdict(list)
    for r in recipes:
        for c in r["combinators"]:
            recipes_by_comb[c].append(r["recipe_id"])

    combinator_catalog = [
        {
            "combinator": name,
            "lean_anchor": anchor,
            "description": desc,
            "recipe_count": len(recipes_by_comb.get(name, [])),
            "recipe_ids": sorted(recipes_by_comb.get(name, [])),
        }
        for name, anchor, desc in combinator_specs
    ]

    # Logical nesting edges R₂ ⊂ R₁ (strictly separate from structural composition!)
    logical_nesting_edges: list[dict[str, Any]] = []
    for edge in hasse_edges:
        parent_cls = classes_by_id.get(edge["parent_class_id"])
        child_cls = classes_by_id.get(edge["child_class_id"])
        if parent_cls is None or child_cls is None:
            continue
        added = sorted(set(child_cls["closure_prop_ids"]) - set(parent_cls["closure_prop_ids"]))
        logical_nesting_edges.append({
            "context_id": edge["context_id"],
            "outer_region_id": edge["parent_class_id"],
            "inner_region_id": edge["child_class_id"],
            "outer_label": _region_label(parent_cls, props_by_id),
            "inner_label": _region_label(child_cls, props_by_id),
            "added_closure_prop_count": len(added),
            "added_representative_props": sorted(
                set(child_cls["representative_prop_ids"]) - set(parent_cls["representative_prop_ids"])
            ),
            "is_tree_edge": bool(edge["is_tree_edge"]),
        })
    logical_nesting_edges.sort(
        key=lambda e: (e["context_id"], e["outer_region_id"], e["inner_region_id"])
    )

    category_counts: dict[str, int] = defaultdict(int)
    for r in recipes:
        cat = str(r.get("composition_axis") or r.get("kind") or "unspecified")
        category_counts[cat] += 1
    recipes_by_category = {k: category_counts[k] for k in sorted(category_counts.keys())}

    return {
        "schema_version": "1.0",
        "kind": "composition-recipes",
        "source_graph_schema": graph.get("schema_version", "1.0"),
        "recipes_source": recipes_source,
        "separation_invariant": "structural_composition_separated_from_logical_nesting_R2_subset_R1",
        "summary_counts": {
            "total_structural_recipes": len(recipes),
            "recipes_by_category": recipes_by_category,
            "logical_nesting_edges": len(logical_nesting_edges),
            "contexts_with_nesting": len({e["context_id"] for e in logical_nesting_edges}),
            "total_contexts": len(ctxs_by_id),
        },
        "combinator_catalog": combinator_catalog,
        "structural_recipes": recipes,
        "logical_nesting_edges": logical_nesting_edges,
    }


def render_composition_recipes_markdown(cr: dict[str, Any]) -> str:
    sc = cr["summary_counts"]
    by_cat = sc.get("recipes_by_category", {})
    cat_breakdown = ", ".join(f"{k}={by_cat[k]}" for k in sorted(by_cat.keys())) if by_cat else "none"
    lines = [
        "# OpenTheory Structural Composition Recipes vs. Logical Nesting (`R₂ ⊂ R₁`)",
        "",
        "<!-- Generated deterministically from atlas/graph.json by tools/generative/views.py -->",
        "",
        "> **Separation Principle:** **Structural composition** builds new composed architectures and tasks from atomic primitives using closed combinators (`seq`, `par`, `scan`, `reparam`, `comp`) plus Lean-proved preservation rules. **Logical nesting** (`R₂ ⊂ R₁`) adds assumptions to restrict an assumption region so ceilings inherit downward without constructing a new object.",
        "",
        f"- **Recipes Source:** `{cr['recipes_source']}` · **Structural Recipes:** {sc['total_structural_recipes']} ({cat_breakdown})",
        f"- **Logical Nesting Edges (`R₂ ⊂ R₁`):** {sc['logical_nesting_edges']} Hasse cover inclusions across {sc['contexts_with_nesting']} contexts",
        "",
        "## 1. Closed Structural Combinators & Preservation Rules",
        "",
        "| Combinator | Lean Syntax Anchor | Recipes | Semantics |",
        "|---|---|---|---|",
    ]
    for comb in cr["combinator_catalog"]:
        lines.append(
            f"| `{comb['combinator']}` | `{comb['lean_anchor']}` | {comb['recipe_count']} | {_md_cell(comb['description'], 96)} |"
        )

    lines += [
        "",
        "## 2. Clickable Composition Recipes (Architectures, Tasks & Multi-Step Derivations)",
        "",
    ]
    for r in cr["structural_recipes"]:
        combs = ", ".join(f"`{c}`" for c in r["combinators"])
        out_pretty = _md_cell(r["composed_output"]["pretty"], 76)
        cert_tag = "lean-backed" if r["backing_sequent_certified"] else "untrusted-plan"
        lines.append(
            f"<details><summary><strong>[{r['composition_axis']}]</strong> {out_pretty} "
            f"({combs} · <code>{r['context_id']}</code> · <code>{cert_tag}</code>)</summary>"
        )
        lines.append("")
        lines.append(f"- **Recipe ID:** `{r['recipe_id']}` (Sequent: `{r['sequent_id'] or '—'}`)")
        inputs_str = "; ".join(_md_cell(i["pretty"], 64) for i in r["atomic_inputs"]) or "∅"
        lines.append(f"- **Atomic Inputs:** {inputs_str}")
        lines.append(f"- **Composed Output:** {_md_cell(r['composed_output']['pretty'], 120)}")
        if r["req_typeclasses"]:
            lines.append(f"- **Required Typeclasses:** {', '.join(f'`{t}`' for t in r['req_typeclasses'])}")
        if r["side_conditions"]:
            lines.append(f"- **Explicit Side Conditions:** {', '.join(f'`{s}`' for s in r['side_conditions'])}")
        lines.append("- **Preservation Steps:**")
        for st in r["preservation_steps"]:
            lines.append(f"  1. `{st['rule_id']}` (`{st['lean_decl'] or 'reflective'}`)")
        if r["lean_anchors"]:
            lines.append(f"- **Lean Anchors:** {', '.join(f'`{a}`' for a in r['lean_anchors'])}")
        lines.append("")
        lines.append("</details>")
        lines.append("")

    lines += [
        "## 3. Logical Nesting (`R₂ ⊂ R₁`, Strictly Separate from Structural Composition)",
        "",
        "| Context | Outer Region (`R₁`, weaker) | Inner Region (`R₂`, stronger) | Added Closure Props | Tree Edge |",
        "|---|---|---|---|---|",
    ]
    nest_cids: set[str] = set()
    nest_cids_by_ctx_label: dict[tuple[str, str], set[str]] = defaultdict(set)
    for e in cr["logical_nesting_edges"]:
        nest_cids.add(e["outer_region_id"])
        nest_cids.add(e["inner_region_id"])
        outer_norm = " ".join(str(e["outer_label"]).replace("|", "\\|").split())
        inner_norm = " ".join(str(e["inner_label"]).replace("|", "\\|").split())
        nest_cids_by_ctx_label[(e["context_id"], outer_norm)].add(e["outer_region_id"])
        nest_cids_by_ctx_label[(e["context_id"], inner_norm)].add(e["inner_region_id"])
    nest_short_ids = _build_short_class_ids(nest_cids)
    for e in cr["logical_nesting_edges"]:
        outer_norm = " ".join(str(e["outer_label"]).replace("|", "\\|").split())
        inner_norm = " ".join(str(e["inner_label"]).replace("|", "\\|").split())
        outer_cell = _md_region_cell(
            e["outer_label"],
            e["outer_region_id"],
            nest_short_ids,
            max_len=56,
            force_tag=len(nest_cids_by_ctx_label[(e["context_id"], outer_norm)]) > 1,
        )
        inner_cell = _md_region_cell(
            e["inner_label"],
            e["inner_region_id"],
            nest_short_ids,
            max_len=56,
            force_tag=len(nest_cids_by_ctx_label[(e["context_id"], inner_norm)]) > 1,
        )
        lines.append(
            f"| `{e['context_id']}` | {outer_cell} | {inner_cell} "
            f"| +{e['added_closure_prop_count']} | `{'yes' if e['is_tree_edge'] else 'non-tree'}` |"
        )
    lines.append("")
    return "\n".join(lines)


def build_audit_view(
    graph: dict[str, Any],
    classes_by_id: dict[str, dict[str, Any]],
    frontiers: list[dict[str, Any]],
) -> dict[str, Any]:
    """Build the 3-View Audit Toggle lens (`tier1-logical`, vacuity, drop-one countermodels, axioms, provenance)."""
    props_by_id = {p["id"]: p for p in graph.get("propositions", [])}
    seqs = sorted(graph.get("sequents", []), key=lambda s: s["id"])
    role_map = _frontier_role_lookup(frontiers)

    def seq_label(seq: dict[str, Any]) -> str:
        concl = props_by_id.get(seq["conclusion_id"], {})
        prem_pretty = [props_by_id[p]["pretty"] for p in seq["premise_ids"] if p in props_by_id]
        return f"{', '.join(prem_pretty) if prem_pretty else '∅'} ⊢ {concl.get('pretty', seq['conclusion_id'])}"

    # Cross-reference drop-one countermodels with permanently minimal proved sequents
    disproved_by_key: dict[tuple[str, tuple[str, ...], str], list[str]] = defaultdict(list)
    for s in seqs:
        if s["status"] == "disproved":
            k = (s["context_id"], tuple(sorted(s["premise_ids"])), s["conclusion_id"])
            disproved_by_key[k].append(s["id"])

    backs_minimal: dict[str, list[str]] = defaultdict(list)
    proved_minimal_records: list[dict[str, Any]] = []
    for s in seqs:
        if s.get("proved_subset_minimal"):
            prems = list(s["premise_ids"])
            backing_ids: list[str] = []
            for p in prems:
                dropped = tuple(sorted(q for q in prems if q != p))
                for d_sid in disproved_by_key.get((s["context_id"], dropped, s["conclusion_id"]), []):
                    backing_ids.append(d_sid)
                    backs_minimal[d_sid].append(s["id"])
            proved_minimal_records.append({
                "sequent_id": s["id"],
                "context_id": s["context_id"],
                "label": seq_label(s),
                "backing_countermodel_ids": sorted(set(backing_ids)),
                "lean_decl": (s.get("proof") or {}).get("lean_decl"),
            })

    tier1_helpers: list[dict[str, Any]] = []
    vacuity_checks: list[dict[str, Any]] = []
    drop_one_countermodels: list[dict[str, Any]] = []
    all_sequent_provenance: list[dict[str, Any]] = []
    proof_kind_counts: dict[str, int] = defaultdict(int)

    substantive_count = 0
    audit_only_count = 0
    inherited_collapsed_count = 0

    for s in seqs:
        layer = classify_view_layer(s)
        if layer == "substantive":
            substantive_count += 1
        else:
            audit_only_count += 1

        cid = s.get("closure_class_id", "")
        if role_map.get((s["context_id"], s["conclusion_id"], cid)) == "inherited-true":
            inherited_collapsed_count += 1

        proof = s.get("proof") or {}
        ce = s.get("counterexample") or {}
        if s["status"] == "disproved":
            pkind = "formal-countermodel" if ce.get("kind") == "formal" else str(ce.get("kind") or "countermodel")
            axioms_list = sorted(set(ce.get("axioms", [])))
            cert_flag = bool(ce.get("certified_by_lean", False))
            decl = ce.get("lean_decl")
        else:
            pkind = str(proof.get("kind") or "none")
            axioms_list = sorted(set(proof.get("axioms", [])))
            cert_flag = bool(proof.get("certified_by_lean", False))
            decl = proof.get("lean_decl")
        proof_kind_counts[pkind] += 1

        label = seq_label(s)
        if s["tier"] == "tier1-logical":
            tier1_helpers.append({
                "sequent_id": s["id"],
                "context_id": s["context_id"],
                "status": s["status"],
                "label": label,
                "proof_kind": pkind,
                "lean_decl": decl,
                "axioms": axioms_list,
                "certified_by_lean": cert_flag,
            })
        if s["status"] in ("proved-vacuous", "proved-antecedent-vacuous"):
            vacuity_checks.append({
                "sequent_id": s["id"],
                "context_id": s["context_id"],
                "status": s["status"],
                "label": label,
                "vacuity_block_lean_decl": proof.get("vacuity_block_lean_decl"),
                "inconsistent_lean_decl": proof.get("inconsistent_lean_decl"),
                "lean_decl": decl,
                "axioms": axioms_list,
                "certified_by_lean": cert_flag,
            })
        if s["status"] == "disproved":
            drop_one_countermodels.append({
                "sequent_id": s["id"],
                "context_id": s["context_id"],
                "closure_class_id": cid,
                "label": label,
                "lean_decl": ce.get("lean_decl"),
                "model_fidelity": ce.get("model_fidelity"),
                "witness_summary": ce.get("witness_summary"),
                "axioms": axioms_list,
                "certified_by_lean": cert_flag,
                "backs_minimal_sequent_ids": sorted(set(backs_minimal.get(s["id"], []))),
            })

        all_sequent_provenance.append({
            "sequent_id": s["id"],
            "context_id": s["context_id"],
            "status": s["status"],
            "tier": s["tier"],
            "view_layer": layer,
            "proof_kind": pkind,
            "lean_decl": decl,
            "nonvacuous_lean_decl": proof.get("nonvacuous_lean_decl"),
            "axioms": axioms_list,
            "certified_by_lean": cert_flag,
            "used_library_decls_count": len(proof.get("used_library_decls", [])),
        })

    # Aggregate axiom audit across every Lean-certified section in graph.json
    per_axiom_counts: dict[str, int] = defaultdict(int)
    observed_axioms: set[str] = set()
    zero_axiom_count = 0

    def record_axioms(axs: Any) -> None:
        nonlocal zero_axiom_count
        if not isinstance(axs, list):
            return
        if len(axs) == 0:
            zero_axiom_count += 1
        for a in set(axs):
            observed_axioms.add(str(a))
            per_axiom_counts[str(a)] += 1

    for s in seqs:
        if s["status"].startswith("proved"):
            record_axioms((s.get("proof") or {}).get("axioms", []))
        elif s["status"] == "disproved":
            record_axioms((s.get("counterexample") or {}).get("axioms", []))
    for a in graph.get("assumption_sets", []):
        if a.get("certified_by_lean"):
            record_axioms(a.get("axioms", []))
    for br in graph.get("bridge_regions", []):
        if br.get("certified_by_lean"):
            record_axioms(br.get("axioms", []))
    for section in ("bridge_transfers", "isolation_theorems", "enumeration_theorems"):
        for item in graph.get(section, []):
            if item.get("certified_by_lean"):
                record_axioms(item.get("axioms", []))

    allowed_set = set(ALLOWED_AXIOMS)
    unauthorized = sorted(observed_axioms - allowed_set)

    isolation_clean = [
        {k: v for k, v in item.items() if k != "tags"}
        for item in sorted(graph.get("isolation_theorems", []), key=lambda x: str(x.get("id", x.get("lean_decl", ""))))
    ]
    enum_clean = [
        {k: v for k, v in item.items() if k != "tags"}
        for item in sorted(graph.get("enumeration_theorems", []), key=lambda x: str(x.get("id", x.get("lean_decl", ""))))
    ]

    M1_CTXS = {"ctx_bare", "ctx_top", "ctx_metric", "ctx_meas", "ctx_prob", "ctx_cost", "ctx_borel_prob", "ctx_full"}
    M3_LAB_CTXS = {"ctx_relabelled_modadd", "ctx_folded_modadd", "ctx_sota_architectures"}

    scope_breakdown: dict[str, dict[str, int]] = {
        "core_general_dl": {"total": 0, "proved_nonvacuous": 0, "native_composed": 0, "disproved": 0, "proved_subset_minimal": 0},
        "m3_modarith_lab": {"total": 0, "proved_nonvacuous": 0, "native_composed": 0, "disproved": 0, "proved_subset_minimal": 0},
        "m1_frozen_logic": {"total": 0, "proved_nonvacuous": 0, "native_composed": 0, "disproved": 0, "proved_subset_minimal": 0},
    }
    for s in seqs:
        ctx_s = s.get("context_id", "")
        if ctx_s in M1_CTXS or s.get("signature_id") == "sig0":
            sc_key = "m1_frozen_logic"
        elif ctx_s in M3_LAB_CTXS:
            sc_key = "m3_modarith_lab"
        else:
            sc_key = "core_general_dl"
        sb = scope_breakdown[sc_key]
        sb["total"] += 1
        if s.get("status") == "proved-nonvacuous":
            sb["proved_nonvacuous"] += 1
        if (s.get("proof") or {}).get("kind") == "native-composed":
            sb["native_composed"] += 1
        if s.get("status") == "disproved":
            sb["disproved"] += 1
        if s.get("proved_subset_minimal"):
            sb["proved_subset_minimal"] += 1

    return {
        "schema_version": "1.0",
        "kind": "audit-view",
        "source_graph_schema": graph.get("schema_version", "1.0"),
        "scope_breakdown": scope_breakdown,
        "toggle_summary": {
            "total_sequents": len(seqs),
            "substantive_count": substantive_count,
            "audit_only_count": audit_only_count,
            "inherited_collapsed_count": inherited_collapsed_count,
            "tier1_logical_count": len(tier1_helpers),
            "vacuous_count": len(vacuity_checks),
            "drop_one_countermodel_count": len(drop_one_countermodels),
            "proved_subset_minimal_count": len(proved_minimal_records),
            "isolation_theorem_count": len(isolation_clean),
            "enumeration_theorem_count": len(enum_clean),
            "closure_class_count": len(classes_by_id),
        },
        "tier1_logical_helpers": tier1_helpers,
        "vacuity_checks": vacuity_checks,
        "drop_one_minimality_countermodels": drop_one_countermodels,
        "proved_subset_minimal_sequents": proved_minimal_records,
        "axiom_audit": {
            "allowed_axioms": list(ALLOWED_AXIOMS),
            "observed_axioms": sorted(observed_axioms),
            "unauthorized_axioms": unauthorized,
            "per_axiom_counts": {k: per_axiom_counts[k] for k in sorted(per_axiom_counts.keys())},
            "zero_axiom_count": zero_axiom_count,
        },
        "certify_graph_provenance": {
            "certified_by_lean": bool(graph.get("certified_by_lean", False)),
            "certifier": dict(graph.get("certifier", {})),
            "proof_kind_counts": {k: proof_kind_counts[k] for k in sorted(proof_kind_counts.keys())},
            "isolation_theorems": isolation_clean,
            "enumeration_theorems": enum_clean,
            "all_sequent_provenance": all_sequent_provenance,
        },
    }


def render_audit_view_markdown(audit: dict[str, Any]) -> str:
    ts = audit["toggle_summary"]
    aa = audit["axiom_audit"]
    prov = audit["certify_graph_provenance"]
    cert = prov.get("certifier", {})

    per_ax = aa["per_axiom_counts"]
    obs_axioms_str = ", ".join(f"`{a}` ({per_ax[a]})" for a in aa["observed_axioms"]) or "*(none)*"
    lines = [
        "# OpenTheory 3-View Audit Lens (Audit Toggle: ON)",
        "",
        "<!-- Generated deterministically from atlas/graph.json by tools/generative/views.py -->",
        "",
        "## 1. CertifyGraph Provenance & Axiom Audit",
        "",
        f"- **Certifier Tool:** `{cert.get('tool', 'unknown')}` (`certified_by_lean={prov['certified_by_lean']}`)",
        f"- **Kernel Modes:** reflective=`{cert.get('kernel_reflective_mode', '—')}`, direct=`{cert.get('kernel_direct_mode', '—')}`, native-compose=`{cert.get('kernel_native_compose_mode', '—')}`",
        f"- **Audit Toggle Split:** {ts['substantive_count']} `substantive` leaves + {ts['audit_only_count']} `audit`-only leaves = {ts['total_sequents']} total sequents ({ts['inherited_collapsed_count']} `inherited-true` collapsed in default frontier view)",
        f"- **Allowed Axioms:** {', '.join(f'`{a}`' for a in aa['allowed_axioms'])}",
        f"- **Observed Axioms:** {obs_axioms_str} (zero-axiom items: {aa['zero_axiom_count']})",
        f"- **Unauthorized Axioms:** {', '.join(f'`{a}`' for a in aa['unauthorized_axioms']) or '**NONE (0)**'}",
        f"- **Proof Kind Counts:** {', '.join(f'`{k}`={v}' for k, v in prov['proof_kind_counts'].items())}",
        "",
        "## 2. `tier1-logical` Helpers",
        "",
        "| Sequent ID | Context | Status | Statement | Lean Declaration | Axioms |",
        "|---|---|---|---|---|---|",
    ]
    for h in audit["tier1_logical_helpers"]:
        axs = ", ".join(h["axioms"]) or "∅"
        lines.append(
            f"| `{h['sequent_id']}` | `{h['context_id']}` | `{h['status']}` | {_md_cell(h['label'], 60)} "
            f"| `{h['lean_decl'] or '—'}` | `{axs}` |"
        )
    if not audit["tier1_logical_helpers"]:
        lines.append("| *(none)* | — | — | — | — | — |")

    lines += [
        "",
        "## 3. Vacuity & Hereditary Non-Vacuity Checks",
        "",
        "| Sequent ID | Context | Status | Vacuity / Inconsistency Certificate | Axioms |",
        "|---|---|---|---|---|",
    ]
    for v in audit["vacuity_checks"]:
        vdecl = v.get("vacuity_block_lean_decl") or v.get("inconsistent_lean_decl") or v.get("lean_decl") or "—"
        axs = ", ".join(v["axioms"]) or "∅"
        lines.append(
            f"| `{v['sequent_id']}` | `{v['context_id']}` | `{v['status']}` | `{vdecl}` | `{axs}` |"
        )
    if not audit["vacuity_checks"]:
        lines.append("| *(none)* | — | — | — | — |")

    lines += [
        "",
        "## 4. Drop-One Minimality Countermodels",
        "",
        "| Countermodel Sequent | Context | Backs Minimal Theorem(s) | Lean Countermodel | Axioms |",
        "|---|---|---|---|---|",
    ]
    for cm in audit["drop_one_minimality_countermodels"]:
        backs = ", ".join(f"`{b}`" for b in cm["backs_minimal_sequent_ids"]) or "*(floor boundary)*"
        axs = ", ".join(cm["axioms"]) or "∅"
        lines.append(
            f"| `{cm['sequent_id']}` | `{cm['context_id']}` | {backs} | `{cm['lean_decl'] or '—'}` | `{axs}` |"
        )

    lines += [
        "",
        "## 5. Isolation & Exact-Enumeration Kernel Certificates",
        "",
        f"- **Isolation Theorems:** {ts['isolation_theorem_count']}",
        f"- **Enumeration & Soundness Theorems:** {ts['enumeration_theorem_count']}",
        "",
        "## 6. Honest Scope Separation (General Core DL/SLT vs. M3 Modular-Arithmetic Lab vs. M1 Frozen Logic)",
        "",
        "| Scope Bucket | Total Sequents | `proved-nonvacuous` | `native-composed` | `disproved` | `proved_subset_minimal` |",
        "|---|---:|---:|---:|---:|---:|",
    ]
    sb_map = audit.get("scope_breakdown", {})
    for sc_key, label in [
        ("core_general_dl", "Core General DL / SLT (`Setting`, `Contexts`, `Bridge`, `Dynamics`, `Learning`)"),
        ("m3_modarith_lab", "M3 Modular-Arithmetic Case-Study Lab (`ctx_relabelled_modadd`, `ctx_folded_modadd`, `ctx_sota_architectures`)"),
        ("m1_frozen_logic", "M1 Frozen Logic & Isolation Foundation (`sig0`)"),
    ]:
        sc = sb_map.get(sc_key, {})
        lines.append(
            f"| {label} | {sc.get('total', 0)} | {sc.get('proved_nonvacuous', 0)} | "
            f"{sc.get('native_composed', 0)} | {sc.get('disproved', 0)} | {sc.get('proved_subset_minimal', 0)} |"
        )
    lines.append("")
    return "\n".join(lines)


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


def render_theorems_treemap_markdown(theorems_tm: dict[str, Any]) -> str:
    """Default substantive frontier view of the Theorem-Space Treemap (Audit Toggle: OFF).

    Highlights substantive frontier theorems (`true-ceiling`, `false-floor`, `open-frontier`)
    while reporting exact collapsed counts for `inherited-true` and `audit` (`tier1-logical`
    and vacuity checks) items, pointing to `audit-view.md` for full inspection.
    """
    ats = theorems_tm.get("audit_toggle_summary", {})
    lines = [
        "# OpenTheory Theorem-Space Treemap (Substantive Frontier View)",
        "",
        "<!-- Generated deterministically from atlas/graph.json by tools/generative/views.py -->",
        "",
        f"> **Audit Toggle: OFF (Substantive Frontier Default)** — Total leaves in `theorems-treemap.json`: **{theorems_tm['total_sequents']}** "
        f"(`substantive`={ats.get('substantive_leaves', 0)}, `true-ceiling`={ats.get('true_ceiling_leaves', 0)}, "
        f"`false-floor`={ats.get('false_floor_leaves', 0)}, `open-frontier`={ats.get('open_frontier_leaves', 0)}; "
        f"collapsed: `inherited-true`={ats.get('inherited_true_leaves', 0)}, `audit` helpers/vacuity={ats.get('audit_leaves', 0)} — see `audit-view.md` & `frontier-brackets.md`).",
        "",
    ]

    def count_collapsed(node: dict[str, Any]) -> tuple[int, int]:
        if node.get("kind") == "sequent_leaf":
            if node.get("view_layer") == "audit":
                return (0, 1)
            if node.get("frontier_role") == "inherited-true":
                return (1, 0)
            return (0, 0)
        inh_tot, aud_tot = 0, 0
        for ch in node.get("children", []):
            i, a = count_collapsed(ch)
            inh_tot += i
            aud_tot += a
        return (inh_tot, aud_tot)

    def walk(node: dict[str, Any], depth: int) -> None:
        indent = "  " * depth
        kind = node.get("kind", "")
        if kind == "sequent_leaf":
            if node.get("view_layer") == "audit" or node.get("frontier_role") == "inherited-true":
                return
            extra = [
                f"role=`{node.get('frontier_role', 'substantive')}`",
                f"status=`{node['status']}`",
                f"tier=`{node['tier']}`",
            ]
            if node.get("proved_subset_minimal"):
                extra.append("`proved_subset_minimal`")
            if node.get("certified_by_lean"):
                extra.append("`lean-certified`")
            lines.append(f"{indent}- **[{kind}]** {node['label']} ({', '.join(extra)})")
            return

        label = node.get("label", node.get("id", ""))
        extra = []
        if "consistency_status" in node:
            extra.append(f"consistency=`{node['consistency_status']}`")
        if kind == "conclusion_head":
            inh_c, aud_c = count_collapsed(node)
            if inh_c:
                extra.append(f"collapsed_inherited={inh_c}")
            if aud_c:
                extra.append(f"collapsed_audit={aud_c}")
        suffix = f" ({', '.join(extra)})" if extra else ""
        lines.append(f"{indent}- **[{kind}]** {label}{suffix}")
        for ch in node.get("children", []):
            walk(ch, depth + 1)

    walk(theorems_tm["root"], 0)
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
        "| Closure Class | Access Model | Status | Distance Metric | Sample / Query Complexity | Lean Certificate |",
        "|---|---|---|---|---|---|",
    ]
    for br in overlay["bridge_regions"]:
        decl = br.get("tester_lean_decl") or br.get("nogo_lean_decl") or "—"
        comp = br.get("sample_query_complexity") or "—"
        comp = comp.replace("|", "\\|")
        lines.append(
            f"| `{br['closure_class_id']}` | `{br['access_model']}` | `{br['bridge_status']}` "
            f"| `{br['distance_metric']}` | {comp} | `{decl}` |"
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
    if overlay.get("bridge_cards"):
        lines += [
            "",
            "## Lean-Audited Bridge Cards (`atlas/bridge/`)",
            "",
            "| Card ID | Axes | Access Models | Statuses | Lean Declarations |",
            "|---|---|---|---|---|",
        ]
        for bc in overlay["bridge_cards"]:
            axes = ", ".join(bc.get("axes", [])) or "—"
            acc = ", ".join(bc.get("access_models", [])) or "—"
            sts = ", ".join(bc.get("bridge_statuses", [])) or "—"
            decls = len(bc.get("lean_decls", []))
            thms = len(bc.get("verified_theorem_decls", []))
            lines.append(f"| `{bc['id']}` | `{axes}` | `{acc}` | `{sts}` | {decls} audited ({thms} kernel-checked) |")
    if overlay.get("spec_claims"):
        lines += [
            "",
            "## Lean-Audited Specification Claim Cards (`specs/claims/`)",
            "",
            "| Claim ID | Assurance | Observable | Region Lean | Soundness Theorems |",
            "|---|---|---|---|---|",
        ]
        for sc in overlay["spec_claims"]:
            sound_str = ", ".join(f"`{d}`" for d in sc.get("sound_lean_decls", [])) or "*(none — experimental)*"
            lines.append(
                f"| `{sc['id']}` | `{sc['assurance_level']}` | `{sc['observable']}` "
                f"| `{sc['region_lean']}` | {sound_str} |"
            )
    lines.append("")
    return "\n".join(lines)


def render_summary_markdown(
    graph: dict[str, Any],
    assumptions_tm: dict[str, Any],
    theorems_tm: dict[str, Any],
    bridge_ov: dict[str, Any],
    frontier_brackets: dict[str, Any] | None = None,
    composition_recipes: dict[str, Any] | None = None,
    audit_view: dict[str, Any] | None = None,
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
        f"- **Lean-Certified Bridge Cards (`atlas/bridge/`):** {bridge_ov['summary_counts']['certified_bridge_cards']}",
        f"- **Lean-Certified Spec Claims (`specs/claims/`):** {bridge_ov['summary_counts']['certified_spec_claims']}",
        f"- **Lean-Certified Isolation Theorems:** {len(graph.get('isolation_theorems', []))}",
        f"- **Lean-Certified Enumeration & Soundness Theorems:** {len(graph.get('enumeration_theorems', []))}",
    ]
    if frontier_brackets is not None:
        fb_sc = frontier_brackets["summary_counts"]
        lines.append(
            f"- **Frontier Compression & `[L_R, U_R]` Sharp Brackets (`frontier-brackets.md`):** "
            f"{fb_sc['total_frontiers']} frontiers (collapsed `inherited_true`={fb_sc['total_inherited_compressed_entries']}, `open_frontier`={fb_sc['total_open_frontier_entries']}); "
            f"{fb_sc['total_brackets']} brackets (`sealed`={fb_sc['sealed_brackets']}, `open-gap`={fb_sc['open_gap_brackets']}, `upper-only`={fb_sc['upper_only_brackets']}, `lower-only`={fb_sc['lower_only_brackets']}, `open`={fb_sc['open_brackets']})"
        )
    if composition_recipes is not None:
        cr_sc = composition_recipes["summary_counts"]
        lines.append(
            f"- **Composition Recipes vs. Logical Nesting (`composition-recipes.md`):** "
            f"{cr_sc['total_structural_recipes']} structural recipes (`seq`/`par`/`scan`/`reparam`/`comp`) separated from {cr_sc['logical_nesting_edges']} logical nesting edges (`R₂ ⊂ R₁`)"
        )
    if audit_view is not None:
        au_ts = audit_view["toggle_summary"]
        lines.append(
            f"- **3-View Audit Toggle (`audit-view.md`):** "
            f"{au_ts['substantive_count']} substantive leaves vs. {au_ts['audit_only_count']} audit-only leaves (`tier1-logical`={au_ts['tier1_logical_count']}, vacuity={au_ts['vacuous_count']}, drop-one countermodels={au_ts['drop_one_countermodel_count']})"
        )
        sb = audit_view.get("scope_breakdown", {})
        if sb:
            cg = sb.get("core_general_dl", {})
            m3 = sb.get("m3_modarith_lab", {})
            m1 = sb.get("m1_frozen_logic", {})
            lines.append(
                f"- **Scope Separation (General Core vs. M3 Lab vs. M1 Frozen):** "
                f"core-general-dl={cg.get('total', 0)} ({cg.get('native_composed', 0)} composed, {cg.get('proved_subset_minimal', 0)} minimal), "
                f"m3-modarith-lab={m3.get('total', 0)} ({m3.get('native_composed', 0)} composed, {m3.get('proved_subset_minimal', 0)} minimal), "
                f"m1-frozen-logic={m1.get('total', 0)} ({m1.get('proved_subset_minimal', 0)} minimal)"
            )
    lines += [
        "",
        "## Exact Lean-Computed Bounded Space Counts ($G_{k,b} = \\mathcal{P}_{k,b}$)",
        "",
        "| Context | Parents | Active Structures | Exact $G_{k,b}$ Counts |",
        "|---|---|---|---|",
    ]
    for ctx in graph.get("contexts", []):
        parents = ", ".join(ctx.get("parent_ids", [])) or "*(root)*"
        counts = ", ".join(f"`{k}`={v}" for k, v in sorted(ctx.get("enum_counts", {}).items()))
        lines.append(f"| `{ctx['id']}` | {parents} | {len(ctx.get('active_structs', []))} | {counts or '*(native templates)*'} |")
    lines.append("")
    return "\n".join(lines)


PROGRAMME_PROFILE_TO_CONTEXTS: dict[str, list[str]] = {
    "linear-plateau": ["ctx_singular_slt", "ctx_coupled_stability_robustness"],
    "finite-mlp": ["ctx_training_dynamics", "ctx_depth_hierarchy", "ctx_setting_iid", "ctx_coupled_stability_robustness"],
    "conv-residual": ["ctx_training_dynamics", "ctx_sota_architectures", "ctx_setting_bridge_near"],
    "transformer-sequence": ["ctx_sequence_icl", "ctx_training_dynamics", "ctx_sota_architectures"],
    "recurrent-state": ["ctx_sequence_icl", "ctx_relabelled_modadd"],
    "wide-feature": ["ctx_feature_learning", "ctx_training_dynamics"],
    "latent-variable": ["ctx_generative_dro", "ctx_l3_contexts"],
    "score-diffusion": ["ctx_generative_dro", "ctx_l3_contexts"],
    "online-neural": ["ctx_expanded_assumptions", "ctx_l3_contexts"],
    "structured-tasks": ["ctx_relabelled_modadd", "ctx_folded_modadd", "ctx_feature_learning", "ctx_setting_bridge_near"],
    "pretrained-adaptation": ["ctx_expanded_assumptions", "ctx_l3_contexts"],
}

# Strictly audited links from `atlas/programme/claims.toml` target IDs to
# Lean-kernel-certified `proved-nonvacuous` sequents in `atlas/graph.json` that
# genuinely prove the stated target (0% Python TCB, validated dynamically against
# `graph["sequents"]`). Open problems (e.g., `mlp-depth-beyond-three`) and distinct
# formalizations are NEVER placed here.
PROGRAMME_TARGET_TO_SEQUENTS: dict[str, list[str]] = {
    "linear-stopping-rule": ["nseq_plateau_stopping_rule"],
    "linear-plateau-risk-limit": ["nseq_plateau_gd_end_to_end", "nseq_singular_exists_isRLCT"],
    "mlp-depth-separation": ["native_r4_telgarsky_shallow_sep", "native_r4_telgarsky_deep_sep", "native_r4_telgarsky_grammar_mlp_lb"],
    "mlp-pl-rate": ["native_jointPL_global_geometric_conv", "native_jointPL_two_layer_pl", "native_localSharpness_pl_geometric", "native_precond_pl_geometric"],
    "mlp-finite-class-risk": ["nseq_uniformDeviation_le", "native_trajGen_contractive_tail", "native_finiteLearning_select_tail"],
    "mlp-heldout-law": ["nseq_universal_heldout_errors", "nseq_heldOut_sound_setting", "native_bridgeDemo_realWorld_heldout"],
    "conv-shared-parameter-risk": ["native_cnn_uniform_deviation_tail", "native_cnn_vs_mlp_sample_ratio", "native_cnn_covering_lt_mlp"],
    "residual-composition-robustness": ["native_deepResidual_depth_indep_exp", "native_resnet_step_contraction", "native_resnet_rep_contraction"],
    "mu-feature-motion": ["native_featureStep_fl_ge", "native_r2_cont_mup_alignment_prob"],
    "latent-elbo-posterior-gap": ["native_r5_elbo_exact_decomposition"],
    "structured-iid-identifies": ["nseq_identifiable_law", "native_instParity_junta", "native_instModAdd_groupLaw"],
    "structured-parity-risk": ["native_r2_staircase_sample_complexity", "native_bridgeDemo_sparseParity_chain"],
    "structured-heldout-law": ["nseq_universal_heldout_errors", "nseq_heldOut_sound_setting", "native_bridgeDemo_realWorld_heldout"],
    "parity-local-test": ["native_bridge_locate_linearity", "native_bridge_linearity_localToGlobal"],
}


def build_programme_coverage(graph: dict[str, Any]) -> dict[str, Any]:
    """Deterministically map `atlas/programme/{scope,claims}.toml` onto Lean-certified `graph.json`.

    UNTRUSTED PROJECTION (0% Python TCB): never stamps `certified_by_lean` on programme items
    themselves; only cross-references `proved-nonvacuous` sequents whose `proof.certified_by_lean`
    was stamped by `CertifyGraph.lean`. Strictly tag-independent.
    """
    scope_path = ROOT / "atlas" / "programme" / "scope.toml"
    claims_path = ROOT / "atlas" / "programme" / "claims.toml"
    scope_data = tomllib.loads(scope_path.read_text(encoding="utf-8")) if scope_path.exists() else {}
    claims_data = tomllib.loads(claims_path.read_text(encoding="utf-8")) if claims_path.exists() else {}

    ctx_ids = {c["id"] for c in graph.get("contexts", [])}
    cert_proved_seqs = {
        s["id"]: s
        for s in graph.get("sequents", [])
        if s.get("status") == "proved-nonvacuous"
        and bool((s.get("proof") or {}).get("certified_by_lean"))
    }

    profiles_out: list[dict[str, Any]] = []
    for p in sorted(scope_data.get("profile", []), key=lambda x: x["id"]):
        pid = p["id"]
        mapped_ctxs = [cid for cid in PROGRAMME_PROFILE_TO_CONTEXTS.get(pid, []) if cid in ctx_ids]
        profiles_out.append({
            "profile_id": pid,
            "title": p.get("title", pid),
            "formal_context_ids": mapped_ctxs,
            "capabilities": list(p.get("capabilities", [])),
        })

    targets_out: list[dict[str, Any]] = []
    status_counts: dict[str, int] = defaultdict(int)
    for t in sorted(claims_data.get("target", []), key=lambda x: x["id"]):
        tid = t["id"]
        prof = t.get("profile", "")
        raw_status = t.get("status", "target")
        linked_ids = [sid for sid in PROGRAMME_TARGET_TO_SEQUENTS.get(tid, []) if sid in cert_proved_seqs]
        if linked_ids:
            eff_status = "lean-certified-in-graph"
        elif raw_status == "published":
            eff_status = "published-external"
        elif raw_status == "conjecture":
            eff_status = "conjecture"
        else:
            eff_status = "open-programme-target"
        status_counts[eff_status] += 1
        targets_out.append({
            "target_id": tid,
            "profile_id": prof,
            "form_id": t.get("form", ""),
            "programme_status": raw_status,
            "unified_status": eff_status,
            "formal_context_ids": [cid for cid in PROGRAMME_PROFILE_TO_CONTEXTS.get(prof, []) if cid in ctx_ids],
            "certified_sequent_ids": linked_ids,
            "certified_lean_decls": sorted({
                str((cert_proved_seqs[sid].get("proof") or {}).get("lean_decl", ""))
                for sid in linked_ids
                if (cert_proved_seqs[sid].get("proof") or {}).get("lean_decl")
            }),
        })

    return {
        "schema_version": "1.0",
        "kind": "programme-coverage",
        "trusted": False,
        "scope_id": scope_data.get("scope", {}).get("id", "deep-learning-v1"),
        "summary_counts": {
            "total_profiles": len(profiles_out),
            "mapped_profiles": sum(1 for p in profiles_out if p["formal_context_ids"]),
            "total_targets": len(targets_out),
            "lean_certified_in_graph": status_counts["lean-certified-in-graph"],
            "published_external": status_counts["published-external"],
            "conjecture": status_counts["conjecture"],
            "open_programme_target": status_counts["open-programme-target"],
        },
        "profiles": profiles_out,
        "targets": targets_out,
    }


def render_programme_coverage_markdown(prog: dict[str, Any]) -> str:
    sc = prog["summary_counts"]
    lines = [
        "# OpenTheory Deep-Learning Programme Coverage",
        "",
        "*Deterministic untrusted projection linking `atlas/programme/{scope,claims}.toml` onto Lean-certified `atlas/graph.json`.*",
        "",
        "## Summary",
        "",
        f"- **Profiles mapped to formal L3 contexts:** {sc['mapped_profiles']} / {sc['total_profiles']}",
        f"- **Programme targets (`claims.toml`):** {sc['total_targets']}",
        f"  - `lean-certified-in-graph`: {sc['lean_certified_in_graph']}",
        f"  - `published-external`: {sc['published_external']}",
        f"  - `conjecture`: {sc['conjecture']}",
        f"  - `open-programme-target`: {sc['open_programme_target']}",
        "",
        "## Profile → Formal L3 Context Mapping",
        "",
        "| Profile | Title | Formal Contexts in `graph.json` |",
        "|---|---|---|",
    ]
    for p in prog["profiles"]:
        ctxs = ", ".join(f"`{c}`" for c in p["formal_context_ids"]) or "*(unmapped)*"
        lines.append(f"| `{p['profile_id']}` | {p['title']} | {ctxs} |")
    lines += [
        "",
        "## Target Coverage Matrix",
        "",
        "| Target | Profile | Form | Unified Status | Certified Sequents |",
        "|---|---|---|---|---|",
    ]
    for t in prog["targets"]:
        sids = ", ".join(f"`{s}`" for s in t["certified_sequent_ids"]) or "—"
        lines.append(f"| `{t['target_id']}` | `{t['profile_id']}` | `{t['form_id']}` | `{t['unified_status']}` | {sids} |")
    lines.append("")
    return "\n".join(lines)


def project_all(graph: dict[str, Any], strip_tags: bool = False) -> dict[str, Any]:
    """Deterministically project all derived view objects from an in-memory `graph` dict."""
    g = strip_all_tags(graph) if strip_tags else graph
    classes_by_id, hasse_edges = compute_hasse_by_context(g)
    frontiers_source, frontiers = resolve_frontiers(g, classes_by_id)
    brackets_source, sharp_brackets = resolve_sharp_brackets(g, classes_by_id)

    assumptions_tm = build_assumptions_treemap(g, classes_by_id)
    theorems_tm = build_theorems_treemap(g, classes_by_id, frontiers=frontiers)
    lattice_dag = build_lattice_dag(g, classes_by_id, hasse_edges)
    proof_dag = build_proof_dag(g)
    bridge_ov = build_bridge_overlay(g)
    frontier_br = build_frontier_brackets(
        g, classes_by_id, frontiers, frontiers_source, sharp_brackets, brackets_source
    )
    comp_recipes = build_composition_recipes(g, classes_by_id, hasse_edges)
    audit_view = build_audit_view(g, classes_by_id, frontiers)
    prog_cov = build_programme_coverage(g)

    return {
        "assumptions-treemap.json": assumptions_tm,
        "assumptions-treemap.md": render_tree_markdown("OpenTheory Assumption-Space Treemap", assumptions_tm["root"]),
        "theorems-treemap.json": theorems_tm,
        "theorems-treemap.md": render_theorems_treemap_markdown(theorems_tm),
        "assumption-lattice-dag.json": lattice_dag,
        "proof-dag.json": proof_dag,
        "bridge-overlay.json": bridge_ov,
        "bridge-overlay.md": render_bridge_markdown(bridge_ov),
        "frontier-brackets.json": frontier_br,
        "frontier-brackets.md": render_frontier_brackets_markdown(frontier_br),
        "composition-recipes.json": comp_recipes,
        "composition-recipes.md": render_composition_recipes_markdown(comp_recipes),
        "audit-view.json": audit_view,
        "audit-view.md": render_audit_view_markdown(audit_view),
        "programme-coverage.json": prog_cov,
        "programme-coverage.md": render_programme_coverage_markdown(prog_cov),
        "summary.md": render_summary_markdown(
            g, assumptions_tm, theorems_tm, bridge_ov, frontier_br, comp_recipes, audit_view
        ),
    }


def write_views(graph_path: Path, out_dir: Path) -> int:
    graph = json.loads(graph_path.read_text(encoding="utf-8"))
    out_dir.mkdir(parents=True, exist_ok=True)
    views = project_all(graph, strip_tags=False)
    for filename, payload in views.items():
        target = out_dir / filename
        if filename.endswith(".json"):
            target.write_text(json.dumps(payload, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        else:
            target.write_text(str(payload), encoding="utf-8")
    return len(views)


def main() -> int:
    parser = argparse.ArgumentParser(description="Project derived views from Lean-certified atlas/graph.json")
    parser.add_argument("--graph", type=Path, default=DEFAULT_GRAPH)
    parser.add_argument("--out", "--out-dir", dest="out", type=Path, default=DEFAULT_OUT_DIR)
    args = parser.parse_args()
    count = write_views(args.graph, args.out)
    print(f"[OK] Projected {count} derived views from {args.graph} to {args.out}")
    return 0


if __name__ == "__main__":
    sys.exit(main())

