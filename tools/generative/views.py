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
  - atlas/views/open-claims.json + .md (Unified *a priori* `ClaimGrammar` Open-Claim Grid
    reconciling Lean-certified `systematic_open_grid`, all formal `OpenFrontier_*` sequents,
    open `atlas/theorems/` cards, and `atlas/programme/claims.toml` targets)
  - atlas/views/summary.md (dashboard + anti-tautology, frontier, bracket, open-claims & audit metrics)

All structural grouping and ordering is strictly tag-independent (T1-T6 / T1-T4 are
optional visual metadata only and never alter hierarchy, membership, or node counts).
"""
from __future__ import annotations

import argparse
import copy
import hashlib
import json
import re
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


def dump_view_json(payload: Any) -> str:
    """Serialize any JSON view deterministically in compact canonical JSON."""
    return json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=False) + "\n"


def reconstruct_assumption_closures(
    graph: dict[str, Any],
) -> tuple[dict[str, frozenset[str]], dict[tuple[str, str], frozenset[str]], list[str]]:
    """Losslessly reconstruct full Moore closures for every assumption set & closure class.

    Supports both legacy full `closure_prop_ids` graphs and compressed graphs that factor
    per-context 0-premise conclusions into `contexts[].unconditional_closure_prop_ids` and
    encode each `assumption_sets[]` entry as a delta (`closure_prop_ids`) over an acyclic
    same-context Hasse ancestor (`closure_parent_class_id`).
    """
    errors: list[str] = []
    uncond_by_ctx: dict[str, frozenset[str]] = {}
    for c in graph.get("contexts", []):
        if isinstance(c, dict) and "id" in c:
            uncond_by_ctx[str(c["id"])] = frozenset(c.get("unconditional_closure_prop_ids") or [])

    asets = graph.get("assumption_sets", [])
    raw_by_ctx_class: dict[tuple[str, str], list[dict[str, Any]]] = defaultdict(list)
    for a in asets:
        raw_by_ctx_class[(str(a["context_id"]), str(a["closure_class_id"]))].append(a)

    resolved_class: dict[tuple[str, str], frozenset[str]] = {}
    visiting: set[tuple[str, str]] = set()

    def resolve_class(ctx_id: str, cid: str) -> frozenset[str]:
        key = (ctx_id, cid)
        if key in resolved_class:
            return resolved_class[key]
        if key in visiting:
            errors.append(f"CLOSURE RECONSTRUCTION VIOLATION: cycle detected at closure_parent_class_id {cid!r} in {ctx_id!r}")
            return frozenset()
        members = raw_by_ctx_class.get(key)
        if not members:
            errors.append(f"CLOSURE RECONSTRUCTION VIOLATION: unknown closure_parent_class_id {cid!r} in context {ctx_id!r}")
            return frozenset()
        visiting.add(key)
        acc: set[str] = set()
        for a in members:
            delta = frozenset(a.get("closure_prop_ids", a.get("prop_ids", [])))
            parent_cid = a.get("closure_parent_class_id")
            if parent_cid is not None:
                p_key = (ctx_id, str(parent_cid))
                if p_key == key:
                    errors.append(f"CLOSURE RECONSTRUCTION VIOLATION: self-parent closure_parent_class_id {cid!r}")
                    parent_cl: frozenset[str] = frozenset()
                elif p_key not in raw_by_ctx_class:
                    errors.append(
                        f"CLOSURE RECONSTRUCTION VIOLATION: assumption_set {a['id']} references unknown or "
                        f"cross-context closure_parent_class_id {parent_cid!r} (context={ctx_id!r})"
                    )
                    parent_cl = frozenset()
                else:
                    parent_cl = resolve_class(ctx_id, str(parent_cid))
                full_a = parent_cl | delta
            else:
                full_a = uncond_by_ctx.get(ctx_id, frozenset()) | delta
            acc.update(full_a)
        visiting.remove(key)
        res = frozenset(acc)
        resolved_class[key] = res
        return res

    for ctx_id, cid in sorted(raw_by_ctx_class.keys()):
        resolve_class(ctx_id, cid)

    full_by_aset: dict[str, frozenset[str]] = {}
    for a in asets:
        ctx_id = str(a["context_id"])
        cid = str(a["closure_class_id"])
        delta = frozenset(a.get("closure_prop_ids", a.get("prop_ids", [])))
        parent_cid = a.get("closure_parent_class_id")
        if parent_cid is not None:
            parent_cl = resolved_class.get((ctx_id, str(parent_cid)), frozenset())
            full_a = parent_cl | delta
        else:
            full_a = uncond_by_ctx.get(ctx_id, frozenset()) | delta
        declared_sz = a.get("closure_size")
        if declared_sz is not None:
            if not isinstance(declared_sz, int) or len(full_a) != declared_sz:
                errors.append(
                    f"CLOSURE RECONSTRUCTION VIOLATION: assumption_set {a['id']} reconstructed closure size "
                    f"{len(full_a)} != declared closure_size {declared_sz!r}"
                )
        full_by_aset[str(a["id"])] = full_a

    return full_by_aset, resolved_class, errors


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
        "frontier_grid",
        "sharp_brackets",
        "composition_recipes",
        "isolation_theorems",
        "enumeration_theorems",
        "missing_minimality_queue",
        "missing_witness_queue",
        "manifests",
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
    full_by_aset, _, closure_errors = reconstruct_assumption_closures(graph)
    if any("cycle detected" in e or "self-parent" in e for e in closure_errors):
        raise ValueError("; ".join(closure_errors))

    classes_by_id: dict[str, dict[str, Any]] = {}
    classes_by_ctx: dict[str, list[dict[str, Any]]] = defaultdict(list)

    for aset in sorted(graph.get("assumption_sets", []), key=lambda a: a["id"]):
        cid = aset["closure_class_id"]
        ctx_id = aset["context_id"]
        st = aset["consistency_status"]
        lean_decl = aset.get("consistency_lean")
        full_cl = sorted(full_by_aset.get(aset["id"], frozenset(aset.get("closure_prop_ids", aset.get("prop_ids", [])))))
        if cid not in classes_by_id:
            cls = {
                "closure_class_id": cid,
                "context_id": ctx_id,
                "closure_prop_ids": full_cl,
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


_CONTEXT_TITLE_ACRONYMS: dict[str, str] = {
    "iid": "i.i.d.",
    "slt": "SLT",
    "icl": "ICL",
    "dro": "DRO",
    "l3": "L3",
    "sota": "SOTA",
    "ml": "ML",
    "dl": "DL",
    "gd": "GD",
    "sgd": "SGD",
    "tv": "TV",
    "kl": "KL",
    "prob": "Probability",
    "meas": "Measurable",
    "top": "Topological",
    "wellposed": "Well-Posed",
    "borel": "Borel",
    "info": "Information",
    "arch": "Architecture",
    "archs": "Architectures",
}
_DISPLAY_STRUCT_NOISE_PREFIXES: tuple[str, ...] = (
    "Decidable",
    "NeZero",
    "Subsingleton",
    "Inhabited",
)


def _split_camel_words(text: str) -> str:
    return re.sub(r"(?<=[a-z0-9])(?=[A-Z])|(?<=[A-Z])(?=[A-Z][a-z])", " ", text)


def _title_case_words(words: list[str]) -> str:
    out: list[str] = []
    for w in words:
        if not w:
            continue
        low = w.lower()
        if low in _CONTEXT_TITLE_ACRONYMS:
            out.append(_CONTEXT_TITLE_ACRONYMS[low])
        elif w.isupper() and len(w) <= 5:
            out.append(w)
        else:
            out.append(w[0].upper() + w[1:])
    return " ".join(out)


def format_context_display_title(ctx: dict[str, Any], scope: str | None = None) -> str:
    """Derive a clean, purely lexical human-readable title for a context (zero hardcoded tasks)."""
    cid = str(ctx.get("id") or "")
    desc = str(ctx.get("description") or "").strip()
    if cid.startswith("ctx_instance_"):
        m = re.search(r"\bfor\s+([A-Za-z][A-Za-z0-9_]*)\s*$", desc)
        if m:
            raw = _split_camel_words(m.group(1)).replace("_", " ")
            return f"{_title_case_words(raw.split())} (Instance)"
    if scope == "task_instance" and ": " in desc:
        after_colon = desc.split(": ", 1)[1]
        phrase = after_colon.split(" (", 1)[0].strip()
        if phrase and len(phrase) <= 64:
            return _title_case_words(phrase.replace("_", " ").split())
    stem = re.sub(r"^ctx_(?:instance_)?", "", cid)
    parts = [p for p in stem.split("_") if p]
    title = _title_case_words(parts) or cid
    if cid.startswith("ctx_instance_"):
        return f"{title} (Instance)"
    return title


def clean_display_structs(raw_structs: list[str] | None) -> list[str]:
    """Deduplicate and clean raw Lean `MetaM` typeclass/struct signatures for display."""
    cleaned: set[str] = set()
    for s in raw_structs or []:
        t = str(s).strip()
        if not t or "fun " in t or "→" in t:
            continue
        head = re.split(r"[\s\[]", t, maxsplit=1)[0].strip("()")
        short = head.rsplit(".", 1)[-1] if "." in head else head
        if not short or any(short.startswith(p) for p in _DISPLAY_STRUCT_NOISE_PREFIXES):
            continue
        cleaned.add(short)
    return sorted(cleaned)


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

    ctxs_by_id = {c["id"]: c for c in graph.get("contexts", []) if isinstance(c, dict) and "id" in c}
    manifests_by_ctx = _manifests_by_context(graph)
    ctx_nodes = []
    for ctx in sorted(graph.get("contexts", []), key=lambda c: c["id"]):
        ctx_id = ctx["id"]
        scope, inst_name = classify_context_scope(ctx_id, ctxs_by_id, manifests_by_ctx, ctx.get("signature_id"))
        roots = [make_class_node(c) for c in children_by_parent.get((ctx_id, None), [])]
        ctx_nodes.append({
            "id": f"ctx:{ctx_id}",
            "kind": "context",
            "context_id": ctx_id,
            "label": ctx_id,
            "display_title": format_context_display_title(ctx, scope),
            "scope": scope,
            "instance_name": inst_name,
            "description": str(ctx.get("description") or ""),
            "parent_context_ids": ctx.get("parent_ids", []),
            "active_structs": ctx.get("active_structs", []),
            "display_structs": clean_display_structs(ctx.get("active_structs", [])),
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

            if "inherited_true_count" in f and isinstance(f["inherited_true_count"], int):
                inherited_true = [
                    {k: v for k, v in item.items() if k != "tags"}
                    if isinstance(item, dict)
                    else {"closure_class_id": str(item), "covered_by_ceiling_ids": [], "redundant_sequent_ids": []}
                    for item in (f.get("inherited_true") or [])
                ]
                inherited_true_count = int(f["inherited_true_count"])
            elif "inherited_true" in f and isinstance(f["inherited_true"], list):
                inherited_true = [
                    {k: v for k, v in item.items() if k != "tags"}
                    if isinstance(item, dict)
                    else {"closure_class_id": str(item), "covered_by_ceiling_ids": [], "redundant_sequent_ids": []}
                    for item in f["inherited_true"]
                ]
                inherited_true_count = len(inherited_true)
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
                inherited_true_count = len(inherited_true)

            if "inherited_false_count" in f and isinstance(f["inherited_false_count"], int):
                inherited_false = [
                    {k: v for k, v in item.items() if k != "tags"}
                    if isinstance(item, dict)
                    else {"closure_class_id": str(item), "refuted_by_floor_ids": [], "redundant_sequent_ids": []}
                    for item in (f.get("inherited_false") or [])
                ]
                inherited_false_count = int(f["inherited_false_count"])
            elif "inherited_false" in f and isinstance(f["inherited_false"], list):
                inherited_false = [
                    {k: v for k, v in item.items() if k != "tags"}
                    if isinstance(item, dict)
                    else {"closure_class_id": str(item), "refuted_by_floor_ids": [], "redundant_sequent_ids": []}
                    for item in f["inherited_false"]
                ]
                inherited_false_count = len(inherited_false)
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
                inherited_false_count = len(inherited_false)

            entry_f: dict[str, Any] = {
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
                "inherited_true_count": inherited_true_count,
                "inherited_true": sorted(inherited_true, key=lambda x: x["closure_class_id"]),
                "false_floor": false_floor,
                "false_floor_sequents": dict(f.get("false_floor_sequents", {})),
                "inherited_false_count": inherited_false_count,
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
            }
            if f.get("claim_template") is not None:
                entry_f["claim_template"] = str(f["claim_template"])
            normalized.append(entry_f)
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


def resolve_frontier_grid(
    graph: dict[str, Any],
    classes_by_id: dict[str, dict[str, Any]],
    frontiers: list[dict[str, Any]],
) -> tuple[str, list[dict[str, Any]]]:
    """Use Lean-supplied `graph['frontier_grid']` when present; else derive untrusted multi-polarity cells."""
    props_by_id = {p["id"]: p for p in graph.get("propositions", [])}
    raw_grid = graph.get("frontier_grid")
    if isinstance(raw_grid, list) and raw_grid:
        normalized: list[dict[str, Any]] = []
        for c in raw_grid:
            if not isinstance(c, dict):
                continue
            tmpl = str(c.get("claim_template") or "unspecified")
            obs = str(
                c.get("observable_head")
                or deduce.OBSERVABLE_BY_TEMPLATE.get(tmpl, f"template:{tmpl}")
            )
            it_concls = sorted({str(x) for x in (c.get("inherited_true_conclusions") or [])})
            it_cnt = int(c["inherited_true_count"]) if isinstance(c.get("inherited_true_count"), int) else len(it_concls)
            cell_obj: dict[str, Any] = {
                "context_id": str(c["context_id"]),
                "closure_class_id": str(c["closure_class_id"]),
                "claim_template": tmpl,
                "observable_head": obs,
                "cell_status": str(c.get("cell_status") or "open-frontier"),
                "inherited_true_count": it_cnt,
                "certified_by_lean": bool(c.get("certified_by_lean", False)),
            }
            p_concls = sorted({str(x) for x in (c.get("proved_conclusions") or [])})
            d_concls = sorted({str(x) for x in (c.get("disproved_conclusions") or [])})
            if_concls = sorted({str(x) for x in (c.get("inherited_false_conclusions") or [])})
            op_conjs = sorted({str(x) for x in (c.get("open_conjectures") or [])})
            op_prov = sorted({str(x) for x in (c.get("open_provenance") or [])})
            if p_concls:
                cell_obj["proved_conclusions"] = p_concls
            if it_concls:
                cell_obj["inherited_true_conclusions"] = it_concls
            if d_concls:
                cell_obj["disproved_conclusions"] = d_concls
            if if_concls:
                cell_obj["inherited_false_conclusions"] = if_concls
            if op_conjs:
                cell_obj["open_conjectures"] = op_conjs
            if op_prov:
                cell_obj["open_provenance"] = op_prov
            normalized.append(cell_obj)
        normalized.sort(key=lambda x: (x["context_id"], x["claim_template"], x["closure_class_id"]))
        return "lean-graph", normalized

    derived = deduce.compute_frontier_grid(classes_by_id, frontiers, graph.get("sequents", []), props_by_id)
    return "untrusted-projection", derived


def resolve_missing_minimality_queue(graph: dict[str, Any]) -> tuple[str, list[dict[str, Any]]]:
    """Use Lean-supplied `graph['missing_minimality_queue']` when present; else derive untrusted queue."""
    props_by_id = {p["id"]: p for p in graph.get("propositions", [])}
    raw_q = graph.get("missing_minimality_queue")
    if isinstance(raw_q, list):
        normalized: list[dict[str, Any]] = []
        for item in raw_q:
            if not isinstance(item, dict):
                continue
            dropped_id = str(item["dropped_premise_id"])
            normalized.append({
                "sequent_id": str(item["sequent_id"]),
                "lean_decl": str(item.get("lean_decl") or ""),
                "context_id": str(item["context_id"]),
                "dropped_premise_id": dropped_id,
                "dropped_premise_pretty": str(
                    item.get("dropped_premise_pretty")
                    or props_by_id.get(dropped_id, {}).get("pretty", dropped_id)
                ),
                "kept_premise_ids": sorted(str(x) for x in (item.get("kept_premise_ids") or [])),
                "conclusion_id": str(item["conclusion_id"]),
                "remaining_to_seal_minimality": int(item.get("remaining_to_seal_minimality", 1)),
            })
        normalized.sort(
            key=lambda x: (
                x["remaining_to_seal_minimality"],
                x["context_id"],
                x["sequent_id"],
                x["dropped_premise_id"],
            )
        )
        return "lean-graph", normalized

    full_by_aset, _, _ = reconstruct_assumption_closures(graph)
    expanded_asets = [
        {**a, "closure_prop_ids": sorted(full_by_aset.get(a["id"], frozenset(a.get("closure_prop_ids", a.get("prop_ids", [])))))}
        for a in graph.get("assumption_sets", [])
    ]
    return "untrusted-projection", deduce.compute_missing_minimality_queue(
        graph.get("sequents", []), props_by_id, assumption_sets=expanded_asets
    )


def resolve_missing_witness_queue(graph: dict[str, Any]) -> tuple[str, list[dict[str, Any]]]:
    """Use Lean-supplied `graph['missing_witness_queue']` when present; else derive untrusted queue."""
    raw_q = graph.get("missing_witness_queue")
    if isinstance(raw_q, list):
        normalized: list[dict[str, Any]] = []
        for item in raw_q:
            if not isinstance(item, dict):
                continue
            normalized.append({
                "sequent_id": str(item["sequent_id"]),
                "lean_decl": str(item.get("lean_decl") or ""),
                "context_id": str(item["context_id"]),
                "unmet_carriers": sorted(str(x) for x in (item.get("unmet_carriers") or [])),
                "unmet_domain_preds": sorted(str(x) for x in (item.get("unmet_domain_preds") or [])),
                "unmet_nat_bounds": sorted(str(x) for x in (item.get("unmet_nat_bounds") or [])),
                "witness_hint": item.get("witness_hint"),
            })
        normalized.sort(key=lambda x: (x["context_id"], x["sequent_id"]))
        return "lean-graph", normalized

    return "untrusted-projection", deduce.compute_missing_witness_queue(graph.get("sequents", []))


M1_FROZEN_CTXS: frozenset[str] = frozenset({
    "ctx_bare", "ctx_top", "ctx_metric", "ctx_meas",
    "ctx_prob", "ctx_cost", "ctx_borel_prob", "ctx_full",
})


def _parse_scope_and_instance(
    raw_scope: Any,
    raw_instance: Any = None,
) -> tuple[str | None, str | None]:
    """Normalize JSON `AtlasScope` encodings (`core_general`, `m1_frozen`, `task_instance[:<name>]`)."""
    inst = str(raw_instance).strip() if isinstance(raw_instance, str) and raw_instance.strip() else None
    if isinstance(raw_scope, dict):
        kind = str(raw_scope.get("kind") or raw_scope.get("scope") or "").strip()
        name = raw_scope.get("name") or raw_scope.get("instance_name") or inst
        raw_scope = kind
        if isinstance(name, str) and name.strip():
            inst = name.strip()
    if not isinstance(raw_scope, str) or not raw_scope.strip():
        return None, inst
    s = raw_scope.strip()
    if s in ("m1_frozen", "m1_frozen_logic", "m1-frozen", "m1Frozen"):
        return "m1_frozen_logic", None
    if s in ("core_general", "core_general_dl", "core-general", "coreGeneral"):
        return "core_general_dl", None
    if s in ("task_instance", "task-instance", "taskInstance"):
        return "task_instance", inst or "unnamed"
    for prefix in ("task_instance:", "task-instance:", "taskInstance:"):
        if s.startswith(prefix):
            parsed = s[len(prefix):].strip()
            return "task_instance", parsed or inst or "unnamed"
    return None, inst


def _manifests_by_context(graph: dict[str, Any]) -> dict[str, dict[str, Any]]:
    by_ctx: dict[str, dict[str, Any]] = {}
    for m in sorted(graph.get("manifests", []), key=lambda x: str(x.get("manifest_id", ""))):
        if not isinstance(m, dict):
            continue
        for cid in m.get("context_ids", []) or []:
            if isinstance(cid, str) and cid not in by_ctx:
                by_ctx[cid] = m
    return by_ctx


def classify_context_scope(
    ctx_id: str,
    ctxs_by_id: dict[str, dict[str, Any]],
    manifests_by_ctx: dict[str, dict[str, Any]],
    signature_id: str | None = None,
) -> tuple[str, str | None]:
    """Dynamically classify a context into `('core_general_dl', None)`, `('m1_frozen_logic', None)`,
    or `('task_instance', <instance_name>)` with ZERO hardcoded task names."""
    if ctx_id in M1_FROZEN_CTXS or signature_id == "sig0":
        return "m1_frozen_logic", None
    ctx = ctxs_by_id.get(ctx_id) or {}
    sc, inst = _parse_scope_and_instance(ctx.get("scope"), ctx.get("instance_name"))
    if sc is not None:
        return sc, inst
    man = manifests_by_ctx.get(ctx_id)
    if man is not None:
        msc, minst = _parse_scope_and_instance(man.get("scope"), man.get("instance_name"))
        if msc is not None:
            return msc, minst
    if ctx_id.startswith("ctx_instance_"):
        return "task_instance", ctx_id.removeprefix("ctx_instance_") or "unnamed"
    return "core_general_dl", None


def _frontier_role_lookup(
    frontiers: list[dict[str, Any]],
    classes_by_id: dict[str, dict[str, Any]] | None = None,
    sequents: list[dict[str, Any]] | None = None,
) -> dict[tuple[str, str, str], str]:
    """Map `(context_id, conclusion_id, closure_class_id)` -> frontier role (lossless under compressed frontiers)."""
    roles: dict[tuple[str, str, str], str] = {}
    frontiers_by_ctx_concl: dict[tuple[str, str], dict[str, Any]] = {}
    for f in frontiers:
        ctx_id = f["context_id"]
        concl_id = f["conclusion_id"]
        if not concl_id:
            continue
        frontiers_by_ctx_concl[(ctx_id, concl_id)] = f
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

    if classes_by_id is not None and sequents is not None:
        cl_sets = {cid: frozenset(c["closure_prop_ids"]) for cid, c in classes_by_id.items()}
        for s in sequents:
            ctx_id = s.get("context_id", "")
            concl_id = s.get("conclusion_id", "")
            cid = s.get("closure_class_id", "")
            key = (ctx_id, concl_id, cid)
            if not cid or key in roles:
                continue
            cls = classes_by_id.get(cid)
            if cls is None or cls.get("consistency_status") == "refuted-inconsistent":
                continue
            f = frontiers_by_ctx_concl.get((ctx_id, concl_id))
            if f is None:
                continue
            cl_c = cl_sets[cid]
            if any(u in cl_sets and cl_sets[u] < cl_c for u in f.get("true_ceiling", [])):
                roles[key] = "inherited-true"
            elif any(v in cl_sets and cl_c < cl_sets[v] for v in f.get("false_floor", [])):
                roles[key] = "inherited-false"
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
    role_map = _frontier_role_lookup(frontiers, classes_by_id, graph.get("sequents", []))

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

        proof_obj = seq.get("proof") or {}
        ce_obj = seq.get("counterexample") or {}
        lean_decl = proof_obj.get("lean_decl") or ce_obj.get("lean_decl")
        axioms = sorted(proof_obj.get("axioms") or ce_obj.get("axioms") or [])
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
                proof_obj.get("certified_by_lean", False)
                or ce_obj.get("certified_by_lean", False)
            ),
            "lean_decl": lean_decl,
            "axioms": axioms,
            "nonvacuity_kernel_certified": bool(proof_obj.get("nonvacuity_kernel_certified", False)),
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

    ctxs_by_id = {c["id"]: c for c in graph.get("contexts", []) if isinstance(c, dict) and "id" in c}
    manifests_by_ctx = _manifests_by_context(graph)
    ctx_nodes = []
    for ctx in sorted(graph.get("contexts", []), key=lambda c: c["id"]):
        ctx_id = ctx["id"]
        scope, inst_name = classify_context_scope(ctx_id, ctxs_by_id, manifests_by_ctx, ctx.get("signature_id"))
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
                "display_title": format_context_display_title(ctx, scope),
                "scope": scope,
                "instance_name": inst_name,
                "description": str(ctx.get("description") or ""),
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
    uncond_by_ctx: dict[str, frozenset[str]] = {
        str(c["id"]): frozenset(c.get("unconditional_closure_prop_ids") or [])
        for c in graph.get("contexts", [])
        if isinstance(c, dict) and "id" in c
    }
    compact_nodes: list[dict[str, Any]] = []
    for k in sorted(classes_by_id.keys()):
        cls = classes_by_id[k]
        full_cl = set(cls["closure_prop_ids"])
        parent_cid = cls.get("canonical_tree_parent")
        if parent_cid is not None and parent_cid in classes_by_id:
            base_cl = set(classes_by_id[parent_cid]["closure_prop_ids"])
        else:
            base_cl = set(uncond_by_ctx.get(cls["context_id"], frozenset()))
        node = dict(cls)
        node["closure_size"] = len(full_cl)
        node["closure_prop_ids"] = sorted(full_cl - base_cl)
        compact_nodes.append(node)
    return {
        "schema_version": "1.0",
        "kind": "assumption-lattice-dag",
        "unconditional_closure_prop_ids_by_context": {
            cid: sorted(vals) for cid, vals in sorted(uncond_by_ctx.items()) if vals
        },
        "nodes": compact_nodes,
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
    frontier_grid: list[dict[str, Any]] | None = None,
    frontier_grid_source: str | None = None,
) -> dict[str, Any]:
    """Project Nested Region × Mechanical Lean Target Observable frontier, multi-polarity
    `(Region × Claim Template)` `frontier_grid[]`, and `[L_R, U_R]` bracket view."""
    props_by_id = {p["id"]: p for p in graph.get("propositions", [])}
    if frontier_grid is None or frontier_grid_source is None:
        frontier_grid_source, frontier_grid = resolve_frontier_grid(graph, classes_by_id, frontiers)
    bridge_by_class: dict[str, list[dict[str, Any]]] = defaultdict(list)
    for br in graph.get("bridge_regions", []):
        bridge_by_class[br["closure_class_id"]].append({
            "access_model": br["access_model"],
            "bridge_status": br["bridge_status"],
            "distance_metric": br.get("distance_metric", "unspecified"),
        })
    for cid in bridge_by_class:
        bridge_by_class[cid].sort(key=lambda x: (x["access_model"], x["bridge_status"], x["distance_metric"]))

    # Precompute strict supersets per consistent class for exact inherited-row collapse accounting
    consistent_by_ctx: dict[str, list[tuple[str, frozenset[str]]]] = defaultdict(list)
    for cls in classes_by_id.values():
        if cls.get("consistency_status", "unknown") != "refuted-inconsistent":
            consistent_by_ctx[cls["context_id"]].append(
                (cls["closure_class_id"], frozenset(cls["closure_prop_ids"]))
            )
    strict_supersets: dict[tuple[str, str], set[str]] = {}
    for ctx_id, items in consistent_by_ctx.items():
        for u_id, u_cl in items:
            strict_supersets[(ctx_id, u_id)] = {
                w_id for w_id, w_cl in items if u_cl < w_cl
            }

    brackets_by_key: dict[tuple[str, str, str], dict[str, Any]] = {}
    obs_by_ctx_class: dict[tuple[str, str], set[str]] = defaultdict(set)
    for b in sharp_brackets:
        key = (b["context_id"], b["closure_class_id"], b["observable_head"])
        brackets_by_key[key] = b
        obs_by_ctx_class[(b["context_id"], b["closure_class_id"])].add(b["observable_head"])

    frontiers_by_ctx_obs: dict[tuple[str, str], list[dict[str, Any]]] = defaultdict(list)
    inherited_row_candidates: set[tuple[str, str, str]] = set()
    for f in frontiers:
        ctx_id = f["context_id"]
        obs = f["observable_head"]
        frontiers_by_ctx_obs[(ctx_id, obs)].append(f)
        tc_set = set(f.get("true_ceiling", []))
        for cid in tc_set:
            obs_by_ctx_class[(ctx_id, cid)].add(obs)
            for w_id in strict_supersets.get((ctx_id, cid), ()):
                if w_id not in tc_set:
                    inherited_row_candidates.add((ctx_id, w_id, obs))
        for item in f.get("inherited_true", []):
            inherited_row_candidates.add((ctx_id, item["closure_class_id"], obs))
        for cid in f.get("false_floor", []):
            obs_by_ctx_class[(ctx_id, cid)].add(obs)
        for item in f.get("inherited_false", []):
            obs_by_ctx_class[(ctx_id, item["closure_class_id"])].add(obs)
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
    emitted_row_keys: set[tuple[str, str, str]] = set()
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
            has_inherited_ceiling = (ctx_id, cid, obs) in inherited_row_candidates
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
            elif has_false_floor:
                ceiling_status = "false-floor"
            elif has_inherited_false:
                ceiling_status = "inherited-false"
            elif open_items:
                ceiling_status = "open-frontier"
            elif has_inherited_ceiling:
                ceiling_status = "inherited-ceiling"
            else:
                ceiling_status = "none"

            # True Frontier Compression: collapse pure inherited-ceiling interior rows without brackets/open frontier
            if ceiling_status == "inherited-ceiling" and b is None and not open_items:
                continue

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

            emitted_row_keys.add((ctx_id, cid, obs))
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

    inherited_true_rows_collapsed = len(inherited_row_candidates - emitted_row_keys)

    bracket_counts: dict[str, int] = defaultdict(int)
    for b in sharp_brackets:
        bracket_counts[b["bracket_status"]] += 1

    collapsed_audit_count = sum(
        1 for s in graph.get("sequents", []) if classify_view_layer(s) == "audit"
    )
    total_inherited_compressed = sum(
        f.get("inherited_true_count", len(f.get("inherited_true", []))) for f in frontiers
    )

    region_labels: dict[str, str] = {
        cid: _region_label(cls, props_by_id)
        for cid, cls in sorted(classes_by_id.items())
    }

    compact_frontiers: list[dict[str, Any]] = []
    for f in frontiers:
        cf: dict[str, Any] = {
            "context_id": f["context_id"],
            "conclusion_id": f["conclusion_id"],
            "conclusion_pretty": f["conclusion_pretty"],
            "observable_head": f["observable_head"],
            "true_ceiling": f["true_ceiling"],
            "inherited_true_count": f.get("inherited_true_count", len(f.get("inherited_true", []))),
            "false_floor": f["false_floor"],
            "inherited_false_count": f.get("inherited_false_count", len(f.get("inherited_false", []))),
            "open_frontier": f["open_frontier"],
            "certified_by_lean": bool(f.get("certified_by_lean", False)),
        }
        if f.get("claim_template") is not None:
            cf["claim_template"] = f["claim_template"]
        if f.get("true_ceiling_sequents"):
            cf["true_ceiling_sequents"] = f["true_ceiling_sequents"]
        if f.get("inherited_true"):
            cf["inherited_true"] = f["inherited_true"]
        if f.get("false_floor_sequents"):
            cf["false_floor_sequents"] = f["false_floor_sequents"]
        if f.get("inherited_false"):
            cf["inherited_false"] = f["inherited_false"]
        if f.get("open_frontier_details"):
            cf["open_frontier_details"] = f["open_frontier_details"]
        if f.get("vacuous_classes"):
            cf["vacuous_classes"] = f["vacuous_classes"]
        if f.get("vacuous_sequents"):
            cf["vacuous_sequents"] = f["vacuous_sequents"]
        if f.get("inconsistent_classes"):
            cf["inconsistent_classes"] = f["inconsistent_classes"]
        compact_frontiers.append(cf)

    enriched_brackets = []
    for b in sharp_brackets:
        eb = dict(b)
        if not eb.get("open_sequents"):
            eb.pop("open_sequents", None)
        if eb.get("sealed_rate") is None:
            eb.pop("sealed_rate", None)
        enriched_brackets.append(eb)

    grid_counts: dict[str, int] = defaultdict(int)
    compact_grid: list[dict[str, Any]] = []
    for cell in frontier_grid:
        ec = dict(cell)
        grid_counts[ec["cell_status"]] += 1
        compact_grid.append(ec)

    return {
        "schema_version": "1.0",
        "kind": "frontier-brackets",
        "source_graph_schema": graph.get("schema_version", "1.0"),
        "frontiers_source": frontiers_source,
        "frontier_grid_source": frontier_grid_source,
        "brackets_source": brackets_source,
        "summary_counts": {
            "total_frontiers": len(frontiers),
            "total_frontier_grid_cells": len(compact_grid),
            "grid_covered_proved": grid_counts["covered-proved"],
            "grid_inherited_proved": grid_counts["inherited-proved"],
            "grid_covered_disproved": grid_counts["covered-disproved"],
            "grid_inherited_disproved": grid_counts["inherited-disproved"],
            "grid_covered_mixed": grid_counts["covered-mixed"],
            "grid_open_frontier": grid_counts["open-frontier"],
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
            "boundary_matrix_rows": len(matrix_rows),
            "inherited_true_rows_collapsed": inherited_true_rows_collapsed,
            "collapsed_audit_sequents": collapsed_audit_count,
        },
        "region_labels": region_labels,
        "frontiers": compact_frontiers,
        "frontier_grid": compact_grid,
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
        f"- **Frontiers Source:** `{fb['frontiers_source']}` · **Frontier Grid Source:** `{fb.get('frontier_grid_source', 'untrusted-projection')}` · **Brackets Source:** `{fb['brackets_source']}`",
        f"- **Top-Down Per-Proposition Frontiers:** {sc['total_frontiers']} targets (`true_ceiling`={sc['total_true_ceiling_entries']}, collapsed `inherited_true`={sc['total_inherited_compressed_entries']}, `false_floor`={sc['total_false_floor_entries']}, `open_frontier`={sc['total_open_frontier_entries']})",
        f"- **Multi-Polarity `(Region × Claim Template)` Grid:** {sc.get('total_frontier_grid_cells', 0)} cells (`covered-proved`={sc.get('grid_covered_proved', 0)}, `inherited-proved`={sc.get('grid_inherited_proved', 0)}, `covered-disproved`={sc.get('grid_covered_disproved', 0)}, `inherited-disproved`={sc.get('grid_inherited_disproved', 0)}, `covered-mixed`={sc.get('grid_covered_mixed', 0)}, `open-frontier`={sc.get('grid_open_frontier', 0)})",
        f"- **`[L_R, U_R]` Sharp Brackets:** {sc['total_brackets']} cells (`sealed`={sc['sealed_brackets']}, `open-gap`={sc['open_gap_brackets']}, `upper-only`={sc['upper_only_brackets']}, `lower-only`={sc['lower_only_brackets']}, `open`={sc['open_brackets']})",
        f"- **Boundary Matrix Rows (Frontier-Compressed):** {sc.get('boundary_matrix_rows', len(fb['matrix_rows']))} boundary/bracket rows (`{sc.get('inherited_true_rows_collapsed', 0)}` pure `inherited-ceiling` interior rows losslessly collapsed)",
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
        inh = str(f.get("inherited_true_count", len(f.get("inherited_true", []))))
        ff = ", ".join(f"`{c[-8:]}`" for c in f["false_floor"]) or "—"
        op = str(len(f.get("open_frontier", [])))
        lines.append(
            f"| `{f['context_id']}` | `{f['observable_head']}` | {_md_cell(f['conclusion_pretty'], 58)} | {tc} | {inh} | {ff} | {op} |"
        )
    grid = fb.get("frontier_grid", [])
    region_labels = fb.get("region_labels", {})
    if grid:
        boundary_grid = [c for c in grid if c.get("cell_status") != "inherited-proved"]
        collapsed_grid = len(grid) - len(boundary_grid)
        lines += [
            "",
            "## Multi-Polarity `(Region × Claim Template)` Generative Frontier Grid",
            "",
            f"*Showing {len(boundary_grid)} boundary cells ({collapsed_grid} purely `inherited-proved` interior cells collapsed — see `frontier-brackets.json` for full cell index).*",
            "",
            "| Context | Region | Claim Template | Cell Status | Proved / Inherited+ | Disproved / Inherited− | Open Conjectures |",
            "|---|---|---|---|---:|---:|---:|",
        ]
        grid_cids = {c["closure_class_id"] for c in boundary_grid}
        grid_short_ids = _build_short_class_ids(grid_cids)
        for cell in boundary_grid:
            reg = _md_region_cell(
                region_labels.get(cell["closure_class_id"], cell.get("region_label", cell["closure_class_id"])),
                cell["closure_class_id"],
                grid_short_ids,
                max_len=48,
                force_tag=True,
            )
            it_cnt = cell.get("inherited_true_count", len(cell.get("inherited_true_conclusions", [])))
            pos_str = f"{len(cell.get('proved_conclusions', []))} / {it_cnt}"
            neg_str = f"{len(cell.get('disproved_conclusions', []))} / {len(cell.get('inherited_false_conclusions', []))}"
            op_cnt = len(cell.get("open_conjectures", []))
            lines.append(
                f"| `{cell['context_id']}` | {reg} | `{cell['claim_template']}` | `{cell['cell_status']}` | {pos_str} | {neg_str} | {op_cnt} |"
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
    role_map = _frontier_role_lookup(frontiers, classes_by_id, seqs)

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
    sequent_role_counts: dict[str, int] = defaultdict(int)

    substantive_count = 0
    audit_only_count = 0
    inherited_collapsed_count = 0

    for s in seqs:
        srole = str(s.get("sequent_role") or (
            "logical-helper" if s.get("tier") == "tier1-logical" else "unspecified"
        ))
        sequent_role_counts[srole] += 1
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
            "nonvacuity_kernel_certified": (
                bool(proof["nonvacuity_kernel_certified"])
                if "nonvacuity_kernel_certified" in proof
                else None
            ),
            "axioms": axioms_list,
            "certified_by_lean": cert_flag,
            "used_library_decls_count": int(
                proof.get("used_library_decl_count", len(proof.get("used_library_decls", [])))
            ),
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
    for section in ("bridge_transfers", "isolation_theorems", "enumeration_theorems", "manifests"):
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
    manifests_clean = [
        {k: v for k, v in item.items() if k != "tags"}
        for item in sorted(graph.get("manifests", []), key=lambda x: str(x.get("manifest_id", x.get("lean_decl", ""))))
        if isinstance(item, dict)
    ]

    ctxs_by_id = {c["id"]: c for c in graph.get("contexts", []) if isinstance(c, dict) and "id" in c}
    manifests_by_ctx = _manifests_by_context(graph)

    def _empty_scope_counts() -> dict[str, int]:
        return {
            "total": 0,
            "proved_nonvacuous": 0,
            "proved_unwitnessed": 0,
            "native_composed": 0,
            "disproved": 0,
            "proved_subset_minimal": 0,
        }

    core_counts = _empty_scope_counts()
    m1_counts = _empty_scope_counts()
    task_instance_labs: dict[str, dict[str, Any]] = {}

    # Pre-seed task_instance_labs from declared task_instance contexts & manifests so 0-sequent instances stay visible
    for ctx_id in sorted(ctxs_by_id.keys()):
        sc_kind, inst_name = classify_context_scope(ctx_id, ctxs_by_id, manifests_by_ctx)
        if sc_kind == "task_instance" and inst_name:
            entry = task_instance_labs.setdefault(
                inst_name, {**_empty_scope_counts(), "context_ids": []}
            )
            if ctx_id not in entry["context_ids"]:
                entry["context_ids"].append(ctx_id)
    for m in manifests_clean:
        msc, minst = _parse_scope_and_instance(m.get("scope"), m.get("instance_name"))
        if msc == "task_instance" and minst:
            entry = task_instance_labs.setdefault(
                minst, {**_empty_scope_counts(), "context_ids": []}
            )
            for cid in sorted(m.get("context_ids", []) or []):
                if cid not in entry["context_ids"]:
                    entry["context_ids"].append(cid)

    for s in seqs:
        ctx_s = s.get("context_id", "")
        sc_kind, inst_name = classify_context_scope(
            ctx_s, ctxs_by_id, manifests_by_ctx, signature_id=s.get("signature_id")
        )
        if sc_kind == "m1_frozen_logic":
            sb = m1_counts
        elif sc_kind == "task_instance" and inst_name:
            sb = task_instance_labs.setdefault(
                inst_name, {**_empty_scope_counts(), "context_ids": []}
            )
            if ctx_s and ctx_s not in sb["context_ids"]:
                sb["context_ids"].append(ctx_s)
        else:
            sb = core_counts
        sb["total"] += 1
        if s.get("status") == "proved-nonvacuous":
            sb["proved_nonvacuous"] += 1
        elif s.get("status") == "proved-unwitnessed":
            sb["proved_unwitnessed"] += 1
        if (s.get("proof") or {}).get("kind") == "native-composed":
            sb["native_composed"] += 1
        if s.get("status") == "disproved":
            sb["disproved"] += 1
        if s.get("proved_subset_minimal"):
            sb["proved_subset_minimal"] += 1

    for inst_name in task_instance_labs:
        task_instance_labs[inst_name]["context_ids"] = sorted(
            set(task_instance_labs[inst_name]["context_ids"])
        )

    scope_breakdown: dict[str, Any] = {
        "core_general_dl": core_counts,
        "m1_frozen_logic": m1_counts,
        "task_instance_labs": {k: task_instance_labs[k] for k in sorted(task_instance_labs.keys())},
    }

    min_q_source, missing_min_queue = resolve_missing_minimality_queue(graph)
    wit_q_source, missing_wit_queue = resolve_missing_witness_queue(graph)
    kernel_nonvac_cnt = sum(
        1 for s in seqs if (s.get("proof") or {}).get("nonvacuity_kernel_certified") is True
    )

    return {
        "schema_version": "1.0",
        "kind": "audit-view",
        "source_graph_schema": graph.get("schema_version", "1.0"),
        "scope_breakdown": scope_breakdown,
        "sequent_role_counts": {k: sequent_role_counts[k] for k in sorted(sequent_role_counts.keys())},
        "toggle_summary": {
            "total_sequents": len(seqs),
            "substantive_count": substantive_count,
            "audit_only_count": audit_only_count,
            "inherited_collapsed_count": inherited_collapsed_count,
            "canonical_claim_count": sequent_role_counts["canonical-claim"],
            "supporting_lemma_count": sequent_role_counts["supporting-lemma"],
            "logical_helper_count": sequent_role_counts["logical-helper"],
            "tier1_logical_count": len(tier1_helpers),
            "vacuous_count": len(vacuity_checks),
            "drop_one_countermodel_count": len(drop_one_countermodels),
            "proved_subset_minimal_count": len(proved_minimal_records),
            "nonvacuity_kernel_certified_count": kernel_nonvac_cnt,
            "missing_minimality_queue_count": len(missing_min_queue),
            "missing_minimality_one_away_count": sum(
                1 for item in missing_min_queue if item["remaining_to_seal_minimality"] == 1
            ),
            "missing_witness_queue_count": len(missing_wit_queue),
            "isolation_theorem_count": len(isolation_clean),
            "enumeration_theorem_count": len(enum_clean),
            "manifest_count": len(manifests_clean),
            "closure_class_count": len(classes_by_id),
        },
        "tier1_logical_helpers": tier1_helpers,
        "vacuity_checks": vacuity_checks,
        "drop_one_minimality_countermodels": drop_one_countermodels,
        "proved_subset_minimal_sequents": proved_minimal_records,
        "missing_minimality_queue_source": min_q_source,
        "missing_minimality_queue": missing_min_queue,
        "missing_witness_queue_source": wit_q_source,
        "missing_witness_queue": missing_wit_queue,
        "manifests": manifests_clean,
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
        f"- **Sequent Role Separation (`ClaimGrammar`):** `canonical-claim`={ts.get('canonical_claim_count', 0)}, `supporting-lemma`={ts.get('supporting_lemma_count', 0)}, `logical-helper`={ts.get('logical_helper_count', 0)}",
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
        f"- **Loaded Pure-Lean Manifests:** {ts.get('manifest_count', 0)}",
        "",
        "## 6. Honest Scope Separation (Core General DL/SLT vs. Task-Instance Labs vs. M1 Frozen Logic)",
        "",
        "| Scope Bucket | Total Sequents | `proved-nonvacuous` | `proved-unwitnessed` | `native-composed` | `disproved` | `proved_subset_minimal` |",
        "|---|---:|---:|---:|---:|---:|---:|",
    ]
    sb_map = audit.get("scope_breakdown", {})
    cg = sb_map.get("core_general_dl", {})
    lines.append(
        f"| Core General DL / SLT (`Setting`, `Contexts`, `Bridge`, `Dynamics`, `Learning`) "
        f"| {cg.get('total', 0)} | {cg.get('proved_nonvacuous', 0)} | {cg.get('proved_unwitnessed', 0)} "
        f"| {cg.get('native_composed', 0)} | {cg.get('disproved', 0)} | {cg.get('proved_subset_minimal', 0)} |"
    )
    inst_labs = sb_map.get("task_instance_labs", {})
    for inst_name in sorted(inst_labs.keys()):
        ic = inst_labs[inst_name]
        ctx_str = ", ".join(f"`{c}`" for c in ic.get("context_ids", [])) or "*(manifest)*"
        lines.append(
            f"| Task-Instance Lab `{inst_name}` ({ctx_str}) "
            f"| {ic.get('total', 0)} | {ic.get('proved_nonvacuous', 0)} | {ic.get('proved_unwitnessed', 0)} "
            f"| {ic.get('native_composed', 0)} | {ic.get('disproved', 0)} | {ic.get('proved_subset_minimal', 0)} |"
        )
    m1 = sb_map.get("m1_frozen_logic", {})
    lines.append(
        f"| M1 Frozen Logic & Isolation Foundation (`sig0`) "
        f"| {m1.get('total', 0)} | {m1.get('proved_nonvacuous', 0)} | {m1.get('proved_unwitnessed', 0)} "
        f"| {m1.get('native_composed', 0)} | {m1.get('disproved', 0)} | {m1.get('proved_subset_minimal', 0)} |"
    )

    min_q = audit.get("missing_minimality_queue", [])
    lines += [
        "",
        f"## 7. Missing Minimality Countermodel Queue (Source: `{audit.get('missing_minimality_queue_source', 'untrusted-projection')}`)",
        "",
        f"- **Queued Drop-One Targets:** {len(min_q)} ({ts.get('missing_minimality_one_away_count', 0)} one countermodel away from sealing `proved_subset_minimal = true`)",
        "",
        "| Remaining | Sequent ID | Context | Dropped Premise | Lean Declaration |",
        "|---:|---|---|---|---|",
    ]
    for item in min_q[:50]:
        lines.append(
            f"| {item['remaining_to_seal_minimality']} | `{item['sequent_id']}` | `{item['context_id']}` "
            f"| {_md_cell(item['dropped_premise_pretty'], 52)} | `{item['lean_decl'] or '—'}` |"
        )
    if len(min_q) > 50:
        lines.append(f"| … | *({len(min_q) - 50} additional queued items in `audit-view.json`)* | — | — | — |")
    if not min_q:
        lines.append("| — | *(none — all premises sealed or redundant)* | — | — | — |")

    wit_q = audit.get("missing_witness_queue", [])
    lines += [
        "",
        f"## 8. Missing Tier-A Kernel Witness Queue (Source: `{audit.get('missing_witness_queue_source', 'untrusted-projection')}`)",
        "",
        f"- **`proved-unwitnessed` Theorems Awaiting Tier-A Kernel Witness:** {len(wit_q)}",
        "",
        "| Sequent ID | Context | Lean Declaration | Unmet Carriers / Predicates / Bounds |",
        "|---|---|---|---|",
    ]
    for item in wit_q[:50]:
        unmet_parts = []
        if item.get("unmet_carriers"):
            unmet_parts.append("carriers: " + ", ".join(item["unmet_carriers"][:3]))
        if item.get("unmet_domain_preds"):
            unmet_parts.append("preds: " + ", ".join(item["unmet_domain_preds"][:3]))
        if item.get("unmet_nat_bounds"):
            unmet_parts.append("bounds: " + ", ".join(item["unmet_nat_bounds"][:3]))
        unmet_str = _md_cell("; ".join(unmet_parts) or "*(awaiting Tier-A instantiation)*", 64)
        lines.append(
            f"| `{item['sequent_id']}` | `{item['context_id']}` | `{item['lean_decl'] or '—'}` | {unmet_str} |"
        )
    if len(wit_q) > 50:
        lines.append(f"| *({len(wit_q) - 50} additional unwitnessed items in `audit-view.json`)* | — | — | — |")
    if not wit_q:
        lines.append("| *(none — 100% Tier-A kernel-witnessed)* | — | — | — |")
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
    open_claims: dict[str, Any] | None = None,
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
            f"{fb_sc['total_frontiers']} per-proposition frontiers (collapsed `inherited_true`={fb_sc['total_inherited_compressed_entries']}, `open_frontier`={fb_sc['total_open_frontier_entries']}); "
            f"{fb_sc.get('total_frontier_grid_cells', 0)} `(Region × Template)` grid cells (`covered-proved`={fb_sc.get('grid_covered_proved', 0)}, `inherited-proved`={fb_sc.get('grid_inherited_proved', 0)}, `covered-disproved`={fb_sc.get('grid_covered_disproved', 0)}, `inherited-disproved`={fb_sc.get('grid_inherited_disproved', 0)}, `covered-mixed`={fb_sc.get('grid_covered_mixed', 0)}, `open-frontier`={fb_sc.get('grid_open_frontier', 0)}); "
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
            f"{au_ts['substantive_count']} substantive leaves vs. {au_ts['audit_only_count']} audit-only leaves (`tier1-logical`={au_ts['tier1_logical_count']}, vacuity={au_ts['vacuous_count']}, drop-one countermodels={au_ts['drop_one_countermodel_count']}); "
            f"roles: `canonical-claim`={au_ts.get('canonical_claim_count', 0)}, `supporting-lemma`={au_ts.get('supporting_lemma_count', 0)}, `logical-helper`={au_ts.get('logical_helper_count', 0)}"
        )
    if open_claims is not None:
        oc_sc = open_claims["summary_counts"]
        oc_cg = open_claims.get("claim_grammar") or {}
        lines.append(
            f"- **Closed `ClaimGrammar` & *A Priori* Open-Claim Grid (`open-claims.md`):** "
            f"{oc_cg.get('total_forms', 0)} algebraic forms ({oc_cg.get('admissible_forms', 0)} admissible, {oc_cg.get('inadmissible_forms', 0)} `n/a`); "
            f"{oc_sc['total_cells']} `(Region × Observable × Modality)` cells "
            f"(`proved-direct`={oc_sc['effective_proved_direct']}, `disproved`={oc_sc['effective_disproved']}, "
            f"`formal-open`={oc_sc['effective_formal_open']}, `prose-open`={oc_sc['effective_prose_open']}, "
            f"`unexplored-open`={oc_sc['effective_unexplored_open']}, `n/a`={oc_sc['na_cells']}); "
            f"unified inventory: {oc_sc['total_lean_open_frontiers']} Lean `OpenFrontier_*`, "
            f"{oc_sc['total_atlas_open_cards']} open atlas cards, {oc_sc['total_programme_open_targets']} open programme targets"
        )
    if audit_view is not None:
        au_ts = audit_view["toggle_summary"]
        lines.append(
            f"- **Research Work Queues (`audit-view.md`):** "
            f"missing-minimality={au_ts.get('missing_minimality_queue_count', 0)} ({au_ts.get('missing_minimality_one_away_count', 0)} one countermodel away from sealing), "
            f"missing-tierA-witness={au_ts.get('missing_witness_queue_count', 0)}"
        )
        sb = audit_view.get("scope_breakdown", {})
        if sb:
            cg = sb.get("core_general_dl", {})
            m1 = sb.get("m1_frozen_logic", {})
            inst_labs = sb.get("task_instance_labs", {})
            parts = [
                f"core-general-dl={cg.get('total', 0)} ({cg.get('native_composed', 0)} composed, {cg.get('proved_subset_minimal', 0)} minimal)",
            ]
            if inst_labs:
                for inst_name in sorted(inst_labs.keys()):
                    ic = inst_labs[inst_name]
                    parts.append(
                        f"task-instance[{inst_name}]={ic.get('total', 0)} ({ic.get('native_composed', 0)} composed, {ic.get('proved_subset_minimal', 0)} minimal)"
                    )
            else:
                parts.append("task-instance-labs=0")
            parts.append(
                f"m1-frozen-logic={m1.get('total', 0)} ({m1.get('proved_subset_minimal', 0)} minimal)"
            )
            lines.append(
                f"- **Scope Separation (General Core vs. Task-Instance Labs vs. M1 Frozen):** {', '.join(parts)}"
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


_CAPABILITY_TO_BASE_CONTEXTS: dict[str, tuple[str, ...]] = {
    "risk-limit": ("ctx_singular_slt",),
    "horizon": ("ctx_sequence_icl",),
    "distribution": ("ctx_generative_dro", "ctx_l3_contexts"),
    "feedback": ("ctx_l3_contexts",),
    "dataset-stability": ("ctx_coupled_stability", "ctx_coupled_stability_robustness"),
    "perturbations": ("ctx_coupled_stability", "ctx_coupled_stability_robustness"),
    "descent": ("ctx_training_dynamics",),
    "features": ("ctx_training_dynamics",),
    "holdout": ("ctx_setting_iid",),
    "shift": ("ctx_setting_bridge_near",),
    "testing": ("ctx_setting_bridge_near",),
}

_ASSUMPTION_TO_BASE_CONTEXTS: dict[str, tuple[str, ...]] = {
    "deep-linear-family": ("ctx_singular_slt",),
    "sequence-target": ("ctx_sequence_icl",),
    "latent-observation": ("ctx_generative_dro", "ctx_l3_contexts"),
    "score-target": ("ctx_generative_dro", "ctx_l3_contexts"),
    "adaptive-feedback": ("ctx_l3_contexts",),
    "adapter-updates": ("ctx_l3_contexts",),
    "iid-dataset": ("ctx_setting_iid",),
    "finite-structured-target": ("ctx_setting_bridge_near", "ctx_setting_iid"),
}


def _read_atlas_theorem_card_meta(atlas_card_id: str) -> dict[str, Any]:
    """Read TOML frontmatter (`+++ ... +++`) of `atlas/theorems/<atlas_card_id>.md` if present."""
    card_path = ROOT / "atlas" / "theorems" / f"{atlas_card_id}.md"
    if not card_path.exists():
        return {}
    text = card_path.read_text(encoding="utf-8")
    parts = text.split("+++")
    if len(parts) < 3:
        return {}
    try:
        return tomllib.loads(parts[1])
    except Exception:
        return {}


def build_programme_coverage(graph: dict[str, Any]) -> dict[str, Any]:
    """Deterministically map `atlas/programme/{scope,claims}.toml` onto Lean-certified `graph.json`.

    100% task-agnostic & dynamic:
    - Maps profiles to universal Layer-1 contexts via `scope.toml` metadata (`contexts`,
      `capabilities`, `assumptions`) plus descendant contexts in `graph.json` (and dynamic
      `task_instance` contexts for structured/testing profiles).
    - Maps targets via `claims.toml` (`lean_decls` and `atlas` theorem-card `lean = [...]`
      frontmatter) + certified `spec_claims[]` against `proof.lean_decl` of
      `proved-nonvacuous` & `certified_by_lean` sequents in `graph.json`.

    UNTRUSTED PROJECTION (0% Python TCB): never stamps `certified_by_lean` on programme items
    themselves. Strictly tag-independent.
    """
    scope_path = ROOT / "atlas" / "programme" / "scope.toml"
    claims_path = ROOT / "atlas" / "programme" / "claims.toml"
    scope_data = tomllib.loads(scope_path.read_text(encoding="utf-8")) if scope_path.exists() else {}
    claims_data = tomllib.loads(claims_path.read_text(encoding="utf-8")) if claims_path.exists() else {}

    ctxs_by_id = {c["id"]: c for c in graph.get("contexts", []) if isinstance(c, dict) and "id" in c}
    ctx_ids = set(ctxs_by_id.keys())
    manifests_by_ctx = _manifests_by_context(graph)

    children_by_ctx: dict[str, list[str]] = defaultdict(list)
    task_instance_ctx_ids: set[str] = set()
    for cid, cobj in ctxs_by_id.items():
        for par in cobj.get("parent_ids", []) or []:
            children_by_ctx[par].append(cid)
        sc_kind, _ = classify_context_scope(cid, ctxs_by_id, manifests_by_ctx)
        if sc_kind == "task_instance":
            task_instance_ctx_ids.add(cid)

    def _expand_descendants(seeds: set[str], include_task_instances: bool) -> list[str]:
        out: set[str] = set()
        queue = sorted(s for s in seeds if s in ctx_ids)
        while queue:
            cur = queue.pop(0)
            if cur in out:
                continue
            if cur in task_instance_ctx_ids and not include_task_instances:
                continue
            out.add(cur)
            for ch in sorted(children_by_ctx.get(cur, [])):
                if ch not in out:
                    queue.append(ch)
        if include_task_instances:
            out |= task_instance_ctx_ids
        return sorted(out)

    cert_proved_seqs: dict[str, dict[str, Any]] = {}
    proved_sids_by_decl: dict[str, list[str]] = defaultdict(list)
    for s in graph.get("sequents", []):
        proof = s.get("proof") or {}
        if (
            s.get("status") == "proved-nonvacuous"
            and bool(proof.get("certified_by_lean"))
            and proof.get("nonvacuity_kernel_certified") is True
        ):
            cert_proved_seqs[s["id"]] = s
            decl = proof.get("lean_decl")
            if isinstance(decl, str) and decl.strip():
                proved_sids_by_decl[decl.strip()].append(s["id"])

    spec_decls_by_atlas_card: dict[str, set[str]] = defaultdict(set)
    for sc in graph.get("spec_claims", []):
        if isinstance(sc, dict) and sc.get("certified_by_lean"):
            sound_decls = [str(d) for d in (sc.get("sound_lean_decls") or []) if isinstance(d, str)]
            for ac in sc.get("atlas_cards", []) or []:
                if isinstance(ac, str) and ac.strip():
                    spec_decls_by_atlas_card[ac.strip()].update(sound_decls)

    profile_contexts: dict[str, list[str]] = {}
    profiles_out: list[dict[str, Any]] = []
    for p in sorted(scope_data.get("profile", []), key=lambda x: x["id"]):
        pid = p["id"]
        caps = list(p.get("capabilities", []))
        assumps = list(p.get("assumptions", []))
        include_inst = ("testing" in caps) or ("finite-structured-target" in assumps)
        explicit_ctxs = p.get("contexts")
        if isinstance(explicit_ctxs, list) and explicit_ctxs:
            seed_ctxs = {str(c) for c in explicit_ctxs if str(c) in ctx_ids}
        else:
            seed_ctxs = set()
            for cap in caps:
                for base_c in _CAPABILITY_TO_BASE_CONTEXTS.get(cap, ()):
                    if base_c in ctx_ids:
                        seed_ctxs.add(base_c)
            for asm in assumps:
                for base_c in _ASSUMPTION_TO_BASE_CONTEXTS.get(asm, ()):
                    if base_c in ctx_ids:
                        seed_ctxs.add(base_c)
            if not seed_ctxs and "ctx_setting_wellposed" in ctx_ids:
                seed_ctxs.add("ctx_setting_wellposed")
        mapped_ctxs = _expand_descendants(seed_ctxs, include_task_instances=include_inst)
        profile_contexts[pid] = mapped_ctxs
        profiles_out.append({
            "profile_id": pid,
            "title": p.get("title", pid),
            "formal_context_ids": mapped_ctxs,
            "capabilities": caps,
        })

    targets_out: list[dict[str, Any]] = []
    status_counts: dict[str, int] = defaultdict(int)
    for t in sorted(claims_data.get("target", []), key=lambda x: x["id"]):
        tid = t["id"]
        prof = t.get("profile", "")
        raw_status = t.get("status", "target")
        candidate_decls: set[str] = set()
        for d in t.get("lean_decls", []) or []:
            if isinstance(d, str) and d.strip():
                candidate_decls.add(d.strip())
        atlas_card_id = t.get("atlas")
        card_meta: dict[str, Any] = {}
        if isinstance(atlas_card_id, str) and atlas_card_id.strip():
            card_meta = _read_atlas_theorem_card_meta(atlas_card_id.strip())
            for d in card_meta.get("lean", []) or []:
                if isinstance(d, str) and d.strip():
                    candidate_decls.add(d.strip())
            candidate_decls.update(spec_decls_by_atlas_card.get(atlas_card_id.strip(), set()))

        linked_ids = sorted({
            sid
            for decl in sorted(candidate_decls)
            for sid in proved_sids_by_decl.get(decl, [])
            if sid in cert_proved_seqs
        })
        card_status = str(card_meta.get("status") or "")
        if linked_ids:
            eff_status = "lean-certified-in-graph"
        elif raw_status == "published" or card_status == "published":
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
            "formal_context_ids": list(profile_contexts.get(prof, [])),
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


_PROGRAMME_FORM_TO_CELL: dict[str, tuple[str, str]] = {
    "recover-law": ("identifiability", "universal"),
    "approximation": ("approximation", "upper"),
    "separation": ("approximation", "separation"),
    "training-rate": ("optimization", "upper"),
    "endpoint": ("optimization", "exact"),
    "feature-learning": ("representation", "lower"),
    "risk": ("population-risk", "upper"),
    "risk-lower": ("population-risk", "lower"),
    "risk-limit": ("population-risk", "exact"),
    "heldout-law": ("generalization", "universal"),
    "robustness": ("perturbation-robustness", "upper"),
    "comparison": ("resource-tradeoff", "separation"),
    "width-limit": ("representation", "exact"),
    "compute-frontier": ("resource-tradeoff", "upper"),
    "horizon": ("population-risk", "upper"),
    "generation": ("distribution-discrepancy", "upper"),
    "regret": ("regret", "upper"),
    "structure-test": ("bridge-testability", "upper"),
    "shift-risk": ("population-risk", "upper"),
    "initialization-scale": ("representation", "exact"),
    "internal-intervention": ("perturbation-robustness", "upper"),
    "calibration": ("generalization", "upper"),
    "dataset-stability": ("stability-privacy", "upper"),
    "sample-scaling": ("sample-query-complexity", "upper"),
}

_PROGRAMME_PROFILE_TO_REGION: dict[str, str] = {
    "linear-plateau": "reg_singular_slt",
    "finite-mlp": "reg_arch_depth_hierarchy",
    "conv-residual": "reg_arch_depth_hierarchy",
    "transformer-sequence": "reg_sequence_icl",
    "recurrent-state": "reg_sequence_icl",
    "wide-feature": "reg_feature_learning",
    "latent-variable": "reg_generative_models",
    "score-diffusion": "reg_generative_models",
    "online-neural": "reg_adaptive_interactive",
    "structured-tasks": "reg_iid_finite_class",
    "pretrained-adaptation": "reg_two_law_shift",
}


def _load_open_atlas_theorem_cards() -> list[dict[str, Any]]:
    """Read open/sourced-open cards from `atlas/theorems/*.md` deterministically (tag-independent)."""
    cards_dir = ROOT / "atlas" / "theorems"
    if not cards_dir.exists():
        return []
    out: list[dict[str, Any]] = []
    for path in sorted(cards_dir.glob("*.md")):
        if path.name == "README.md":
            continue
        text = path.read_text(encoding="utf-8")
        parts = text.split("+++")
        if len(parts) < 3:
            continue
        try:
            meta = tomllib.loads(parts[1])
        except Exception:
            continue
        status = str(meta.get("status") or "")
        if status not in ("open", "sourced-open", "conjecture"):
            continue
        out.append({
            "id": str(meta.get("id") or path.stem),
            "title": str(meta.get("title") or path.stem.replace("-", " ")),
            "status": status,
            "quantity": str(meta.get("quantity") or "T4"),
            "modality": str(meta.get("modality") or "upper"),
            "region": sorted(str(r) for r in (meta.get("region") or []) if isinstance(r, str)),
            "card_path": str(path.relative_to(ROOT)),
        })
    return out


def build_open_claims_view(
    graph: dict[str, Any],
    prog_cov: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Deterministically project the unified *a priori* Open-Claim Grid (`open-claims.json`).

    Reconciles:
      1. Lean-certified `claim_grammar` (6 × 13 × 6 = 468 forms) and `systematic_open_grid`
         (13 canonical regions × 78 forms = 1,014 cells) from `atlas/graph.json`,
      2. ALL formal Lean `OpenFrontier_*` sequents in `graph['sequents']` (general core + task instances),
      3. Open `atlas/theorems/*.md` cards and open `atlas/programme/claims.toml` targets as
         strictly untrusted `prose-open` overlays (`trusted: False`, zero Python TCB).
    """
    if prog_cov is None:
        prog_cov = build_programme_coverage(graph)

    raw_cg = graph.get("claim_grammar")
    raw_sog = graph.get("systematic_open_grid")
    has_lean_grid = isinstance(raw_cg, dict) and isinstance(raw_sog, dict)

    ctxs_by_id = {c["id"]: c for c in graph.get("contexts", []) if isinstance(c, dict) and "id" in c}
    manifests_by_ctx = _manifests_by_context(graph)

    # 1. Collect ALL Lean-registered OpenFrontier_* sequents from graph['sequents'] (zero dropped!)
    lean_open_frontiers: list[dict[str, Any]] = []
    for s in sorted(graph.get("sequents", []), key=lambda x: x["id"]):
        if s.get("status") != "uninvestigated":
            continue
        proof = s.get("proof") or {}
        decl = proof.get("open_frontier_decl")
        if not isinstance(decl, str) or not decl.strip():
            continue
        ctx_id = str(s.get("context_id") or "")
        sc_kind, inst_name = classify_context_scope(
            ctx_id, ctxs_by_id, manifests_by_ctx, signature_id=s.get("signature_id")
        )
        lean_open_frontiers.append({
            "id": decl.strip(),
            "sequent_id": s["id"],
            "lean_decl": decl.strip(),
            "context_id": ctx_id,
            "scope": sc_kind,
            "instance_name": inst_name,
            "claim_template": str(s.get("claim_template") or ""),
            "description": str(proof.get("description") or ""),
            "premise_ids": list(s.get("premise_ids") or []),
            "conclusion_id": str(s.get("conclusion_id") or ""),
            "certified_by_lean": False,
        })

    # 2. Load open atlas cards and open programme targets
    atlas_open_cards = _load_open_atlas_theorem_cards()
    open_prog_targets = [
        t for t in prog_cov.get("targets", [])
        if t.get("unified_status") != "lean-certified-in-graph"
    ]

    if not has_lean_grid:
        return {
            "schema_version": "1.0",
            "kind": "open-claims",
            "trusted": False,
            "source": "untrusted-projection",
            "prose_overlay_source": "atlas/programme/claims.toml + atlas/theorems/*.md",
            "claim_grammar": None,
            "summary_counts": {
                "total_cells": 0,
                "na_cells": 0,
                "admissible_cells": 0,
                "lean_proved_direct": 0,
                "lean_disproved": 0,
                "lean_formal_open": 0,
                "lean_unexplored_open": 0,
                "effective_proved_direct": 0,
                "effective_disproved": 0,
                "effective_formal_open": 0,
                "effective_prose_open": 0,
                "effective_unexplored_open": 0,
                "cells_with_active_open_frontiers": 0,
                "total_lean_open_frontiers": len(lean_open_frontiers),
                "lean_open_frontiers_core": sum(1 for x in lean_open_frontiers if x["scope"] != "task_instance"),
                "lean_open_frontiers_task_instance": sum(1 for x in lean_open_frontiers if x["scope"] == "task_instance"),
                "total_atlas_open_cards": len(atlas_open_cards),
                "reconciled_atlas_open_cards": 0,
                "total_programme_open_targets": len(open_prog_targets),
                "reconciled_programme_targets": 0,
            },
            "lean_open_frontiers": lean_open_frontiers,
            "atlas_open_cards": atlas_open_cards,
            "region_summary": [],
            "cells": [],
        }

    # 3. Index Lean-certified cells by (region_id, observable, modality)
    raw_regions = list(raw_sog.get("regions") or [])
    regions_by_id = {str(r["id"]): r for r in raw_regions if isinstance(r, dict) and "id" in r}
    raw_cells = list(raw_sog.get("cells") or [])
    admissible_by_key: dict[tuple[str, str, str], dict[str, Any]] = {}
    admissible_by_obs_mod: dict[tuple[str, str], list[str]] = defaultdict(list)
    for c in raw_cells:
        if not isinstance(c, dict):
            continue
        rk = (str(c["region_id"]), str(c["observable"]), str(c["modality"]))
        if c.get("status") != "n/a":
            admissible_by_key[rk] = c
            admissible_by_obs_mod[(rk[1], rk[2])].append(rk[0])

    def _pick_admissible_key(preferred_reg: str, obs: str, mod: str) -> tuple[str, str, str] | None:
        if (preferred_reg, obs, mod) in admissible_by_key:
            return (preferred_reg, obs, mod)
        cands = admissible_by_obs_mod.get((obs, mod), [])
        if "reg_iid_general" in cands:
            return ("reg_iid_general", obs, mod)
        if cands:
            return (sorted(cands)[0], obs, mod)
        return None

    # 4. Reconcile open programme targets onto admissible grid cells
    prog_by_key: dict[tuple[str, str, str], list[str]] = defaultdict(list)
    reconciled_prog = 0
    for t in open_prog_targets:
        tid = str(t["target_id"])
        prof = str(t.get("profile_id") or "")
        form = str(t.get("form_id") or "")
        obs, mod = _PROGRAMME_FORM_TO_CELL.get(form, ("population-risk", "upper"))
        if form in ("shift-risk", "dataset-stability"):
            pref_reg = "reg_two_law_shift"
        elif prof == "finite-mlp" and form in ("heldout-law", "calibration", "risk", "risk-lower", "sample-scaling"):
            pref_reg = "reg_iid_general"
        else:
            pref_reg = _PROGRAMME_PROFILE_TO_REGION.get(prof, "reg_iid_general")
        chosen = _pick_admissible_key(pref_reg, obs, mod)
        if chosen is not None:
            prog_by_key[chosen].append(tid)
            reconciled_prog += 1

    # 5. Reconcile open atlas theorem cards onto admissible grid cells
    cards_by_key: dict[tuple[str, str, str], list[str]] = defaultdict(list)
    cards_out: list[dict[str, Any]] = []
    reconciled_cards = 0
    qty_to_obs = {
        "T1": "identifiability",
        "T2": "approximation",
        "T3": "optimization",
        "T4": "population-risk",
    }
    for card in atlas_open_cards:
        qty = card["quantity"]
        obs = qty_to_obs.get(qty, "population-risk")
        mod = card["modality"]
        if obs == "identifiability" and mod not in ("exact", "universal", "nogo"):
            mod = "universal"
        card_prims = set(card["region"])
        best_reg = "reg_iid_general"
        best_score = (-1, "")
        for r in raw_regions:
            rid = str(r["id"])
            if (rid, obs, mod) not in admissible_by_key:
                continue
            r_prims = set(r.get("axes_primitives") or [])
            overlap = len(card_prims & r_prims)
            if qty == "T3" and rid == "reg_training_dynamics":
                overlap += 2
            elif qty == "T2" and rid == "reg_arch_depth_hierarchy":
                overlap += 1
            score = (overlap, -len(rid))
            if score > best_score:
                best_score = score
                best_reg = rid
        chosen = _pick_admissible_key(best_reg, obs, mod)
        mapped_cell_id = f"{chosen[0]}:{chosen[1]}:{chosen[2]}" if chosen is not None else None
        if chosen is not None:
            cards_by_key[chosen].append(card["id"])
            reconciled_cards += 1
        cards_out.append({**card, "mapped_cell_id": mapped_cell_id})

    # 6. Assemble unified cells & per-region rollups
    merged_cells: list[dict[str, Any]] = []
    lean_counts: dict[str, int] = defaultdict(int)
    eff_counts: dict[str, int] = defaultdict(int)
    active_open_cells = 0
    reg_rollup: dict[str, dict[str, Any]] = {}
    for r in raw_regions:
        rid = str(r["id"])
        reg_rollup[rid] = {
            "region_id": rid,
            "region_label": str(r.get("label") or rid),
            "setting_kind": str(r.get("setting_kind") or ""),
            "axes_primitives": list(r.get("axes_primitives") or []),
            "context_ids": list(r.get("context_ids") or []),
            "total_cells": 0,
            "na_cells": 0,
            "proved_direct": 0,
            "disproved": 0,
            "formal_open": 0,
            "prose_open": 0,
            "unexplored_open": 0,
            "active_open_cells": 0,
            "formal_open_count": 0,
            "prose_open_count": 0,
        }

    for c in sorted(raw_cells, key=lambda x: str(x.get("cell_id", ""))):
        rid = str(c["region_id"])
        obs = str(c["observable"])
        mod = str(c["modality"])
        rk = (rid, obs, mod)
        lean_st = str(c.get("status") or "unexplored-open")
        lean_counts[lean_st] += 1
        f_decls = sorted(str(x) for x in (c.get("formal_open_decls") or []))
        p_targs = sorted(set(prog_by_key.get(rk, [])))
        a_cards = sorted(set(cards_by_key.get(rk, [])))

        if lean_st == "n/a":
            eff_st = "n/a"
        elif lean_st == "proved-direct":
            eff_st = "proved-direct"
        elif lean_st == "disproved":
            eff_st = "disproved"
        elif f_decls:
            eff_st = "formal-open"
        elif p_targs or a_cards:
            eff_st = "prose-open"
        else:
            eff_st = "unexplored-open"

        eff_counts[eff_st] += 1
        has_active_open = (lean_st != "n/a") and bool(f_decls or p_targs or a_cards)
        if has_active_open:
            active_open_cells += 1

        rr = reg_rollup.get(rid)
        if rr is not None:
            rr["total_cells"] += 1
            if eff_st == "n/a":
                rr["na_cells"] += 1
            elif eff_st == "proved-direct":
                rr["proved_direct"] += 1
            elif eff_st == "disproved":
                rr["disproved"] += 1
            elif eff_st == "formal-open":
                rr["formal_open"] += 1
            elif eff_st == "prose-open":
                rr["prose_open"] += 1
            else:
                rr["unexplored_open"] += 1
            if has_active_open:
                rr["active_open_cells"] += 1
            rr["formal_open_count"] += len(f_decls)
            rr["prose_open_count"] += len(p_targs) + len(a_cards)

        merged_cells.append({
            "cell_id": str(c["cell_id"]),
            "region_id": rid,
            "region_label": str(c.get("region_label") or rid),
            "setting_kind": str(c.get("setting_kind") or ""),
            "observable": obs,
            "modality": mod,
            "claim_form_id": str(c.get("claim_form_id") or ""),
            "lean_status": lean_st,
            "effective_status": eff_st,
            "na_reason": c.get("na_reason"),
            "proved_count": int(c.get("proved_count", len(c.get("proved_sequents") or []))),
            "disproved_count": len(c.get("disproved_sequents") or []),
            "formal_open_decls": f_decls,
            "prose_open_targets": p_targs,
            "atlas_open_cards": a_cards,
            "has_active_open_frontiers": has_active_open,
            "lean_cell_certified": bool(c.get("certified_by_lean", False)),
        })

    cg_summary = {
        "lean_module": str(raw_cg.get("lean_module") or "Foundations.Generative.ClaimGrammar"),
        "partition_theorem": str(raw_cg.get("partition_theorem") or ""),
        "total_forms": int(raw_cg.get("total_forms", 0)),
        "admissible_forms": int(raw_cg.get("admissible_forms", 0)),
        "inadmissible_forms": int(raw_cg.get("inadmissible_forms", 0)),
        "setting_kinds": list(raw_cg.get("setting_kinds") or []),
        "observable_kinds": list(raw_cg.get("observable_kinds") or []),
        "modalities": list(raw_cg.get("modalities") or []),
    }

    # 7. Honest 6+1 Assumption-Vocabulary Grounding Audit across canonical claims
    props_by_id = {p["id"]: p for p in graph.get("propositions", []) if isinstance(p, dict) and "id" in p}
    core_canon_total = 0
    core_canon_assumptions = 0
    core_canon_grammar = 0
    task_inst_canon_total = 0
    for s in graph.get("sequents", []):
        if s.get("sequent_role") != "canonical-claim":
            continue
        if s.get("status") not in ("proved-nonvacuous", "proved-unwitnessed", "disproved"):
            continue
        sc_kind, _ = classify_context_scope(
            str(s.get("context_id") or ""), ctxs_by_id, manifests_by_ctx, signature_id=s.get("signature_id")
        )
        if sc_kind == "task_instance":
            task_inst_canon_total += 1
            continue
        if sc_kind == "m1_frozen_logic":
            continue
        core_canon_total += 1
        decl_str = str((s.get("proof") or {}).get("lean_decl") or (s.get("counterexample") or {}).get("lean_decl") or "")
        prem_blob = " ".join(
            f"{(props_by_id.get(pid) or {}).get('canonical_ast', '')} {(props_by_id.get(pid) or {}).get('pretty', '')}"
            for pid in (s.get("premise_ids") or [])
        )
        concl_blob = (
            f"{(props_by_id.get(s.get('conclusion_id', '')) or {}).get('canonical_ast', '')} "
            f"{(props_by_id.get(s.get('conclusion_id', '')) or {}).get('pretty', '')}"
        )
        full_blob = f"{decl_str} {prem_blob} {concl_blob}"
        if (
            "Assumptions.Task." in prem_blob
            or "Assumptions.Population." in prem_blob
            or "Assumptions.Sampling." in prem_blob
            or "Assumptions.Architecture." in prem_blob
            or "Assumptions.Algorithm." in prem_blob
            or "Assumptions.Objective." in prem_blob
            or "Assumptions.Joint." in prem_blob
            or "Assumptions.Setting" in prem_blob
            or "Assumptions.Near" in prem_blob
            or "Assumptions.Grammar." in prem_blob
        ):
            core_canon_assumptions += 1
        if "Grammar." in full_blob or "Models.Grammar" in full_blob or "Assumptions.Grammar." in full_blob:
            core_canon_grammar += 1

    grounding_audit = {
        "core_general_canonical_claims": core_canon_total,
        "core_general_assumptions_axis_grounded": core_canon_assumptions,
        "core_general_grammar_grounded": core_canon_grammar,
        "core_general_assumptions_grounding_pct": (
            round(100.0 * core_canon_assumptions / core_canon_total, 1) if core_canon_total else 0.0
        ),
        "task_instance_canonical_claims": task_inst_canon_total,
    }

    raw_ca2 = graph.get("claim_algebra_v2")
    raw_sog2 = graph.get("systematic_open_grid_v2")
    ca2_out = dict(raw_ca2) if isinstance(raw_ca2, dict) else None
    sog2_out = dict(raw_sog2) if isinstance(raw_sog2, dict) else None

    return {
        "schema_version": "1.0",
        "kind": "open-claims",
        "trusted": False,
        "source": "lean-certified-grid+untrusted-prose-overlay",
        "prose_overlay_source": "atlas/programme/claims.toml + atlas/theorems/*.md",
        "claim_grammar": cg_summary,
        "claim_algebra_v2": ca2_out,
        "systematic_open_grid_v2": sog2_out,
        "grounding_audit": grounding_audit,
        "summary_counts": {
            "total_cells": len(merged_cells),
            "na_cells": lean_counts["n/a"],
            "admissible_cells": len(merged_cells) - lean_counts["n/a"],
            "lean_proved_direct": lean_counts["proved-direct"],
            "lean_disproved": lean_counts["disproved"],
            "lean_formal_open": lean_counts["formal-open"],
            "lean_unexplored_open": lean_counts["unexplored-open"],
            "effective_proved_direct": eff_counts["proved-direct"],
            "effective_disproved": eff_counts["disproved"],
            "effective_formal_open": eff_counts["formal-open"],
            "effective_prose_open": eff_counts["prose-open"],
            "effective_unexplored_open": eff_counts["unexplored-open"],
            "cells_with_active_open_frontiers": active_open_cells,
            "total_lean_open_frontiers": len(lean_open_frontiers),
            "lean_open_frontiers_core": sum(1 for x in lean_open_frontiers if x["scope"] != "task_instance"),
            "lean_open_frontiers_task_instance": sum(1 for x in lean_open_frontiers if x["scope"] == "task_instance"),
            "total_atlas_open_cards": len(cards_out),
            "reconciled_atlas_open_cards": reconciled_cards,
            "total_programme_open_targets": len(open_prog_targets),
            "reconciled_programme_targets": reconciled_prog,
        },
        "lean_open_frontiers": lean_open_frontiers,
        "atlas_open_cards": cards_out,
        "region_summary": [reg_rollup[str(r["id"])] for r in raw_regions if str(r["id"]) in reg_rollup],
        "cells": merged_cells,
    }


def render_open_claims_markdown(oc: dict[str, Any]) -> str:
    sc = oc["summary_counts"]
    cg = oc.get("claim_grammar") or {}
    lines = [
        "# OpenTheory Systematic Open-Claim Atlas (`ClaimGrammar` Grid)",
        "",
        "<!-- Generated deterministically from Lean-certified atlas/graph.json + prose overlays by tools/generative/views.py -->",
        "",
        "## 1. Closed Algebraic Claim Grammar (`Foundations.Generative.ClaimGrammar`)",
        "",
        f"- **Product Space:** `SettingKind` ({len(cg.get('setting_kinds', []))}) × `ObservableKind` ({len(cg.get('observable_kinds', []))}) × `ClaimModality` ({len(cg.get('modalities', []))}) = **{cg.get('total_forms', 0)}** claim forms",
        f"- **Kernel-Proved Partition (`{cg.get('partition_theorem', '—')}`):** **{cg.get('admissible_forms', 0)}** admissible + **{cg.get('inadmissible_forms', 0)}** `n/a` (every `n/a` cell carries an explicit mathematical justification)",
        "",
        "## 2. *A Priori* `(Canonical Region × Observable × Modality)` Grid Summary",
        "",
        f"- **Total Enumerated Grid Cells:** {sc['total_cells']} ({sc['admissible_cells']} admissible, {sc['na_cells']} `n/a`)",
        f"- **Lean-Certified Statuses (`atlas/graph.json`):** `proved-direct`={sc['lean_proved_direct']}, `disproved`={sc['lean_disproved']}, `formal-open`={sc['lean_formal_open']}, `unexplored-open`={sc['lean_unexplored_open']}",
        f"- **Unified Statuses (with untrusted prose overlay):** `proved-direct`={sc['effective_proved_direct']}, `disproved`={sc['effective_disproved']}, `formal-open`={sc['effective_formal_open']}, `prose-open`={sc['effective_prose_open']}, `unexplored-open`={sc['effective_unexplored_open']} ({sc['cells_with_active_open_frontiers']} admissible cells carry active open frontiers)",
        f"- **Reconciled Open Inventory:** {sc['total_lean_open_frontiers']} Lean `OpenFrontier_*` ({sc['lean_open_frontiers_core']} core-general + {sc['lean_open_frontiers_task_instance']} task-instance), {sc['reconciled_atlas_open_cards']}/{sc['total_atlas_open_cards']} open `atlas/theorems/` cards, {sc['reconciled_programme_targets']}/{sc['total_programme_open_targets']} open `atlas/programme/claims.toml` targets",
        f"- **6+1 Assumption-Lattice Grounding (Honesty Metric):** {(oc.get('grounding_audit') or {}).get('core_general_assumptions_axis_grounded', 0)}/{(oc.get('grounding_audit') or {}).get('core_general_canonical_claims', 0)} ({(oc.get('grounding_audit') or {}).get('core_general_assumptions_grounding_pct', 0.0)}%) proved/disproved core-general canonical claims phrase their Lean premises directly via `Assumptions.<Axis>` / `Setting` / `Near` (plus {(oc.get('grounding_audit') or {}).get('core_general_grammar_grounded', 0)} touching `Models.Grammar`; {(oc.get('grounding_audit') or {}).get('task_instance_canonical_claims', 0)} task-instance lab claims excluded from the general grid)",
        "",
        "## 3. Per-Region Coverage Rollup",
        "",
        "| Region | Setting Kind | `proved-direct` | `disproved` | `formal-open` | `prose-open` | `unexplored-open` | `n/a` | Active Open Cells |",
        "|---|---|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for r in oc.get("region_summary", []):
        lines.append(
            f"| `{r['region_id']}` ({r['region_label']}) | `{r['setting_kind']}` "
            f"| {r['proved_direct']} | {r['disproved']} | {r['formal_open']} "
            f"| {r['prose_open']} | {r['unexplored_open']} | {r['na_cells']} | {r['active_open_cells']} |"
        )
    if not oc.get("region_summary"):
        lines.append("| *(no Lean-certified systematic_open_grid in source graph)* | — | 0 | 0 | 0 | 0 | 0 | 0 | 0 |")

    lines += [
        "",
        "## 4. Formal Lean `OpenFrontier_*` Declarations (All Registered Targets)",
        "",
        "| Lean Declaration | Scope | Context | Claim Template |",
        "|---|---|---|---|",
    ]
    for f in oc.get("lean_open_frontiers", []):
        scope_label = f"`{f['scope']}`" + (f" (`{f['instance_name']}`)" if f.get("instance_name") else "")
        lines.append(
            f"| `{f['lean_decl']}` | {scope_label} | `{f['context_id']}` | `{f['claim_template']}` |"
        )
    if not oc.get("lean_open_frontiers"):
        lines.append("| *(none)* | — | — | — |")

    lines += [
        "",
        "## 5. Open `atlas/theorems/` Cards Mapped to Grid Cells",
        "",
        "| Card ID | Quantity | Modality | Mapped Grid Cell | Status |",
        "|---|---|---|---|---|",
    ]
    for card in oc.get("atlas_open_cards", []):
        mcell = f"`{card['mapped_cell_id']}`" if card.get("mapped_cell_id") else "*(unmapped)*"
        lines.append(
            f"| `{card['id']}` | `{card['quantity']}` | `{card['modality']}` | {mcell} | `{card['status']}` |"
        )
    if not oc.get("atlas_open_cards"):
        lines.append("| *(none)* | — | — | — | — |")

    ca2 = oc.get("claim_algebra_v2")
    sog2 = oc.get("systematic_open_grid_v2")
    if isinstance(ca2, dict) and isinstance(sog2, dict):
        s2 = sog2.get("summary") or {}
        lines += [
            "",
            "## 6. 4-Stage × 5-Operator Lifecycle Claim Algebra (`Foundations.Generative.ClaimAlgebra`, v2)",
            "",
            f"- **Product Space:** `SettingKind` ({len(ca2.get('setting_kinds', []))}) × `ObservableV2` ({len(ca2.get('observables', []))}) × `ClaimModality` ({len(ca2.get('modalities', []))}) = **{ca2.get('total_forms', 0)}** claim forms (`{ca2.get('admissible_forms', 0)}` admissible + `{ca2.get('inadmissible_forms', 0)}` `n/a`, proved by `{ca2.get('partition_theorem', '—')}`)",
            f"- **Lifecycle Open Grid (`13 regions × 21 observables × 6 modalities`):** **{s2.get('total_cells', 0)}** total cells ({s2.get('admissible_cells', 0)} admissible, {s2.get('na_cells', 0)} `n/a`; Lean-certified: `proved-direct`={s2.get('proved_direct', 0)}, `disproved`={s2.get('disproved', 0)}, `formal-open`={s2.get('formal_open', 0)}, `unexplored-open`={s2.get('unexplored_open', 0)})",
            "",
            "### 6.1 Coverage by Lifecycle Stage",
            "",
            "| Lifecycle Stage | Admissible | `proved-direct` | `disproved` | `formal-open` | `unexplored-open` | `n/a` |",
            "|---|---:|---:|---:|---:|---:|---:|",
        ]
        for st in sog2.get("stage_summary", []) or []:
            lines.append(
                f"| {st['stage_label']} | {st['admissible_cells']} | {st['proved_direct']} "
                f"| {st['disproved']} | {st['formal_open']} | {st['unexplored_open']} | {st['na_cells']} |"
            )
        lines += [
            "",
            "### 6.2 Coverage Across All 21 Lifecycle Observables",
            "",
            "| Stage | Observable | Primary Operator | Tier | `proved-direct` | `disproved` | `formal-open` | `unexplored-open` | `n/a` |",
            "|---|---|---|---|---:|---:|---:|---:|---:|",
        ]
        for ob in sog2.get("observable_summary", []) or []:
            tier_lbl = "Core (T1)" if ob.get("is_tier1_core") else "Derived (T2)"
            lines.append(
                f"| {ob['stage_label']} | `{ob['observable_id']}` | `{ob['primary_operator']}` | {tier_lbl} "
                f"| {ob['proved_direct']} | {ob['disproved']} | {ob['formal_open']} "
                f"| {ob['unexplored_open']} | {ob['na_cells']} |"
            )

    lines.append("")
    return "\n".join(lines)


def project_all(graph: dict[str, Any], strip_tags: bool = False) -> dict[str, Any]:
    """Deterministically project all derived view objects from an in-memory `graph` dict."""
    g = strip_all_tags(graph) if strip_tags else graph
    classes_by_id, hasse_edges = compute_hasse_by_context(g)
    frontiers_source, frontiers = resolve_frontiers(g, classes_by_id)
    frontier_grid_source, frontier_grid = resolve_frontier_grid(g, classes_by_id, frontiers)
    brackets_source, sharp_brackets = resolve_sharp_brackets(g, classes_by_id)

    assumptions_tm = build_assumptions_treemap(g, classes_by_id)
    theorems_tm = build_theorems_treemap(g, classes_by_id, frontiers=frontiers)
    lattice_dag = build_lattice_dag(g, classes_by_id, hasse_edges)
    proof_dag = build_proof_dag(g)
    bridge_ov = build_bridge_overlay(g)
    frontier_br = build_frontier_brackets(
        g,
        classes_by_id,
        frontiers,
        frontiers_source,
        sharp_brackets,
        brackets_source,
        frontier_grid=frontier_grid,
        frontier_grid_source=frontier_grid_source,
    )
    comp_recipes = build_composition_recipes(g, classes_by_id, hasse_edges)
    audit_view = build_audit_view(g, classes_by_id, frontiers)
    prog_cov = build_programme_coverage(g)
    open_claims = build_open_claims_view(g, prog_cov=prog_cov)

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
        "open-claims.json": open_claims,
        "open-claims.md": render_open_claims_markdown(open_claims),
        "summary.md": render_summary_markdown(
            g, assumptions_tm, theorems_tm, bridge_ov, frontier_br, comp_recipes, audit_view, open_claims
        ),
    }


def write_views(graph_path: Path, out_dir: Path) -> int:
    graph = json.loads(graph_path.read_text(encoding="utf-8"))
    out_dir.mkdir(parents=True, exist_ok=True)
    views = project_all(graph, strip_tags=False)
    for filename, payload in views.items():
        target = out_dir / filename
        if filename.endswith(".json"):
            target.write_text(dump_view_json(payload), encoding="utf-8")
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

