#!/usr/bin/env python3
"""Two-lens Frontier Open-Theorem Queue for OpenTheory (100% Kernel-Derived Inputs).

Untrusted, read-only, task-agnostic CLI consuming ONLY the Lean-certified 3-zoom Atlas
(`atlas/strategic.json`, `atlas/families/*.json`, `atlas/formal-index.json`).
Zero-Python TCB: this script never stamps certified statuses and never writes into `atlas/`.

All three structural inputs come directly from Lean's compiled `.olean` environment via
`tools/atlas_engine/CertifyAtlas.lean`:
  1. **Kernel-evaluated 882-cell `ClaimForm` taxonomy** (`formal-index.json["taxonomy_claim_forms"]`)
     — zero duplicated `naReason` or observable projections in Python.
  2. **100% `.olean` auto-discovery** (`discovered_theorem_families` & `discovered_dominance_edges`)
     — covers ALL non-alias `TheoremFamily` and dominance declarations, merged cleanly with curated
     manifests so newly proved theorems are never invisible even before manual registration.
  3. **Kernel-extracted Lean `Expr` constants** (`region_conjuncts`, `kernel_countermodel_consts`,
     `kernel_cert_constants`) — `drop_one` and `bridge_closure` operate on actual Lean constant
     identities rather than free-text string tags.

Ordering uses transparent lexicographic mathematical priority tiers (Tier 1..3), with zero
arbitrary heuristic point weights.

Usage:
  python3 tools/frontier_queue.py
  python3 tools/frontier_queue.py --top 20 --scope core
  python3 tools/frontier_queue.py --curated-only
  python3 tools/frontier_queue.py --lens outside-in --family optimization
  python3 tools/frontier_queue.py --format json
  python3 tools/frontier_queue.py --emit-stub <target-id>
"""
from __future__ import annotations

import argparse
import json
import re
import sys
from collections import Counter, defaultdict
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_ATLAS = ROOT / "atlas"

# Canonical ordering over settings and quantifiers for deterministic tie-breaking.
SETTING_RANK: dict[str, int] = {
    "batch": 0,
    "stream": 1,
    "adaptiveInteractive": 2,
    "generative": 3,
    "adversarialOnline": 4,
    "oracleQuery": 5,
    "randomSize": 6,
}

# Primary quantifiers expected for blank-quantifier detection per Problem Family.
PRIMARY_QUANTIFIERS_FOR_FAMILY: dict[str, tuple[str, ...]] = {
    "identifiability": ("deterministic",),
    "approximation": ("deterministic", "existential"),
    "landscape": ("deterministic", "highProb"),
    "optimization": ("deterministic", "highProb", "expectation"),
    "representation": ("deterministic", "highProb", "expectation"),
    "generalization": ("highProb", "expectation", "minimax"),
    "robustness": ("deterministic", "highProb", "expectation"),
    "limits": ("minimax", "highProb"),
    "bridge": ("deterministic", "highProb", "expectation"),
}

STATIC_WHITEBOX_AXES: frozenset[str] = frozenset({"architecture", "objective"})
TRAINED_LEARNER_FAMILIES: frozenset[str] = frozenset({
    "generalization",
    "optimization",
    "representation",
    "robustness",
})
BLACKBOX_ACCESS_MODELS: frozenset[str] = frozenset({
    "fixedDesign",
    "samples",
    "twoSamples",
    "queries",
    "adaptive",
})


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------


def short_const(const_name: str) -> str:
    """Display-friendly suffix for a fully-qualified Lean constant."""
    for pref in (
        "OpenTheory.Assumptions.World.",
        "OpenTheory.Assumptions.Learner.",
        "OpenTheory.Assumptions.Joint.",
        "OpenTheory.Assumptions.Instances.",
        "OpenTheory.Assumptions.",
        "OpenTheory.Objects.",
        "OpenTheory.Theorems.",
        "OpenTheory.Problems.",
        "StatLean.StatisticalLearning.",
    ):
        if const_name.startswith(pref):
            return const_name[len(pref):]
    return const_name


def slugify(text: str) -> str:
    s = re.sub(r"[^a-zA-Z0-9]+", "_", text).strip("_").lower()
    return s or "item"


def infer_axis_from_lean_const(const_name: str) -> str:
    if const_name.startswith("OpenTheory.Assumptions.World.Population."):
        return "population"
    if const_name.startswith("OpenTheory.Assumptions.World.Task."):
        return "task"
    if const_name.startswith("OpenTheory.Assumptions.World.Sampling."):
        return "sampling"
    if const_name.startswith("OpenTheory.Assumptions.Learner.Architecture.") or const_name.startswith(
        "OpenTheory.Objects.Architecture."
    ):
        return "architecture"
    if const_name.startswith("OpenTheory.Assumptions.Learner.Optimizer.") or const_name.startswith(
        "OpenTheory.Objects.Optimizer."
    ):
        return "optimizer"
    if const_name.startswith("OpenTheory.Assumptions.Learner.Objective.") or const_name.startswith(
        "OpenTheory.Objects.Objective."
    ):
        return "objective"
    return "joint"


def is_static_code_const(const_name: str) -> bool:
    return infer_axis_from_lean_const(const_name) in STATIC_WHITEBOX_AXES


def is_bridgeable_assumption_const(const_name: str) -> bool:
    """True for genuine assumption predicates (excludes bare vocabulary/math/contract types)."""
    if const_name.startswith("OpenTheory.Problems."):
        return False
    if const_name.startswith("OpenTheory.Objects.Metrics."):
        return False
    if const_name.startswith("OpenTheory.Objects.Derived."):
        return False
    return (
        const_name.startswith("OpenTheory.Assumptions.")
        or const_name.startswith("StatLean.")
        or const_name in {"Continuous", "LipschitzWith", "ConvexOn", "StrongConvexOn", "AnalyticOn", "AnalyticOnNhd"}
    )


# ---------------------------------------------------------------------------
# Data structures
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class TaxonomyData:
    families: tuple[str, ...]
    stages: tuple[str, ...]
    settings: tuple[str, ...]
    operators: tuple[str, ...]
    quantifiers: tuple[str, ...]
    modalities: tuple[str, ...]
    observables: dict[str, dict[str, Any]]
    admissible_cells: tuple[tuple[str, str, str], ...]
    inadmissible_cells: tuple[tuple[str, str, str, str], ...]
    na_reason_map: dict[tuple[str, str, str], str]


@dataclass(frozen=True)
class UnifiedFrontier:
    """Unified view of a Pareto-maximal `TheoremFamily` (curated OR auto-discovered)."""

    id: str
    decl: str
    module: str
    family: str
    scope: str
    observable: str | None
    operator: str | None
    quantifier: str | None
    modality: str | None
    setting: str
    curated: bool
    auto_pareto: bool
    region_conjuncts: tuple[tuple[str, str], ...]  # ((const, kind), ...)
    countermodel_decls: tuple[str, ...]
    countermodel_consts: frozenset[str]
    setup_head: str | None


@dataclass(frozen=True)
class AtlasSnapshot:
    strategic: dict[str, Any]
    formal_index: dict[str, Any]
    taxonomy: TaxonomyData
    families: dict[str, dict[str, Any]]
    curated_entries: list[dict[str, Any]]
    curated_pareto: list[dict[str, Any]]
    discovered_families: list[dict[str, Any]]
    discovered_dom_edges: list[dict[str, Any]]
    unified_pareto: list[UnifiedFrontier]
    dominance_edges: list[dict[str, Any]]
    rate_brackets: list[dict[str, Any]]
    quantifier_gaps: list[dict[str, Any]]
    open_claims: list[dict[str, Any]]
    bridge_matrix: list[dict[str, Any]]


@dataclass
class OpenTarget:
    id: str
    lens: str  # "inside-out" | "outside-in"
    operator: str  # drop_one | quantifier_lift | bracket_completion | bridge_closure | blank_claim_form | blank_quantifier
    family: str
    scope: str
    tier: int  # 1 (highest) .. 4
    rank_key: tuple[Any, ...]
    rationale: str
    title: str
    question: str
    win_prove: str
    win_refute: str
    nonvacuous_guarantee: str
    source_ids: list[str] = field(default_factory=list)
    source_decls: list[str] = field(default_factory=list)
    linked_open_claims: list[str] = field(default_factory=list)
    metadata: dict[str, Any] = field(default_factory=dict)


def _load_taxonomy(formal_index: dict[str, Any]) -> TaxonomyData:
    raw = formal_index.get("taxonomy_claim_forms")
    if not isinstance(raw, dict):
        raise ValueError(
            "atlas/formal-index.json is missing kernel-exported `taxonomy_claim_forms`. "
            "Re-run `lake build certify_atlas && lake exe certify_atlas`."
        )
    obs_map = {o["id"]: o for o in raw["observables"]}
    adm: list[tuple[str, str, str]] = []
    inadm: list[tuple[str, str, str, str]] = []
    na_map: dict[tuple[str, str, str], str] = {}
    for row in raw["claim_forms"]:
        s, o, m, is_adm, reason = row[0], row[1], row[2], row[3], row[4]
        if is_adm:
            adm.append((s, o, m))
        else:
            r = reason or "inadmissible"
            inadm.append((s, o, m, r))
            na_map[(s, o, m)] = r
    return TaxonomyData(
        families=tuple(raw["families"]),
        stages=tuple(raw["stages"]),
        settings=tuple(raw["settings"]),
        operators=tuple(raw["operators"]),
        quantifiers=tuple(raw["quantifiers"]),
        modalities=tuple(raw["modalities"]),
        observables=obs_map,
        admissible_cells=tuple(adm),
        inadmissible_cells=tuple(inadm),
        na_reason_map=na_map,
    )


def load_atlas(atlas_dir: Path, *, curated_only: bool = False) -> AtlasSnapshot:
    strategic_path = atlas_dir / "strategic.json"
    formal_index_path = atlas_dir / "formal-index.json"
    if not strategic_path.is_file() or not formal_index_path.is_file():
        raise FileNotFoundError(
            f"Missing Atlas files under {atlas_dir}. Run `lake exe certify_atlas` first."
        )
    strategic = json.loads(strategic_path.read_text(encoding="utf-8"))
    formal_index = json.loads(formal_index_path.read_text(encoding="utf-8"))
    taxonomy = _load_taxonomy(formal_index)

    families: dict[str, dict[str, Any]] = {}
    curated_entries: list[dict[str, Any]] = []
    dominance_edges: list[dict[str, Any]] = []
    rate_brackets: list[dict[str, Any]] = []
    quantifier_gaps: list[dict[str, Any]] = []
    open_claims: list[dict[str, Any]] = []
    bridge_matrix: list[dict[str, Any]] = []

    for fam in taxonomy.families:
        fpath = atlas_dir / "families" / f"{fam}.json"
        fdata = json.loads(fpath.read_text(encoding="utf-8"))
        families[fam] = fdata
        by_q = fdata.get("pareto_frontier", {}).get("by_quantifier", {})
        for q_entries in by_q.values():
            curated_entries.extend(q_entries)
        for ed in fdata.get("dominance_dag", {}).get("edges", []):
            dominance_edges.append({**ed, "_family": fam})
        for rb in fdata.get("rate_brackets", []):
            rate_brackets.append({**rb, "_family": fam})
        of = fdata.get("open_frontiers", {})
        for qg in of.get("quantifier_gaps", []):
            quantifier_gaps.append({**qg, "_family": fam})
        for oc in of.get("open_conjectures", []):
            open_claims.append(oc)
        if fam == "bridge":
            bridge_matrix = list(fdata.get("systematic_bridge_matrix", []))

    curated_pareto = [e for e in curated_entries if e.get("pareto") is True]
    curated_by_decl = {e["decl"]: e for e in curated_entries}
    curated_by_id = {e["id"]: e for e in curated_entries}

    discovered_families = list(formal_index.get("discovered_theorem_families", []))
    discovered_dom_edges = list(formal_index.get("discovered_dominance_edges", []))

    # Build unified Pareto frontier covering 100% of `.olean` discoveries (or curated-only).
    unified_pareto: list[UnifiedFrontier] = []
    seen_decls: set[str] = set()

    if curated_only or not discovered_families:
        for e in sorted(curated_pareto, key=lambda x: x["id"]):
            conj = tuple(
                (c["const"], c["kind"]) for c in e.get("kernel_region_conjuncts", [])
            )
            unified_pareto.append(
                UnifiedFrontier(
                    id=e["id"],
                    decl=e["decl"],
                    module=e["module"],
                    family=e["family"],
                    scope=e["scope"],
                    observable=e["observable"],
                    operator=e["operator"],
                    quantifier=e["quantifier"],
                    modality=e["modality"],
                    setting=e["setting"],
                    curated=True,
                    auto_pareto=True,
                    region_conjuncts=conj,
                    countermodel_decls=tuple(e.get("countermodel_decls", [])),
                    countermodel_consts=frozenset(e.get("kernel_countermodel_consts", [])),
                    setup_head=e.get("kernel_setup_head"),
                )
            )
    else:
        valid_fams = set(taxonomy.families)
        for df in sorted(discovered_families, key=lambda x: x["decl"]):
            if not df.get("auto_pareto", True):
                continue
            decl = df["decl"]
            cur = curated_by_decl.get(decl) or (
                curated_by_id.get(df["curated_id"]) if df.get("curated_id") else None
            )
            if cur is not None and cur.get("pareto") is False:
                continue
            fam = cur["family"] if cur else df["family"]
            if fam not in valid_fams:
                # Skip helper families in non-family modules (e.g. Witnesses) if family unresolved.
                continue
            if decl in seen_decls:
                continue
            seen_decls.add(decl)
            conj = tuple(
                (c["const"], c["kind"])
                for c in (cur.get("kernel_region_conjuncts") if cur else None) or df.get("region_conjuncts", [])
            )
            unified_pareto.append(
                UnifiedFrontier(
                    id=cur["id"] if cur else f"auto.{slugify(short_const(decl))}",
                    decl=decl,
                    module=cur["module"] if cur else df["module"],
                    family=fam,
                    scope=cur["scope"] if cur else df["scope"],
                    observable=cur["observable"] if cur else df.get("observable"),
                    operator=cur["operator"] if cur else df.get("operator"),
                    quantifier=cur["quantifier"] if cur else df.get("quantifier"),
                    modality=cur["modality"] if cur else df.get("modality"),
                    setting=cur["setting"] if cur else df.get("setting", "batch"),
                    curated=cur is not None,
                    auto_pareto=True,
                    region_conjuncts=conj,
                    countermodel_decls=tuple(cur.get("countermodel_decls", [])) if cur else (),
                    countermodel_consts=frozenset(cur.get("kernel_countermodel_consts", [])) if cur else frozenset(),
                    setup_head=(cur.get("kernel_setup_head") if cur else None) or df.get("setup_head"),
                )
            )

    return AtlasSnapshot(
        strategic=strategic,
        formal_index=formal_index,
        taxonomy=taxonomy,
        families=families,
        curated_entries=curated_entries,
        curated_pareto=curated_pareto,
        discovered_families=discovered_families,
        discovered_dom_edges=discovered_dom_edges,
        unified_pareto=unified_pareto,
        dominance_edges=dominance_edges,
        rate_brackets=rate_brackets,
        quantifier_gaps=quantifier_gaps,
        open_claims=open_claims,
        bridge_matrix=bridge_matrix,
    )


# ---------------------------------------------------------------------------
# Lens 1: Inside-Out (Kernel-Extracted, Assumption-Agnostic Frontier Boundary)
# ---------------------------------------------------------------------------


def build_inside_out_targets(
    snap: AtlasSnapshot,
    *,
    include_structural: bool = False,
) -> list[OpenTarget]:
    targets: list[OpenTarget] = []
    tax = snap.taxonomy

    fam_pareto_counts = Counter(f.family for f in snap.unified_pareto)
    const_citation_counts: Counter[str] = Counter()
    const_citing_frontiers: dict[str, list[UnifiedFrontier]] = defaultdict(list)
    const_trained_families: dict[str, set[str]] = defaultdict(set)

    for uf in snap.unified_pareto:
        for cname, ckind in uf.region_conjuncts:
            if ckind == "assumption" or include_structural:
                const_citation_counts[cname] += 1
                const_citing_frontiers[cname].append(uf)
                if uf.family in TRAINED_LEARNER_FAMILIES:
                    const_trained_families[cname].add(uf.family)

    open_claims_by_frontier: dict[str, list[str]] = defaultdict(list)
    for oc in snap.open_claims:
        for fid in oc.get("related_frontier_ids", []):
            open_claims_by_frontier[fid].append(oc["id"])

    pareto_by_fosm: dict[tuple[str, str, str, str, str], list[UnifiedFrontier]] = defaultdict(list)
    for uf in snap.unified_pareto:
        if uf.observable and uf.modality:
            pareto_by_fosm[(uf.family, uf.observable, uf.scope, uf.modality, uf.setting)].append(uf)

    sharp_bracket_decls: set[str] = set()
    open_bracket_decls: set[str] = set()
    for rb in snap.rate_brackets:
        for k in ("lower_decl", "upper_decl"):
            d = rb.get(k)
            if d:
                (sharp_bracket_decls if rb.get("sharp") else open_bracket_decls).add(d)

    tracked_qgap_by_fid: dict[str, list[dict[str, Any]]] = defaultdict(list)
    for qg in snap.quantifier_gaps:
        tracked_qgap_by_fid[qg["frontier_id"]].append(qg)

    def scope_rank(scope: str) -> int:
        return 0 if scope == "core-general" else 1

    # --- Operator 1: Drop-one assumption relaxation (`R \ {A_i}` from kernel `Expr` conjuncts) ---
    for uf in sorted(snap.unified_pareto, key=lambda x: x.id):
        active_conj = [
            (c, k) for c, k in uf.region_conjuncts if k == "assumption" or include_structural
        ]
        if len(active_conj) < 2:
            # Need >= 2 conjuncts so dropping one leaves a well-formed non-trivial region.
            continue
        linked_ocs = sorted(set(open_claims_by_frontier.get(uf.id, [])))
        for cname, ckind in active_conj:
            # Kernel-constant countermodel exclusion: if any attached countermodel's compiled Lean
            # type already references `cname`, this drop-one direction is already refuted.
            if cname in uf.countermodel_consts:
                continue
            cites = const_citation_counts[cname]
            remaining = [short_const(x) for x, _ in active_conj if x != cname]
            sr = scope_rank(uf.scope)
            # Tier 3 for drop-one; prioritize non-structural core-general high-citation constants
            # on thin families without countermodels.
            tier = 3
            rank_key = (
                tier,
                sr,
                2 if ckind == "assumption" else 4,
                -cites,
                (0 if not uf.countermodel_decls else 1000) + fam_pareto_counts[uf.family],
                f"{uf.id}:{cname}",
            )
            tid = f"io.drop1.{slugify(uf.id)}.{slugify(short_const(cname))}"
            targets.append(
                OpenTarget(
                    id=tid,
                    lens="inside-out",
                    operator="drop_one",
                    family=uf.family,
                    scope=uf.scope,
                    tier=tier,
                    rank_key=rank_key,
                    rationale=f"T{tier}|{'core' if sr == 0 else 'inst'}|cites={cites}|fam_pf={fam_pareto_counts[uf.family]}",
                    title=f"Drop `{short_const(cname)}` from `{uf.id}`",
                    question=(
                        f"Does `{uf.id}` ({uf.observable or '?'}/{uf.modality or '?'}/{uf.quantifier or '?'}) "
                        f"still hold when dropping kernel conjunct `{cname}` "
                        f"(keeping {', '.join(remaining[:6])}), or is `{short_const(cname)}` strictly necessary?"
                    ),
                    win_prove=(
                        f"New `TheoremFamily` without `{cname}` + `Problems.StrictlyDominates` "
                        f"collapsing `{uf.id}` off the Pareto frontier."
                    ),
                    win_refute=(
                        f"Minimality countermodel in `Theorems/Witnesses/Minimality.lean` proving "
                        f"`{cname}` cannot be dropped from `{uf.id}`."
                    ),
                    nonvacuous_guarantee=(
                        f"Inherited automatically: R ⊆ R \\ {{{short_const(cname)}}}, so "
                        f"`Witnessed R` implies `Witnessed (R \\ {{{short_const(cname)}}})`."
                    ),
                    source_ids=[uf.id],
                    source_decls=[uf.decl],
                    linked_open_claims=linked_ocs,
                    metadata={
                        "dropped_const": cname,
                        "conjunct_kind": ckind,
                        "remaining_consts": [x for x, _ in active_conj if x != cname],
                        "curated_source": uf.curated,
                        "observable": uf.observable,
                        "operator": uf.operator,
                        "quantifier": uf.quantifier,
                        "modality": uf.modality,
                        "setting": uf.setting,
                        "const_frontier_citations": cites,
                    },
                )
            )

    # --- Operator 2: Quantifier lift (`E -> P -> forall`, `asymptotic -> finite-sample`) ---
    stronger_map: dict[str, set[str]] = {
        "expectation": {"highProb", "deterministic"},
        "asymptotic": {"highProb", "deterministic"},
        "existential": {"highProb", "deterministic"},
    }
    for uf in sorted(snap.unified_pareto, key=lambda x: x.id):
        q = uf.quantifier
        if not q or q not in stronger_map:
            continue
        tracked = tracked_qgap_by_fid.get(uf.id, [])
        if tracked:
            for qg in tracked:
                target_q = qg["target_quantifier"]
                sr = scope_rank(uf.scope)
                tier = 1
                rank_key = (tier, sr, 2, 0, fam_pareto_counts[uf.family], qg["id"])
                tid = f"io.qlift.{slugify(qg['id'])}"
                targets.append(
                    OpenTarget(
                        id=tid,
                        lens="inside-out",
                        operator="quantifier_lift",
                        family=uf.family,
                        scope=uf.scope,
                        tier=tier,
                        rank_key=rank_key,
                        rationale=f"T{tier}|tracked-qgap|{'core' if sr == 0 else 'inst'}|{q}->{target_q}",
                        title=f"Lift `{uf.id}` from `{q}` to `{target_q}`",
                        question=qg["gap_summary"],
                        win_prove=(
                            f"Stronger `{target_q}` `TheoremFamily` on the same region + "
                            f"`Problems.StrictlyDominates` edge over `{uf.id}`."
                        ),
                        win_refute=(
                            f"Separation countermodel proving `{q}` cannot lift to `{target_q}` on this region."
                        ),
                        nonvacuous_guarantee=f"Same region R as verified `{uf.id}`.",
                        source_ids=[uf.id, qg["id"]],
                        source_decls=[uf.decl],
                        linked_open_claims=sorted(set(open_claims_by_frontier.get(uf.id, []))),
                        metadata={
                            "proved_quantifier": q,
                            "target_quantifier": target_q,
                            "tracked_gap_id": qg["id"],
                            "observable": uf.observable,
                            "operator": uf.operator,
                            "modality": uf.modality,
                            "setting": uf.setting,
                        },
                    )
                )
            continue

        target_q = (
            "deterministic"
            if (q in {"asymptotic", "existential"} and uf.family in {"approximation", "landscape", "optimization", "identifiability"})
            else "highProb"
        )
        if uf.observable and uf.modality:
            peers = pareto_by_fosm.get((uf.family, uf.observable, uf.scope, uf.modality, uf.setting), [])
            uf_consts = {c for c, k in uf.region_conjuncts if k == "assumption"}
            already_lifted = any(
                peer.decl != uf.decl
                and peer.quantifier in stronger_map[q]
                and (
                    not uf_consts
                    or {c for c, k in peer.region_conjuncts if k == "assumption"}.issubset(uf_consts)
                )
                for peer in peers
            )
            if already_lifted:
                continue
        sr = scope_rank(uf.scope)
        tier = 2 if q in {"expectation", "asymptotic"} else 3
        rank_key = (tier, sr, 3, 0, fam_pareto_counts[uf.family], uf.id)
        tid = f"io.qlift.{slugify(uf.id)}.{slugify(target_q)}"
        targets.append(
            OpenTarget(
                id=tid,
                lens="inside-out",
                operator="quantifier_lift",
                family=uf.family,
                scope=uf.scope,
                tier=tier,
                rank_key=rank_key,
                rationale=f"T{tier}|qlift|{'core' if sr == 0 else 'inst'}|{q}->{target_q}",
                title=f"Lift `{uf.id}` from `{q}` to `{target_q}`",
                question=(
                    f"Can `{uf.id}` ({uf.observable or '?'}/{uf.modality or '?'}) be strengthened "
                    f"from `{q}` to `{target_q}` on the same kernel region?"
                ),
                win_prove=(
                    f"Stronger `{target_q}` `TheoremFamily` + `Problems.StrictlyDominates` edge over `{uf.id}`."
                ),
                win_refute=(
                    f"Separation countermodel showing `{q}` does not imply `{target_q}` on this region."
                ),
                nonvacuous_guarantee=f"Same region R as verified `{uf.id}`.",
                source_ids=[uf.id],
                source_decls=[uf.decl],
                linked_open_claims=sorted(set(open_claims_by_frontier.get(uf.id, []))),
                metadata={
                    "proved_quantifier": q,
                    "target_quantifier": target_q,
                    "tracked_gap_id": None,
                    "curated_source": uf.curated,
                    "observable": uf.observable,
                    "operator": uf.operator,
                    "modality": uf.modality,
                    "setting": uf.setting,
                },
            )
        )

    # --- Operator 3: Rate-bracket completion (`[L_R, U_R]`) ---
    # Tier 1: explicitly registered open brackets (`sharp == False`).
    for rb in sorted(snap.rate_brackets, key=lambda x: x["id"]):
        if rb.get("sharp"):
            continue
        fam = rb["_family"]
        missing_side = (
            "lower" if not rb.get("lower_decl")
            else "upper" if not rb.get("upper_decl")
            else "tighten_gap"
        )
        sr = scope_rank(rb["scope"])
        tier = 1
        rank_key = (tier, sr, 1, 0, fam_pareto_counts[fam], rb["id"])
        decls = [d for d in (rb.get("lower_decl"), rb.get("upper_decl")) if d]
        tid = f"io.bracket.{slugify(rb['id'])}"
        targets.append(
            OpenTarget(
                id=tid,
                lens="inside-out",
                operator="bracket_completion",
                family=fam,
                scope=rb["scope"],
                tier=tier,
                rank_key=rank_key,
                rationale=f"T{tier}|open-bracket|{'core' if sr == 0 else 'inst'}|missing={missing_side}",
                title=f"Close open rate bracket `{rb['id']}` ({rb['observable']})",
                question=(
                    f"Seal [{rb['lower_rate']}, {rb['upper_rate']}] on `{rb['region_label']}` "
                    f"(missing/open: {missing_side}). {rb['gap_note']}"
                ),
                win_prove=f"Matching {missing_side} bound promoting `{rb['id']}` to `sharp = true`.",
                win_refute="Tighter opposite-side bound proving the minimax rate lies strictly inside the gap.",
                nonvacuous_guarantee=f"Region `{rb['region_label']}` already inhabited by proved endpoint(s).",
                source_ids=[rb["id"]],
                source_decls=decls,
                metadata={
                    "tier_kind": "open_registered_bracket",
                    "missing_side": missing_side,
                    "observable": rb["observable"],
                    "lower_rate": rb["lower_rate"],
                    "upper_rate": rb["upper_rate"],
                    "region_label": rb["region_label"],
                },
            )
        )

    # Tier 3: quantitative Pareto upper/lower frontiers lacking a matching opposing-side frontier.
    opposing_by_key: dict[tuple[str, str, str, str], list[UnifiedFrontier]] = defaultdict(list)
    for uf in snap.unified_pareto:
        if uf.observable and uf.modality in {"upper", "lower"}:
            opposing_by_key[(uf.observable, uf.scope, uf.setting, uf.modality)].append(uf)

    for uf in sorted(snap.unified_pareto, key=lambda x: x.id):
        obs = uf.observable
        mod = uf.modality
        if not obs or mod not in {"upper", "lower"}:
            continue
        obs_info = tax.observables.get(obs)
        if not obs_info or not obs_info.get("is_quantitative", False):
            continue
        if uf.decl in sharp_bracket_decls or uf.decl in open_bracket_decls:
            continue
        opp = "lower" if mod == "upper" else "upper"
        # Check kernel-exported taxonomy admissibility directly!
        if (uf.setting, obs, opp) in tax.na_reason_map:
            continue
        opp_peers = opposing_by_key.get((obs, uf.scope, uf.setting, opp), [])
        uf_consts = {c for c, k in uf.region_conjuncts if k == "assumption"}
        has_matching_opp = any(
            (not uf_consts)
            or bool(uf_consts & {c for c, k in p2.region_conjuncts if k == "assumption"})
            for p2 in opp_peers
        )
        if has_matching_opp:
            continue
        sr = scope_rank(uf.scope)
        tier = 3
        rank_key = (
            tier,
            sr,
            1 if mod == "upper" else 3,
            0 if uf.curated else 1,
            fam_pareto_counts[uf.family],
            uf.id,
        )
        tid = f"io.bracket.match_{opp}.{slugify(uf.id)}"
        targets.append(
            OpenTarget(
                id=tid,
                lens="inside-out",
                operator="bracket_completion",
                family=uf.family,
                scope=uf.scope,
                tier=tier,
                rank_key=rank_key,
                rationale=f"T{tier}|unmatched-{mod}|{'core' if sr == 0 else 'inst'}|fam_pf={fam_pareto_counts[uf.family]}",
                title=f"Prove matching `{opp}` bound for `{uf.id}`",
                question=(
                    f"`{uf.id}` proves a `{mod}` bound on `{obs}` ({uf.setting}), "
                    f"with no matching `{opp}` bound on its kernel region. What is the matching `{opp}` rate?"
                ),
                win_prove=f"Matching `{opp}` `TheoremFamily` sealing a sharp `[L_R, U_R]` `RateBracketEntry`.",
                win_refute=f"Strictly tighter `{mod}` bound proving `{uf.id}` is loose before a matching `{opp}` exists.",
                nonvacuous_guarantee=f"Same region R as verified `{uf.id}`.",
                source_ids=[uf.id],
                source_decls=[uf.decl],
                linked_open_claims=sorted(set(open_claims_by_frontier.get(uf.id, []))),
                metadata={
                    "tier_kind": "unmatched_one_sided_frontier",
                    "proved_side": mod,
                    "missing_side": opp,
                    "curated_source": uf.curated,
                    "observable": obs,
                    "setting": uf.setting,
                    "operator": uf.operator,
                    "quantifier": "minimax" if opp == "lower" else uf.quantifier,
                    "modality": opp,
                },
            )
        )

    # --- Operator 4: Systematic Bridge closure (exact Lean constant matching!) ---
    bridge_by_prim: dict[str, list[dict[str, Any]]] = defaultdict(list)
    bridge_by_const: dict[str, list[dict[str, Any]]] = defaultdict(list)
    for cell in snap.bridge_matrix:
        bridge_by_prim[cell["primitive"]].append(cell)
        for c in cell.get("kernel_cert_constants", []):
            bridge_by_const[c].append(cell)

    # Tier 1: explicit `openGap` Bridge cells
    for cell in sorted(snap.bridge_matrix, key=lambda x: x["id"]):
        if cell["status"] != "openGap":
            continue
        sr = scope_rank(cell["scope"])
        tier = 1
        rank_key = (tier, sr, 0, 0, 0, cell["id"])
        tid = f"io.bridge.opengap.{slugify(cell['id'])}"
        targets.append(
            OpenTarget(
                id=tid,
                lens="inside-out",
                operator="bridge_closure",
                family="bridge",
                scope=cell["scope"],
                tier=tier,
                rank_key=rank_key,
                rationale=f"T{tier}|bridge-openGap|{'core' if sr == 0 else 'inst'}|{cell['axis']}",
                title=f"Close Bridge `openGap` `{cell['primitive']}` ({cell['access']})",
                question=(
                    f"Resolve Bridge cell `{cell['id']}` (`{cell['axis']}` / `{cell['primitive']}` "
                    f"under `{cell['access']}` access, metric `{cell['metric']}`): {cell['notes']}"
                ),
                win_prove=(
                    f"Prove `BlackBoxTesterCert` / `CoupledEmpiricalBridgeContract` upgrading `{cell['id']}` "
                    f"from `openGap` to `testable`."
                ),
                win_refute=f"Prove `UntestableCert` establishing impossibility under `{cell['access']}`.",
                nonvacuous_guarantee=f"Registered Bridge cell `{cell['id']}` on axis `{cell['axis']}`.",
                source_ids=[cell["id"]],
                source_decls=[d for d in (cell.get("cert_decl"), cell.get("transfer_decl")) if d],
                metadata={
                    "tier_kind": "bridge_open_gap",
                    "axis": cell["axis"],
                    "primitive": cell["primitive"],
                    "access": cell["access"],
                    "metric": cell["metric"],
                    "kernel_cert_constants": cell.get("kernel_cert_constants", []),
                },
            )
        )

    # Tier 2 (non-static) / Tier 3 (static): `whiteBox`-only cells lacking black-box verdict
    for cell in sorted(snap.bridge_matrix, key=lambda x: x["id"]):
        if cell["status"] != "whiteBox":
            continue
        prim = cell["primitive"]
        peers = bridge_by_prim.get(prim, [])
        has_blackbox = any(
            p["access"] in BLACKBOX_ACCESS_MODELS and p["status"] in {"testable", "untestable"}
            for p in peers
        )
        if has_blackbox:
            continue
        static_axis = cell["axis"] in STATIC_WHITEBOX_AXES
        cites = sum(const_citation_counts.get(c, 0) for c in cell.get("kernel_cert_constants", []))
        sr = scope_rank(cell["scope"])
        tier = 3 if static_axis else 2
        rank_key = (tier, sr, 1, -cites, 0, cell["id"])
        tid = f"io.bridge.blackbox.{slugify(cell['id'])}"
        targets.append(
            OpenTarget(
                id=tid,
                lens="inside-out",
                operator="bridge_closure",
                family="bridge",
                scope=cell["scope"],
                tier=tier,
                rank_key=rank_key,
                rationale=f"T{tier}|wb-only|{'core' if sr == 0 else 'inst'}|{cell['axis']}|cites={cites}",
                title=f"Classify black-box testability of `{prim}` (currently `whiteBox`-only)",
                question=(
                    f"`{prim}` (axis `{cell['axis']}`) has a `whiteBox` cert (`{cell['id']}`) but no "
                    f"black-box (`samples`/`queries`/`adaptive`) tester or impossibility theorem."
                ),
                win_prove=f"Prove `BlackBoxTesterCert` (under `samples`/`queries`/`adaptive`) for `{prim}`.",
                win_refute=f"Prove `UntestableCert` proving white-box inspection is strictly necessary.",
                nonvacuous_guarantee=f"Primitive `{prim}` already certified under `whiteBox` (`{cell['id']}`).",
                source_ids=[cell["id"]],
                source_decls=[d for d in (cell.get("cert_decl"), cell.get("transfer_decl")) if d],
                metadata={
                    "tier_kind": "bridge_whitebox_to_blackbox",
                    "axis": cell["axis"],
                    "primitive": prim,
                    "static_whitebox_axis": static_axis,
                    "kernel_cert_constants": cell.get("kernel_cert_constants", []),
                    "frontier_citations": cites,
                },
            )
        )

    # Tier 2: `testable` cells with `fixedParam`/no transfer whose kernel constants appear in trained-learner frontiers
    for cell in sorted(snap.bridge_matrix, key=lambda x: x["id"]):
        if cell["status"] != "testable":
            continue
        tc = cell.get("transfer_channel")
        if tc in {"trainedStability", "trainedPureDP", "datasetDistribution", "heldoutPosttrain"}:
            continue
        trained_fams: set[str] = set()
        for c in cell.get("kernel_cert_constants", []):
            trained_fams |= const_trained_families.get(c, set())
        if not trained_fams:
            continue
        sr = scope_rank(cell["scope"])
        tier = 2
        rank_key = (tier, sr, 2, -len(trained_fams), 0, cell["id"])
        tid = f"io.bridge.transfer.{slugify(cell['id'])}"
        targets.append(
            OpenTarget(
                id=tid,
                lens="inside-out",
                operator="bridge_closure",
                family="bridge",
                scope=cell["scope"],
                tier=tier,
                rank_key=rank_key,
                rationale=f"T{tier}|trained-transfer|{'core' if sr == 0 else 'inst'}|fams={len(trained_fams)}",
                title=f"Lift `{cell['primitive']}` Bridge transfer to trained learners (`CoupledEmpiricalBridgeContract`)",
                question=(
                    f"`{cell['primitive']}` is black-box testable (`{cell['id']}`, channel={tc or 'none'}) "
                    f"and its kernel constants appear in trained-learner families ({', '.join(sorted(trained_fams))}), "
                    f"but lacks a coupled trained-learner transfer contract with explicit `ResidualAssumptions`."
                ),
                win_prove="Prove `CoupledEmpiricalBridgeContract` with explicit non-empty `ResidualAssumptions`.",
                win_refute="Prove a countermodel showing black-box metric closeness does not transfer without stronger residuals.",
                nonvacuous_guarantee=f"Grounded on verified testable cell `{cell['id']}`.",
                source_ids=[cell["id"]],
                source_decls=[d for d in (cell.get("cert_decl"), cell.get("transfer_decl")) if d],
                metadata={
                    "tier_kind": "bridge_trained_transfer",
                    "axis": cell["axis"],
                    "primitive": cell["primitive"],
                    "current_transfer_channel": tc,
                    "trained_families": sorted(trained_fams),
                },
            )
        )

    # Tier 2 / 3: Lean assumption constants cited by >= 2 Pareto frontiers with ZERO Bridge coverage!
    for cname, count in sorted(const_citation_counts.items(), key=lambda kv: (-kv[1], kv[0])):
        if count < 2:
            continue
        if not is_bridgeable_assumption_const(cname):
            continue
        if cname in bridge_by_const:
            continue
        citing = const_citing_frontiers[cname]
        scopes = {u.scope for u in citing}
        scope = "core-general" if "core-general" in scopes else sorted(scopes)[0]
        fams = sorted({u.family for u in citing})
        static_axis = is_static_code_const(cname)
        sr = scope_rank(scope)
        tier = 3 if static_axis else 2
        rank_key = (tier, sr, 0, -count, -len(fams), cname)
        tid = f"io.bridge.unbridged.{slugify(short_const(cname))}"
        targets.append(
            OpenTarget(
                id=tid,
                lens="inside-out",
                operator="bridge_closure",
                family="bridge",
                scope=scope,
                tier=tier,
                rank_key=rank_key,
                rationale=f"T{tier}|unbridged-const|{'core' if sr == 0 else 'inst'}|cites={count}|fams={len(fams)}",
                title=f"Bridge unbridged Lean assumption `{short_const(cname)}` ({count} Pareto frontiers)",
                question=(
                    f"Kernel assumption `{cname}` appears in {count} Pareto frontiers across "
                    f"{', '.join(fams)}, yet occurs in zero `systematic_bridge_matrix` certificate types. "
                    f"Is it `whiteBox`, black-box `testable`, or provably `untestable`?"
                ),
                win_prove=(
                    f"Prove `WhiteBoxCert` or `BlackBoxTesterCert` (+ transfer contract) referencing `{cname}` "
                    f"and register it in `systematic_bridge_matrix`."
                ),
                win_refute=f"Prove `UntestableCert` establishing that `{cname}` cannot be certified black-box.",
                nonvacuous_guarantee=f"Inhabited by {count} verified Pareto frontiers (e.g. `{citing[0].id}`).",
                source_ids=[u.id for u in citing[:5]],
                source_decls=[u.decl for u in citing[:3]],
                metadata={
                    "tier_kind": "bridge_unbridged_const",
                    "lean_const": cname,
                    "inferred_axis": infer_axis_from_lean_const(cname),
                    "static_whitebox_axis": static_axis,
                    "frontier_citations": count,
                    "citing_families": fams,
                },
            )
        )

    targets.sort(key=lambda t: t.rank_key)
    return targets


# ---------------------------------------------------------------------------
# Lens 2: Outside-In (Kernel-Exported 882-Cell Assumption-Free Question Map)
# ---------------------------------------------------------------------------


def build_outside_in_map(snap: AtlasSnapshot) -> dict[str, Any]:
    """Project all unified Pareto frontiers + OpenClaims onto the kernel-exported 882-cell grid."""
    tax = snap.taxonomy

    pareto_by_cell: dict[tuple[str, str, str], list[str]] = defaultdict(list)
    curated_by_cell: dict[tuple[str, str, str], list[str]] = defaultdict(list)
    open_by_cell: dict[tuple[str, str, str], list[str]] = defaultdict(list)
    pareto_quants_by_obs: dict[str, set[str]] = defaultdict(set)
    open_quants_by_obs: dict[str, set[str]] = defaultdict(set)
    pareto_by_obs: dict[str, list[str]] = defaultdict(list)
    fam_quants_present: dict[str, set[str]] = defaultdict(set)

    for uf in snap.unified_pareto:
        if uf.observable and uf.modality:
            key = (uf.setting, uf.observable, uf.modality)
            pareto_by_cell[key].append(uf.id)
            if uf.curated:
                curated_by_cell[key].append(uf.id)
            pareto_by_obs[uf.observable].append(uf.id)
        if uf.observable and uf.quantifier:
            pareto_quants_by_obs[uf.observable].add(uf.quantifier)
        if uf.quantifier:
            fam_quants_present[uf.family].add(uf.quantifier)

    for oc in snap.open_claims:
        key = (oc["setting"], oc["observable"], oc["modality"])
        open_by_cell[key].append(oc["id"])
        open_quants_by_obs[oc["observable"]].add(oc["quantifier"])

    fam_stats: dict[str, dict[str, int | float]] = {}
    for fam in tax.families:
        fam_adm = [c for c in tax.admissible_cells if tax.observables[c[1]]["family"] == fam]
        fam_na = [c for c in tax.inadmissible_cells if tax.observables[c[1]]["family"] == fam]
        populated = sum(1 for c in fam_adm if pareto_by_cell.get(c))
        pop_curated = sum(1 for c in fam_adm if curated_by_cell.get(c))
        oc_only = sum(1 for c in fam_adm if not pareto_by_cell.get(c) and open_by_cell.get(c))
        blank = len(fam_adm) - populated - oc_only
        pct = round((100.0 * populated / len(fam_adm)), 1) if fam_adm else 0.0
        fam_stats[fam] = {
            "total_cells": len(fam_adm) + len(fam_na),
            "admissible_cells": len(fam_adm),
            "na_cells": len(fam_na),
            "populated_by_pareto": populated,
            "populated_by_curated": pop_curated,
            "open_claim_only": oc_only,
            "blank_admissible": blank,
            "coverage_pct": pct,
        }

    blank_targets: list[OpenTarget] = []

    # 1. Assumption-free blank `(observable, modality)` structural slots across admissible settings
    adm_settings_by_obs_mod: dict[tuple[str, str], list[str]] = defaultdict(list)
    for s, o, m in tax.admissible_cells:
        adm_settings_by_obs_mod[(o, m)].append(s)

    for (obs, mod), valid_settings in sorted(adm_settings_by_obs_mod.items()):
        obs_meta = tax.observables[obs]
        fam = obs_meta["family"]
        stage = obs_meta["stage"]
        prim_op = obs_meta["primary_operator"]
        blank_settings = [
            s
            for s in valid_settings
            if not pareto_by_cell.get((s, obs, mod)) and not open_by_cell.get((s, obs, mod))
        ]
        if not blank_settings:
            continue
        populated_settings = [s for s in valid_settings if pareto_by_cell.get((s, obs, mod))]
        oc_settings = [
            s
            for s in valid_settings
            if not pareto_by_cell.get((s, obs, mod)) and open_by_cell.get((s, obs, mod))
        ]
        virgin_obs = len(pareto_by_obs.get(obs, [])) == 0
        virgin_obs_mod = len(populated_settings) == 0 and len(oc_settings) == 0

        top_setting = min(blank_settings, key=lambda s: SETTING_RANK.get(s, 99))
        # Lexicographic tiers: T1=virgin observable, T2=virgin (obs, modality), T4=partial setting gap
        tier = 1 if virgin_obs else (2 if virgin_obs_mod else 4)
        mod_rank = 0 if mod in {"upper", "lower", "exact", "nogo"} else 1
        cov_pct = float(fam_stats[fam]["coverage_pct"])
        rank_key = (tier, cov_pct, SETTING_RANK.get(top_setting, 99), mod_rank, fam, obs, mod)
        tid = f"oi.claim.{slugify(fam)}.{slugify(obs)}.{slugify(mod)}"
        tag = "virgin-obs" if virgin_obs else ("virgin-cell" if virgin_obs_mod else "partial-settings")
        blank_targets.append(
            OpenTarget(
                id=tid,
                lens="outside-in",
                operator="blank_claim_form",
                family=fam,
                scope="core-general",
                tier=tier,
                rank_key=rank_key,
                rationale=f"T{tier}|{tag}|fam_cov={cov_pct:.1f}%|top={top_setting}",
                title=f"Blank claim slot: `{fam}` / `{obs}` (`{mod}`)",
                question=(
                    f"[Assumption-free] What is the weakest non-vacuous region R ⊆ Setup "
                    f"(using existing or brand-new Lean assumptions) for which `{obs}` satisfies "
                    f"`{mod}` (operator `{prim_op}`) in setting(s) {', '.join(blank_settings)} — "
                    f"or does an impossibility theorem hold?"
                ),
                win_prove=(
                    f"Formalize a witnessed `OpenClaim` (`WellPosedWitnessed R`) and prove a "
                    f"`TheoremFamily` populating `({top_setting}, {obs}, {mod})`."
                ),
                win_refute=(
                    f"Prove a `nogo` / minimax impossibility `TheoremFamily` for `({obs}, {mod})`."
                ),
                nonvacuous_guarantee=(
                    "Assumption-free slot: any candidate promoted to `Problems.OpenClaim` MUST "
                    "carry a kernel-checked `WellPosedWitnessed R` proof."
                ),
                metadata={
                    "stage": stage,
                    "observable": obs,
                    "operator": prim_op,
                    "modality": mod,
                    "recommended_setting": top_setting,
                    "blank_settings": blank_settings,
                    "populated_settings": populated_settings,
                    "open_claim_settings": oc_settings,
                    "virgin_observable": virgin_obs,
                    "virgin_observable_modality": virgin_obs_mod,
                },
            )
        )

    # 2. Core quantifier blind spots per observable (e.g., stochastic optimization / robustness)
    for obs, obs_meta in sorted(tax.observables.items()):
        fam = obs_meta["family"]
        prim_op = obs_meta["primary_operator"]
        present_qs = pareto_quants_by_obs.get(obs, set())
        oc_qs = open_quants_by_obs.get(obs, set())
        if not present_qs:
            continue
        for q in PRIMARY_QUANTIFIERS_FOR_FAMILY.get(fam, ()):
            if q in present_qs or q in oc_qs:
                continue
            family_blindspot = q not in fam_quants_present.get(fam, set())
            tier = 1 if family_blindspot else 3
            cov_pct = float(fam_stats[fam]["coverage_pct"])
            rank_key = (tier, cov_pct, 0 if q in {"highProb", "expectation"} else 1, fam, obs, q)
            tid = f"oi.quant.{slugify(fam)}.{slugify(obs)}.{slugify(q)}"
            tag = "family-quant-blindspot" if family_blindspot else "obs-quant-gap"
            blank_targets.append(
                OpenTarget(
                    id=tid,
                    lens="outside-in",
                    operator="blank_quantifier",
                    family=fam,
                    scope="core-general",
                    tier=tier,
                    rank_key=rank_key,
                    rationale=f"T{tier}|{tag}|fam_cov={cov_pct:.1f}%|missing={q}",
                    title=f"Missing `{q}` quantifier on `{fam}` / `{obs}`",
                    question=(
                        f"[Assumption-free] `{obs}` currently has Pareto frontiers only in "
                        f"{{{', '.join(sorted(present_qs))}}}, with 0 `{q}` frontiers and 0 `{q}` "
                        f"OpenClaims. What is the weakest non-vacuous region R ⊆ Setup yielding a "
                        f"`{q}` guarantee on `{obs}`?"
                    ),
                    win_prove=f"Prove a `{q}` `TheoremFamily` directly on `Objects.Setup` for `{obs}`.",
                    win_refute=f"Prove a separation showing `{obs}` cannot satisfy `{q}` without extra assumptions.",
                    nonvacuous_guarantee="Assumption-free slot: promote via `OpenClaim.ofWellPosedWitness`.",
                    metadata={
                        "stage": obs_meta["stage"],
                        "observable": obs,
                        "operator": prim_op,
                        "missing_quantifier": q,
                        "present_quantifiers": sorted(present_qs),
                        "family_wide_blindspot": family_blindspot,
                        "modality": "lower" if q == "minimax" else "upper",
                        "recommended_setting": "batch",
                    },
                )
            )

    blank_targets.sort(key=lambda t: t.rank_key)

    total_adm = len(tax.admissible_cells)
    total_na = len(tax.inadmissible_cells)
    total_pop = sum(1 for c in tax.admissible_cells if pareto_by_cell.get(c))
    total_pop_curated = sum(1 for c in tax.admissible_cells if curated_by_cell.get(c))
    total_oc_only = sum(
        1 for c in tax.admissible_cells if not pareto_by_cell.get(c) and open_by_cell.get(c)
    )
    total_blank = total_adm - total_pop - total_oc_only

    return {
        "grid_totals": {
            "all_claim_forms": total_adm + total_na,
            "admissible": total_adm,
            "inadmissible_na": total_na,
            "populated_by_pareto": total_pop,
            "populated_by_curated": total_pop_curated,
            "open_claim_only": total_oc_only,
            "blank_admissible": total_blank,
            "coverage_pct": round(100.0 * total_pop / total_adm, 1) if total_adm else 0.0,
        },
        "by_family": fam_stats,
        "blank_targets": blank_targets,
    }


# ---------------------------------------------------------------------------
# Zero-`sorry` Lean `OpenClaim` Stub Emitter
# ---------------------------------------------------------------------------


def emit_open_claim_stub(target: OpenTarget, tax: TaxonomyData) -> str:
    """Emit a parser-safe, zero-`sorry` `Problems.OpenClaim` Lean skeleton for `target`."""
    meta = target.metadata
    decl_name = f"openClaim_{slugify(target.id)}"
    fam = target.family
    obs = meta.get("observable") or "generalization"
    obs_info = tax.observables.get(obs, {})
    op = meta.get("operator") or obs_info.get("primary_operator", "valueBound")
    quant = meta.get("target_quantifier") or meta.get("missing_quantifier") or meta.get("quantifier") or "highProb"
    mod = meta.get("modality") or meta.get("missing_side") or "upper"
    if mod not in tax.modalities:
        mod = "upper"
    setting = meta.get("recommended_setting") or meta.get("setting") or "batch"
    if setting not in tax.settings:
        setting = "batch"

    source_note = ", ".join(target.source_decls) if target.source_decls else "(assumption-free slot)"
    return "\n".join([
        f"/-! ### Proposed `OpenClaim` Stub for `{target.id}`",
        f"- **Lens / Operator:** `{target.lens}` / `{target.operator}` ({target.rationale})",
        f"- **Title:** {target.title}",
        f"- **Question:** {target.question}",
        f"- **Source(s):** {source_note}",
        f"- **Win (Prove):** {target.win_prove}",
        f"- **Win (Refute):** {target.win_refute}",
        "-/",
        "",
        "open OpenTheory.Objects OpenTheory.Assumptions.Lattice OpenTheory.Problems",
        "",
        f"/-- Zero-`sorry` OpenClaim target `{target.id}`.",
        "Replace `CandidateRegion`, `CandidateConclusion`, and `hwp`",
        "with concrete Lean definitions on `Objects.Setup` (zero `sorry` allowed). -/",
        f"def {decl_name}",
        "    {X Y O Θ U T D : Type*} [Zero T]",
        "    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]",
        "    [MeasurableSpace Θ] [MeasurableSpace D]",
        "    (CandidateRegion : Region (Setup X Y O Θ U T D))",
        "    (CandidateConclusion : Setup X Y O Θ U T D → Prop)",
        "    (hwp : WellPosedWitnessed CandidateRegion) :",
        "    OpenClaim (Setup X Y O Θ U T D) :=",
        "  OpenClaim.ofWellPosedWitness",
        "    { region := CandidateRegion",
        "      conclusion := CandidateConclusion",
        f"      family := .{fam}",
        f"      signature := {{ observable := .{obs}, operator := .{op}, quantifier := .{quant}, modality := .{mod} }}",
        f"      setting := .{setting} }}",
        f'    "{target.id}"',
        "    hwp",
        f'    "{target.title.replace(chr(34), chr(39))}"',
        "",
    ])


# ---------------------------------------------------------------------------
# Filtering, Reporting & CLI
# ---------------------------------------------------------------------------


def filter_targets(
    targets: list[OpenTarget],
    *,
    family: str | None = None,
    scope: str = "all",
    operator: str | None = None,
) -> list[OpenTarget]:
    out: list[OpenTarget] = []
    for t in targets:
        if family and t.family != family:
            continue
        if scope == "core" and t.scope != "core-general":
            continue
        if scope == "instances" and t.scope == "core-general":
            continue
        if operator and t.operator != operator:
            continue
        out.append(t)
    return out


def render_text(
    snap: AtlasSnapshot,
    inside_out: list[OpenTarget],
    outside_in: dict[str, Any],
    *,
    lens: str,
    top: int,
    markdown: bool = False,
) -> str:
    lines: list[str] = []
    totals = snap.strategic.get("totals", {})
    gt = outside_in["grid_totals"]
    cur_count = sum(1 for u in snap.unified_pareto if u.curated)
    auto_extra = len(snap.unified_pareto) - cur_count

    hdr = "# OpenTheory Two-Lens Frontier Open-Theorem Queue" if markdown else "=== OpenTheory Two-Lens Frontier Open-Theorem Queue ==="
    lines.append(hdr)
    lines.append(
        f"Kernel-Certified Atlas: {len(snap.unified_pareto)} unified auto-Pareto frontiers "
        f"({cur_count} curated + {auto_extra} auto-discovered unregistered), "
        f"{totals.get('open_claims_count', '?')} OpenClaims, "
        f"{totals.get('bridge_matrix_cells', '?')} Bridge cells, "
        f"{totals.get('rate_brackets_sharp', '?')}/{totals.get('rate_brackets_total', '?')} sharp brackets"
    )
    lines.append(
        f"Kernel Taxonomy 882-cell grid: {gt['admissible']} admissible ({gt['inadmissible_na']} n/a) | "
        f"{gt['populated_by_pareto']} populated ({gt['coverage_pct']}%; {gt['populated_by_curated']} curated), "
        f"{gt['open_claim_only']} OpenClaim-only, {gt['blank_admissible']} blank"
    )
    lines.append("")

    if lens in {"all", "inside-out"}:
        op_counts = Counter(t.operator for t in inside_out)
        lines.append("## Lens 1 — Inside-Out (Kernel-Extracted, Assumption-Agnostic Boundary)" if markdown else "--- LENS 1: INSIDE-OUT (Kernel-Extracted, Assumption-Agnostic Boundary) ---")
        lines.append(
            f"Total candidates: {len(inside_out)} "
            f"(drop_one={op_counts['drop_one']}, quantifier_lift={op_counts['quantifier_lift']}, "
            f"bracket_completion={op_counts['bracket_completion']}, bridge_closure={op_counts['bridge_closure']})"
        )
        lines.append("")
        if markdown:
            lines.append("| # | Priority | Operator | Family | Scope | ID | Target |")
            lines.append("| ---: | :--- | :--- | :--- | :--- | :--- | :--- |")
            for idx, t in enumerate(inside_out[:top], 1):
                lines.append(
                    f"| {idx} | `{t.rationale}` | `{t.operator}` | `{t.family}` | `{t.scope}` | `{t.id}` | {t.title} |"
                )
        else:
            for idx, t in enumerate(inside_out[:top], 1):
                oc_tag = f" [linked: {', '.join(t.linked_open_claims)}]" if t.linked_open_claims else ""
                lines.append(
                    f"  {idx:2d}. [{t.rationale}] ({t.operator:18s} | {t.family:14s}) {t.id}"
                )
                lines.append(f"      {t.title}{oc_tag}")
        lines.append("")

    if lens in {"all", "outside-in"}:
        blank_targets: list[OpenTarget] = outside_in["blank_targets"]
        lines.append("## Lens 2 — Outside-In (Kernel-Exported 882-Cell Assumption-Free Map)" if markdown else "--- LENS 2: OUTSIDE-IN (Kernel-Exported 882-Cell Assumption-Free Map) ---")
        if markdown:
            lines.append("| Family | Admissible | Populated (Curated) | OpenClaim-only | Blank | Coverage | n/a |")
            lines.append("| :--- | ---: | ---: | ---: | ---: | ---: | ---: |")
            for fam in snap.taxonomy.families:
                st = outside_in["by_family"][fam]
                lines.append(
                    f"| `{fam}` | {st['admissible_cells']} | {st['populated_by_pareto']} ({st['populated_by_curated']}) | "
                    f"{st['open_claim_only']} | {st['blank_admissible']} | {st['coverage_pct']}% | {st['na_cells']} |"
                )
        else:
            lines.append("  Family            Adm  Pop(Cur)  OC   Blank  Cov%   n/a")
            for fam in snap.taxonomy.families:
                st = outside_in["by_family"][fam]
                lines.append(
                    f"  {fam:16s}  {st['admissible_cells']:3d}  {st['populated_by_pareto']:3d}({st['populated_by_curated']:2d})  "
                    f"{st['open_claim_only']:2d}   {st['blank_admissible']:4d}  {st['coverage_pct']:5.1f}%  {st['na_cells']:3d}"
                )
        lines.append("")
        lines.append(f"Top {min(top, len(blank_targets))} of {len(blank_targets)} assumption-free blank structural slots:")
        if markdown:
            lines.append("")
            lines.append("| # | Priority | Slot Type | Family | ID | Blank Question Slot |")
            lines.append("| ---: | :--- | :--- | :--- | :--- | :--- |")
            for idx, t in enumerate(blank_targets[:top], 1):
                lines.append(
                    f"| {idx} | `{t.rationale}` | `{t.operator}` | `{t.family}` | `{t.id}` | {t.title} |"
                )
        else:
            for idx, t in enumerate(blank_targets[:top], 1):
                lines.append(
                    f"  {idx:2d}. [{t.rationale}] ({t.operator:16s} | {t.family:14s}) {t.id}"
                )
                lines.append(f"      {t.title}")
        lines.append("")

    return "\n".join(lines)


def generate_queue(
    atlas_dir: Path,
    *,
    curated_only: bool = False,
    include_structural: bool = False,
    family: str | None = None,
    scope: str = "all",
    operator: str | None = None,
) -> dict[str, Any]:
    snap = load_atlas(atlas_dir, curated_only=curated_only)
    inside_all = build_inside_out_targets(snap, include_structural=include_structural)
    inside_filtered = filter_targets(
        inside_all, family=family, scope=scope, operator=operator
    )
    outside = build_outside_in_map(snap)
    outside_filtered = filter_targets(
        outside["blank_targets"], family=family, scope="all", operator=operator
    )
    outside["blank_targets"] = outside_filtered
    return {
        "snapshot": snap,
        "inside_out": inside_filtered,
        "outside_in": outside,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Two-lens Frontier Open-Theorem Queue (100% kernel-derived inputs from atlas/)."
    )
    parser.add_argument("--atlas", type=Path, default=DEFAULT_ATLAS, help="Path to 3-zoom atlas/ directory")
    parser.add_argument("--lens", choices=("all", "inside-out", "outside-in"), default="all")
    parser.add_argument("--scope", choices=("all", "core", "instances"), default="all")
    parser.add_argument("--family", default=None, help="Filter to a single ProblemFamily")
    parser.add_argument(
        "--operator",
        choices=("drop_one", "quantifier_lift", "bracket_completion", "bridge_closure", "blank_claim_form", "blank_quantifier"),
        default=None,
    )
    parser.add_argument("--curated-only", action="store_true", help="Restrict to curated manifest frontiers only (default: all .olean auto-discovered)")
    parser.add_argument("--top", type=int, default=15, help="Number of top targets per lens to display")
    parser.add_argument("--include-structural", action="store_true", help="Include kernel-tagged structural conjuncts in drop-one")
    parser.add_argument("--format", choices=("text", "markdown", "json"), default="text")
    parser.add_argument("--emit-stub", metavar="TARGET_ID", default=None, help="Emit a zero-sorry Lean OpenClaim stub for a target ID")
    args = parser.parse_args(argv)

    result = generate_queue(
        args.atlas,
        curated_only=args.curated_only,
        include_structural=args.include_structural,
        family=args.family,
        scope=args.scope,
        operator=args.operator,
    )
    snap: AtlasSnapshot = result["snapshot"]
    inside_out: list[OpenTarget] = result["inside_out"]
    outside_in: dict[str, Any] = result["outside_in"]

    if args.family and args.family not in snap.taxonomy.families:
        print(f"[ERROR] Unknown family `{args.family}`; expected one of {snap.taxonomy.families}", file=sys.stderr)
        return 1

    if args.emit_stub:
        all_targets = inside_out + outside_in["blank_targets"]
        by_id = {t.id: t for t in all_targets}
        if args.emit_stub not in by_id:
            print(f"[ERROR] Unknown target ID: {args.emit_stub}", file=sys.stderr)
            return 1
        print(emit_open_claim_stub(by_id[args.emit_stub], snap.taxonomy))
        return 0

    if args.format == "json":
        def serialize_target(t: OpenTarget) -> dict[str, Any]:
            d = asdict(t)
            d["rank_key"] = list(t.rank_key)
            return d

        payload = {
            "untrusted_proposer": "tools/frontier_queue.py",
            "unified_pareto_count": len(snap.unified_pareto),
            "inside_out_count": len(inside_out),
            "inside_out": [serialize_target(t) for t in inside_out[: args.top] if args.lens in {"all", "inside-out"}],
            "outside_in": {
                "grid_totals": outside_in["grid_totals"],
                "by_family": outside_in["by_family"],
                "blank_targets_count": len(outside_in["blank_targets"]),
                "blank_targets": [
                    serialize_target(t) for t in outside_in["blank_targets"][: args.top] if args.lens in {"all", "outside-in"}
                ],
            },
        }
        print(json.dumps(payload, indent=2))
        return 0

    print(
        render_text(
            snap,
            inside_out,
            outside_in,
            lens=args.lens,
            top=args.top,
            markdown=(args.format == "markdown"),
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
