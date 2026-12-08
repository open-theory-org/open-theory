#!/usr/bin/env python3
"""Two-lens Frontier Open-Theorem Queue for OpenTheory.

Untrusted, read-only, task-agnostic CLI consuming the Lean-certified 3-zoom Atlas
(`atlas/strategic.json` + `atlas/families/*.json`). Zero-Python TCB: this script
never stamps certified statuses and never writes into `atlas/`.

Two complementary lenses:
  1. **Inside-Out (Assumption-Agnostic Frontier Expansion):**
     Starts strictly from kernel-certified Pareto-maximal theorems `T = (R, G)` and
     applies four boundary operators — regardless of what assumptions `R` uses:
       - `drop_one`           : relax `R` to `R \\ {A_i}` (prove `StrictlyDominates` or Countermodel)
       - `quantifier_lift`    : lift `expectation`/`asymptotic`/`existential` -> `highProb`/`deterministic`
       - `bracket_completion` : close open `[L_R, U_R]` brackets or match one-sided bounds
       - `bridge_closure`     : close `openGap` cells, `whiteBox`-only cells, missing trained transfers,
                                and unbridged primitives cited across Pareto frontiers
  2. **Outside-In (Assumption-Free Question Map):**
     Projects all certified Pareto frontiers and `OpenClaim`s onto the exact kernel-proved
     882-cell `ClaimForm = SettingKind x Observable x Modality` partition from
     `formal/core/Problems/Taxonomy.lean` (plus quantifier coverage per observable) and
     surfaces every blank admissible region across all 9 Problem Families without
     pre-committing to any fixed assumption structure.

Usage:
  python3 tools/frontier_queue.py
  python3 tools/frontier_queue.py --top 25 --scope core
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

# ---------------------------------------------------------------------------
# Exact mirror of `formal/core/Problems/Taxonomy.lean` (882-cell ClaimForm grid)
# ---------------------------------------------------------------------------

PROBLEM_FAMILIES: tuple[str, ...] = (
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

LIFECYCLE_STAGES: tuple[str, ...] = (
    "worldData",
    "networkLandscape",
    "trainingRepresentation",
    "inferenceDeployment",
)

OBSERVABLES: tuple[str, ...] = (
    # Stage 1: World & Data (2)
    "identifiability",
    "bridgeTestability",
    # Stage 2: Static Network & Landscape (3)
    "approximation",
    "landscapeGeometry",
    "resourceTradeoff",
    # Stage 3: Training & Inner Representation (6)
    "optimization",
    "implicitBias",
    "trajectorySharpness",
    "representation",
    "circuitStructure",
    "adaptationForgetting",
    # Stage 4: Inference & Deployment (10)
    "generalization",
    "populationRisk",
    "sampleOrQueryComplexity",
    "calibration",
    "inferenceHorizon",
    "stabilityOrPrivacy",
    "memorizationLeakage",
    "perturbationRobustness",
    "distributionDiscrepancy",
    "regret",
)

SETTING_KINDS: tuple[str, ...] = (
    "batch",
    "stream",
    "randomSize",
    "adaptiveInteractive",
    "adversarialOnline",
    "generative",
    "oracleQuery",
)

CLAIM_OPERATORS: tuple[str, ...] = (
    "valueBound",
    "limitEndpoint",
    "sensitivityShift",
    "pairedSeparation",
    "testabilityNoGo",
)

QUANTIFIERS: tuple[str, ...] = (
    "deterministic",
    "highProb",
    "expectation",
    "asymptotic",
    "minimax",
    "existential",
)

MODALITIES: tuple[str, ...] = (
    "upper",
    "lower",
    "exact",
    "universal",
    "separation",
    "nogo",
)

OBSERVABLE_FAMILY: dict[str, str] = {
    "identifiability": "identifiability",
    "approximation": "approximation",
    "resourceTradeoff": "approximation",
    "landscapeGeometry": "landscape",
    "optimization": "optimization",
    "implicitBias": "optimization",
    "trajectorySharpness": "optimization",
    "representation": "representation",
    "circuitStructure": "representation",
    "adaptationForgetting": "representation",
    "generalization": "generalization",
    "populationRisk": "generalization",
    "calibration": "generalization",
    "inferenceHorizon": "generalization",
    "distributionDiscrepancy": "generalization",
    "regret": "generalization",
    "stabilityOrPrivacy": "robustness",
    "memorizationLeakage": "robustness",
    "perturbationRobustness": "robustness",
    "sampleOrQueryComplexity": "limits",
    "bridgeTestability": "bridge",
}

OBSERVABLE_STAGE: dict[str, str] = {
    "identifiability": "worldData",
    "bridgeTestability": "worldData",
    "approximation": "networkLandscape",
    "landscapeGeometry": "networkLandscape",
    "resourceTradeoff": "networkLandscape",
    "optimization": "trainingRepresentation",
    "implicitBias": "trainingRepresentation",
    "trajectorySharpness": "trainingRepresentation",
    "representation": "trainingRepresentation",
    "circuitStructure": "trainingRepresentation",
    "adaptationForgetting": "trainingRepresentation",
    "generalization": "inferenceDeployment",
    "populationRisk": "inferenceDeployment",
    "sampleOrQueryComplexity": "inferenceDeployment",
    "calibration": "inferenceDeployment",
    "inferenceHorizon": "inferenceDeployment",
    "stabilityOrPrivacy": "inferenceDeployment",
    "memorizationLeakage": "inferenceDeployment",
    "perturbationRobustness": "inferenceDeployment",
    "distributionDiscrepancy": "inferenceDeployment",
    "regret": "inferenceDeployment",
}

OBSERVABLE_PRIMARY_OPERATOR: dict[str, str] = {
    "identifiability": "testabilityNoGo",
    "bridgeTestability": "testabilityNoGo",
    "approximation": "valueBound",
    "landscapeGeometry": "valueBound",
    "resourceTradeoff": "pairedSeparation",
    "optimization": "valueBound",
    "implicitBias": "limitEndpoint",
    "trajectorySharpness": "sensitivityShift",
    "representation": "sensitivityShift",
    "circuitStructure": "valueBound",
    "adaptationForgetting": "sensitivityShift",
    "generalization": "valueBound",
    "populationRisk": "valueBound",
    "sampleOrQueryComplexity": "valueBound",
    "calibration": "valueBound",
    "inferenceHorizon": "limitEndpoint",
    "stabilityOrPrivacy": "sensitivityShift",
    "memorizationLeakage": "sensitivityShift",
    "perturbationRobustness": "sensitivityShift",
    "distributionDiscrepancy": "valueBound",
    "regret": "valueBound",
}

OBSERVABLE_QUANTITATIVE: dict[str, bool] = {
    obs: obs not in {"identifiability", "bridgeTestability"} for obs in OBSERVABLES
}

# Natural core quantifiers expected for blank-slot detection per family/observable.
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

# Setting priority weights for ranking assumption-free blank ClaimForm slots.
SETTING_PRIORITY: dict[str, int] = {
    "batch": 14,
    "stream": 11,
    "adaptiveInteractive": 10,
    "generative": 10,
    "adversarialOnline": 9,
    "oracleQuery": 9,
    "randomSize": 7,
}

# Bare structural typing/container primitives excluded from drop-one by default
# unless `--include-structural` is passed.
STRUCTURAL_PRIMITIVE_PREFIXES: tuple[str, ...] = (
    "Fintype ",
    "Finite ",
    "MeasurableSpace ",
    "Nonempty ",
    "Setup.",
    "Access.",
    "Instances.",
    "Metrics.",
    "Derived.",
    "Problems.",
    "Objects.",
)
STRUCTURAL_PRIMITIVE_EXACT: frozenset[str] = frozenset({
    "Fintype",
    "Finite",
    "MeasurableSpace",
    "Nonempty",
    "PairedSetup",
    "FamilySetup",
    "CoupledSetup",
    "AdaptSetup",
    "AdvOnlineSetup",
    "InteractiveSetup",
    "BatchSetup",
    "StreamSetup",
    "FlowSetup",
    "RandomSizeSetup",
    "Population.IsProbability",
    "Setup.WellPosed",
    "CountableClass",
    "CoupledEmpiricalBridgeContract",
    "NearTransferContract",
    "BlackBoxTesterCert",
    "UntestableCert",
    "WhiteBoxCert",
    "LocalToGlobalCert",
})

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


def na_reason(setting: str, observable: str, modality: str) -> str | None:
    """Exact Python mirror of `OpenTheory.Problems.ClaimForm.naReason`."""
    # Setting-level exclusions
    if setting in {"batch", "randomSize"} and observable == "regret":
        return "regret requires sequential stream, adaptive interactive, or adversarial online feedback"
    if setting == "generative" and observable == "regret":
        return "generative distribution modeling measures discrepancy or likelihood, not online regret"
    if setting == "oracleQuery" and observable == "regret":
        return "statistical query oracles measure query complexity rather than online prediction regret"
    if setting == "adaptiveInteractive" and observable == "distributionDiscrepancy":
        return "generative distribution discrepancy is defined on non-adaptive data laws"
    if setting == "adversarialOnline" and observable == "distributionDiscrepancy":
        return "adversarial online settings are distribution-free without a reference data law"
    if setting == "oracleQuery" and observable == "distributionDiscrepancy":
        return "statistical query oracles expose tolerance-bounded expectations rather than sample laws"
    if setting == "adversarialOnline" and observable == "bridgeTestability":
        return "bridge testability tests stochastic world-axis assumptions absent in adversarial online settings"
    if setting == "adversarialOnline" and observable == "memorizationLeakage":
        return "memorization/extraction applies to stochastic training datasets, not distribution-free adversarial sequences"
    if setting == "oracleQuery" and observable == "memorizationLeakage":
        return "statistical query oracles expose only population expectations, not individual training records"
    if setting == "oracleQuery" and observable == "calibration":
        return "calibration evaluates probabilistic input-output predictors rather than SQ/CSQ query protocols"
    if setting == "oracleQuery" and observable == "perturbationRobustness":
        return "input perturbation robustness evaluates predictors on perturbed inputs rather than SQ/CSQ query protocols"

    # Observable x Modality structural exclusions
    obs_mod_exclusions: dict[tuple[str, str], str] = {
        ("identifiability", "upper"): "identifiability is structural (exact/universal/nogo), not an upper rate",
        ("identifiability", "lower"): "identifiability is structural (exact/universal/nogo), not a lower rate",
        ("identifiability", "separation"): "identifiability is per-setting rather than a class separation",
        ("bridgeTestability", "exact"): "bridge testability classifies tester upper/lower bounds and no-go limits",
        ("bridgeTestability", "universal"): "bridge testability depends on the access model and alternative",
        ("bridgeTestability", "separation"): "bridge testability separates hypothesis from alternative via upper/lower/nogo",
        ("regret", "universal"): "regret bounds depend on the comparator class and feedback horizon",
        ("regret", "exact"): "regret is characterized by upper/lower bounds and minimax limits",
        ("representation", "nogo"): "representation motion is quantitative (upper/lower/exact/separation)",
        ("representation", "universal"): "representation displacement depends on parameterization and init scale",
        ("circuitStructure", "universal"): "circuit/subnetwork specialization depends on architecture and task",
        ("trajectorySharpness", "separation"): "trajectory sharpness is a per-optimizer-step stability property",
        ("implicitBias", "upper"): "implicit bias characterizes an exact limit/endpoint, separation, or no-go",
        ("implicitBias", "lower"): "implicit bias characterizes an exact limit/endpoint, separation, or no-go",
        ("landscapeGeometry", "universal"): "loss-landscape geometry depends explicitly on architecture and data",
        ("resourceTradeoff", "universal"): "resource frontiers depend explicitly on the budget model",
        ("resourceTradeoff", "nogo"): "resource impossibilities are expressed as lower bounds or separations",
        ("adaptationForgetting", "universal"): "adaptation/forgetting depends on source-target shift and adapter rank",
        ("calibration", "separation"): "calibration is evaluated per predictor via upper/lower/exact/universal bounds",
        ("calibration", "nogo"): "calibration limits are expressed as lower bounds",
        ("inferenceHorizon", "universal"): "rollout/length horizon behavior depends on architecture and context budget",
        ("stabilityOrPrivacy", "separation"): "stability/privacy are per-procedure bounds rather than class separations",
        ("memorizationLeakage", "universal"): "memorization/extraction depends on sample size and model capacity",
        ("perturbationRobustness", "separation"): "perturbation robustness is per-model/architecture rather than a class separation",
        ("distributionDiscrepancy", "universal"): "distribution discrepancy depends on the reference and generator laws",
        ("distributionDiscrepancy", "separation"): "generative discrepancy is measured by upper/lower/exact bounds",
        ("sampleOrQueryComplexity", "universal"): "sample/query complexity depends on target family complexity",
        ("sampleOrQueryComplexity", "exact"): "tight sample/query complexity is a matched [L_R, U_R] upper/lower bracket",
        ("generalization", "exact"): "generalization gaps are upper/lower/universal/separation bounds",
        ("generalization", "nogo"): "generalization limits are minimax lower bounds",
        ("approximation", "universal"): "approximation error depends on both target regularity and predictor class",
    }
    return obs_mod_exclusions.get((observable, modality))


def all_claim_forms() -> list[tuple[str, str, str]]:
    """All 7 x 21 x 6 = 882 cells of `SettingKind x Observable x Modality`."""
    return [
        (s, o, m)
        for s in SETTING_KINDS
        for o in OBSERVABLES
        for m in MODALITIES
    ]


def admissible_claim_forms() -> list[tuple[str, str, str]]:
    return [c for c in all_claim_forms() if na_reason(*c) is None]


def inadmissible_claim_forms() -> list[tuple[str, str, str]]:
    return [c for c in all_claim_forms() if na_reason(*c) is not None]


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------


def prim_tail(primitive: str) -> str:
    return primitive.rsplit(".", 1)[-1].strip()


def slugify(text: str) -> str:
    s = re.sub(r"[^a-zA-Z0-9]+", "_", text).strip("_").lower()
    return s or "item"


def norm_token(text: str) -> str:
    return re.sub(r"[^a-z0-9]+", "", text.lower())


def is_structural_primitive(primitive: str) -> bool:
    if primitive in STRUCTURAL_PRIMITIVE_EXACT:
        return True
    return any(primitive.startswith(pref) for pref in STRUCTURAL_PRIMITIVE_PREFIXES)


def countermodel_covers_primitive(countermodels: list[str], primitive: str) -> bool:
    """Conservatively check if any countermodel decl already refutes dropping `primitive`."""
    if not countermodels:
        return False
    tail = norm_token(prim_tail(primitive))
    full = norm_token(primitive)
    if len(tail) < 4:
        return False
    # Split camel/snake words for partial-word matching when a countermodel uses `_drop_<word>`.
    words = [w.lower() for w in re.findall(r"[A-Z]?[a-z0-9]+", prim_tail(primitive)) if len(w) >= 4]
    for cm in countermodels:
        cm_norm = norm_token(cm.rsplit(".", 1)[-1])
        if tail in cm_norm or full in cm_norm:
            return True
        if "drop" in cm_norm:
            after_drop = cm_norm.split("drop", 1)[1]
            if after_drop and (after_drop in tail or tail in after_drop):
                return True
            if words and all(w in after_drop for w in words):
                return True
    return False


def explicit_axis_of_primitive(primitive: str) -> str | None:
    prefixes = (
        ("Population.", "population"),
        ("Task.", "task"),
        ("Sampling.", "sampling"),
        ("Architecture.", "architecture"),
        ("Optimizer.", "optimizer"),
        ("Objective.", "objective"),
        ("Joint.", "joint"),
    )
    for pref, ax in prefixes:
        if primitive.startswith(pref):
            return ax
    return None


# ---------------------------------------------------------------------------
# Data structures
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class AtlasSnapshot:
    strategic: dict[str, Any]
    families: dict[str, dict[str, Any]]
    all_entries: list[dict[str, Any]]
    pareto_entries: list[dict[str, Any]]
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
    score: int
    score_breakdown: dict[str, int]
    title: str
    question: str
    win_prove: str
    win_refute: str
    nonvacuous_guarantee: str
    source_ids: list[str] = field(default_factory=list)
    source_decls: list[str] = field(default_factory=list)
    linked_open_claims: list[str] = field(default_factory=list)
    metadata: dict[str, Any] = field(default_factory=dict)


def load_atlas(atlas_dir: Path) -> AtlasSnapshot:
    strategic_path = atlas_dir / "strategic.json"
    if not strategic_path.is_file():
        raise FileNotFoundError(
            f"Missing {strategic_path}. Run `lake exe certify_atlas` first."
        )
    strategic = json.loads(strategic_path.read_text(encoding="utf-8"))
    families: dict[str, dict[str, Any]] = {}
    all_entries: list[dict[str, Any]] = []
    dominance_edges: list[dict[str, Any]] = []
    rate_brackets: list[dict[str, Any]] = []
    quantifier_gaps: list[dict[str, Any]] = []
    open_claims: list[dict[str, Any]] = []
    bridge_matrix: list[dict[str, Any]] = []

    for fam in PROBLEM_FAMILIES:
        fpath = atlas_dir / "families" / f"{fam}.json"
        fdata = json.loads(fpath.read_text(encoding="utf-8"))
        families[fam] = fdata
        by_q = fdata.get("pareto_frontier", {}).get("by_quantifier", {})
        for q_entries in by_q.values():
            all_entries.extend(q_entries)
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

    pareto_entries = [e for e in all_entries if e.get("pareto") is True]
    return AtlasSnapshot(
        strategic=strategic,
        families=families,
        all_entries=all_entries,
        pareto_entries=pareto_entries,
        dominance_edges=dominance_edges,
        rate_brackets=rate_brackets,
        quantifier_gaps=quantifier_gaps,
        open_claims=open_claims,
        bridge_matrix=bridge_matrix,
    )


# ---------------------------------------------------------------------------
# Lens 1: Inside-Out (Assumption-Agnostic Frontier Boundary Expansion)
# ---------------------------------------------------------------------------


def build_inside_out_targets(
    snap: AtlasSnapshot,
    *,
    include_structural: bool = False,
) -> list[OpenTarget]:
    targets: list[OpenTarget] = []

    # Pre-index family thinness, primitive citations, open-claim links, and Bridge cells.
    fam_pareto_counts = Counter(e["family"] for e in snap.pareto_entries)
    prim_citation_counts: Counter[str] = Counter()
    prim_tail_citations: Counter[str] = Counter()
    prim_trained_families: dict[str, set[str]] = defaultdict(set)
    prim_citing_frontiers: dict[str, list[dict[str, Any]]] = defaultdict(list)

    for e in snap.pareto_entries:
        for p in e.get("region_primitives", []):
            prim_citation_counts[p] += 1
            prim_tail_citations[prim_tail(p)] += 1
            prim_citing_frontiers[p].append(e)
            if e["family"] in TRAINED_LEARNER_FAMILIES:
                prim_trained_families[p].add(e["family"])
                prim_trained_families[prim_tail(p)].add(e["family"])

    open_claims_by_frontier: dict[str, list[str]] = defaultdict(list)
    for oc in snap.open_claims:
        for fid in oc.get("related_frontier_ids", []):
            open_claims_by_frontier[fid].append(oc["id"])

    # Indexed lookup of Pareto frontiers by (family, observable, scope, modality)
    pareto_by_fosm: dict[tuple[str, str, str, str], list[dict[str, Any]]] = defaultdict(list)
    for e in snap.pareto_entries:
        pareto_by_fosm[(e["family"], e["observable"], e["scope"], e["modality"])].append(e)

    # Indexed lookup of sharp rate-bracket endpoint declarations
    sharp_bracket_decls: set[str] = set()
    open_bracket_decls: set[str] = set()
    for rb in snap.rate_brackets:
        for k in ("lower_decl", "upper_decl"):
            d = rb.get(k)
            if d:
                if rb.get("sharp"):
                    sharp_bracket_decls.add(d)
                else:
                    open_bracket_decls.add(d)

    # Indexed lookup of tracked quantifier gaps by frontier_id
    tracked_qgap_by_fid: dict[str, list[dict[str, Any]]] = defaultdict(list)
    for qg in snap.quantifier_gaps:
        tracked_qgap_by_fid[qg["frontier_id"]].append(qg)

    def thinness_bonus(fam: str) -> int:
        cnt = fam_pareto_counts.get(fam, 0)
        if cnt <= 5:
            return 14
        if cnt <= 10:
            return 9
        if cnt <= 15:
            return 5
        return 0

    def scope_bonus(scope: str) -> int:
        return 20 if scope == "core-general" else 6

    # --- Operator 1: Drop-one assumption relaxation (`R \ {A_i}`) ---
    for e in sorted(snap.pareto_entries, key=lambda x: x["id"]):
        prims = e.get("region_primitives", [])
        if len(prims) < 2:
            # Dropping the sole primitive leaves an unconstrained trivial region; skip.
            continue
        cms = e.get("countermodel_decls", [])
        linked_ocs = sorted(set(open_claims_by_frontier.get(e["id"], [])))
        for p in prims:
            structural = is_structural_primitive(p)
            if structural and not include_structural:
                continue
            if countermodel_covers_primitive(cms, p):
                continue
            cites = prim_citation_counts[p]
            sb = scope_bonus(e["scope"])
            tb = thinness_bonus(e["family"])
            impact = min(20, 4 + cites * 2)
            urgency = 10 if not cms else 5
            if structural:
                urgency = max(0, urgency - 8)
            score = sb + tb + impact + urgency
            remaining = [x for x in prims if x != p]
            tid = f"io.drop1.{slugify(e['id'])}.{slugify(prim_tail(p))}"
            targets.append(
                OpenTarget(
                    id=tid,
                    lens="inside-out",
                    operator="drop_one",
                    family=e["family"],
                    scope=e["scope"],
                    score=score,
                    score_breakdown={
                        "scope": sb,
                        "family_thinness": tb,
                        "primitive_leverage": impact,
                        "minimality_urgency": urgency,
                    },
                    title=f"Drop `{p}` from `{e['id']}`",
                    question=(
                        f"Does `{e['id']}` ({e['observable']}/{e['modality']}/{e['quantifier']}) "
                        f"still hold on region R \\ {{{p}}} (keeping {', '.join(remaining)}), "
                        f"or is `{p}` strictly necessary?"
                    ),
                    win_prove=(
                        f"New `TheoremFamily` on R \\ {{{p}}} + `Problems.StrictlyDominates` "
                        f"edge collapsing `{e['id']}` off the Pareto frontier."
                    ),
                    win_refute=(
                        f"Minimality countermodel in `Theorems/Witnesses/Minimality.lean` proving "
                        f"`{p}` cannot be dropped from `{e['id']}`."
                    ),
                    nonvacuous_guarantee=(
                        f"Inherited automatically: R ⊆ R \\ {{{p}}}, so `Witnessed R` implies "
                        f"`Witnessed (R \\ {{{p}}})`."
                    ),
                    source_ids=[e["id"]],
                    source_decls=[e["decl"]],
                    linked_open_claims=linked_ocs,
                    metadata={
                        "dropped_primitive": p,
                        "remaining_primitives": remaining,
                        "structural": structural,
                        "observable": e["observable"],
                        "operator": e["operator"],
                        "quantifier": e["quantifier"],
                        "modality": e["modality"],
                        "setting": e["setting"],
                        "primitive_frontier_citations": cites,
                    },
                )
            )

    # --- Operator 2: Quantifier lift (`E -> P -> forall`, `asymptotic -> finite-sample`) ---
    stronger_map: dict[str, set[str]] = {
        "expectation": {"highProb", "deterministic"},
        "asymptotic": {"highProb", "deterministic"},
        "existential": {"highProb", "deterministic"},
    }
    for e in sorted(snap.pareto_entries, key=lambda x: x["id"]):
        q = e["quantifier"]
        if q not in stronger_map:
            continue
        tracked = tracked_qgap_by_fid.get(e["id"], [])
        if tracked:
            for qg in tracked:
                target_q = qg["target_quantifier"]
                sb = scope_bonus(e["scope"])
                tb = thinness_bonus(e["family"])
                score = sb + tb + 32
                tid = f"io.qlift.{slugify(qg['id'])}"
                targets.append(
                    OpenTarget(
                        id=tid,
                        lens="inside-out",
                        operator="quantifier_lift",
                        family=e["family"],
                        scope=e["scope"],
                        score=score,
                        score_breakdown={
                            "scope": sb,
                            "family_thinness": tb,
                            "tracked_qgap_urgency": 32,
                        },
                        title=f"Lift `{e['id']}` from `{q}` to `{target_q}`",
                        question=qg["gap_summary"],
                        win_prove=(
                            f"Stronger `{target_q}` `TheoremFamily` on the same region + "
                            f"`Problems.StrictlyDominates` edge over `{e['id']}`."
                        ),
                        win_refute=(
                            f"Separation countermodel proving `{q}` cannot strengthen to `{target_q}` "
                            f"on `{e['id']}`'s region without extra assumptions."
                        ),
                        nonvacuous_guarantee=f"Same region R as verified `{e['id']}`.",
                        source_ids=[e["id"], qg["id"]],
                        source_decls=[e["decl"]],
                        linked_open_claims=sorted(set(open_claims_by_frontier.get(e["id"], []))),
                        metadata={
                            "proved_quantifier": q,
                            "target_quantifier": target_q,
                            "tracked_gap_id": qg["id"],
                            "observable": e["observable"],
                            "operator": e["operator"],
                            "modality": e["modality"],
                            "setting": e["setting"],
                        },
                    )
                )
            continue

        # Untracked quantifier lift check: skip if an equivalent/stronger frontier already lifts it.
        target_q = (
            "deterministic"
            if (q in {"asymptotic", "existential"} and e["family"] in {"approximation", "landscape", "optimization", "identifiability"})
            else "highProb"
        )
        peers = pareto_by_fosm.get((e["family"], e["observable"], e["scope"], e["modality"]), [])
        e_prims = set(e.get("region_primitives", []))
        already_lifted = any(
            peer["id"] != e["id"]
            and peer["quantifier"] in stronger_map[q]
            and set(peer.get("region_primitives", [])).issubset(e_prims)
            for peer in peers
        )
        if already_lifted:
            continue
        sb = scope_bonus(e["scope"])
        tb = thinness_bonus(e["family"])
        urgency = 22 if q in {"expectation", "asymptotic"} else 16
        score = sb + tb + urgency
        tid = f"io.qlift.{slugify(e['id'])}.{slugify(target_q)}"
        targets.append(
            OpenTarget(
                id=tid,
                lens="inside-out",
                operator="quantifier_lift",
                family=e["family"],
                scope=e["scope"],
                score=score,
                score_breakdown={
                    "scope": sb,
                    "family_thinness": tb,
                    "lift_urgency": urgency,
                },
                title=f"Lift `{e['id']}` from `{q}` to `{target_q}`",
                question=(
                    f"Can `{e['id']}` ({e['observable']}/{e['modality']}) be strengthened from "
                    f"`{q}` to `{target_q}` on the same region ({', '.join(e.get('region_primitives', []))})?"
                ),
                win_prove=(
                    f"Stronger `{target_q}` `TheoremFamily` + `Problems.StrictlyDominates` edge over `{e['id']}`."
                ),
                win_refute=(
                    f"Separation countermodel showing `{q}` does not imply `{target_q}` on this region."
                ),
                nonvacuous_guarantee=f"Same region R as verified `{e['id']}`.",
                source_ids=[e["id"]],
                source_decls=[e["decl"]],
                linked_open_claims=sorted(set(open_claims_by_frontier.get(e["id"], []))),
                metadata={
                    "proved_quantifier": q,
                    "target_quantifier": target_q,
                    "tracked_gap_id": None,
                    "observable": e["observable"],
                    "operator": e["operator"],
                    "modality": e["modality"],
                    "setting": e["setting"],
                },
            )
        )

    # --- Operator 3: Rate-bracket completion (`[L_R, U_R]`) ---
    # Tier A: explicitly registered open brackets (`sharp == False`).
    for rb in sorted(snap.rate_brackets, key=lambda x: x["id"]):
        if rb.get("sharp"):
            continue
        fam = rb["_family"]
        missing_side = (
            "lower" if not rb.get("lower_decl")
            else "upper" if not rb.get("upper_decl")
            else "tighten_gap"
        )
        sb = scope_bonus(rb["scope"])
        tb = thinness_bonus(fam)
        urgency = 42
        score = sb + tb + urgency
        decls = [d for d in (rb.get("lower_decl"), rb.get("upper_decl")) if d]
        tid = f"io.bracket.{slugify(rb['id'])}"
        targets.append(
            OpenTarget(
                id=tid,
                lens="inside-out",
                operator="bracket_completion",
                family=fam,
                scope=rb["scope"],
                score=score,
                score_breakdown={
                    "scope": sb,
                    "family_thinness": tb,
                    "open_bracket_urgency": urgency,
                },
                title=f"Close open rate bracket `{rb['id']}` ({rb['observable']})",
                question=(
                    f"Seal [{rb['lower_rate']}, {rb['upper_rate']}] on `{rb['region_label']}` "
                    f"(missing/open: {missing_side}). {rb['gap_note']}"
                ),
                win_prove=(
                    f"Matching {missing_side} bound promoting `{rb['id']}` to `sharp = true`."
                ),
                win_refute=(
                    f"Tighter opposite-side bound proving the true minimax rate sits strictly inside the current gap."
                ),
                nonvacuous_guarantee=f"Region `{rb['region_label']}` already inhabited by proved endpoint(s).",
                source_ids=[rb["id"]],
                source_decls=decls,
                metadata={
                    "tier": "open_registered_bracket",
                    "missing_side": missing_side,
                    "observable": rb["observable"],
                    "lower_rate": rb["lower_rate"],
                    "upper_rate": rb["upper_rate"],
                    "region_label": rb["region_label"],
                },
            )
        )

    # Tier B: quantitative Pareto upper/lower frontiers without a matching opposing-side frontier.
    opposing_by_key: dict[tuple[str, str, str, str], list[dict[str, Any]]] = defaultdict(list)
    for e in snap.pareto_entries:
        if e["modality"] in {"upper", "lower"}:
            opposing_by_key[(e["observable"], e["scope"], e["setting"], e["modality"])].append(e)

    for e in sorted(snap.pareto_entries, key=lambda x: x["id"]):
        mod = e["modality"]
        obs = e["observable"]
        if mod not in {"upper", "lower"} or not OBSERVABLE_QUANTITATIVE.get(obs, False):
            continue
        if e["decl"] in sharp_bracket_decls or e["decl"] in open_bracket_decls:
            continue
        opp = "lower" if mod == "upper" else "upper"
        # Skip if opposing modality is inadmissible on this (setting, observable).
        if na_reason(e["setting"], obs, opp) is not None:
            continue
        opp_peers = opposing_by_key.get((obs, e["scope"], e["setting"], opp), [])
        e_prims = {p for p in e.get("region_primitives", []) if not is_structural_primitive(p)}
        has_matching_opp = any(
            len(e_prims & {p for p in p2.get("region_primitives", []) if not is_structural_primitive(p)}) >= 1
            for p2 in opp_peers
        )
        if has_matching_opp:
            continue
        sb = scope_bonus(e["scope"])
        tb = thinness_bonus(e["family"])
        urgency = 24 if mod == "upper" else 20
        score = sb + tb + urgency
        tid = f"io.bracket.match_{opp}.{slugify(e['id'])}"
        targets.append(
            OpenTarget(
                id=tid,
                lens="inside-out",
                operator="bracket_completion",
                family=e["family"],
                scope=e["scope"],
                score=score,
                score_breakdown={
                    "scope": sb,
                    "family_thinness": tb,
                    "unmatched_bound_urgency": urgency,
                },
                title=f"Prove matching `{opp}` bound for `{e['id']}`",
                question=(
                    f"`{e['id']}` proves a `{mod}` bound on `{obs}` ({e['setting']}), "
                    f"with no matching `{opp}` bound on the same region "
                    f"({', '.join(e.get('region_primitives', []))}). What is the matching `{opp}` rate?"
                ),
                win_prove=(
                    f"Matching `{opp}` `TheoremFamily` sealing a sharp `[L_R, U_R]` `RateBracketEntry`."
                ),
                win_refute=(
                    f"Strictly tighter `{mod}` bound proving `{e['id']}` is loose before a matching `{opp}` bound exists."
                ),
                nonvacuous_guarantee=f"Same region R as verified `{e['id']}`.",
                source_ids=[e["id"]],
                source_decls=[e["decl"]],
                linked_open_claims=sorted(set(open_claims_by_frontier.get(e["id"], []))),
                metadata={
                    "tier": "unmatched_one_sided_frontier",
                    "proved_side": mod,
                    "missing_side": opp,
                    "observable": obs,
                    "setting": e["setting"],
                    "operator": e["operator"],
                    "quantifier": "minimax" if opp == "lower" else e["quantifier"],
                    "modality": opp,
                },
            )
        )

    # --- Operator 4: Systematic Bridge closure ---
    bridge_by_prim: dict[str, list[dict[str, Any]]] = defaultdict(list)
    bridge_by_tail: dict[str, list[dict[str, Any]]] = defaultdict(list)
    for cell in snap.bridge_matrix:
        bridge_by_prim[cell["primitive"]].append(cell)
        bridge_by_tail[prim_tail(cell["primitive"])].append(cell)

    # Tier A: explicit `openGap` Bridge cells
    for cell in sorted(snap.bridge_matrix, key=lambda x: x["id"]):
        if cell["status"] != "openGap":
            continue
        sb = scope_bonus(cell["scope"])
        urgency = 48
        score = sb + urgency + 8
        tid = f"io.bridge.opengap.{slugify(cell['id'])}"
        targets.append(
            OpenTarget(
                id=tid,
                lens="inside-out",
                operator="bridge_closure",
                family="bridge",
                scope=cell["scope"],
                score=score,
                score_breakdown={
                    "scope": sb,
                    "open_gap_urgency": urgency,
                    "bridge_impact": 8,
                },
                title=f"Close Bridge `openGap` `{cell['primitive']}` ({cell['access']})",
                question=(
                    f"Resolve Bridge cell `{cell['id']}` (`{cell['axis']}` / `{cell['primitive']}` "
                    f"under `{cell['access']}` access, metric `{cell['metric']}`): {cell['notes']}"
                ),
                win_prove=(
                    f"Prove `BlackBoxTesterCert` / `CoupledEmpiricalBridgeContract` upgrading `{cell['id']}` "
                    f"from `openGap` to `testable`."
                ),
                win_refute=(
                    f"Prove `UntestableCert` establishing information-theoretic impossibility under `{cell['access']}`."
                ),
                nonvacuous_guarantee=(
                    f"Registered Bridge cell `{cell['id']}` on axis `{cell['axis']}`."
                ),
                source_ids=[cell["id"]],
                source_decls=[d for d in (cell.get("cert_decl"), cell.get("transfer_decl")) if d],
                metadata={
                    "tier": "bridge_open_gap",
                    "axis": cell["axis"],
                    "primitive": cell["primitive"],
                    "access": cell["access"],
                    "metric": cell["metric"],
                },
            )
        )

    # Tier B: `whiteBox`-only cells lacking a black-box (`testable` or `untestable`) classification
    for cell in sorted(snap.bridge_matrix, key=lambda x: x["id"]):
        if cell["status"] != "whiteBox":
            continue
        prim = cell["primitive"]
        peers = bridge_by_prim.get(prim, [])
        has_blackbox_verdict = any(
            p["access"] in BLACKBOX_ACCESS_MODELS and p["status"] in {"testable", "untestable"}
            for p in peers
        )
        if has_blackbox_verdict:
            continue
        static_axis = cell["axis"] in STATIC_WHITEBOX_AXES
        sb = scope_bonus(cell["scope"])
        urgency = 10 if static_axis else 28
        cites = max(prim_citation_counts.get(prim, 0), prim_tail_citations.get(prim_tail(prim), 0))
        impact = min(14, 4 + cites * 2)
        score = sb + urgency + impact
        tid = f"io.bridge.blackbox.{slugify(cell['id'])}"
        targets.append(
            OpenTarget(
                id=tid,
                lens="inside-out",
                operator="bridge_closure",
                family="bridge",
                scope=cell["scope"],
                score=score,
                score_breakdown={
                    "scope": sb,
                    "blackbox_urgency": urgency,
                    "primitive_leverage": impact,
                },
                title=f"Classify black-box testability of `{prim}` (currently `whiteBox`-only)",
                question=(
                    f"`{prim}` (axis `{cell['axis']}`) has a `whiteBox` cert (`{cell['id']}`) but no "
                    f"black-box (`samples`/`queries`/`adaptive`) tester or impossibility theorem. "
                    f"Is it black-box testable or provably `UntestableCert`?"
                ),
                win_prove=(
                    f"Prove `BlackBoxTesterCert` (under `samples`/`queries`/`adaptive`) for `{prim}`."
                ),
                win_refute=(
                    f"Prove `UntestableCert` proving white-box inspection is strictly necessary for `{prim}`."
                ),
                nonvacuous_guarantee=f"Primitive `{prim}` already certified under `whiteBox` (`{cell['id']}`).",
                source_ids=[cell["id"]],
                source_decls=[d for d in (cell.get("cert_decl"), cell.get("transfer_decl")) if d],
                metadata={
                    "tier": "bridge_whitebox_to_blackbox",
                    "axis": cell["axis"],
                    "primitive": prim,
                    "static_whitebox_axis": static_axis,
                    "frontier_citations": cites,
                },
            )
        )

    # Tier C: `testable` Bridge cells with `fixedParam`/no transfer used by trained-learner frontiers
    for cell in sorted(snap.bridge_matrix, key=lambda x: x["id"]):
        if cell["status"] != "testable":
            continue
        tc = cell.get("transfer_channel")
        if tc in {"trainedStability", "trainedPureDP", "datasetDistribution", "heldoutPosttrain"}:
            continue
        prim = cell["primitive"]
        trained_fams = sorted(
            prim_trained_families.get(prim, set()) | prim_trained_families.get(prim_tail(prim), set())
        )
        if not trained_fams:
            continue
        sb = scope_bonus(cell["scope"])
        urgency = 26
        impact = min(14, 4 + len(trained_fams) * 3)
        score = sb + urgency + impact
        tid = f"io.bridge.transfer.{slugify(cell['id'])}"
        targets.append(
            OpenTarget(
                id=tid,
                lens="inside-out",
                operator="bridge_closure",
                family="bridge",
                scope=cell["scope"],
                score=score,
                score_breakdown={
                    "scope": sb,
                    "trained_transfer_urgency": urgency,
                    "family_impact": impact,
                },
                title=f"Lift `{prim}` Bridge transfer to trained learners (`CoupledEmpiricalBridgeContract`)",
                question=(
                    f"`{prim}` is black-box testable (`{cell['id']}`, channel={tc or 'none'}) and cited "
                    f"in trained-learner families ({', '.join(trained_fams)}), but lacks a coupled trained-learner "
                    f"transfer contract with explicit `ResidualAssumptions`."
                ),
                win_prove=(
                    f"Prove `CoupledEmpiricalBridgeContract` (via stability, Pure-DP, dataset-TV, or held-out) "
                    f"with explicit non-empty `ResidualAssumptions`."
                ),
                win_refute=(
                    f"Prove an impossibility countermodel showing black-box `{cell['metric']}` closeness "
                    f"does not transfer to trained learners without stronger residual assumptions."
                ),
                nonvacuous_guarantee=f"Grounded on verified testable cell `{cell['id']}`.",
                source_ids=[cell["id"]],
                source_decls=[d for d in (cell.get("cert_decl"), cell.get("transfer_decl")) if d],
                metadata={
                    "tier": "bridge_trained_transfer",
                    "axis": cell["axis"],
                    "primitive": prim,
                    "current_transfer_channel": tc,
                    "trained_families": trained_fams,
                },
            )
        )

    # Tier D: frequently cited non-structural primitives with ZERO Bridge matrix coverage
    seen_unbridged: set[str] = set()
    for prim, count in sorted(prim_citation_counts.items(), key=lambda kv: (-kv[1], kv[0])):
        if count < 2:
            continue
        if is_structural_primitive(prim):
            continue
        tail = prim_tail(prim)
        if prim in bridge_by_prim or tail in bridge_by_tail or tail in seen_unbridged:
            continue
        seen_unbridged.add(tail)
        citing = prim_citing_frontiers[prim]
        scopes = {e["scope"] for e in citing}
        scope = "core-general" if "core-general" in scopes else sorted(scopes)[0]
        fams = sorted({e["family"] for e in citing})
        sb = scope_bonus(scope)
        inferred_axis = explicit_axis_of_primitive(prim) or "joint"
        static_axis = inferred_axis in STATIC_WHITEBOX_AXES
        impact = min(24, 4 + count * 3 + len(fams) * 2)
        urgency = 6 if static_axis else 18
        score = sb + impact + urgency
        tid = f"io.bridge.unbridged.{slugify(prim)}"
        targets.append(
            OpenTarget(
                id=tid,
                lens="inside-out",
                operator="bridge_closure",
                family="bridge",
                scope=scope,
                score=score,
                score_breakdown={
                    "scope": sb,
                    "citation_leverage": impact,
                    "unbridged_urgency": urgency,
                },
                title=f"Add Bridge classification for unbridged primitive `{prim}` ({count} frontiers)",
                question=(
                    f"`{prim}` is assumed by {count} Pareto frontiers across {', '.join(fams)}, "
                    f"yet has zero cells in `systematic_bridge_matrix`. Is it `whiteBox`, "
                    f"black-box `testable`, or provably `untestable`?"
                ),
                win_prove=(
                    f"Prove `WhiteBoxCert` or `BlackBoxTesterCert` (+ transfer contract) for `{prim}` "
                    f"and register it in `systematic_bridge_matrix`."
                ),
                win_refute=(
                    f"Prove `UntestableCert` establishing that `{prim}` cannot be certified from black-box access."
                ),
                nonvacuous_guarantee=(
                    f"Inhabited by {count} verified Pareto frontiers (e.g. `{citing[0]['id']}`)."
                ),
                source_ids=[e["id"] for e in citing[:5]],
                source_decls=[e["decl"] for e in citing[:3]],
                metadata={
                    "tier": "bridge_unbridged_primitive",
                    "primitive": prim,
                    "inferred_axis": inferred_axis,
                    "static_whitebox_axis": static_axis,
                    "frontier_citations": count,
                    "citing_families": fams,
                },
            )
        )

    targets.sort(key=lambda t: (-t.score, t.id))
    return targets


# ---------------------------------------------------------------------------
# Lens 2: Outside-In (Full Assumption-Free Question Map across 882 ClaimForms)
# ---------------------------------------------------------------------------


def build_outside_in_map(snap: AtlasSnapshot) -> dict[str, Any]:
    """Build the assumption-free 882-cell coverage map and ranked blank slots."""
    admissible = admissible_claim_forms()
    inadmissible = inadmissible_claim_forms()

    pareto_by_cell: dict[tuple[str, str, str], list[str]] = defaultdict(list)
    open_by_cell: dict[tuple[str, str, str], list[str]] = defaultdict(list)
    pareto_by_obs_mod: dict[tuple[str, str], list[str]] = defaultdict(list)
    open_by_obs_mod: dict[tuple[str, str], list[str]] = defaultdict(list)
    pareto_quants_by_obs: dict[str, set[str]] = defaultdict(set)
    open_quants_by_obs: dict[str, set[str]] = defaultdict(set)
    pareto_by_obs: dict[str, list[str]] = defaultdict(list)

    for e in snap.pareto_entries:
        key = (e["setting"], e["observable"], e["modality"])
        pareto_by_cell[key].append(e["id"])
        pareto_by_obs_mod[(e["observable"], e["modality"])].append(e["id"])
        pareto_quants_by_obs[e["observable"]].add(e["quantifier"])
        pareto_by_obs[e["observable"]].append(e["id"])

    for oc in snap.open_claims:
        key = (oc["setting"], oc["observable"], oc["modality"])
        open_by_cell[key].append(oc["id"])
        open_by_obs_mod[(oc["observable"], oc["modality"])].append(oc["id"])
        open_quants_by_obs[oc["observable"]].add(oc["quantifier"])

    fam_stats: dict[str, dict[str, int | float]] = {}
    for fam in PROBLEM_FAMILIES:
        fam_adm = [c for c in admissible if OBSERVABLE_FAMILY[c[1]] == fam]
        fam_na = [c for c in inadmissible if OBSERVABLE_FAMILY[c[1]] == fam]
        populated = sum(1 for c in fam_adm if pareto_by_cell.get(c))
        oc_only = sum(
            1 for c in fam_adm if not pareto_by_cell.get(c) and open_by_cell.get(c)
        )
        blank = len(fam_adm) - populated - oc_only
        pct = round((100.0 * populated / len(fam_adm)), 1) if fam_adm else 0.0
        fam_stats[fam] = {
            "total_cells": len(fam_adm) + len(fam_na),
            "admissible_cells": len(fam_adm),
            "na_cells": len(fam_na),
            "populated_by_pareto": populated,
            "open_claim_only": oc_only,
            "blank_admissible": blank,
            "coverage_pct": pct,
        }

    fam_pareto_counts = Counter(e["family"] for e in snap.pareto_entries)

    def thinness_bonus(fam: str) -> int:
        cnt = fam_pareto_counts.get(fam, 0)
        if cnt <= 5:
            return 16
        if cnt <= 10:
            return 11
        if cnt <= 15:
            return 6
        return 0

    blank_targets: list[OpenTarget] = []

    # 1. Group blank admissible cells by `(observable, modality)` — completely assumption-free!
    adm_settings_by_obs_mod: dict[tuple[str, str], list[str]] = defaultdict(list)
    for s, o, m in admissible:
        adm_settings_by_obs_mod[(o, m)].append(s)

    for (obs, mod), valid_settings in sorted(adm_settings_by_obs_mod.items()):
        fam = OBSERVABLE_FAMILY[obs]
        stage = OBSERVABLE_STAGE[obs]
        prim_op = OBSERVABLE_PRIMARY_OPERATOR[obs]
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
        virgin_obs_mod = len(populated_settings) == 0 and len(oc_settings) == 0
        virgin_obs = len(pareto_by_obs.get(obs, [])) == 0

        # Prioritize virgin (observable, modality) slots & core settings.
        top_setting = max(blank_settings, key=lambda s: SETTING_PRIORITY.get(s, 0))
        setting_w = SETTING_PRIORITY.get(top_setting, 6)
        virgin_w = 24 if virgin_obs else (16 if virgin_obs_mod else 6)
        mod_w = 10 if mod in {"upper", "lower", "exact", "nogo"} else 6
        tb = thinness_bonus(fam)
        score = setting_w + virgin_w + mod_w + tb

        tid = f"oi.claim.{slugify(fam)}.{slugify(obs)}.{slugify(mod)}"
        blank_targets.append(
            OpenTarget(
                id=tid,
                lens="outside-in",
                operator="blank_claim_form",
                family=fam,
                scope="core-general",
                score=score,
                score_breakdown={
                    "virgin_territory": virgin_w,
                    "family_thinness": tb,
                    "top_setting_priority": setting_w,
                    "modality_priority": mod_w,
                },
                title=f"Blank claim slot: `{fam}` / `{obs}` (`{mod}`)",
                question=(
                    f"[Assumption-free] What is the weakest non-vacuous region R ⊆ Setup "
                    f"(using existing or new Lean assumptions) for which `{obs}` satisfies "
                    f"modality `{mod}` (operator `{prim_op}`) in setting(s) "
                    f"{', '.join(blank_settings)} — or does an impossibility theorem hold?"
                ),
                win_prove=(
                    f"Formalize a witnessed `OpenClaim` (`WellPosedWitnessed R`) and prove a "
                    f"`TheoremFamily` populating `({top_setting}, {obs}, {mod})`."
                ),
                win_refute=(
                    f"Prove a `nogo` / minimax impossibility `TheoremFamily` explaining why "
                    f"`({obs}, {mod})` fails without stronger structural assumptions."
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

    # 2. Missing primary quantifiers per observable (e.g., stochastic highProb/expectation in Optimization!)
    fam_quants_present: dict[str, set[str]] = defaultdict(set)
    for e in snap.pareto_entries:
        fam_quants_present[e["family"]].add(e["quantifier"])

    for obs in OBSERVABLES:
        fam = OBSERVABLE_FAMILY[obs]
        prim_op = OBSERVABLE_PRIMARY_OPERATOR[obs]
        expected_qs = PRIMARY_QUANTIFIERS_FOR_FAMILY.get(fam, ())
        present_qs = pareto_quants_by_obs.get(obs, set())
        oc_qs = open_quants_by_obs.get(obs, set())
        if not present_qs:
            # Already surfaced with virgin_observable bonus above; avoid noisy double listing.
            continue
        for q in expected_qs:
            if q in present_qs or q in oc_qs:
                continue
            tb = thinness_bonus(fam)
            stochastic_w = 24 if (fam in {"optimization", "robustness", "landscape"} and q in {"highProb", "expectation"}) else 16
            family_blindspot_w = 18 if q not in fam_quants_present.get(fam, set()) else 0
            score = tb + stochastic_w + family_blindspot_w + 14
            tid = f"oi.quant.{slugify(fam)}.{slugify(obs)}.{slugify(q)}"
            blank_targets.append(
                OpenTarget(
                    id=tid,
                    lens="outside-in",
                    operator="blank_quantifier",
                    family=fam,
                    scope="core-general",
                    score=score,
                    score_breakdown={
                        "stochastic_or_core_gap": stochastic_w,
                        "family_quantifier_blindspot": family_blindspot_w,
                        "family_thinness": tb,
                        "quantifier_coverage": 14,
                    },
                    title=f"Missing `{q}` quantifier on `{fam}` / `{obs}`",
                    question=(
                        f"[Assumption-free] `{obs}` currently has Pareto frontiers only in "
                        f"{{{', '.join(sorted(present_qs))}}}, with 0 `{q}` frontiers and 0 `{q}` "
                        f"OpenClaims. What is the weakest non-vacuous region R ⊆ Setup yielding a "
                        f"`{q}` guarantee on `{obs}`?"
                    ),
                    win_prove=(
                        f"Prove a `{q}` `TheoremFamily` directly on `Objects.Setup` for `{obs}`."
                    ),
                    win_refute=(
                        f"Prove a separation showing `{obs}` cannot satisfy `{q}` without an "
                        f"explicit extra assumption."
                    ),
                    nonvacuous_guarantee=(
                        "Assumption-free slot: promote via `OpenClaim.ofWellPosedWitness`."
                    ),
                    metadata={
                        "stage": OBSERVABLE_STAGE[obs],
                        "observable": obs,
                        "operator": prim_op,
                        "missing_quantifier": q,
                        "present_quantifiers": sorted(present_qs),
                        "family_wide_blindspot": family_blindspot_w > 0,
                        "modality": "lower" if q == "minimax" else "upper",
                        "recommended_setting": "batch",
                    },
                )
            )

    blank_targets.sort(key=lambda t: (-t.score, t.id))

    total_adm = len(admissible)
    total_na = len(inadmissible)
    total_pop = sum(1 for c in admissible if pareto_by_cell.get(c))
    total_oc_only = sum(
        1 for c in admissible if not pareto_by_cell.get(c) and open_by_cell.get(c)
    )
    total_blank = total_adm - total_pop - total_oc_only

    return {
        "grid_totals": {
            "all_claim_forms": len(all_claim_forms()),
            "admissible": total_adm,
            "inadmissible_na": total_na,
            "populated_by_pareto": total_pop,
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


def emit_open_claim_stub(target: OpenTarget) -> str:
    """Emit a parser-safe, zero-`sorry` `Problems.OpenClaim` Lean skeleton for `target`."""
    meta = target.metadata
    decl_name = f"openClaim_{slugify(target.id)}"
    fam = target.family
    obs = meta.get("observable", "generalization")
    op = meta.get("operator", OBSERVABLE_PRIMARY_OPERATOR.get(obs, "valueBound"))
    quant = meta.get("target_quantifier") or meta.get("missing_quantifier") or meta.get("quantifier", "highProb")
    mod = meta.get("modality") or meta.get("missing_side") or "upper"
    if mod not in MODALITIES:
        mod = "upper"
    setting = meta.get("recommended_setting") or meta.get("setting", "batch")
    if setting not in SETTING_KINDS:
        setting = "batch"

    source_note = ", ".join(target.source_decls) if target.source_decls else "(assumption-free slot)"
    return "\n".join([
        f"/-! ### Proposed `OpenClaim` Stub for `{target.id}`",
        f"- **Lens / Operator:** `{target.lens}` / `{target.operator}` (score `{target.score}`)",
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
        "Replace `CandidateRegion`, `CandidateConclusion`, and `candidateRegion_wellPosedWitnessed`",
        "with the concrete Lean definitions on `Objects.Setup` (no `sorry` allowed). -/",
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

    hdr = "# OpenTheory Two-Lens Frontier Open-Theorem Queue" if markdown else "=== OpenTheory Two-Lens Frontier Open-Theorem Queue ==="
    lines.append(hdr)
    lines.append(
        f"Certified Atlas: {totals.get('pareto_frontier_count', '?')} Pareto frontiers, "
        f"{totals.get('open_claims_count', '?')} OpenClaims, "
        f"{totals.get('bridge_matrix_cells', '?')} Bridge cells, "
        f"{totals.get('rate_brackets_sharp', '?')}/{totals.get('rate_brackets_total', '?')} sharp brackets"
    )
    lines.append(
        f"Taxonomy 882-cell grid: {gt['admissible']} admissible ({gt['inadmissible_na']} n/a) | "
        f"{gt['populated_by_pareto']} populated ({gt['coverage_pct']}%), "
        f"{gt['open_claim_only']} OpenClaim-only, {gt['blank_admissible']} blank"
    )
    lines.append("")

    if lens in {"all", "inside-out"}:
        op_counts = Counter(t.operator for t in inside_out)
        lines.append("## Lens 1 — Inside-Out (Assumption-Agnostic Frontier Boundary)" if markdown else "--- LENS 1: INSIDE-OUT (Assumption-Agnostic Frontier Boundary) ---")
        lines.append(
            f"Total candidates: {len(inside_out)} "
            f"(drop_one={op_counts['drop_one']}, quantifier_lift={op_counts['quantifier_lift']}, "
            f"bracket_completion={op_counts['bracket_completion']}, bridge_closure={op_counts['bridge_closure']})"
        )
        lines.append("")
        if markdown:
            lines.append("| # | Score | Operator | Family | Scope | ID | Target |")
            lines.append("| ---: | ---: | :--- | :--- | :--- | :--- | :--- |")
            for idx, t in enumerate(inside_out[:top], 1):
                lines.append(
                    f"| {idx} | {t.score} | `{t.operator}` | `{t.family}` | `{t.scope}` | `{t.id}` | {t.title} |"
                )
        else:
            for idx, t in enumerate(inside_out[:top], 1):
                oc_tag = f" [linked: {', '.join(t.linked_open_claims)}]" if t.linked_open_claims else ""
                lines.append(
                    f"  {idx:2d}. [{t.score:2d}] ({t.operator:18s} | {t.family:14s} | {t.scope}) {t.id}"
                )
                lines.append(f"      {t.title}{oc_tag}")
        lines.append("")

    if lens in {"all", "outside-in"}:
        blank_targets: list[OpenTarget] = outside_in["blank_targets"]
        lines.append("## Lens 2 — Outside-In (Assumption-Free 882-Cell Question Map)" if markdown else "--- LENS 2: OUTSIDE-IN (Assumption-Free 882-Cell Question Map) ---")
        if markdown:
            lines.append("| Family | Admissible | Populated | OpenClaim-only | Blank | Coverage | n/a |")
            lines.append("| :--- | ---: | ---: | ---: | ---: | ---: | ---: |")
            for fam in PROBLEM_FAMILIES:
                st = outside_in["by_family"][fam]
                lines.append(
                    f"| `{fam}` | {st['admissible_cells']} | {st['populated_by_pareto']} | "
                    f"{st['open_claim_only']} | {st['blank_admissible']} | {st['coverage_pct']}% | {st['na_cells']} |"
                )
        else:
            lines.append("  Family            Adm  Pop  OC   Blank  Cov%   n/a")
            for fam in PROBLEM_FAMILIES:
                st = outside_in["by_family"][fam]
                lines.append(
                    f"  {fam:16s}  {st['admissible_cells']:3d}  {st['populated_by_pareto']:3d}  "
                    f"{st['open_claim_only']:2d}   {st['blank_admissible']:4d}  {st['coverage_pct']:5.1f}%  {st['na_cells']:3d}"
                )
        lines.append("")
        lines.append(f"Top {min(top, len(blank_targets))} of {len(blank_targets)} assumption-free blank structural slots:")
        if markdown:
            lines.append("")
            lines.append("| # | Score | Slot Type | Family | ID | Blank Question Slot |")
            lines.append("| ---: | ---: | :--- | :--- | :--- | :--- |")
            for idx, t in enumerate(blank_targets[:top], 1):
                lines.append(
                    f"| {idx} | {t.score} | `{t.operator}` | `{t.family}` | `{t.id}` | {t.title} |"
                )
        else:
            for idx, t in enumerate(blank_targets[:top], 1):
                lines.append(
                    f"  {idx:2d}. [{t.score:2d}] ({t.operator:16s} | {t.family:14s}) {t.id}"
                )
                lines.append(f"      {t.title}")
        lines.append("")

    return "\n".join(lines)


def generate_queue(
    atlas_dir: Path,
    *,
    include_structural: bool = False,
    family: str | None = None,
    scope: str = "all",
    operator: str | None = None,
) -> dict[str, Any]:
    snap = load_atlas(atlas_dir)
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
        description="Two-lens Frontier Open-Theorem Queue (read-only, untrusted consumer of atlas/)."
    )
    parser.add_argument("--atlas", type=Path, default=DEFAULT_ATLAS, help="Path to 3-zoom atlas/ directory")
    parser.add_argument("--lens", choices=("all", "inside-out", "outside-in"), default="all")
    parser.add_argument("--scope", choices=("all", "core", "instances"), default="all")
    parser.add_argument("--family", choices=PROBLEM_FAMILIES, default=None)
    parser.add_argument(
        "--operator",
        choices=("drop_one", "quantifier_lift", "bracket_completion", "bridge_closure", "blank_claim_form", "blank_quantifier"),
        default=None,
    )
    parser.add_argument("--top", type=int, default=15, help="Number of top targets per lens to display")
    parser.add_argument("--include-structural", action="store_true", help="Include bare structural primitives in drop-one")
    parser.add_argument("--format", choices=("text", "markdown", "json"), default="text")
    parser.add_argument("--emit-stub", metavar="TARGET_ID", default=None, help="Emit a zero-sorry Lean OpenClaim stub for a target ID")
    args = parser.parse_args(argv)

    result = generate_queue(
        args.atlas,
        include_structural=args.include_structural,
        family=args.family,
        scope=args.scope,
        operator=args.operator,
    )
    snap: AtlasSnapshot = result["snapshot"]
    inside_out: list[OpenTarget] = result["inside_out"]
    outside_in: dict[str, Any] = result["outside_in"]

    if args.emit_stub:
        all_targets = inside_out + outside_in["blank_targets"]
        by_id = {t.id: t for t in all_targets}
        if args.emit_stub not in by_id:
            print(f"[ERROR] Unknown target ID: {args.emit_stub}", file=sys.stderr)
            return 1
        print(emit_open_claim_stub(by_id[args.emit_stub]))
        return 0

    if args.format == "json":
        payload = {
            "untrusted_proposer": "tools/frontier_queue.py",
            "inside_out_count": len(inside_out),
            "inside_out": [asdict(t) for t in inside_out[: args.top] if args.lens in {"all", "inside-out"}],
            "outside_in": {
                "grid_totals": outside_in["grid_totals"],
                "by_family": outside_in["by_family"],
                "blank_targets_count": len(outside_in["blank_targets"]),
                "blank_targets": [
                    asdict(t) for t in outside_in["blank_targets"][: args.top] if args.lens in {"all", "outside-in"}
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
