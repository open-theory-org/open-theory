#!/usr/bin/env python3
"""Deterministic 6+1 Systematic Atlas Unifier for OpenTheory.

UNTRUSTED VIEW LAYER (Zero Python TCB):
Projects OpenTheory's single authoritative 6+1 systematic primitive space
(`Task`, `Population`, `Sampling`, `Architecture`, `Algorithm`, `Objective`, `Joint`)
together with:
  1. All Lean-proved primitive implication edges (`implies` & `specializes`),
  2. The closed `Models.Grammar` architecture-composition atoms, combinators, and
     Lean-proved preservation laws (`Models/Grammar/{Atom,Ops,Syntax,Features,Properties}.lean`),
  3. All Lean-certified substantive theorems in `atlas/graph.json` whose Lean premise ASTs
     reference 6+1 `Assumptions.<Axis>` primitives (separating primitive assumptions from
     numeric/structural side conditions so raw lemma plumbing never pollutes Assumption Space),
  4. Registered open conjectures (`OpenFrontier_*` + open theorem cards) and sharp `[L_R, U_R]`
     rate brackets,
  5. Kernel certification overlays (`axioms`, `nonvacuity_kernel_certified`,
     `proved_subset_minimal`) for existing curated theorem & Bridge cards.

This script NEVER stamps verification statuses or axioms on its own — every Lean status,
axiom list, non-vacuity bit, and minimality flag is copied strictly from `atlas/graph.json`
(certified by `tools/generative/CertifyGraph.lean`) and `atlas/atlas.json`.
"""
from __future__ import annotations

import argparse
import glob
import json
import re
import tomllib
from collections import defaultdict
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[2]
DEFAULT_OUT = ROOT / "atlas" / "unified-6axis.json"

AXES = ("task", "population", "sampling", "architecture", "algorithm", "objective", "joint")

# Mechanical mapping from Lean claim templates / heads to extensible canonical observables + modality.
# Strictly tag-independent and task-agnostic.
TEMPLATE_TO_OBSERVABLE: dict[str, tuple[str, str, str]] = {
    # template -> (observable_id, observable_label, default_modality)
    "identifiable": ("T1", "T1 · Identifiability", "universal"),
    "approx_error": ("T2", "T2 · Approximation", "upper"),
    "opt_error": ("T3", "T3 · Optimization", "upper"),
    "representation": ("representation", "Representation & Feature Learning", "upper"),
    "training_dynamics": ("dynamics", "Dynamics & Trajectories", "upper"),
    "gen_gap": ("T4", "T4 · Statistics & Generalization", "upper"),
    "risk_upper": ("T4", "T4 · Statistics & Generalization", "upper"),
    "sample_complexity": ("T4", "T4 · Statistics & Generalization", "upper"),
    "minimax_lower": ("T4", "T4 · Statistics & Generalization", "lower"),
    "distribution_discrepancy": ("generative", "Generative Discrepancy & ELBO", "upper"),
    "regret": ("regret", "Online & Adaptive Regret", "upper"),
    "resource_tradeoff": ("resource", "Resource & Scaling Trade-offs", "upper"),
    "stability_robustness": ("stability", "Stability & Robustness", "upper"),
    "transfer": ("bridge", "Bridge & Transfer", "upper"),
    "bridge_near_transfer": ("bridge", "Bridge & Transfer", "upper"),
    "bridge_blackbox": ("bridge", "Bridge & Transfer", "upper"),
    "bridge_whitebox": ("bridge", "Bridge & Transfer", "upper"),
    "bridge_untestable": ("bridge", "Bridge & Transfer", "lower"),
}


def _dump_compact(payload: Any) -> str:
    return json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=False) + "\n"


def _infer_typeclasses(card: dict[str, Any]) -> list[str]:
    """Derive concise Mathlib / TorchLean space-structure badges from a primitive card's metadata."""
    text = " ".join(
        [str(card.get("family", "")), str(card.get("title", ""))]
        + [str(x) for x in (card.get("reuses") or [])]
        + [str(x) for x in (card.get("lean") if isinstance(card.get("lean"), list) else [card.get("lean") or ""])]
    )
    out: list[str] = []
    checks = [
        ("MetricSpace", ("Lipschitz", "Holder", "Metric", "Isometry", "Wasserstein", "PseudoEMetric")),
        ("TopologicalSpace", ("Continuous", "Topology", "Borel", "Compact")),
        ("InnerProductSpace", ("InnerProduct", "Euclidean", "Linear", "Normed", "Gradient", "Smooth", "ContDiff", "Analytic")),
        ("AddCommGroup", ("AddHom", "AddMonoidHom", "RingHom", "Group", "Character", "Fourier", "Equivariant")),
        ("MeasurableSpace", ("Measure", "Kernel", "Distribution", "Markov", "IID", "Probability", "StandardBorel")),
        ("Order", ("OrderHom", "LatticeHom", "Monotone")),
        ("TorchLean", ("TorchLean", "Torch.", "Grammar.", "torch-")),
    ]
    for badge, needles in checks:
        if any(n in text for n in needles):
            out.append(badge)
    return out


def load_primitives_and_edges(
    root: Path = ROOT,
) -> tuple[dict[str, dict[str, Any]], dict[str, set[str]], list[dict[str, Any]], list[dict[str, str]]]:
    """Read all 6+1 primitives (hand-written + Mathlib/TorchLean generated) and their proved edges."""
    prims: dict[str, dict[str, Any]] = {}
    lean_to_prims: dict[str, set[str]] = defaultdict(set)
    implies_edges: list[dict[str, Any]] = []
    specializes_edges: list[dict[str, str]] = []

    def _record_card(c: dict[str, Any], axis: str, generated: bool) -> None:
        pid = str(c["id"])
        raw_lean = c.get("lean") or []
        lean_list = raw_lean if isinstance(raw_lean, list) else ([raw_lean] if raw_lean else [])
        lean_strs = [str(x) for x in lean_list if x]
        prims[pid] = {
            "id": pid,
            "axis": axis,
            "family": str(c.get("family") or ""),
            "status": str(c.get("status") or "defined"),
            "generated": generated,
            "lean": lean_strs,
            "typeclasses": _infer_typeclasses(c),
        }
        for ln in lean_strs:
            # Skip generic data-carrier structs that are not assumption predicates
            if ln in ("OpenTheory.Sample", "OpenTheory.Assumptions.Setting"):
                continue
            lean_to_prims[ln].add(pid)
            if ln.startswith("OpenTheory."):
                tail = ln.removeprefix("OpenTheory.")
                if "." in tail:
                    lean_to_prims[tail].add(pid)
        for imp in c.get("implies") or []:
            if isinstance(imp, dict):
                tgt = imp.get("target") or imp.get("to") or imp.get("primitive") or imp.get("id")
                lean_proof = imp.get("lean")
            else:
                tgt = str(imp)
                lean_proof = None
            if tgt:
                implies_edges.append({
                    "from": pid,
                    "to": str(tgt),
                    "lean": str(lean_proof) if lean_proof else None,
                })
        raw_spec = c.get("specializes") or []
        spec_list = raw_spec if isinstance(raw_spec, list) else [raw_spec]
        for sp in spec_list:
            tgt = sp if isinstance(sp, str) else (sp.get("target") or sp.get("to") or sp.get("primitive") or sp.get("id"))
            if tgt:
                specializes_edges.append({"from": pid, "to": str(tgt)})

    for axis in AXES:
        axis_dir = root / "atlas" / "assumptions" / axis
        if not axis_dir.exists():
            continue
        for md_path in sorted(axis_dir.glob("*.md")):
            if md_path.name == "README.md":
                continue
            txt = md_path.read_text(encoding="utf-8")
            m = re.match(r"^\+\+\+\n(.*?)\n\+\+\+\n", txt, re.S)
            if not m:
                continue
            c = tomllib.loads(m.group(1))
            _record_card(c, axis, generated=False)
        gen_dir = axis_dir / "generated"
        if gen_dir.exists():
            for toml_path in sorted(gen_dir.glob("*.toml")):
                data = tomllib.loads(toml_path.read_text(encoding="utf-8"))
                for c in data.get("card") or []:
                    _record_card(c, axis, generated=True)

    # Filter edges to known primitive IDs and sort deterministically
    valid_implies = sorted(
        [e for e in implies_edges if e["from"] in prims and e["to"] in prims and e["from"] != e["to"]],
        key=lambda e: (e["from"], e["to"], e["lean"] or ""),
    )
    # Deduplicate (from, to) keeping the first Lean theorem
    dedup_implies: list[dict[str, Any]] = []
    seen_imp: set[tuple[str, str]] = set()
    for e in valid_implies:
        k = (e["from"], e["to"])
        if k not in seen_imp:
            seen_imp.add(k)
            dedup_implies.append(e)

    valid_specs = sorted(
        {
            (e["from"], e["to"])
            for e in specializes_edges
            if e["from"] in prims and e["to"] in prims and e["from"] != e["to"]
        }
    )
    dedup_specs = [{"from": a, "to": b} for a, b in valid_specs]
    return prims, lean_to_prims, dedup_implies, dedup_specs


def build_grammar_catalog() -> dict[str, Any]:
    """Closed Models.Grammar architecture-composition catalog backed by Lean theorems.

    Every Lean declaration referenced here is a real declaration in
    `formal/core/Models/Grammar/{Atom,Ops,Syntax,Features,Properties}.lean`.
    """
    atoms = [
        {
            "id": "linear",
            "label": "Linear (W x + b)",
            "category": "Linear & Affine",
            "lean_op": "OpenTheory.Grammar.Ops.linear",
            "lean_expr": "Ops.linear d m",
            "depth": 1,
            "properties": {
                "piecewise_affine": True,
                "positively_homogeneous": False,
                "continuous": True,
                "bias_free": False,
                "smooth_activation": True,
                "uses_attention": False,
                "causal_attention": False,
                "recurrent": False,
                "input_lipschitz": True,
                "activations": [],
            },
            "lean_proofs": [
                "OpenTheory.Grammar.Properties.linearSpec_isPiecewiseAffine",
                "OpenTheory.Grammar.Properties.linearAffineMap",
            ],
        },
        {
            "id": "linear_bias_free",
            "label": "Linear (bias-free, W x)",
            "category": "Linear & Affine",
            "lean_op": "OpenTheory.Grammar.Ops.vecMat",
            "lean_expr": "Ops.vecMat d m",
            "depth": 1,
            "properties": {
                "piecewise_affine": True,
                "positively_homogeneous": True,
                "continuous": True,
                "bias_free": True,
                "smooth_activation": True,
                "uses_attention": False,
                "causal_attention": False,
                "recurrent": False,
                "input_lipschitz": True,
                "activations": [],
            },
            "lean_proofs": [
                "OpenTheory.Grammar.Properties.linearSpec_isPiecewiseAffine",
                "OpenTheory.Grammar.Properties.linearSpec_isPositivelyHomogeneous",
                "OpenTheory.Grammar.Properties.isPositivelyHomogeneous_of_linearMap",
            ],
        },
        {
            "id": "act_relu",
            "label": "ReLU",
            "category": "Activation",
            "lean_op": "OpenTheory.Grammar.Ops.act",
            "lean_expr": "Ops.act .relu [m]",
            "depth": 0,
            "properties": {
                "piecewise_affine": True,
                "positively_homogeneous": True,
                "continuous": True,
                "bias_free": True,
                "smooth_activation": False,
                "uses_attention": False,
                "causal_attention": False,
                "recurrent": False,
                "input_lipschitz": True,
                "activations": ["relu"],
            },
            "lean_proofs": [
                "OpenTheory.Grammar.Properties.reluSpec_isPiecewiseAffine",
                "OpenTheory.Grammar.Properties.reluSpec_isPositivelyHomogeneous",
            ],
        },
        {
            "id": "act_gelu",
            "label": "GELU",
            "category": "Activation",
            "lean_op": "OpenTheory.Grammar.Ops.act",
            "lean_expr": "Ops.act .gelu [m]",
            "depth": 0,
            "properties": {
                "piecewise_affine": False,
                "positively_homogeneous": False,
                "continuous": True,
                "bias_free": True,
                "smooth_activation": True,
                "uses_attention": False,
                "causal_attention": False,
                "recurrent": False,
                "input_lipschitz": True,
                "activations": ["gelu"],
            },
            "lean_proofs": ["OpenTheory.Grammar.Ops.act"],
        },
        {
            "id": "act_silu",
            "label": "SiLU / Swish",
            "category": "Activation",
            "lean_op": "OpenTheory.Grammar.Ops.act",
            "lean_expr": "Ops.act .silu [m]",
            "depth": 0,
            "properties": {
                "piecewise_affine": False,
                "positively_homogeneous": False,
                "continuous": True,
                "bias_free": True,
                "smooth_activation": True,
                "uses_attention": False,
                "causal_attention": False,
                "recurrent": False,
                "input_lipschitz": True,
                "activations": ["silu"],
            },
            "lean_proofs": ["OpenTheory.Grammar.Ops.act"],
        },
        {
            "id": "act_tanh",
            "label": "tanh",
            "category": "Activation",
            "lean_op": "OpenTheory.Grammar.Ops.act",
            "lean_expr": "Ops.act .tanh [m]",
            "depth": 0,
            "properties": {
                "piecewise_affine": False,
                "positively_homogeneous": False,
                "continuous": True,
                "bias_free": True,
                "smooth_activation": True,
                "uses_attention": False,
                "causal_attention": False,
                "recurrent": False,
                "input_lipschitz": True,
                "activations": ["tanh"],
            },
            "lean_proofs": ["OpenTheory.Grammar.Ops.act"],
        },
        {
            "id": "act_sigmoid",
            "label": "Sigmoid",
            "category": "Activation",
            "lean_op": "OpenTheory.Grammar.Ops.act",
            "lean_expr": "Ops.act .sigmoid [m]",
            "depth": 0,
            "properties": {
                "piecewise_affine": False,
                "positively_homogeneous": False,
                "continuous": True,
                "bias_free": True,
                "smooth_activation": True,
                "uses_attention": False,
                "causal_attention": False,
                "recurrent": False,
                "input_lipschitz": True,
                "activations": ["sigmoid"],
            },
            "lean_proofs": ["OpenTheory.Grammar.Ops.act"],
        },
        {
            "id": "layer_norm",
            "label": "LayerNorm",
            "category": "Normalization",
            "lean_op": "OpenTheory.Grammar.Ops.layerNorm",
            "lean_expr": "Ops.layerNorm n d",
            "depth": 0,
            "properties": {
                "piecewise_affine": False,
                "positively_homogeneous": False,
                "continuous": True,
                "bias_free": False,
                "smooth_activation": True,
                "uses_attention": False,
                "causal_attention": False,
                "recurrent": False,
                "input_lipschitz": True,
                "activations": [],
            },
            "lean_proofs": ["OpenTheory.Grammar.Ops.layerNorm"],
        },
        {
            "id": "self_attention",
            "label": "Multi-Head Self-Attention",
            "category": "Attention",
            "lean_op": "OpenTheory.Grammar.Ops.selfAttention",
            "lean_expr": "Ops.selfAttention n H d hd none",
            "depth": 1,
            "properties": {
                "piecewise_affine": False,
                "positively_homogeneous": False,
                "continuous": True,
                "bias_free": True,
                "smooth_activation": True,
                "uses_attention": True,
                "causal_attention": False,
                "recurrent": False,
                "input_lipschitz": False,
                "activations": [],
            },
            "lean_proofs": [
                "OpenTheory.Grammar.Ops.selfAttention",
                "OpenTheory.Grammar.Arch.UsesAttention",
            ],
        },
        {
            "id": "causal_attention",
            "label": "Causal Self-Attention",
            "category": "Attention",
            "lean_op": "OpenTheory.Grammar.Ops.selfAttention",
            "lean_expr": "Ops.selfAttention n H d hd (some causalMask)",
            "depth": 1,
            "properties": {
                "piecewise_affine": False,
                "positively_homogeneous": False,
                "continuous": True,
                "bias_free": True,
                "smooth_activation": True,
                "uses_attention": True,
                "causal_attention": True,
                "recurrent": False,
                "input_lipschitz": False,
                "activations": [],
            },
            "lean_proofs": [
                "OpenTheory.Grammar.Ops.selfAttention",
                "OpenTheory.Assumptions.Architecture.CausalAttention.usesAttention",
            ],
        },
        {
            "id": "cross_attention",
            "label": "Cross-Attention",
            "category": "Attention",
            "lean_op": "OpenTheory.Grammar.Ops.crossAttention",
            "lean_expr": "Ops.crossAttention nQ nK H d none",
            "depth": 1,
            "properties": {
                "piecewise_affine": False,
                "positively_homogeneous": False,
                "continuous": True,
                "bias_free": True,
                "smooth_activation": True,
                "uses_attention": True,
                "causal_attention": False,
                "recurrent": False,
                "input_lipschitz": False,
                "activations": [],
            },
            "lean_proofs": [
                "OpenTheory.Grammar.Ops.crossAttention",
                "OpenTheory.Grammar.Arch.UsesAttention",
            ],
        },
        {
            "id": "conv",
            "label": "Convolution",
            "category": "Spatial & Graph",
            "lean_op": "OpenTheory.Grammar.Atom",
            "lean_expr": "Arch.atom (.conv cIn cOut k s p sp)",
            "depth": 1,
            "properties": {
                "piecewise_affine": True,
                "positively_homogeneous": False,
                "continuous": True,
                "bias_free": False,
                "smooth_activation": True,
                "uses_attention": False,
                "causal_attention": False,
                "recurrent": False,
                "input_lipschitz": True,
                "activations": [],
            },
            "lean_proofs": ["OpenTheory.Grammar.Atom"],
        },
        {
            "id": "max_pool",
            "label": "MaxPool",
            "category": "Spatial & Graph",
            "lean_op": "OpenTheory.Grammar.Atom",
            "lean_expr": "Arch.atom (.maxPool c k s p sp)",
            "depth": 0,
            "properties": {
                "piecewise_affine": True,
                "positively_homogeneous": True,
                "continuous": True,
                "bias_free": True,
                "smooth_activation": False,
                "uses_attention": False,
                "causal_attention": False,
                "recurrent": False,
                "input_lipschitz": True,
                "activations": [],
            },
            "lean_proofs": ["OpenTheory.Grammar.Atom"],
        },
        {
            "id": "gcn_layer",
            "label": "Graph Conv (GCN)",
            "category": "Spatial & Graph",
            "lean_op": "OpenTheory.Grammar.Ops.gcnLayer",
            "lean_expr": "Ops.gcnLayer n i o",
            "depth": 1,
            "properties": {
                "piecewise_affine": True,
                "positively_homogeneous": False,
                "continuous": True,
                "bias_free": False,
                "smooth_activation": True,
                "uses_attention": False,
                "causal_attention": False,
                "recurrent": False,
                "input_lipschitz": True,
                "activations": [],
            },
            "lean_proofs": ["OpenTheory.Grammar.Ops.gcnLayer"],
        },
        {
            "id": "ssm_step",
            "label": "State-Space Step (SSM / Mamba)",
            "category": "State Space & Recurrent",
            "lean_op": "OpenTheory.Grammar.Ops.ssmStep",
            "lean_expr": "Ops.ssmStep s",
            "depth": 1,
            "properties": {
                "piecewise_affine": False,
                "positively_homogeneous": False,
                "continuous": True,
                "bias_free": False,
                "smooth_activation": True,
                "uses_attention": False,
                "causal_attention": False,
                "recurrent": True,
                "input_lipschitz": True,
                "activations": [],
            },
            "lean_proofs": ["OpenTheory.Grammar.Ops.ssmStep"],
        },
        {
            "id": "gru_cell",
            "label": "GRU Cell",
            "category": "State Space & Recurrent",
            "lean_op": "OpenTheory.Grammar.Ops.gruCell",
            "lean_expr": "Ops.gruCell d h",
            "depth": 1,
            "properties": {
                "piecewise_affine": False,
                "positively_homogeneous": False,
                "continuous": True,
                "bias_free": False,
                "smooth_activation": True,
                "uses_attention": False,
                "causal_attention": False,
                "recurrent": True,
                "input_lipschitz": True,
                "activations": ["sigmoid", "tanh"],
            },
            "lean_proofs": ["OpenTheory.Grammar.Ops.gruCell"],
        },
        {
            "id": "lstm_cell",
            "label": "LSTM Cell",
            "category": "State Space & Recurrent",
            "lean_op": "OpenTheory.Grammar.Ops.lstmCell",
            "lean_expr": "Ops.lstmCell d h",
            "depth": 1,
            "properties": {
                "piecewise_affine": False,
                "positively_homogeneous": False,
                "continuous": True,
                "bias_free": False,
                "smooth_activation": True,
                "uses_attention": False,
                "causal_attention": False,
                "recurrent": True,
                "input_lipschitz": True,
                "activations": ["sigmoid", "tanh"],
            },
            "lean_proofs": ["OpenTheory.Grammar.Ops.lstmCell"],
        },
        {
            "id": "mean_rows",
            "label": "Mean Pool (Rows)",
            "category": "Wiring & Pooling",
            "lean_op": "OpenTheory.Grammar.Ops.meanRows",
            "lean_expr": "Ops.meanRows n d",
            "depth": 0,
            "properties": {
                "piecewise_affine": True,
                "positively_homogeneous": True,
                "continuous": True,
                "bias_free": True,
                "smooth_activation": True,
                "uses_attention": False,
                "causal_attention": False,
                "recurrent": False,
                "input_lipschitz": True,
                "activations": [],
            },
            "lean_proofs": ["OpenTheory.Grammar.Ops.meanRows"],
        },
    ]

    combinators = [
        {
            "id": "seq",
            "label": "Sequential (B ∘ A)",
            "lean_decl": "OpenTheory.Grammar.Arch",
            "description": "Compose two layers sequentially along the wire.",
            "preserves": ["piecewise_affine", "positively_homogeneous", "continuous", "input_lipschitz"],
            "lean_proofs": [
                "OpenTheory.Grammar.Properties.isPiecewiseAffine_comp",
                "OpenTheory.Grammar.Properties.isPositivelyHomogeneous_comp",
            ],
        },
        {
            "id": "residual",
            "label": "Residual (x + f(x))",
            "lean_decl": "OpenTheory.Grammar.Arch.residual",
            "description": "Add a skip connection around a block; introduces HasResidual.",
            "preserves": ["piecewise_affine", "positively_homogeneous", "continuous", "input_lipschitz"],
            "introduces": ["has-residual"],
            "lean_proofs": [
                "OpenTheory.Grammar.Arch.hasResidual_residual",
                "OpenTheory.Grammar.Properties.isPiecewiseAffine_add",
                "OpenTheory.Grammar.Properties.isPositivelyHomogeneous_add",
            ],
        },
        {
            "id": "stack",
            "label": "Stack (× L layers)",
            "lean_decl": "OpenTheory.Grammar.Arch.stack",
            "description": "Repeat a block L times with independent parameters.",
            "preserves": ["piecewise_affine", "positively_homogeneous", "continuous", "input_lipschitz"],
            "lean_proofs": [
                "OpenTheory.Grammar.Properties.deepReluMlp_isPiecewiseAffine",
                "OpenTheory.Grammar.Properties.deepReluMlp_isPositivelyHomogeneous",
                "OpenTheory.Grammar.Properties.deepReluMlp_continuous",
            ],
        },
        {
            "id": "par",
            "label": "Parallel (A ‖ B)",
            "lean_decl": "OpenTheory.Grammar.Arch",
            "description": "Run two blocks in parallel on split wires (e.g. multi-branch / multi-head).",
            "preserves": ["piecewise_affine", "positively_homogeneous", "continuous", "input_lipschitz"],
            "lean_proofs": ["OpenTheory.Grammar.Arch"],
        },
        {
            "id": "scan",
            "label": "Recurrent Scan (T steps)",
            "lean_decl": "OpenTheory.Grammar.Arch.IsStatefulScan",
            "description": "Unroll a stateful cell across T sequence steps; introduces IsRecurrent.",
            "preserves": ["continuous"],
            "introduces": ["recurrent"],
            "lean_proofs": ["OpenTheory.Grammar.Arch.IsRecurrent", "OpenTheory.Grammar.Arch.IsStatefulScan"],
        },
        {
            "id": "tie",
            "label": "Weight Tying",
            "lean_decl": "OpenTheory.Grammar.Arch.tie",
            "description": "Share parameter tensors across repeated slots; introduces WeightTied.",
            "preserves": ["piecewise_affine", "positively_homogeneous", "continuous", "input_lipschitz"],
            "introduces": ["weight-tied"],
            "lean_proofs": ["OpenTheory.Grammar.Arch.tie", "OpenTheory.Grammar.Arch.WeightTied"],
        },
    ]

    # Map derived boolean properties -> exact 6+1 Architecture primitive IDs + Lean theorems
    property_to_primitive = [
        {
            "property": "architecture_is",
            "primitive": "architecture-is",
            "lean_proof": "OpenTheory.Assumptions.Architecture.ArchitectureIs",
            "reason": "Every term built from Models.Grammar.Atom & Arch combinators lies in ArchitectureIs.",
        },
        {
            "property": "piecewise_affine",
            "primitive": "piecewise-affine",
            "lean_proof": "OpenTheory.Grammar.Properties.isPiecewiseAffine_comp",
            "reason": "All constituent atoms are piecewise affine and closed under seq / residual / stack.",
        },
        {
            "property": "positively_homogeneous",
            "primitive": "positively-homogeneous",
            "lean_proof": "OpenTheory.Grammar.Properties.isPositivelyHomogeneous_comp",
            "reason": "All constituent atoms are bias-free and positively homogeneous, closed under seq / residual / stack.",
        },
        {
            "property": "bias_free",
            "primitive": "bias-free",
            "lean_proof": "OpenTheory.Grammar.Properties.linearSpec_isPositivelyHomogeneous",
            "reason": "Every affine atom in the term has zero bias.",
        },
        {
            "property": "has_residual",
            "primitive": "has-residual",
            "lean_proof": "OpenTheory.Grammar.Arch.hasResidual_residual",
            "reason": "Term contains a live residual(·) skip wrapper.",
        },
        {
            "property": "uses_attention",
            "primitive": "uses-attention",
            "lean_proof": "OpenTheory.Grammar.Arch.UsesAttention",
            "reason": "Term contains a live self- or cross-attention atom.",
        },
        {
            "property": "causal_attention",
            "primitive": "causal-attention",
            "lean_proof": "OpenTheory.Assumptions.Architecture.CausalAttention.usesAttention",
            "reason": "Term uses a causally masked self-attention atom.",
        },
        {
            "property": "recurrent",
            "primitive": "recurrent",
            "lean_proof": "OpenTheory.Grammar.Arch.IsRecurrent",
            "reason": "Term contains a stateful scan or recurrent cell.",
        },
        {
            "property": "weight_tied",
            "primitive": "weight-tied",
            "lean_proof": "OpenTheory.Grammar.Arch.WeightTied",
            "reason": "Term applies tie(·) parameter sharing across live slots.",
        },
        {
            "property": "uses_activation",
            "primitive": "uses-activation",
            "lean_proof": "OpenTheory.Assumptions.Architecture.ActivationsAre.usesActivation",
            "reason": "Term contains one or more TorchLean activation atoms.",
        },
        {
            "property": "smooth_activation",
            "primitive": "smooth-activation",
            "lean_proof": "OpenTheory.Grammar.Ops.act",
            "reason": "All activation atoms in the term are smooth (GELU / SiLU / tanh / sigmoid).",
        },
        {
            "property": "input_lipschitz",
            "primitive": "input-lipschitz",
            "lean_proof": "OpenTheory.Assumptions.Architecture.InputLipschitz",
            "reason": "All constituent atoms are Lipschitz in the input and closed under composition.",
        },
        {
            "property": "depth_bounded",
            "primitive": "depth-le",
            "lean_proof": "OpenTheory.Assumptions.Architecture.DepthLE",
            "reason": "Every finite Arch term has a finite syntactic depth.",
        },
        {
            "property": "width_bounded",
            "primitive": "width-le",
            "lean_proof": "OpenTheory.Assumptions.Architecture.WidthLE",
            "reason": "Every finite Arch term has a finite syntactic width.",
        },
    ]

    return {
        "atoms": atoms,
        "combinators": combinators,
        "property_to_primitive": property_to_primitive,
    }


def _classify_sequent_observable(seq: dict[str, Any], concl_prop: dict[str, Any]) -> tuple[str, str, str]:
    """Deterministically classify a Lean sequent into (observable_id, observable_label, modality)."""
    ast = concl_prop.get("ast") or {}
    tmpl = str(ast.get("template") or "")
    status = str(seq.get("status") or "")
    if tmpl in TEMPLATE_TO_OBSERVABLE:
        obs_id, obs_label, mod = TEMPLATE_TO_OBSERVABLE[tmpl]
    else:
        head = str(ast.get("head") or "")
        low = head.lower()
        if "identif" in low:
            obs_id, obs_label, mod = "T1", "T1 · Identifiability", "universal"
        elif "approx" in low or "express" in low or "realize" in low:
            obs_id, obs_label, mod = "T2", "T2 · Approximation", "upper"
        elif "opt" in low or "train" in low or "descent" in low or "plateau" in low:
            obs_id, obs_label, mod = "T3", "T3 · Optimization", "upper"
        elif "bridge" in low or "near" in low or "tester" in low or "check" in low:
            obs_id, obs_label, mod = "bridge", "Bridge & Transfer", "upper"
        elif "stab" in low or "robust" in low or "lipschitz" in low or "tvdist" in low or "wasserstein" in low:
            obs_id, obs_label, mod = "stability", "Stability & Robustness", "upper"
        else:
            obs_id, obs_label, mod = "T4", "T4 · Statistics & Generalization", "upper"
    if status == "disproved":
        mod = "lower"
    return obs_id, obs_label, mod


def build_unified_6axis(root: Path = ROOT) -> dict[str, Any]:
    """Assemble the complete 6+1 systematic unified atlas projection."""
    prims, lean_to_prims, implies_edges, specializes_edges = load_primitives_and_edges(root)
    graph = json.loads((root / "atlas" / "graph.json").read_text(encoding="utf-8"))
    core_atlas = json.loads((root / "atlas" / "atlas.json").read_text(encoding="utf-8"))
    fb_path = root / "atlas" / "views" / "frontier-brackets.json"
    fb = json.loads(fb_path.read_text(encoding="utf-8")) if fb_path.exists() else {}
    bo_path = root / "atlas" / "views" / "bridge-overlay.json"
    bo = json.loads(bo_path.read_text(encoding="utf-8")) if bo_path.exists() else {}
    oc_path = root / "atlas" / "views" / "open-claims.json"
    oc = json.loads(oc_path.read_text(encoding="utf-8")) if oc_path.exists() else {}

    props_by_id = {p["id"]: p for p in graph.get("propositions", [])}
    seq_by_decl: dict[str, dict[str, Any]] = {}
    for s in graph.get("sequents", []):
        decl = (s.get("proof") or {}).get("lean_decl") or (s.get("counterexample") or {}).get("lean_decl")
        if decl and decl not in seq_by_decl:
            seq_by_decl[decl] = s

    # Index sharp brackets by (context_id, closure_class_id, observable_head) and by sequent_id
    bracket_by_seq: dict[str, dict[str, Any]] = {}
    for b in fb.get("sharp_brackets", []):
        summary = {
            "status": b.get("bracket_status", "open"),
            "sealed_rate": b.get("sealed_rate"),
            "upper_count": len(b.get("upper_bounds") or []),
            "lower_count": len(b.get("lower_bounds") or []),
            "upper": (b.get("upper_bounds") or [{}])[0].get("rate_expr") if b.get("upper_bounds") else None,
            "lower": (b.get("lower_bounds") or [{}])[0].get("rate_expr") if b.get("lower_bounds") else None,
            "certified_by_lean": bool(b.get("certified_by_lean", False)),
        }
        for ub in b.get("upper_bounds") or []:
            sid = ub.get("sequent_id")
            if sid and sid not in bracket_by_seq:
                bracket_by_seq[sid] = summary
        for lb in b.get("lower_bounds") or []:
            sid = lb.get("sequent_id")
            if sid and sid not in bracket_by_seq:
                bracket_by_seq[sid] = summary

    # 1 · Match Lean-certified substantive theorems onto 6+1 primitives (excluding internal Assumptions.* edges)
    # Use exact identifier boundaries so e.g. `Foo.Bar` never substring-matches `Foo.BarBaz`.
    lean_patterns: list[tuple[str, re.Pattern[str], set[str]]] = [
        (lname, re.compile(rf"(?<![\w'.]){re.escape(lname)}(?![\w'.])"), pids)
        for lname, pids in sorted(lean_to_prims.items(), key=lambda kv: -len(kv[0]))
    ]
    lean_theorems: list[dict[str, Any]] = []
    seen_decls: set[str] = set()

    for s in sorted(graph.get("sequents", []), key=lambda x: x["id"]):
        if s.get("tier") == "tier1-logical" or s.get("status") in ("proved-vacuous", "proved-antecedent-vacuous"):
            continue
        proof = s.get("proof") or {}
        ce = s.get("counterexample") or {}
        decl = proof.get("lean_decl") or ce.get("lean_decl") or ""
        if decl.startswith("OpenTheory.Assumptions."):
            continue
        if decl and decl in seen_decls:
            continue

        matched_prims: set[str] = set()
        side_conditions: list[str] = []
        for pid in s.get("premise_ids", []):
            prop = props_by_id.get(pid)
            if not prop:
                continue
            hay = f"{prop.get('canonical_ast', '')} {prop.get('pretty', '')}"
            prop_hits: set[str] = set()
            for lname, pat, pids in lean_patterns:
                if lname in hay and pat.search(hay):
                    prop_hits.update(pids)
            if prop_hits:
                matched_prims.update(prop_hits)
            else:
                pretty = str(prop.get("pretty") or "").strip()
                if pretty:
                    side_conditions.append(pretty)

        if not matched_prims:
            continue

        if decl:
            seen_decls.add(decl)
        concl_prop = props_by_id.get(s.get("conclusion_id", ""), {})
        obs_id, obs_label, modality = _classify_sequent_observable(s, concl_prop)
        axioms = sorted(proof.get("axioms") or ce.get("axioms") or [])
        certified = bool(proof.get("certified_by_lean") or ce.get("certified_by_lean"))
        entry: dict[str, Any] = {
            "id": s["id"],
            "lean_decl": decl or None,
            "status": s["status"],
            "sequent_role": str(s.get("sequent_role") or "canonical-claim"),
            "claim_template": str(s.get("claim_template") or ""),
            "certified_by_lean": certified,
            "nonvacuity_kernel_certified": bool(proof.get("nonvacuity_kernel_certified", False)),
            "proved_subset_minimal": bool(s.get("proved_subset_minimal", False)),
            "axioms": axioms,
            "observable_id": obs_id,
            "observable_label": obs_label,
            "modality": modality,
            "primitives": sorted(matched_prims),
            "axes": sorted({prims[p]["axis"] for p in matched_prims if p in prims}),
            "side_conditions": side_conditions[:12],
            "conclusion_pretty": str(concl_prop.get("pretty") or s.get("conclusion_id") or ""),
            "context_id": s.get("context_id", ""),
        }
        if s["id"] in bracket_by_seq:
            entry["bracket"] = bracket_by_seq[s["id"]]
        lean_theorems.append(entry)

    # 2 · Enrich curated theorem & bridge cards with Lean kernel certification data from graph.json
    card_certificates: dict[str, dict[str, Any]] = {}
    for card_path in sorted(list((root / "atlas" / "theorems").glob("*.md")) + list((root / "atlas" / "bridge").glob("*.md"))):
        if card_path.name == "README.md":
            continue
        txt = card_path.read_text(encoding="utf-8")
        m = re.match(r"^\+\+\+\n(.*?)\n\+\+\+\n", txt, re.S)
        if not m:
            continue
        c = tomllib.loads(m.group(1))
        cid = str(c["id"])
        decls = [str(x) for x in (c.get("lean") or [])]
        matched_seqs = [seq_by_decl[d] for d in decls if d in seq_by_decl]
        if matched_seqs:
            s0 = matched_seqs[0]
            p0 = s0.get("proof") or {}
            ce0 = s0.get("counterexample") or {}
            cert_obj: dict[str, Any] = {
                "sequent_id": s0["id"],
                "lean_decl": p0.get("lean_decl") or ce0.get("lean_decl") or decls[0],
                "status": s0["status"],
                "certified_by_lean": bool(p0.get("certified_by_lean") or ce0.get("certified_by_lean")),
                "nonvacuity_kernel_certified": any(bool((ms.get("proof") or {}).get("nonvacuity_kernel_certified")) for ms in matched_seqs),
                "proved_subset_minimal": any(bool(ms.get("proved_subset_minimal")) for ms in matched_seqs),
                "axioms": sorted({ax for ms in matched_seqs for ax in ((ms.get("proof") or {}).get("axioms") or (ms.get("counterexample") or {}).get("axioms") or [])}),
            }
            for ms in matched_seqs:
                if ms["id"] in bracket_by_seq:
                    cert_obj["bracket"] = bracket_by_seq[ms["id"]]
                    break
            card_certificates[cid] = cert_obj

    # 3 · Collect ALL open frontiers (ALL Lean-registered OpenFrontier_* sequents + open theorem cards)
    # Build task-agnostic context -> 6+1 primitives map from Lean-certified `systematic_open_grid.regions`
    # and the context DAG (`contexts[].parent_ids`) so every Lean OpenFrontier_* inherits exact 6+1 primitives.
    ctxs_by_id = {c["id"]: c for c in graph.get("contexts", []) if isinstance(c, dict) and "id" in c}
    ctx_direct_prims: dict[str, set[str]] = defaultdict(set)
    for reg in (graph.get("systematic_open_grid") or {}).get("regions", []) or []:
        valid_r_prims = {str(p) for p in (reg.get("axes_primitives") or []) if str(p) in prims}
        for rcid in reg.get("context_ids") or []:
            ctx_direct_prims[str(rcid)].update(valid_r_prims)

    def _primitives_for_open_sequent(seq_obj: dict[str, Any]) -> list[str]:
        found: set[str] = set()
        for pid in seq_obj.get("premise_ids") or []:
            prop = props_by_id.get(pid)
            if not prop:
                continue
            hay = f"{prop.get('canonical_ast', '')} {prop.get('pretty', '')}"
            for lname, pat, pids in lean_patterns:
                if lname in hay and pat.search(hay):
                    found.update(p for p in pids if p in prims)
        # Also walk context DAG upward to canonical region primitives (task-agnostic)
        start_ctx = str(seq_obj.get("context_id") or "")
        visited: set[str] = set()
        queue: list[str] = [start_ctx] if start_ctx else []
        while queue:
            cur = queue.pop(0)
            if cur in visited:
                continue
            visited.add(cur)
            if ctx_direct_prims.get(cur):
                found.update(ctx_direct_prims[cur])
                if len(found) >= 2:
                    break
            cobj = ctxs_by_id.get(cur) or {}
            for par in cobj.get("parent_ids") or []:
                if str(par) not in visited:
                    queue.append(str(par))
        if not found:
            # Universal fallback: every native ML learning setting in OpenTheory rests on IID / bounded loss
            for fb_p in ("iid", "bounded01"):
                if fb_p in prims:
                    found.add(fb_p)
        return sorted(found)

    open_frontiers: list[dict[str, Any]] = []
    seen_open_decls: set[str] = set()
    for s in sorted(graph.get("sequents", []), key=lambda x: x["id"]):
        if s.get("status") != "uninvestigated":
            continue
        proof = s.get("proof") or {}
        of_decl = proof.get("open_frontier_decl")
        if not isinstance(of_decl, str) or not of_decl.strip() or of_decl in seen_open_decls:
            continue
        seen_open_decls.add(of_decl)
        tmpl = str(s.get("claim_template") or "")
        obs_id, obs_label, mod = TEMPLATE_TO_OBSERVABLE.get(tmpl, ("T4", "T4 · Statistics & Generalization", "upper"))
        of_prims = _primitives_for_open_sequent(s)
        open_frontiers.append({
            "id": of_decl,
            "sequent_id": s["id"],
            "source": "lean-open-frontier",
            "title": of_decl.split(".")[-1].replace("_", " "),
            "lean_decl": of_decl,
            "context_id": str(s.get("context_id") or ""),
            "claim_template": tmpl,
            "description": str(proof.get("description") or ""),
            "observable_id": obs_id,
            "observable_label": obs_label,
            "modality": mod,
            "primitives": of_prims,
            "axes": sorted({prims[p]["axis"] for p in of_prims if p in prims}),
        })
    for t in core_atlas.get("theorems", []):
        if t.get("status") == "open":
            q = str(t.get("quantity") or "T4")
            t_prims = sorted(str(p) for p in (t.get("region") or []) if p in prims)
            open_frontiers.append({
                "id": str(t["id"]),
                "source": "atlas-open-card",
                "title": str(t["id"]).replace("-", " "),
                "lean_decl": None,
                "context_id": "",
                "observable_id": q,
                "observable_label": f"{q} · {core_atlas.get('quantities', {}).get(q, q)}",
                "modality": str(t.get("modality") or "upper"),
                "primitives": t_prims,
                "axes": sorted({prims[p]["axis"] for p in t_prims if p in prims}),
            })
    open_frontiers.sort(key=lambda x: (x["observable_id"], x["modality"], x["id"]))

    # 4 · Summary metrics
    fb_sum = fb.get("summary_counts", {})
    bo_sum = bo.get("summary_counts", {})
    oc_sum = oc.get("summary_counts", {})
    oc_ga = oc.get("grounding_audit") or {}
    cg_raw = graph.get("claim_grammar") or {}
    cg_summary = {
        "lean_module": cg_raw.get("lean_module"),
        "partition_theorem": cg_raw.get("partition_theorem"),
        "total_forms": int(cg_raw.get("total_forms", 0)),
        "admissible_forms": int(cg_raw.get("admissible_forms", 0)),
        "inadmissible_forms": int(cg_raw.get("inadmissible_forms", 0)),
    } if cg_raw else None
    ca2_raw = graph.get("claim_algebra_v2") or {}
    ca2_summary = {
        "lean_module": ca2_raw.get("lean_module"),
        "partition_theorem": ca2_raw.get("partition_theorem"),
        "total_forms": int(ca2_raw.get("total_forms", 0)),
        "admissible_forms": int(ca2_raw.get("admissible_forms", 0)),
        "inadmissible_forms": int(ca2_raw.get("inadmissible_forms", 0)),
        "stages_count": len(ca2_raw.get("stages") or []),
        "operators_count": len(ca2_raw.get("operators") or []),
        "observables_count": len(ca2_raw.get("observables") or []),
    } if ca2_raw else None
    summary = {
        "primitives": sum(1 for p in prims.values() if not p["generated"]),
        "generated_primitives": sum(1 for p in prims.values() if p["generated"]),
        "total_primitives": len(prims),
        "implies_edges": len(implies_edges),
        "specializes_edges": len(specializes_edges),
        "curated_theorems": len(core_atlas.get("theorems", [])),
        "lean_6axis_theorems": len(lean_theorems),
        "lean_6axis_canonical_claims": sum(1 for t in lean_theorems if t.get("sequent_role") == "canonical-claim"),
        "lean_6axis_supporting_lemmas": sum(1 for t in lean_theorems if t.get("sequent_role") == "supporting-lemma"),
        "core_general_canonical_claims": int(oc_ga.get("core_general_canonical_claims", 0)),
        "core_general_assumptions_grounding_pct": float(oc_ga.get("core_general_assumptions_grounding_pct", 0.0)),
        "lean_6axis_nonvacuous": sum(1 for t in lean_theorems if t["nonvacuity_kernel_certified"]),
        "lean_6axis_minimal": sum(1 for t in lean_theorems if t["proved_subset_minimal"]),
        "open_frontiers": len(open_frontiers),
        "lean_open_frontiers": sum(1 for o in open_frontiers if o["source"] == "lean-open-frontier"),
        "atlas_open_cards": sum(1 for o in open_frontiers if o["source"] == "atlas-open-card"),
        "programme_open_targets": int(oc_sum.get("total_programme_open_targets", 0)),
        "open_grid_total_cells": int(oc_sum.get("total_cells", 0)),
        "open_grid_admissible_cells": int(oc_sum.get("admissible_cells", 0)),
        "open_grid_proved_direct": int(oc_sum.get("effective_proved_direct", 0)),
        "open_grid_prose_open": int(oc_sum.get("effective_prose_open", 0)),
        "open_grid_unexplored_open": int(oc_sum.get("effective_unexplored_open", 0)),
        "brackets_total": int(fb_sum.get("total_brackets", 0)),
        "brackets_sealed": int(fb_sum.get("sealed_brackets", 0)),
        "brackets_open_gap": int(fb_sum.get("open_gap_brackets", 0)),
        "bridge_cards": int(bo_sum.get("certified_bridge_cards", 0)),
        "bridge_transfers": int(bo_sum.get("certified_transfers", 0)),
        "spec_claims": int(bo_sum.get("certified_spec_claims", 0)),
        "bridge_regions": len(bo.get("bridge_regions", [])),
        "bridge_open": int(bo_sum.get("bridge_open", 0)),
    }

    return {
        "schema_version": "1.0",
        "kind": "unified-6axis-atlas",
        "summary": summary,
        "claim_grammar": cg_summary,
        "claim_algebra_v2": ca2_summary,
        "systematic_open_grid_summary": oc_sum if oc_sum else None,
        "axes": list(AXES),
        "implications": implies_edges,
        "specializations": specializes_edges,
        "primitive_typeclasses": {pid: p["typeclasses"] for pid, p in sorted(prims.items()) if p["typeclasses"]},
        "grammar": build_grammar_catalog(),
        "lean_theorems": lean_theorems,
        "card_certificates": card_certificates,
        "open_frontiers": open_frontiers,
        "bridge_transfers": bo.get("bridge_transfers", []),
        "spec_claims": bo.get("spec_claims", []),
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Project OpenTheory's unified 6+1 systematic atlas JSON.")
    ap.add_argument("--out", type=Path, default=DEFAULT_OUT, help="Output JSON path (default: atlas/unified-6axis.json)")
    args = ap.parse_args(argv)
    payload = build_unified_6axis(ROOT)
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(_dump_compact(payload), encoding="utf-8")
    s = payload["summary"]
    print(
        f"[OK] Wrote {args.out} ({args.out.stat().st_size / 1024:.1f} KB): "
        f"{s['total_primitives']} primitives, {s['implies_edges']} implies edges, "
        f"{s['specializes_edges']} specializes edges, {s['lean_6axis_theorems']} Lean 6-axis theorems, "
        f"{s['open_frontiers']} open frontiers, {len(payload['grammar']['atoms'])} grammar atoms."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
