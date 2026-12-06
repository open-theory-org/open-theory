"""Regression unit tests for OpenTheory's task-agnostic generative graph certifier contract,
view projector determinism, Hasse spanning-tree invariants, dynamic scopes, and adversarial rejection.
"""
from __future__ import annotations

import copy
import hashlib
import json
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools" / "generative"))
sys.path.insert(0, str(ROOT / "tests" / "regression"))

import deduce  # noqa: E402
import views as view_proj  # noqa: E402
import coverage_gate  # noqa: E402
import check_generative  # noqa: E402


def _make_prop(ctx_id: str, canon: str, pretty: str, pred_name: str, tags: list[str] | None = None) -> dict:
    h = hashlib.sha256(canon.encode("utf-8")).hexdigest()
    return {
        "id": f"prop:sig0:{ctx_id}:{h}",
        "min_signature_id": "sig0",
        "min_context_id": ctx_id,
        "canonical_ast": canon,
        "ast": {"kind": "pred", "pred_idx": 0, "pred_name": pred_name, "args": []},
        "size": 2,
        "bool_depth": 0,
        "pretty": pretty,
        "origin": "enumerated",
        "min_budget_k": 2,
        "transport_links": [],
        "tags": tags or [],
    }


def _make_native_prop(
    ctx_id: str,
    canon: str,
    pretty: str,
    head: str,
    template: str | None = None,
    req_typeclasses: list[str] | None = None,
    tags: list[str] | None = None,
) -> dict:
    h = hashlib.sha256(canon.encode("utf-8")).hexdigest()
    return {
        "id": f"prop:sig_native_ml:{ctx_id}:{h}",
        "min_signature_id": "sig_native_ml",
        "min_context_id": ctx_id,
        "canonical_ast": canon,
        "ast": {
            "kind": "native",
            "head": head,
            "template": template,
            "req_typeclasses": list(req_typeclasses or []),
        },
        "size": 1,
        "bool_depth": 0,
        "pretty": pretty,
        "lean_prop": canon,
        "origin": "imported",
        "transport_links": [],
        "tags": list(tags or []),
    }


def _sample_graph() -> dict:
    p_a = _make_prop("ctx_a", "Pr(0,Nil)", "A()", "A", tags=["T1"])
    p_b = _make_prop("ctx_a", "Pr(1,Nil)", "B()", "B", tags=["T2"])
    p_c = _make_prop("ctx_a", "Pr(2,Nil)", "C()", "C", tags=["T3"])
    return {
        "schema_version": "1.0",
        "certified_by_lean": True,
        "certifier": {"tool": "tools/generative/CertifyGraph.lean"},
        "signatures": [{"id": "sig0"}],
        "contexts": [
            {"id": "ctx_a", "parent_ids": [], "active_structs": [], "enum_counts": {"k3_b0": 3}},
        ],
        "propositions": [p_a, p_b, p_c],
        "assumption_sets": [
            {
                "id": "aset_empty",
                "context_id": "ctx_a",
                "prop_ids": [],
                "closure_prop_ids": [],
                "closure_class_id": "cls_0",
                "consistency_status": "witnessed",
                "consistency_lean": "OpenTheory.w0",
                "axioms": [],
                "certified_by_lean": True,
            },
            {
                "id": "aset_a",
                "context_id": "ctx_a",
                "prop_ids": [p_a["id"]],
                "closure_prop_ids": [p_a["id"]],
                "closure_class_id": "cls_a",
                "consistency_status": "witnessed",
                "consistency_lean": "OpenTheory.wa",
                "axioms": [],
                "certified_by_lean": True,
            },
            {
                "id": "aset_b",
                "context_id": "ctx_a",
                "prop_ids": [p_b["id"]],
                "closure_prop_ids": [p_b["id"]],
                "closure_class_id": "cls_b",
                "consistency_status": "witnessed",
                "consistency_lean": "OpenTheory.wb",
                "axioms": [],
                "certified_by_lean": True,
            },
            {
                "id": "aset_ab",
                "context_id": "ctx_a",
                "prop_ids": [p_a["id"], p_b["id"]],
                "closure_prop_ids": sorted([p_a["id"], p_b["id"], p_c["id"]]),
                "closure_class_id": "cls_ab",
                "consistency_status": "witnessed",
                "consistency_lean": "OpenTheory.wab",
                "axioms": [],
                "certified_by_lean": True,
            },
        ],
        "sequents": [
            {
                "id": "seq_ab_c",
                "signature_id": "sig0",
                "context_id": "ctx_a",
                "assumption_set_id": "aset_ab",
                "closure_class_id": "cls_ab",
                "premise_ids": [p_a["id"], p_b["id"]],
                "conclusion_id": p_c["id"],
                "status": "proved-nonvacuous",
                "tier": "tier2-substantive",
                "proof": {
                    "kind": "reflective-deriv",
                    "certified_by_lean": True,
                    "nonvacuity_kernel_certified": True,
                    "axioms": ["propext"],
                    "used_sequent_ids": [],
                    "used_library_decls": [],
                },
                "counterexample": None,
                "currently_subset_minimal_in_R": True,
                "currently_weakest_class_in_R": True,
                "proved_subset_minimal": False,
                "tags": ["T1", "T4"],
            },
            {
                "id": "seq_a_not_c",
                "signature_id": "sig0",
                "context_id": "ctx_a",
                "assumption_set_id": "aset_a",
                "closure_class_id": "cls_a",
                "premise_ids": [p_a["id"]],
                "conclusion_id": p_c["id"],
                "status": "disproved",
                "tier": "none",
                "proof": {"certified_by_lean": False},
                "counterexample": {"kind": "formal", "certified_by_lean": True, "axioms": []},
                "currently_subset_minimal_in_R": False,
                "currently_weakest_class_in_R": False,
                "proved_subset_minimal": False,
                "tags": ["T2"],
            },
        ],
        "bridge_regions": [
            {
                "closure_class_id": "cls_a",
                "access_model": "queries",
                "distance_metric": "d",
                "bridge_status": "black-box-testable",
                "tester_lean_decl": "OpenTheory.Bridge.t",
                "axioms": [],
                "certified_by_lean": True,
            }
        ],
        "bridge_transfers": [
            {
                "id": "tr_1",
                "sequent_id": "seq_ab_c",
                "distance_metric": "d",
                "transfer_scope": "fixed-param",
                "penalty_formula": "b + B*eps",
                "regularity_lemmas": [],
                "lean_decl": "OpenTheory.Bridge.tr",
                "axioms": [],
                "certified_by_lean": True,
            }
        ],
        "isolation_theorems": [{"id": "iso", "kind": "syntactic", "lean_decl": "X", "axioms": [], "certified_by_lean": True}],
        "enumeration_theorems": [{"id": "en", "lean_decl": "Y", "axioms": [], "certified_by_lean": True}],
    }


def _make_full_pr4_fixture(known_decls: set[str]) -> dict:
    """Build a 100% self-contained PR-4-schema Lean-certified graph fixture passing ALL
    `check_generative.validate_graph` invariants (all 8 M1 contexts, universal native contexts,
    Tier-A `nonvacuity_kernel_certified=true`, `frontier_grid[]`, `missing_minimality_queue[]`,
    `missing_witness_queue[]`, `manifests[]`, dynamic `scope`/`instance_name`)."""
    real_decl = next(iter(sorted(d for d in known_decls if d.startswith("OpenTheory."))))
    m1_ctxs = [
        {"id": "ctx_bare", "signature_id": "sig0", "parent_ids": [], "active_structs": [], "scope": "m1_frozen", "instance_name": None, "enum_counts": {"k3_b0": 5}},
        {"id": "ctx_top", "signature_id": "sig0", "parent_ids": ["ctx_bare"], "active_structs": ["TopologicalSpace[X]"], "scope": "m1_frozen", "instance_name": None, "enum_counts": {"k3_b0": 5}},
        {"id": "ctx_metric", "signature_id": "sig0", "parent_ids": ["ctx_top"], "active_structs": ["TopologicalSpace[X]", "PseudoEMetricSpace[X]"], "scope": "m1_frozen", "instance_name": None, "enum_counts": {"k3_b0": 5}},
        {"id": "ctx_meas", "signature_id": "sig0", "parent_ids": ["ctx_bare"], "active_structs": ["MeasurableSpace[X]"], "scope": "m1_frozen", "instance_name": None, "enum_counts": {"k3_b0": 5}},
        {"id": "ctx_prob", "signature_id": "sig0", "parent_ids": ["ctx_meas"], "active_structs": ["MeasurableSpace[X]", "IsProbabilityMeasure[P]"], "scope": "m1_frozen", "instance_name": None, "enum_counts": {"k3_b0": 5}},
        {"id": "ctx_cost", "signature_id": "sig0", "parent_ids": ["ctx_bare"], "active_structs": ["CostModel[X]"], "scope": "m1_frozen", "instance_name": None, "enum_counts": {"k3_b0": 5}},
        {"id": "ctx_borel_prob", "signature_id": "sig0", "parent_ids": ["ctx_top", "ctx_prob"], "active_structs": ["TopologicalSpace[X]", "MeasurableSpace[X]", "IsProbabilityMeasure[P]", "BorelSpace[X]"], "scope": "m1_frozen", "instance_name": None, "enum_counts": {"k3_b0": 5}},
        {"id": "ctx_full", "signature_id": "sig0", "parent_ids": ["ctx_metric", "ctx_borel_prob", "ctx_cost"], "active_structs": ["TopologicalSpace[X]", "PseudoEMetricSpace[X]", "MeasurableSpace[X]", "IsProbabilityMeasure[P]", "BorelSpace[X]", "CostModel[X]"], "scope": "m1_frozen", "instance_name": None, "enum_counts": {"k3_b0": 5}},
    ]
    native_ctxs = [
        {
            "id": "ctx_setting_wellposed",
            "signature_id": "sig_native_ml",
            "parent_ids": ["ctx_borel_prob"],
            "active_structs": ["MeasurableSpace[X]", "IsProbabilityMeasure[P]", "BorelSpace[X]"],
            "scope": "core_general",
            "instance_name": None,
            "enum_counts": {},
        },
        {
            "id": "ctx_setting_iid",
            "signature_id": "sig_native_ml",
            "parent_ids": ["ctx_setting_wellposed"],
            "active_structs": ["MeasurableSpace[X]", "IsProbabilityMeasure[P]", "BorelSpace[X]", "MetricSpace[X]"],
            "scope": "core_general",
            "instance_name": None,
            "enum_counts": {},
        },
        {
            "id": "ctx_instance_demo",
            "signature_id": "sig_native_ml",
            "parent_ids": ["ctx_setting_iid"],
            "active_structs": ["MeasurableSpace[X]", "IsProbabilityMeasure[P]", "BorelSpace[X]", "MetricSpace[X]", "Fintype[X]"],
            "scope": "task_instance",
            "instance_name": "demo_lab",
            "enum_counts": {},
        },
    ]

    p_lip = _make_prop("ctx_full", "Pr(0,Nil)", "Lip(f)", "Lipschitz", tags=["T1"])
    p_cont = _make_prop("ctx_full", "Pr(1,Nil)", "Cont(f)", "Continuous", tags=["T2"])
    p_meas = _make_prop("ctx_full", "Pr(2,Nil)", "Meas(f)", "Measurable", tags=["T3"])
    p_bot = _make_prop("ctx_full", "Bot", "⊥", "Bot", tags=["T1"])
    p_imp_vac = _make_prop("ctx_full", "Imp(Bot,Pr(1,Nil))", "⊥ → Cont(f)", "Imp", tags=["T1"])

    p_nat_a = _make_native_prop("ctx_setting_iid", "PredA(v0:Setting)", "PredA s", "PredA", req_typeclasses=["MeasurableSpace[X]"], tags=["T1"])
    p_nat_b = _make_native_prop("ctx_setting_iid", "PredB(v0:Setting)", "PredB s", "PredB", req_typeclasses=["MetricSpace[X]"], tags=["T2"])
    p_nat_c1 = _make_native_prop("ctx_setting_iid", "RiskUpper1(v0:Setting)", "Risk1(s) ≤ O(1/√n)", "RiskUpper1", template="risk_upper", req_typeclasses=["MeasurableSpace[X]"], tags=["T4"])
    p_nat_c2 = _make_native_prop("ctx_setting_iid", "RiskUpper2(v0:Setting)", "Risk2(s) ≤ O(1/n)", "RiskUpper2", template="risk_upper", req_typeclasses=["MeasurableSpace[X]"], tags=["T4"])
    p_nat_u = _make_native_prop("ctx_setting_iid", "UnwitGoal(v0:Setting)", "UnwitGoal s", "UnwitGoal", template="gen_gap", req_typeclasses=["MeasurableSpace[X]"], tags=["T4"])
    p_nat_zmod = _make_native_prop("ctx_instance_demo", "ZModPred(ZMod(v0:Mod))", "ZModPred (ZMod p)", "ZModPred", template="identifiable", req_typeclasses=["Fintype[X]"], tags=["T1"])

    asets = [
        {"id": "aset_full_0", "context_id": "ctx_full", "prop_ids": [], "closure_prop_ids": [], "closure_class_id": "cls_full_0", "consistency_status": "witnessed", "consistency_lean": real_decl, "axioms": [], "certified_by_lean": True},
        {"id": "aset_full_lip", "context_id": "ctx_full", "prop_ids": [p_lip["id"]], "closure_prop_ids": sorted([p_lip["id"], p_cont["id"], p_meas["id"]]), "closure_class_id": "cls_full_lip", "consistency_status": "witnessed", "consistency_lean": real_decl, "axioms": [], "certified_by_lean": True},
        {"id": "aset_full_cont", "context_id": "ctx_full", "prop_ids": [p_cont["id"]], "closure_prop_ids": sorted([p_cont["id"], p_meas["id"]]), "closure_class_id": "cls_full_cont", "consistency_status": "witnessed", "consistency_lean": real_decl, "axioms": [], "certified_by_lean": True},
        {"id": "aset_full_bot", "context_id": "ctx_full", "prop_ids": [p_bot["id"]], "closure_prop_ids": [p_bot["id"]], "closure_class_id": "cls_full_bot", "consistency_status": "refuted-inconsistent", "consistency_lean": real_decl, "axioms": [], "certified_by_lean": True},
        {"id": "aset_iid_0", "context_id": "ctx_setting_iid", "prop_ids": [], "closure_prop_ids": [], "closure_class_id": "cls_iid_0", "consistency_status": "witnessed", "consistency_lean": real_decl, "axioms": [], "certified_by_lean": True},
        {"id": "aset_iid_a", "context_id": "ctx_setting_iid", "prop_ids": [p_nat_a["id"]], "closure_prop_ids": sorted([p_nat_a["id"], p_nat_c1["id"]]), "closure_class_id": "cls_iid_a", "consistency_status": "witnessed", "consistency_lean": real_decl, "axioms": [], "certified_by_lean": True},
        {"id": "aset_iid_ab", "context_id": "ctx_setting_iid", "prop_ids": sorted([p_nat_a["id"], p_nat_b["id"]]), "closure_prop_ids": sorted([p_nat_a["id"], p_nat_b["id"], p_nat_c1["id"]]), "closure_class_id": "cls_iid_ab", "consistency_status": "witnessed", "consistency_lean": real_decl, "axioms": [], "certified_by_lean": True},
        {"id": "aset_demo_0", "context_id": "ctx_instance_demo", "prop_ids": [], "closure_prop_ids": [p_nat_zmod["id"]], "closure_class_id": "cls_demo_0", "consistency_status": "witnessed", "consistency_lean": real_decl, "axioms": [], "certified_by_lean": True},
    ]

    sequents = [
        # M1 chain: Lip -> Cont -> Meas (shared proposition Cont appears as concl and premise!)
        {
            "id": "seq_m1_lip_cont",
            "signature_id": "sig0",
            "context_id": "ctx_full",
            "assumption_set_id": "aset_full_lip",
            "closure_class_id": "cls_full_lip",
            "premise_ids": [p_lip["id"]],
            "conclusion_id": p_cont["id"],
            "status": "proved-nonvacuous",
            "tier": "tier2-substantive",
            "proof": {
                "kind": "reflective-deriv",
                "lean_decl": real_decl,
                "nonvacuous_lean_decl": real_decl,
                "nonvacuity_kernel_certified": True,
                "axioms": ["propext"],
                "used_sequent_ids": [],
                "used_library_decls": [],
                "certified_by_lean": True,
            },
            "counterexample": None,
            "currently_subset_minimal_in_R": True,
            "currently_weakest_class_in_R": True,
            "proved_subset_minimal": True,
            "tags": ["T1"],
        },
        {
            "id": "seq_m1_dis_empty_cont",
            "signature_id": "sig0",
            "context_id": "ctx_full",
            "assumption_set_id": "aset_full_0",
            "closure_class_id": "cls_full_0",
            "premise_ids": [],
            "conclusion_id": p_cont["id"],
            "status": "disproved",
            "tier": "none",
            "proof": {"certified_by_lean": False},
            "counterexample": {"kind": "formal", "lean_decl": real_decl, "axioms": [], "certified_by_lean": True},
            "currently_subset_minimal_in_R": False,
            "currently_weakest_class_in_R": False,
            "proved_subset_minimal": False,
            "tags": ["T1"],
        },
        {
            "id": "seq_m1_cont_meas",
            "signature_id": "sig0",
            "context_id": "ctx_full",
            "assumption_set_id": "aset_full_cont",
            "closure_class_id": "cls_full_cont",
            "premise_ids": [p_cont["id"]],
            "conclusion_id": p_meas["id"],
            "status": "proved-nonvacuous",
            "tier": "tier2-substantive",
            "proof": {
                "kind": "reflective-deriv",
                "lean_decl": real_decl,
                "nonvacuous_lean_decl": real_decl,
                "nonvacuity_kernel_certified": True,
                "axioms": [],
                "used_sequent_ids": ["seq_m1_lip_cont"],
                "used_library_decls": [],
                "certified_by_lean": True,
            },
            "counterexample": None,
            "currently_subset_minimal_in_R": True,
            "currently_weakest_class_in_R": True,
            "proved_subset_minimal": False,
            "tags": ["T2"],
        },
        {
            "id": "seq_m1_vac",
            "signature_id": "sig0",
            "context_id": "ctx_full",
            "assumption_set_id": "aset_full_bot",
            "closure_class_id": "cls_full_bot",
            "premise_ids": [p_bot["id"]],
            "conclusion_id": p_cont["id"],
            "status": "proved-vacuous",
            "tier": "tier1-logical",
            "proof": {
                "kind": "reflective-deriv",
                "lean_decl": real_decl,
                "inconsistent_lean_decl": real_decl,
                "nonvacuity_kernel_certified": False,
                "axioms": [],
                "used_sequent_ids": [],
                "used_library_decls": [],
                "certified_by_lean": True,
            },
            "counterexample": None,
            "currently_subset_minimal_in_R": False,
            "currently_weakest_class_in_R": False,
            "proved_subset_minimal": False,
            "tags": [],
        },
        {
            "id": "seq_m1_ante_vac",
            "signature_id": "sig0",
            "context_id": "ctx_full",
            "assumption_set_id": "aset_full_0",
            "closure_class_id": "cls_full_0",
            "premise_ids": [],
            "conclusion_id": p_imp_vac["id"],
            "status": "proved-antecedent-vacuous",
            "tier": "tier1-logical",
            "proof": {
                "kind": "reflective-deriv",
                "lean_decl": real_decl,
                "vacuity_block_lean_decl": real_decl,
                "nonvacuity_kernel_certified": False,
                "axioms": [],
                "used_sequent_ids": [],
                "used_library_decls": [],
                "certified_by_lean": True,
            },
            "counterexample": None,
            "currently_subset_minimal_in_R": False,
            "currently_weakest_class_in_R": False,
            "proved_subset_minimal": False,
            "tags": [],
        },
        {
            "id": "seq_m1_unres",
            "signature_id": "sig0",
            "context_id": "ctx_full",
            "assumption_set_id": "aset_full_0",
            "closure_class_id": "cls_full_0",
            "premise_ids": [],
            "conclusion_id": p_meas["id"],
            "status": "unresolved",
            "tier": "none",
            "proof": {"certified_by_lean": False},
            "counterexample": None,
            "search_budget": {"calculus_id": "D0", "max_size_k": 4, "max_bool_depth_b": 1, "max_steps": 64},
            "currently_subset_minimal_in_R": False,
            "currently_weakest_class_in_R": False,
            "proved_subset_minimal": False,
            "tags": [],
        },
        {
            "id": "seq_m1_uninv",
            "signature_id": "sig0",
            "context_id": "ctx_full",
            "assumption_set_id": "aset_full_0",
            "closure_class_id": "cls_full_0",
            "premise_ids": [],
            "conclusion_id": p_lip["id"],
            "status": "uninvestigated",
            "tier": "none",
            "proof": {"certified_by_lean": False},
            "counterexample": None,
            "currently_subset_minimal_in_R": False,
            "currently_weakest_class_in_R": False,
            "proved_subset_minimal": False,
            "tags": [],
        },
        # Native sequents in ctx_setting_iid:
        #   - PredA |- RiskUpper1 (proved-nonvacuous, minimal via empty |- RiskUpper1 disproved)
        #   - PredA, PredB |- RiskUpper2 (disproved! -> creates legitimate covered-mixed cell at cls_iid_ab for risk_upper!)
        #   - PredA, PredB |- UnwitGoal (proved-unwitnessed -> enters missing_witness_queue!)
        {
            "id": "seq_nat_a_c1",
            "signature_id": "sig_native_ml",
            "context_id": "ctx_setting_iid",
            "assumption_set_id": "aset_iid_a",
            "closure_class_id": "cls_iid_a",
            "claim_template": "risk_upper",
            "premise_ids": [p_nat_a["id"]],
            "conclusion_id": p_nat_c1["id"],
            "distinct_non_defeq_prop_premise_count": 1,
            "req_typeclasses": ["MeasurableSpace[X]"],
            "req_structs": ["MeasurableSpace[X]"],
            "status": "proved-nonvacuous",
            "tier": "tier2-substantive",
            "proof": {
                "kind": "direct-lean",
                "lean_decl": real_decl,
                "lean_type": "∀ (s : Setting), PredA s → RiskUpper1 s",
                "nonvacuous_lean_decl": real_decl,
                "nonvacuity_kernel_certified": True,
                "axioms": ["propext"],
                "used_sequent_ids": [],
                "used_library_decls": [],
                "certified_by_lean": True,
            },
            "counterexample": None,
            "currently_subset_minimal_in_R": True,
            "currently_weakest_class_in_R": True,
            "proved_subset_minimal": True,
            "tags": ["T4"],
        },
        {
            "id": "seq_nat_0_not_c1",
            "signature_id": "sig_native_ml",
            "context_id": "ctx_setting_iid",
            "assumption_set_id": "aset_iid_0",
            "closure_class_id": "cls_iid_0",
            "claim_template": "risk_upper",
            "premise_ids": [],
            "conclusion_id": p_nat_c1["id"],
            "distinct_non_defeq_prop_premise_count": 0,
            "req_typeclasses": ["MeasurableSpace[X]"],
            "req_structs": ["MeasurableSpace[X]"],
            "status": "disproved",
            "tier": "none",
            "proof": {"certified_by_lean": False},
            "counterexample": {"kind": "formal", "lean_decl": real_decl, "axioms": [], "certified_by_lean": True},
            "currently_subset_minimal_in_R": False,
            "currently_weakest_class_in_R": False,
            "proved_subset_minimal": False,
            "tags": ["T4"],
        },
        {
            "id": "seq_nat_ab_not_c2",
            "signature_id": "sig_native_ml",
            "context_id": "ctx_setting_iid",
            "assumption_set_id": "aset_iid_ab",
            "closure_class_id": "cls_iid_ab",
            "claim_template": "risk_upper",
            "premise_ids": sorted([p_nat_a["id"], p_nat_b["id"]]),
            "conclusion_id": p_nat_c2["id"],
            "distinct_non_defeq_prop_premise_count": 2,
            "req_typeclasses": ["MeasurableSpace[X]", "MetricSpace[X]"],
            "req_structs": ["MeasurableSpace[X]", "MetricSpace[X]"],
            "status": "disproved",
            "tier": "none",
            "proof": {"certified_by_lean": False},
            "counterexample": {"kind": "formal", "lean_decl": real_decl, "axioms": [], "certified_by_lean": True},
            "currently_subset_minimal_in_R": False,
            "currently_weakest_class_in_R": False,
            "proved_subset_minimal": False,
            "tags": ["T4"],
        },
        {
            "id": "seq_nat_ab_unwit",
            "signature_id": "sig_native_ml",
            "context_id": "ctx_setting_iid",
            "assumption_set_id": "aset_iid_ab",
            "closure_class_id": "cls_iid_ab",
            "claim_template": "gen_gap",
            "premise_ids": sorted([p_nat_a["id"], p_nat_b["id"]]),
            "conclusion_id": p_nat_u["id"],
            "distinct_non_defeq_prop_premise_count": 2,
            "req_typeclasses": ["MeasurableSpace[X]", "MetricSpace[X]"],
            "req_structs": ["MeasurableSpace[X]", "MetricSpace[X]"],
            "status": "proved-unwitnessed",
            "tier": "tier2-substantive",
            "proof": {
                "kind": "direct-lean",
                "lean_decl": real_decl,
                "lean_type": "∀ (s : Setting), PredA s → PredB s → UnwitGoal s",
                "nonvacuity_kernel_certified": False,
                "axioms": ["propext"],
                "used_sequent_ids": [],
                "used_library_decls": [],
                "certified_by_lean": True,
            },
            "counterexample": None,
            "currently_subset_minimal_in_R": True,
            "currently_weakest_class_in_R": True,
            "proved_subset_minimal": False,
            "tags": ["T4"],
        },
        # Genuine ZMod theorem in dynamic task-instance context
        {
            "id": "seq_demo_zmod",
            "signature_id": "sig_native_ml",
            "context_id": "ctx_instance_demo",
            "assumption_set_id": "aset_demo_0",
            "closure_class_id": "cls_demo_0",
            "claim_template": "identifiable",
            "premise_ids": [],
            "conclusion_id": p_nat_zmod["id"],
            "distinct_non_defeq_prop_premise_count": 0,
            "req_typeclasses": ["Fintype[X]"],
            "req_structs": ["Fintype[X]"],
            "status": "proved-nonvacuous",
            "tier": "tier2-substantive",
            "proof": {
                "kind": "direct-lean",
                "lean_decl": real_decl,
                "lean_type": "∀ (p : ℕ), ZModPred (ZMod p)",
                "nonvacuous_lean_decl": real_decl,
                "nonvacuity_kernel_certified": True,
                "axioms": ["propext"],
                "used_sequent_ids": [],
                "used_library_decls": [],
                "certified_by_lean": True,
            },
            "counterexample": None,
            "currently_subset_minimal_in_R": True,
            "currently_weakest_class_in_R": True,
            "proved_subset_minimal": False,
            "tags": ["T1"],
        },
    ]

    bridge_regions = [
        {
            "closure_class_id": a["closure_class_id"],
            "access_model": "samples",
            "distance_metric": "tv",
            "bridge_status": "bridge-open",
            "axioms": [],
            "certified_by_lean": False,
        }
        for a in asets
    ]

    graph: dict = {
        "schema_version": "1.0",
        "certified_by_lean": True,
        "certifier": {
            "tool": "tools/generative/CertifyGraph.lean",
            "proposals_accepted": 0,
            "witness_mismatches_downgraded": 0,
        },
        "signatures": [{"id": "sig0"}, {"id": "sig_native_ml"}],
        "contexts": m1_ctxs + native_ctxs,
        "propositions": [p_lip, p_cont, p_meas, p_bot, p_imp_vac, p_nat_a, p_nat_b, p_nat_c1, p_nat_c2, p_nat_u, p_nat_zmod],
        "assumption_sets": asets,
        "sequents": sequents,
        "bridge_regions": bridge_regions,
        "bridge_transfers": [
            {
                "id": "tr_demo",
                "sequent_id": "seq_nat_a_c1",
                "distance_metric": "tv",
                "transfer_scope": "fixed-param",
                "penalty_formula": "eps",
                "regularity_lemmas": [],
                "lean_decl": real_decl,
                "axioms": ["propext"],
                "certified_by_lean": True,
            }
        ],
        "isolation_theorems": [{"id": "iso_1", "kind": "syntactic", "lean_decl": real_decl, "axioms": [], "certified_by_lean": True}],
        "enumeration_theorems": [{"id": "enum_1", "lean_decl": real_decl, "axioms": [], "certified_by_lean": True}],
        "manifests": [
            {
                "manifest_id": "manifest_core_bridge",
                "module": "Bridge.Generative.CoreBridgeManifest",
                "lean_decl": real_decl,
                "scope": "core_general",
                "instance_name": None,
                "context_ids": ["ctx_setting_wellposed", "ctx_setting_iid"],
                "covered_modules": [],
                "axioms": [],
                "certified_by_lean": True,
            },
            {
                "manifest_id": "manifest_instance_demo",
                "module": "Specs.Instances.DemoLab.AtlasManifest",
                "lean_decl": real_decl,
                "scope": "task_instance",
                "instance_name": "demo_lab",
                "context_ids": ["ctx_instance_demo"],
                "covered_modules": ["Theory.Instances.DemoLab.Main"],
                "axioms": [],
                "certified_by_lean": True,
            },
        ],
    }

    # Populate Lean-shaped frontiers, frontier_grid, missing_minimality_queue, missing_witness_queue
    classes_by_id, _ = view_proj.compute_hasse_by_context(graph)
    props_by_id = {p["id"]: p for p in graph["propositions"]}
    frontiers = deduce.compute_frontiers(classes_by_id, sequents, props_by_id)
    for f in frontiers:
        f["certified_by_lean"] = True
    fgrid = deduce.compute_frontier_grid(classes_by_id, frontiers, sequents, props_by_id)
    for cell in fgrid:
        cell["certified_by_lean"] = True
    graph["frontiers"] = frontiers
    graph["frontier_grid"] = fgrid
    graph["missing_minimality_queue"] = deduce.compute_missing_minimality_queue(
        sequents, props_by_id, assumption_sets=asets
    )
    graph["missing_witness_queue"] = deduce.compute_missing_witness_queue(sequents)
    return graph


class TestGenerativeViews(unittest.TestCase):
    def test_diamond_hasse_canonical_spanning_tree_single_occurrence(self) -> None:
        g = _sample_graph()
        classes, hasse_edges = view_proj.compute_hasse_by_context(g)
        self.assertEqual(classes["cls_ab"]["immediate_upper_covers"], ["cls_a", "cls_b"])
        self.assertEqual(classes["cls_ab"]["canonical_tree_parent"], "cls_a")
        tree_edges = [e for e in hasse_edges if e["child_class_id"] == "cls_ab" and e["is_tree_edge"]]
        nontree_edges = [e for e in hasse_edges if e["child_class_id"] == "cls_ab" and not e["is_tree_edge"]]
        self.assertEqual(len(tree_edges), 1)
        self.assertEqual(tree_edges[0]["parent_class_id"], "cls_a")
        self.assertEqual(len(nontree_edges), 1)
        self.assertEqual(nontree_edges[0]["parent_class_id"], "cls_b")

        projected = view_proj.project_all(g, strip_tags=False)
        atm = projected["assumptions-treemap.json"]
        ttm = projected["theorems-treemap.json"]

        cids = check_generative.collect_ids_by_kind(atm["root"], "closure_class")
        self.assertEqual(len(cids), len(set(cids)))
        self.assertEqual(len(cids), 4)

        lids = check_generative.collect_ids_by_kind(ttm["root"], "sequent_leaf")
        self.assertEqual(len(lids), len(set(lids)))
        self.assertEqual(len(lids), len(g["sequents"]))

        val_errs: list[str] = []
        check_generative._check_parent_values_ge_children(atm["root"], val_errs, "atm")
        self.assertEqual(val_errs, [])

    def test_order_independent_consistency_merge_and_contradiction(self) -> None:
        g = _sample_graph()
        dup = copy.deepcopy(g["assumption_sets"][1])
        dup["id"] = "aset_a_0_unknown"
        dup["consistency_status"] = "unknown"
        dup["consistency_lean"] = None
        g["assumption_sets"].insert(0, dup)
        classes, _ = view_proj.compute_hasse_by_context(g)
        self.assertEqual(classes["cls_a"]["consistency_status"], "witnessed")

        dup["consistency_status"] = "refuted-inconsistent"
        with self.assertRaises(ValueError):
            view_proj.compute_hasse_by_context(g)

    def test_tag_stripping_invariance(self) -> None:
        g = _sample_graph()
        v1 = view_proj.project_all(g, strip_tags=False)
        v2 = view_proj.project_all(g, strip_tags=True)
        self.assertEqual(set(v1.keys()), check_generative.REQUIRED_VIEWS)
        for fname in v1:
            if fname == "theorems-treemap.json":
                self.assertEqual(
                    check_generative.structural_skeleton(v1[fname]["root"]),
                    check_generative.structural_skeleton(v2[fname]["root"]),
                )
            else:
                self.assertEqual(v1[fname], v2[fname])

    def test_disproved_sequent_marks_lean_certified_in_treemap_and_proof_dag(self) -> None:
        g = _sample_graph()
        projected = view_proj.project_all(g)
        ttm = projected["theorems-treemap.json"]
        leaves: list[dict] = []

        def walk(n: dict) -> None:
            if n.get("kind") == "sequent_leaf":
                leaves.append(n)
            for ch in n.get("children", []):
                walk(ch)

        walk(ttm["root"])
        by_id = {lf["sequent_id"]: lf for lf in leaves}
        self.assertTrue(by_id["seq_a_not_c"]["certified_by_lean"])
        pdag_by_id = {n["sequent_id"]: n for n in projected["proof-dag.json"]["nodes"]}
        self.assertTrue(pdag_by_id["seq_a_not_c"]["certified_by_lean"])
        self.assertEqual(pdag_by_id["seq_a_not_c"]["proof_kind"], "formal-countermodel")

    def test_dynamic_scope_breakdown_frontier_grid_and_work_queues(self) -> None:
        known = check_generative.check_lean_decls.declared_names()
        g = _make_full_pr4_fixture(known)
        views = view_proj.project_all(g, strip_tags=False)
        stripped = view_proj.project_all(g, strip_tags=True)
        self.assertEqual(set(views.keys()), check_generative.REQUIRED_VIEWS)

        # Dynamic scope_breakdown has core_general_dl, m1_frozen_logic, and dynamic task_instance_labs['demo_lab']
        av = views["audit-view.json"]
        sb = av["scope_breakdown"]
        self.assertIn("core_general_dl", sb)
        self.assertIn("m1_frozen_logic", sb)
        self.assertIn("task_instance_labs", sb)
        self.assertNotIn("m3_modarith_lab", sb)
        self.assertIn("demo_lab", sb["task_instance_labs"])
        self.assertEqual(sb["task_instance_labs"]["demo_lab"]["total"], 1)
        self.assertEqual(sb["task_instance_labs"]["demo_lab"]["context_ids"], ["ctx_instance_demo"])

        # Missing minimality queue and missing witness queue projected into audit-view and summary
        self.assertEqual(av["missing_minimality_queue_source"], "lean-graph")
        self.assertEqual(av["missing_witness_queue_source"], "lean-graph")
        self.assertEqual([w["sequent_id"] for w in av["missing_witness_queue"]], ["seq_nat_ab_unwit"])
        self.assertEqual([m["sequent_id"] for m in av["missing_minimality_queue"]], ["seq_m1_cont_meas"])
        self.assertIn("Missing Minimality Countermodel Queue", views["audit-view.md"])
        self.assertIn("Missing Tier-A Kernel Witness Queue", views["audit-view.md"])
        self.assertIn("Research Work Queues", views["summary.md"])
        self.assertIn("task-instance[demo_lab]", views["summary.md"])

        # Frontier grid projected into frontier-brackets.{json,md} with legitimate covered-mixed cell!
        fb = views["frontier-brackets.json"]
        self.assertEqual(fb["frontier_grid_source"], "lean-graph")
        mixed_cells = [
            c for c in fb["frontier_grid"]
            if c["context_id"] == "ctx_setting_iid"
            and c["closure_class_id"] == "cls_iid_ab"
            and c["claim_template"] == "risk_upper"
        ]
        self.assertEqual(len(mixed_cells), 1)
        self.assertEqual(mixed_cells[0]["cell_status"], "covered-mixed")
        self.assertIn("Multi-Polarity", views["frontier-brackets.md"])

        # 100% tag invariance across all 17 views
        for fname in views:
            if fname == "theorems-treemap.json":
                self.assertEqual(
                    check_generative.structural_skeleton(views[fname]["root"]),
                    check_generative.structural_skeleton(stripped[fname]["root"]),
                )
            else:
                self.assertEqual(views[fname], stripped[fname], f"Tag invariance failed on {fname}")


class TestAdversarialGraphRejection(unittest.TestCase):
    """Adversarial rejection tests against check_generative.validate_graph & task-agnostic gates."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.known_decls = check_generative.check_lean_decls.declared_names()
        cls.base_graph = _make_full_pr4_fixture(cls.known_decls)

    def test_valid_pr4_fixture_passes_cleanly(self) -> None:
        errs, summary = check_generative.validate_graph(self.base_graph, known_lean_decls=self.known_decls)
        self.assertEqual(errs, [])
        self.assertEqual(summary["views_count"], len(check_generative.REQUIRED_VIEWS))
        self.assertGreater(summary["frontier_grid_cells"], 0)
        self.assertEqual(summary["missing_witness_queue"], 1)
        self.assertEqual(summary["manifests"], 2)

    def test_rejects_plumbing_head_in_sharp_brackets(self) -> None:
        g = copy.deepcopy(self.base_graph)
        g["sharp_brackets"] = [{
            "context_id": "ctx_setting_iid",
            "closure_class_id": "cls_iid_a",
            "observable_head": "Norm.norm",
            "bracket_status": "upper-only",
            "upper_bounds": [{"sequent_id": g["sequents"][0]["id"], "rate_expr": "O(1)"}],
            "lower_bounds": [],
            "certified_by_lean": False,
        }]
        errs, _ = check_generative.validate_graph(g, known_lean_decls=self.known_decls)
        self.assertTrue(any("BRACKET PLUMBING REGRESSION" in e for e in errs), errs)

    def test_rejects_corrupted_claim_grammar_partition(self) -> None:
        g = copy.deepcopy(self.base_graph)
        g["claim_grammar"] = {
            "total_forms": 468,
            "admissible_forms": 300,
            "inadmissible_forms": 100,
            "inadmissible_catalog": [],
        }
        errs, _ = check_generative.validate_graph(g, known_lean_decls=self.known_decls)
        self.assertTrue(any("claim_grammar: partition mismatch" in e for e in errs), errs)

    def test_rejects_corrupted_claim_algebra_v2(self) -> None:
        g = copy.deepcopy(self.base_graph)
        g["claim_algebra_v2"] = {
            "total_forms": 756,
            "admissible_forms": 400,
            "inadmissible_forms": 100,
            "stages": [],
            "operators": [],
            "observables": [],
        }
        errs, _ = check_generative.validate_graph(g, known_lean_decls=self.known_decls)
        self.assertTrue(any("claim_algebra_v2: partition mismatch" in e for e in errs), errs)
        self.assertTrue(any("claim_algebra_v2: expected 4 lifecycle stages" in e for e in errs), errs)

    def test_rejects_sorry_axiom(self) -> None:
        g = copy.deepcopy(self.base_graph)
        g["sequents"][0]["proof"]["axioms"].append("sorryAx")
        errs, _ = check_generative.validate_graph(g, known_lean_decls=self.known_decls)
        self.assertTrue(any("sorryAx" in e for e in errs))

    def test_rejects_fabricated_lean_decl_name(self) -> None:
        g = copy.deepcopy(self.base_graph)
        g["sequents"][0]["proof"]["lean_decl"] = "OpenTheory.Generative.does_not_exist_123"
        errs, _ = check_generative.validate_graph(g, known_lean_decls=self.known_decls)
        self.assertTrue(any("not found" in e for e in errs))

    def test_rejects_broken_witnessed_propagation(self) -> None:
        g = copy.deepcopy(self.base_graph)
        for a in g["assumption_sets"]:
            if a["context_id"] == "ctx_full" and a["prop_ids"] == []:
                a["consistency_status"] = "unknown"
                a["consistency_lean"] = None
                a["certified_by_lean"] = False
        errs, _ = check_generative.validate_graph(g, known_lean_decls=self.known_decls)
        self.assertTrue(any("PROPAGATION VIOLATION" in e for e in errs))

    def test_rejects_proved_and_disproved_contradiction(self) -> None:
        g = copy.deepcopy(self.base_graph)
        s0 = copy.deepcopy(g["sequents"][0])
        s0["id"] = "seq_contradictory_clone"
        s0["status"] = "disproved"
        s0["counterexample"] = {
            "kind": "formal",
            "lean_decl": s0["proof"]["lean_decl"],
            "axioms": [],
            "certified_by_lean": True,
        }
        g["sequents"].append(s0)
        errs, _ = check_generative.validate_graph(g, known_lean_decls=self.known_decls)
        self.assertTrue(any("CONTRADICTION" in e for e in errs))

    def test_rejects_vacuous_minimality_claim(self) -> None:
        g = copy.deepcopy(self.base_graph)
        for s in g["sequents"]:
            if s["status"] == "proved-vacuous":
                s["currently_subset_minimal_in_R"] = True
        errs, _ = check_generative.validate_graph(g, known_lean_decls=self.known_decls)
        self.assertTrue(any("vacuous status" in e for e in errs))

    def test_rejects_unbacked_permanent_minimality(self) -> None:
        g = copy.deepcopy(self.base_graph)
        g["sequents"] = [s for s in g["sequents"] if s["id"] != "seq_m1_dis_empty_cont"]
        errs, _ = check_generative.validate_graph(g, known_lean_decls=self.known_decls)
        self.assertTrue(any("proved_subset_minimal=true" in e for e in errs))

    def test_rejects_sha256_tampering(self) -> None:
        g = copy.deepcopy(self.base_graph)
        g["propositions"][0]["canonical_ast"] = "TAMPERED"
        errs, _ = check_generative.validate_graph(g, known_lean_decls=self.known_decls)
        self.assertTrue(any("SHA-256 canonical ID mismatch" in e for e in errs))

    def test_rejects_alpha_collision_tautology_on_substantive_sequent(self) -> None:
        g = copy.deepcopy(self.base_graph)
        target = next(
            s for s in g["sequents"]
            if s.get("signature_id") == "sig_native_ml"
            and s.get("tier") == "tier2-substantive"
            and s.get("premise_ids")
        )
        target["conclusion_id"] = target["premise_ids"][0]
        errs, _ = check_generative.validate_graph(g, known_lean_decls=self.known_decls)
        self.assertTrue(any("ALPHA-COLLISION / REFLEXIVE TAUTOLOGY" in e for e in errs), errs)

    def test_rejects_non_kernel_certified_proved_nonvacuous_forgery(self) -> None:
        # 1. Explicit nonvacuity_kernel_certified=False on proved-nonvacuous -> REJECTED
        g1 = copy.deepcopy(self.base_graph)
        target1 = next(s for s in g1["sequents"] if s["id"] == "seq_nat_a_c1")
        target1["proof"]["nonvacuity_kernel_certified"] = False
        errs1, _ = check_generative.validate_graph(g1, known_lean_decls=self.known_decls)
        self.assertTrue(any("NON-VACUITY CERTIFICATION VIOLATION" in e for e in errs1), errs1)

        # 2. Missing nonvacuity_kernel_certified key on proved-nonvacuous -> REJECTED
        g2 = copy.deepcopy(self.base_graph)
        target2 = next(s for s in g2["sequents"] if s["id"] == "seq_nat_a_c1")
        del target2["proof"]["nonvacuity_kernel_certified"]
        errs2, _ = check_generative.validate_graph(g2, known_lean_decls=self.known_decls)
        self.assertTrue(any("NON-VACUITY CERTIFICATION VIOLATION" in e for e in errs2), errs2)

        # 3. Forged nonvacuity_kernel_certified=True on proved-unwitnessed -> REJECTED
        g3 = copy.deepcopy(self.base_graph)
        target3 = next(s for s in g3["sequents"] if s["id"] == "seq_nat_ab_unwit")
        target3["proof"]["nonvacuity_kernel_certified"] = True
        errs3, _ = check_generative.validate_graph(g3, known_lean_decls=self.known_decls)
        self.assertTrue(any("NON-VACUITY CERTIFICATION VIOLATION" in e for e in errs3), errs3)

    def test_rejects_fake_covered_mixed_contradiction_in_frontier_grid(self) -> None:
        # 1. Same conclusion_id placed in BOTH positive & negative polarities under covered-mixed -> REJECTED!
        g1 = copy.deepcopy(self.base_graph)
        mixed = next(c for c in g1["frontier_grid"] if c["cell_status"] == "covered-mixed")
        same_concl = (mixed["proved_conclusions"] or mixed["inherited_true_conclusions"])[0]
        mixed["disproved_conclusions"] = sorted(set(mixed["disproved_conclusions"]) | {same_concl})
        errs1, _ = check_generative.validate_graph(g1, known_lean_decls=self.known_decls)
        self.assertTrue(any("FRONTIER GRID CONTRADICTION" in e for e in errs1), errs1)

        # 2. Fake covered-mixed label when negative polarity lists are empty -> REJECTED!
        g2 = copy.deepcopy(self.base_graph)
        pos_only = next(c for c in g2["frontier_grid"] if c["cell_status"] == "covered-proved")
        pos_only["cell_status"] = "covered-mixed"
        errs2, _ = check_generative.validate_graph(g2, known_lean_decls=self.known_decls)
        self.assertTrue(any("FRONTIER GRID STATUS VIOLATION" in e for e in errs2), errs2)

        # 3. Cross-check contradiction: cell marks conclusion negative while per-proposition frontier proves it -> REJECTED!
        g3 = copy.deepcopy(self.base_graph)
        pos_cell = next(c for c in g3["frontier_grid"] if c["cell_status"] == "covered-proved")
        proved_concl = pos_cell["proved_conclusions"][0]
        pos_cell["proved_conclusions"] = []
        pos_cell["disproved_conclusions"] = [proved_concl]
        pos_cell["cell_status"] = "covered-disproved"
        errs3, _ = check_generative.validate_graph(g3, known_lean_decls=self.known_decls)
        self.assertTrue(any("FRONTIER GRID CONTRADICTION" in e for e in errs3), errs3)

        # 4. Unknown/typo prop_id inside frontier_grid[] -> REJECTED!
        g4 = copy.deepcopy(self.base_graph)
        g4["frontier_grid"][0]["open_conjectures"] = ["prop:sig_native_ml:ctx_setting_iid:typo_unknown_id"]
        errs4, _ = check_generative.validate_graph(g4, known_lean_decls=self.known_decls)
        self.assertTrue(any("unknown proposition id(s)" in e for e in errs4), errs4)

    def test_rejects_non_zmod_mod_role_leak_and_premise_collapse(self) -> None:
        # 1. Leak :Mod role tag onto a non-ZMod native theorem -> REJECTED!
        g1 = copy.deepcopy(self.base_graph)
        bad_prop = _make_native_prop(
            "ctx_setting_iid",
            "LE.le(OfNat(Nat,2),v0:Mod)",
            "2 ≤ p",
            "LE.le",
            req_typeclasses=["MeasurableSpace[X]"],
        )
        g1["propositions"].append(bad_prop)
        target = next(s for s in g1["sequents"] if s["id"] == "seq_nat_a_c1")
        target["premise_ids"] = [bad_prop["id"]]
        errs1, _ = check_generative.validate_graph(g1, known_lean_decls=self.known_decls)
        self.assertTrue(any("leaked :Mod role tag" in e for e in errs1), errs1)

        # 2. Spurious premise collapse (unique_premise_id_count != distinct_non_defeq_prop_premise_count) -> REJECTED!
        g2 = copy.deepcopy(self.base_graph)
        target2 = next(s for s in g2["sequents"] if s["id"] == "seq_nat_a_c1")
        target2["distinct_non_defeq_prop_premise_count"] = 2
        errs2, _ = check_generative.validate_graph(g2, known_lean_decls=self.known_decls)
        self.assertTrue(any("spurious premise collapse" in e for e in errs2), errs2)

        # 3. Missing distinct_non_defeq_prop_premise_count on native tier2-substantive proved sequent -> REJECTED!
        g3 = copy.deepcopy(self.base_graph)
        target3 = next(s for s in g3["sequents"] if s["id"] == "seq_nat_a_c1")
        del target3["distinct_non_defeq_prop_premise_count"]
        errs3, _ = check_generative.validate_graph(g3, known_lean_decls=self.known_decls)
        self.assertTrue(any("missing distinct_non_defeq_prop_premise_count" in e for e in errs3), errs3)

        # 4. Refuted-inconsistent class injected into per-proposition true_ceiling -> REJECTED!
        g4 = copy.deepcopy(self.base_graph)
        f_full = next(f for f in g4["frontiers"] if f["context_id"] == "ctx_full" and f["true_ceiling"])
        f_full["true_ceiling"].append("cls_full_bot")
        errs4, _ = check_generative.validate_graph(g4, known_lean_decls=self.known_decls)
        self.assertTrue(any("refuted-inconsistent class cls_full_bot appears in true_ceiling" in e for e in errs4), errs4)

    def test_dynamic_programme_coverage_maps_all_profiles_on_pr4_base_contexts(self) -> None:
        pr4_ctxs = [
            {"id": cid, "parent_ids": [], "active_structs": [], "scope": "m1_frozen", "instance_name": None}
            for cid in ("ctx_bare", "ctx_top", "ctx_metric", "ctx_meas", "ctx_prob", "ctx_cost", "ctx_borel_prob", "ctx_full")
        ] + [
            {"id": cid, "parent_ids": ["ctx_borel_prob"], "active_structs": [], "scope": "core_general", "instance_name": None}
            for cid in (
                "ctx_info_theory", "ctx_setting_wellposed", "ctx_setting_iid",
                "ctx_setting_bridge_near", "ctx_l3_contexts", "ctx_training_dynamics",
                "ctx_singular_slt", "ctx_coupled_stability", "ctx_sequence_icl", "ctx_generative_dro",
            )
        ] + [
            {
                "id": "ctx_instance_alpha",
                "parent_ids": ["ctx_setting_iid"],
                "active_structs": [],
                "scope": "task_instance",
                "instance_name": "alpha",
            }
        ]
        g = {"contexts": pr4_ctxs, "sequents": [], "spec_claims": [], "manifests": []}
        pc = view_proj.build_programme_coverage(g)
        self.assertEqual(pc["summary_counts"]["mapped_profiles"], pc["summary_counts"]["total_profiles"])
        self.assertEqual(pc["summary_counts"]["total_profiles"], 11)
        by_pid = {p["profile_id"]: p["formal_context_ids"] for p in pc["profiles"]}
        self.assertIn("ctx_instance_alpha", by_pid["structured-tasks"])
        self.assertNotIn("ctx_instance_alpha", by_pid["finite-mlp"])

    def test_rejects_missing_minimality_and_witness_queue_tampering(self) -> None:
        # 1. Dropping an unsealed premise from missing_minimality_queue -> REJECTED!
        g1 = copy.deepcopy(self.base_graph)
        g1["missing_minimality_queue"] = []
        errs1, _ = check_generative.validate_graph(g1, known_lean_decls=self.known_decls)
        self.assertTrue(any("MISSING MINIMALITY QUEUE INCOMPLETE" in e for e in errs1), errs1)

        # 2. Omitting a proved-unwitnessed sequent from missing_witness_queue -> REJECTED!
        g2 = copy.deepcopy(self.base_graph)
        g2["missing_witness_queue"] = []
        errs2, _ = check_generative.validate_graph(g2, known_lean_decls=self.known_decls)
        self.assertTrue(any("MISSING WITNESS QUEUE MISMATCH" in e for e in errs2), errs2)

        # 3. Putting a proved-nonvacuous sequent into missing_witness_queue -> REJECTED!
        g3 = copy.deepcopy(self.base_graph)
        g3["missing_witness_queue"].append({
            "sequent_id": "seq_nat_a_c1",
            "lean_decl": g3["sequents"][0]["proof"]["lean_decl"],
            "context_id": "ctx_setting_iid",
            "unmet_carriers": [],
            "unmet_domain_preds": [],
            "unmet_nat_bounds": [],
            "witness_hint": None,
        })
        errs3, _ = check_generative.validate_graph(g3, known_lean_decls=self.known_decls)
        self.assertTrue(any("MISSING WITNESS QUEUE VIOLATION" in e for e in errs3), errs3)

        # 4. Already proved-redundant premise (via proved-unwitnessed subset proof) left in missing_minimality_queue -> REJECTED!
        g4 = copy.deepcopy(self.base_graph)
        s_cont_meas = next(s for s in g4["sequents"] if s["id"] == "seq_m1_cont_meas")
        # Add proved-unwitnessed empty-premise proof of Meas(f), making Cont(f) redundant in seq_m1_cont_meas
        g4["sequents"].append({
            "id": "seq_m1_unwit_empty_meas",
            "signature_id": "sig0",
            "context_id": "ctx_full",
            "assumption_set_id": "aset_full_0",
            "closure_class_id": "cls_full_0",
            "premise_ids": [],
            "conclusion_id": s_cont_meas["conclusion_id"],
            "status": "proved-unwitnessed",
            "tier": "tier2-substantive",
            "proof": {
                "kind": "reflective-deriv",
                "lean_decl": s_cont_meas["proof"]["lean_decl"],
                "nonvacuity_kernel_certified": False,
                "axioms": [],
                "used_sequent_ids": [],
                "used_library_decls": [],
                "certified_by_lean": True,
            },
            "counterexample": None,
            "currently_subset_minimal_in_R": True,
            "currently_weakest_class_in_R": True,
            "proved_subset_minimal": False,
            "tags": [],
        })
        g4["missing_witness_queue"] = deduce.compute_missing_witness_queue(g4["sequents"])
        # Confirm deduce.compute_missing_minimality_queue drops the now-redundant premise cleanly
        recomputed_q = deduce.compute_missing_minimality_queue(
            g4["sequents"], g4["propositions"], assumption_sets=g4["assumption_sets"]
        )
        self.assertEqual([x for x in recomputed_q if x["sequent_id"] == "seq_m1_cont_meas"], [])
        # Leaving the stale redundant entry in g4["missing_minimality_queue"] MUST be rejected!
        errs4, _ = check_generative.validate_graph(g4, known_lean_decls=self.known_decls)
        self.assertTrue(any("erroneously queued in missing_minimality_queue[]" in e for e in errs4), errs4)

    def test_programme_coverage_requires_strict_nonvacuity_kernel_certified_true(self) -> None:
        base_seq = {
            "id": "seq_heldout",
            "signature_id": "sig_native_ml",
            "context_id": "ctx_setting_iid",
            "premise_ids": [],
            "conclusion_id": "p0",
            "status": "proved-nonvacuous",
            "tier": "tier2-substantive",
            "proof": {
                "kind": "direct-lean",
                "lean_decl": "OpenTheory.Regions.universal_heldout_errors",
                "certified_by_lean": True,
                "nonvacuity_kernel_certified": True,
                "axioms": ["propext"],
            },
        }
        g_ok = {
            "contexts": [{"id": "ctx_setting_iid", "parent_ids": [], "active_structs": [], "scope": "core_general", "instance_name": None}],
            "sequents": [base_seq],
            "spec_claims": [],
            "manifests": [],
        }
        pc_ok = view_proj.build_programme_coverage(g_ok)
        t_ok = next(t for t in pc_ok["targets"] if t["target_id"] == "mlp-heldout-law")
        self.assertEqual(t_ok["certified_sequent_ids"], ["seq_heldout"])
        self.assertEqual(t_ok["unified_status"], "lean-certified-in-graph")

        # Omitted (None) or False nonvacuity_kernel_certified MUST NOT be linked as certified!
        for bad_val in (None, False):
            g_bad = copy.deepcopy(g_ok)
            if bad_val is None:
                del g_bad["sequents"][0]["proof"]["nonvacuity_kernel_certified"]
            else:
                g_bad["sequents"][0]["proof"]["nonvacuity_kernel_certified"] = False
            pc_bad = view_proj.build_programme_coverage(g_bad)
            t_bad = next(t for t in pc_bad["targets"] if t["target_id"] == "mlp-heldout-law")
            self.assertEqual(t_bad["certified_sequent_ids"], [])
            self.assertNotEqual(t_bad["unified_status"], "lean-certified-in-graph")

    def test_rejects_task_hardcoding_grep_violation_and_python_tools_are_clean(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            (td_path / "Engine").mkdir()
            (td_path / "Engine" / "Clean.lean").write_text("def ok : Nat := 1\n", encoding="utf-8")
            (td_path / "views.py").write_text("x = 'core_general'\n", encoding="utf-8")
            self.assertEqual(check_generative.check_task_agnostic_tools(td_path), [])

            # Inject forbidden task-specific token in .py and .lean -> BOTH rejected!
            (td_path / "views.py").write_text("M3_LAB = 'm3_modarith_lab'\n", encoding="utf-8")
            (td_path / "Engine" / "Bad.lean").write_text("-- FoldedMod special case\n", encoding="utf-8")
            errs = check_generative.check_task_agnostic_tools(td_path)
            self.assertTrue(any("views.py:1" in e and "TASK-AGNOSTIC VIOLATION" in e for e in errs), errs)
            self.assertTrue(any("Engine/Bad.lean:1" in e and "TASK-AGNOSTIC VIOLATION" in e for e in errs), errs)

            # Also verify validate_graph(check_task_agnostic_dir=td_path) surfaces the violation
            g_errs, _ = check_generative.validate_graph(
                self.base_graph,
                known_lean_decls=self.known_decls,
                check_task_agnostic_dir=td_path,
            )
            self.assertTrue(any("TASK-AGNOSTIC VIOLATION" in e for e in g_errs), g_errs)

        # Verify ALL Python & TOML files in real tools/generative/ have 0 task-specific matches!
        real_py_toml_errs = [
            e for e in check_generative.check_task_agnostic_tools(check_generative.TOOLS_GEN_DIR)
            if ".py:" in e or ".toml:" in e
        ]
        self.assertEqual(real_py_toml_errs, [])

    def test_canonical_vocabulary_audit_dynamic_instances_and_manifests(self) -> None:
        # 1. Real formal/core/Theory accounts for 100% of disk files
        audit = coverage_gate.audit_canonical_vocabulary()
        by_scope = audit["by_scope"]
        total_disk = len(list((ROOT / "formal" / "core" / "Theory").rglob("*.lean")))
        total_counted = sum(v["files"] for v in by_scope.values())
        self.assertEqual(total_counted, total_disk)
        self.assertGreater(by_scope["core-canonical"]["files"], 0)
        self.assertIn("task-instance-lab", by_scope)

        # 2. Dynamic discovery of */Instances/<TaskName>/*.lean AND manifests[].covered_modules
        with tempfile.TemporaryDirectory() as td:
            core_tmp = Path(td)
            (core_tmp / "Theory" / "Generative").mkdir(parents=True)
            (core_tmp / "Theory" / "Instances" / "AlphaBench").mkdir(parents=True)
            (core_tmp / "Theory" / "Generative" / "General.lean").write_text(
                "import OpenTheory.Assumptions.Basic\ndef x : Assumptions.Setting := sorry\n",
                encoding="utf-8",
            )
            (core_tmp / "Theory" / "Instances" / "AlphaBench" / "Dynamics.lean").write_text(
                "structure BenchCfg where\n  n : Nat\n",
                encoding="utf-8",
            )
            (core_tmp / "Theory" / "Generative" / "BetaManifested.lean").write_text(
                "def betaVal : Nat := 2\n",
                encoding="utf-8",
            )
            fake_graph = {
                "manifests": [
                    {
                        "manifest_id": "manifest_beta",
                        "scope": "task_instance",
                        "instance_name": "BetaBench",
                        "covered_modules": ["Theory.Generative.BetaManifested"],
                    }
                ],
                "contexts": [],
                "sequents": [],
            }
            dyn = coverage_gate.audit_canonical_vocabulary(graph=fake_graph, core_root=core_tmp)
            self.assertEqual(dyn["by_scope"]["core-canonical"]["files"], 1)
            self.assertEqual(dyn["by_scope"]["task-instance-lab"]["files"], 2)
            self.assertIn("AlphaBench", dyn["by_instance"])
            self.assertIn("BetaBench", dyn["by_instance"])
            self.assertEqual(dyn["by_instance"]["AlphaBench"]["bespoke_structs"], 1)

    def test_lossless_frontier_and_closure_compression_and_adversarial_rejection(self) -> None:
        # Build a compressed PR-4 fixture using unconditional_closure_prop_ids + Hasse closure_parent_class_id
        # + compressed frontiers[] (inherited_true_count, inherited_true=[]) + compressed frontier_grid[]!
        g = copy.deepcopy(self.base_graph)
        by_ctx: dict[str, list[dict]] = {}
        for a in g["assumption_sets"]:
            by_ctx.setdefault(a["context_id"], []).append(a)
        uncond_by_ctx: dict[str, list[str]] = {}
        for ctx_id, al in by_ctx.items():
            cls_map = {a["closure_class_id"]: frozenset(a["closure_prop_ids"]) for a in al}
            empty_a = [a for a in al if not a.get("prop_ids")]
            uncond = frozenset(empty_a[0]["closure_prop_ids"]) if empty_a else frozenset()
            uncond_by_ctx[ctx_id] = sorted(uncond)
            for a in al:
                cid = a["closure_class_id"]
                cset = cls_map[cid]
                parents = [p for p, pset in cls_map.items() if pset < cset]
                a["closure_size"] = len(cset)
                if parents:
                    best_p = max(parents, key=lambda p: (len(cls_map[p]), p))
                    a["closure_parent_class_id"] = best_p
                    a["closure_prop_ids"] = sorted(cset - cls_map[best_p])
                else:
                    a["closure_parent_class_id"] = None
                    a["closure_prop_ids"] = sorted(cset - uncond)
        for c in g["contexts"]:
            c["unconditional_closure_prop_ids"] = uncond_by_ctx.get(c["id"], [])

        # Compress frontiers[] & frontier_grid[] cleanly (matching Engine/Frontier.lean)
        seq_tmpl_by_ctx_concl = {
            (s["context_id"], s["conclusion_id"]): s["claim_template"]
            for s in g["sequents"]
            if s.get("claim_template")
        }
        for f in g["frontiers"]:
            f["claim_template"] = seq_tmpl_by_ctx_concl.get(
                (f["context_id"], f["conclusion_id"]), f["observable_head"]
            )
            f["inherited_true_count"] = len(f.get("inherited_true", []))
            f["inherited_false_count"] = len(f.get("inherited_false", []))
            f["inherited_true"] = []
        for cell in g["frontier_grid"]:
            cell["inherited_true_count"] = len(cell.get("inherited_true_conclusions", []))
            cell.pop("inherited_true_conclusions", None)

        # 1. Compressed graph passes 100% of validate_graph & exact Moore closure reconstruction!
        errs, summary = check_generative.validate_graph(g, known_lean_decls=self.known_decls)
        self.assertEqual(errs, [], errs)
        self.assertEqual(summary["views_count"], len(check_generative.REQUIRED_VIEWS))
        full_orig, _, _ = view_proj.reconstruct_assumption_closures(self.base_graph)
        full_comp, _, comp_errs = view_proj.reconstruct_assumption_closures(g)
        self.assertEqual(comp_errs, [])
        self.assertEqual(full_orig, full_comp)

        # Verify frontier-brackets.json collapses pure inherited-ceiling rows & dumps compact JSON cleanly
        views = view_proj.project_all(g, strip_tags=False)
        fb = views["frontier-brackets.json"]
        self.assertIn("inherited_true_rows_collapsed", fb["summary_counts"])
        self.assertTrue(
            all(
                r["ceiling_status"] != "inherited-ceiling"
                or r["sharp_bracket"].get("has_bracket")
                or r["open_frontier"]
                for r in fb["matrix_rows"]
            )
        )
        # When the stronger class has no sharp bracket on pred:Measurable, its pure inherited-ceiling row collapses!
        g_nob = copy.deepcopy(g)
        g_nob["sharp_brackets"] = [
            b for b in fb["sharp_brackets"]
            if not (b["closure_class_id"] == "cls_full_lip" and b["observable_head"] == "pred:Measurable")
        ]
        fb_nob = view_proj.project_all(g_nob, strip_tags=False)["frontier-brackets.json"]
        self.assertGreaterEqual(fb_nob["summary_counts"]["inherited_true_rows_collapsed"], 1)
        self.assertFalse(
            any(
                r["closure_class_id"] == "cls_full_lip" and r["observable_head"] == "pred:Measurable"
                for r in fb_nob["matrix_rows"]
            )
        )
        compact_str = view_proj.dump_view_json(fb)
        self.assertNotIn("\n  ", compact_str)
        self.assertEqual(json.loads(compact_str), fb)

        # 2. Adversarial: tampering with closure_size -> REJECTED!
        g_bad_sz = copy.deepcopy(g)
        g_bad_sz["assumption_sets"][0]["closure_size"] += 1
        errs_sz, _ = check_generative.validate_graph(g_bad_sz, known_lean_decls=self.known_decls)
        self.assertTrue(any("CLOSURE RECONSTRUCTION VIOLATION" in e for e in errs_sz), errs_sz)

        # 3. Adversarial: tampering with frontier inherited_true_count -> REJECTED!
        g_bad_fc = copy.deepcopy(g)
        g_bad_fc["frontiers"][0]["inherited_true_count"] += 1
        errs_fc, _ = check_generative.validate_graph(g_bad_fc, known_lean_decls=self.known_decls)
        self.assertTrue(any("FRONTIER COMPRESSION COUNT VIOLATION" in e for e in errs_fc), errs_fc)

        # 4. Adversarial: tampering with frontier_grid inherited_true_count -> REJECTED!
        g_bad_gc = copy.deepcopy(g)
        g_bad_gc["frontier_grid"][0]["inherited_true_count"] += 1
        errs_gc, _ = check_generative.validate_graph(g_bad_gc, known_lean_decls=self.known_decls)
        self.assertTrue(any("FRONTIER GRID COUNT VIOLATION" in e for e in errs_gc), errs_gc)


if __name__ == "__main__":
    unittest.main()
