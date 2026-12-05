"""Unit tests for untrusted bounded conjecture, schematic & native-Lean lattice engine,
multi-signature view projection, and generative gate validation."""
from __future__ import annotations

import copy
import hashlib
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools" / "generative"))
sys.path.insert(0, str(ROOT / "tests" / "regression"))

import deduce  # noqa: E402
import views as view_proj  # noqa: E402
import check_generative  # noqa: E402
import test_generative_foundation as gen_fixtures  # noqa: E402


def _var(idx: int) -> dict:
    return {"kind": "var", "idx": idx}


def _op(op_idx: int, name: str, *args: dict) -> dict:
    return {"kind": "op", "op_idx": op_idx, "op_name": name, "args": list(args)}


def _pred(pred_idx: int, name: str, *args: dict) -> dict:
    return {"kind": "pred", "pred_idx": pred_idx, "pred_name": name, "args": list(args)}


class BoundedDeduceEngineTests(unittest.TestCase):
    def test_sublists_len_le_exact_cardinality(self):
        items = ["a", "b", "c", "d"]
        subs = deduce.sublists_len_le(items, 2)
        # C(4,0) + C(4,1) + C(4,2) = 1 + 4 + 6 = 11
        self.assertEqual(len(subs), 11)
        self.assertEqual(subs[0], [])
        self.assertIn(["a", "d"], subs)
        self.assertTrue(all(len(s) <= 2 for s in subs))

    def test_schematic_lip_comp_derives_multi_step_chain_to_measurable(self):
        rules = deduce.default_sig0_schematic_rules()
        # Lip(L1, f), Lip(L2, g) |- Measurable(compXYZ(g, f))
        # Derived automatically by chaining ruleLipComp -> ruleLipContGF -> ruleContMeasGF!
        f, g, L1, L2 = _var(0), _var(1), _var(3), _var(4)
        lip_f = _pred(3, "LipschitzXY", L1, f)
        lip_g = _pred(4, "LipschitzYZ", L2, g)
        meas_gf = _pred(8, "MeasurableXZ", _op(2, "compXYZ", g, f))

        full_structs = {
            "TopologicalSpace[X]", "TopologicalSpace[Y]", "TopologicalSpace[Z]",
            "PseudoEMetricSpace[X]", "PseudoEMetricSpace[Y]", "PseudoEMetricSpace[Z]",
            "MeasurableSpace[X]", "MeasurableSpace[Y]", "MeasurableSpace[Z]",
            "BorelSpace[X]", "BorelSpace[Y]", "BorelSpace[Z]",
        }
        res = deduce.search_derivation([lip_f, lip_g], meas_gf, full_structs, rules, deduce.SearchBudget())
        self.assertEqual(res.status, "proved-candidate")
        self.assertEqual(res.tier, "tier2-substantive")
        self.assertFalse(res.vacuous_bot_elim)
        self.assertIn("ruleLipComp", res.used_rules)
        self.assertIn("ruleContMeasGF", res.used_rules)
        self.assertGreater(res.steps_used, 0)

    def test_tier1_deriv_shapes_match_lean_checkderiv(self):
        # Verify notElim uses (dNot, dP) and iffIntro uses direct (dLR, dRL) matching CheckDeriv.lean
        f = _var(0)
        p = _pred(0, "ContinuousXY", f)
        not_p = {"kind": "not", "arg": p}
        res_not = deduce.search_derivation([p, not_p], {"kind": "bot"}, set(), [], deduce.SearchBudget())
        self.assertEqual(res_not.status, "proved-candidate")
        self.assertEqual(res_not.deriv["kind"], "notElim")
        self.assertEqual(res_not.deriv["dNot"], {"kind": "hyp", "idx": 1})
        self.assertEqual(res_not.deriv["dP"], {"kind": "hyp", "idx": 0})
        res_iff = deduce.search_derivation([], {"kind": "iff", "lhs": p, "rhs": p}, set(), [], deduce.SearchBudget())
        self.assertEqual(res_iff.status, "proved-candidate")
        self.assertEqual(res_iff.deriv["kind"], "iffIntro")
        self.assertEqual(res_iff.deriv["dLR"], {"kind": "hyp", "idx": 0})
        self.assertEqual(res_iff.deriv["dRL"], {"kind": "hyp", "idx": 0})

    def test_schematic_rule_works_on_swapped_and_arbitrary_terms_and_depth_3(self):
        # Single schematic ruleLipComp_self on X->X derives depth-3 Lipschitz chain f3 ∘ (f2 ∘ f1)
        m_f = {"kind": "meta", "name": "f"}
        m_g = {"kind": "meta", "name": "g"}
        m_L1 = {"kind": "meta", "name": "L1"}
        m_L2 = {"kind": "meta", "name": "L2"}
        lip_endo = deduce.SchematicRule(
            rule_id="ruleLipCompEndo",
            rule_idx=0,
            req_structs=("metric[X]",),
            premises=(
                _pred(3, "Lip", m_L1, m_f),
                _pred(3, "Lip", m_L2, m_g),
            ),
            conclusion=_pred(
                3, "Lip",
                _op(3, "mul", m_L2, m_L1),
                _op(2, "comp", m_g, m_f),
            ),
            meta_vars=("L1", "L2", "f", "g"),
        )
        f1, f2, f3 = _var(0), _var(1), _var(2)
        L1, L2, L3 = _var(3), _var(4), _var(5)
        prems = [_pred(3, "Lip", L1, f1), _pred(3, "Lip", L2, f2), _pred(3, "Lip", L3, f3)]
        goal = _pred(
            3, "Lip",
            _op(3, "mul", L3, _op(3, "mul", L2, L1)),
            _op(2, "comp", f3, _op(2, "comp", f2, f1)),
        )
        res = deduce.search_derivation(prems, goal, {"metric[X]"}, [lip_endo], deduce.SearchBudget())
        self.assertEqual(res.status, "proved-candidate")
        self.assertEqual(res.used_rules, ["ruleLipCompEndo"])
        self.assertEqual(res.deriv["kind"], "ruleApp")

    def test_structural_isolation_blocks_borel_rule_in_metric_only_context(self):
        rules = deduce.default_sig0_schematic_rules()
        f, L1 = _var(0), _var(3)
        lip_f = _pred(3, "LipschitzXY", L1, f)
        meas_f = _pred(6, "MeasurableXY", f)
        # In ctx_metric (no measurable / no borel!), Lip(f) |- Measurable(f) MUST remain unresolved
        metric_only = {"TopologicalSpace[X]", "TopologicalSpace[Y]", "PseudoEMetricSpace[X]", "PseudoEMetricSpace[Y]"}
        res = deduce.search_derivation([lip_f], meas_f, metric_only, rules, deduce.SearchBudget(max_steps=64))
        self.assertEqual(res.status, "unresolved")
        self.assertGreater(res.steps_used, 0)

    def test_vacuous_bot_elim_excluded_from_horn_closure_and_minimality(self):
        rules = deduce.default_sig0_schematic_rules()
        f, L1 = _var(0), _var(3)
        pool = [
            {"id": "p_bot", "ast": {"kind": "bot"}},
            {"id": "p_lip_f", "ast": _pred(3, "LipschitzXY", L1, f)},
            {"id": "p_cont_f", "ast": _pred(0, "ContinuousXY", f)},
        ]
        report = deduce.explore_context(
            ctx_id="ctx_metric",
            active_structs=["TopologicalSpace[X]", "TopologicalSpace[Y]", "PseudoEMetricSpace[X]", "PseudoEMetricSpace[Y]"],
            prop_pool=pool,
            rules=rules,
            max_premises_m=1,
            budget=deduce.SearchBudget(max_steps=64),
        )
        by_pair = {(tuple(c["premise_ids"]), c["conclusion_id"]): c for c in report["candidates"]}
        # bot |- cont_f is proved via botElim -> MUST NOT be marked subset-minimal candidate
        bot_seq = by_pair[(("p_bot",), "p_cont_f")]
        self.assertEqual(bot_seq["status"], "proved-candidate")
        self.assertTrue(bot_seq["vacuous_bot_elim"])
        self.assertFalse(bot_seq["currently_subset_minimal_candidate"])
        # lip_f |- cont_f is substantive & minimal
        lip_seq = by_pair[(("p_lip_f",), "p_cont_f")]
        self.assertEqual(lip_seq["status"], "proved-candidate")
        self.assertEqual(lip_seq["tier"], "tier2-substantive")
        self.assertTrue(lip_seq["currently_subset_minimal_candidate"])
        # Horn closure from p_bot does NOT explode to p_cont_f
        cl = deduce.compute_nonvacuous_horn_closure(["p_bot"], report["candidates"], "ctx_metric")
        self.assertEqual(cl, ["p_bot"])


def _native_prop(
    min_ctx: str,
    canon: str,
    pretty: str,
    head: str,
    template: str | None = None,
    req_typeclasses: list[str] | None = None,
    tags: list[str] | None = None,
) -> dict:
    digest = hashlib.sha256(canon.encode("utf-8")).hexdigest()
    return {
        "id": f"prop:sig_native_ml:{min_ctx}:{digest}",
        "min_signature_id": "sig_native_ml",
        "min_context_id": min_ctx,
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


def _assert_zero_python_tcb(test_case: unittest.TestCase, obj: object, path: str = "$") -> None:
    """Recursively verify `deduce.py` output NEVER stamps certified_by_lean=True or axioms."""
    if isinstance(obj, dict):
        if "certified_by_lean" in obj:
            test_case.assertFalse(
                obj["certified_by_lean"],
                f"Zero-Python-TCB violation: certified_by_lean=True at {path}",
            )
        test_case.assertNotIn(
            "axioms",
            obj,
            f"Zero-Python-TCB violation: axioms stamped by Python at {path}",
        )
        for k, v in obj.items():
            _assert_zero_python_tcb(test_case, v, f"{path}.{k}")
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            _assert_zero_python_tcb(test_case, v, f"{path}[{i}]")


def _sample_native_catalog() -> dict:
    p_lip = _native_prop(
        "ctx_ml_metric",
        "LipschitzWith L f",
        "Lipschitz(L, f)",
        head="LipschitzWith",
        template=None,
        req_typeclasses=["MetricSpace[X]"],
        tags=["T1"],
    )
    p_cont = _native_prop(
        "ctx_ml_metric",
        "Continuous f",
        "Continuous(f)",
        head="Continuous",
        template=None,
        req_typeclasses=["MetricSpace[X]"],
        tags=["T1"],
    )
    p_meas = _native_prop(
        "ctx_ml_borel_prob",
        "Measurable f",
        "Measurable(f)",
        head="Measurable",
        template=None,
        req_typeclasses=["MeasurableSpace[X]", "BorelSpace[X]"],
        tags=["T2"],
    )
    p_iid = _native_prop(
        "ctx_ml_borel_prob",
        "Sampling.IID s",
        "IID(s)",
        head="OpenTheory.Assumptions.Sampling.IID",
        template=None,
        req_typeclasses=["IsProbabilityMeasure[P]"],
        tags=["T2"],
    )
    p_gap = _native_prop(
        "ctx_ml_borel_prob",
        "genGap s <= eps",
        "GenGap(s) <= eps",
        head="OpenTheory.Regions.uniformDeviation_le",
        template="gen_gap_bound",
        req_typeclasses=["MeasurableSpace[X]", "BorelSpace[X]", "IsProbabilityMeasure[P]"],
        tags=["T3"],
    )
    return {
        "schema_version": "1.0",
        "extractor": "tools/generative/SpecializeSig.lean",
        "signature_id": "sig_native_ml",
        "contexts": [
            {
                "id": "ctx_ml_metric",
                "parent_ids": [],
                "active_structs": ["MetricSpace[X]"],
            },
            {
                "id": "ctx_ml_borel_prob",
                "parent_ids": ["ctx_ml_metric"],
                "active_structs": ["MetricSpace[X]", "MeasurableSpace[X]", "BorelSpace[X]", "IsProbabilityMeasure[P]"],
            },
        ],
        "claim_templates": [
            {"id": "gen_gap_bound", "observable": "genGap", "tags": ["T3"]},
        ],
        "propositions": [p_lip, p_cont, p_meas, p_iid, p_gap],
        "rules": [
            {
                "rule_id": "r_lip_cont",
                "lean_decl": "LipschitzWith.continuous",
                "context_id": "ctx_ml_metric",
                "req_typeclasses": ["MetricSpace[X]"],
                "premise_ids": [p_lip["id"]],
                "side_conditions": [],
                "conclusion_id": p_cont["id"],
                "tier": "tier2-substantive",
                "is_conditional": False,
                "axioms": ["propext"],
            },
            {
                "rule_id": "r_cont_meas",
                "lean_decl": "Continuous.measurable",
                "context_id": "ctx_ml_borel_prob",
                "req_typeclasses": ["MetricSpace[X]", "MeasurableSpace[X]", "BorelSpace[X]"],
                "premise_ids": [p_cont["id"]],
                "side_conditions": [],
                "conclusion_id": p_meas["id"],
                "tier": "tier2-substantive",
                "is_conditional": False,
                "axioms": ["propext"],
            },
            {
                "rule_id": "r_hoeffding_gap",
                "lean_decl": "OpenTheory.Regions.uniformDeviation_le",
                "context_id": "ctx_ml_borel_prob",
                "req_typeclasses": ["MeasurableSpace[X]", "BorelSpace[X]", "IsProbabilityMeasure[P]"],
                "premise_ids": [p_meas["id"], p_iid["id"]],
                "side_conditions": [p_meas["id"]],
                "conclusion_id": p_gap["id"],
                "tier": "tier2-substantive",
                "is_conditional": True,
                "axioms": ["Classical.choice", "Quot.sound", "propext"],
            },
            {
                "rule_id": "r_collapsed_bad",
                "lean_decl": "OpenTheory.Bogus.collapsedEdge",
                "context_id": "ctx_ml_borel_prob",
                "req_typeclasses": ["MetricSpace[X]"],
                "premise_ids": [p_lip["id"]],
                "side_conditions": ["untracked_hidden_side_cond"],
                "conclusion_id": p_gap["id"],
                "tier": "tier2-substantive",
                "is_conditional": True,
                "axioms": ["propext"],
            },
        ],
    }


class NativeGuardedLatticeTests(unittest.TestCase):
    def test_rule_admissibility_blocks_missing_typeclasses(self):
        rule = deduce.NativeRule(
            rule_id="r_cont_meas",
            lean_decl="Continuous.measurable",
            req_typeclasses=("MetricSpace[X]", "MeasurableSpace[X]", "BorelSpace[X]"),
            premise_ids=("p_cont",),
            side_conditions=(),
            conclusion_id="p_meas",
            tier="tier2-substantive",
        )
        ctx_metric = deduce.NativeContext(
            id="ctx_ml_metric",
            active_structs=frozenset({"MetricSpace[X]"}),
            parent_ids=(),
        )
        ctx_borel = deduce.NativeContext(
            id="ctx_ml_borel",
            active_structs=frozenset({"MetricSpace[X]", "MeasurableSpace[X]", "BorelSpace[X]"}),
            parent_ids=("ctx_ml_metric",),
        )
        self.assertFalse(deduce.rule_admissible_in_context(rule, ctx_metric))
        reason = deduce.rule_admissibility_reason(rule, ctx_metric)
        self.assertIsNotNone(reason)
        self.assertTrue(reason.startswith("missing_typeclasses:"))
        self.assertIn("BorelSpace[X]", reason)
        self.assertTrue(deduce.rule_admissible_in_context(rule, ctx_borel))

    def test_rule_admissibility_blocks_collapsed_side_conditions_and_empty_conditional(self):
        ctx = deduce.NativeContext(
            id="ctx_full_ml",
            active_structs=frozenset({"MeasurableSpace[X]", "IsProbabilityMeasure[P]"}),
        )
        # Collapsed side condition missing from premise_ids -> MUST be blocked (fixes B1)
        collapsed = deduce.NativeRule(
            rule_id="r_collapsed",
            lean_decl="OpenTheory.Regions.uniformDeviation_le",
            req_typeclasses=("MeasurableSpace[X]", "IsProbabilityMeasure[P]"),
            premise_ids=("p_iid",),
            side_conditions=("p_meas_loss",),
            conclusion_id="p_gap",
            tier="tier2-substantive",
            is_conditional=True,
        )
        self.assertFalse(deduce.rule_admissible_in_context(collapsed, ctx))
        self.assertIn("collapsed_side_conditions", deduce.rule_admissibility_reason(collapsed, ctx) or "")

        # Explicit side condition included in premise_ids -> admissible!
        explicit = deduce.NativeRule(
            rule_id="r_explicit",
            lean_decl="OpenTheory.Regions.uniformDeviation_le",
            req_typeclasses=("MeasurableSpace[X]", "IsProbabilityMeasure[P]"),
            premise_ids=("p_iid", "p_meas_loss"),
            side_conditions=("p_meas_loss",),
            conclusion_id="p_gap",
            tier="tier2-substantive",
            is_conditional=True,
        )
        self.assertTrue(deduce.rule_admissible_in_context(explicit, ctx))

        # Conditional rule with empty premise_ids -> blocked!
        empty_cond = deduce.NativeRule(
            rule_id="r_empty_cond",
            lean_decl="OpenTheory.SomeRule",
            req_typeclasses=(),
            premise_ids=(),
            side_conditions=(),
            conclusion_id="p_gap",
            tier="tier2-substantive",
            is_conditional=True,
        )
        self.assertFalse(deduce.rule_admissible_in_context(empty_cond, ctx))

        # Vacuous rule -> blocked!
        vacuous_rule = deduce.NativeRule(
            rule_id="r_vac",
            lean_decl="OpenTheory.Vac",
            req_typeclasses=(),
            premise_ids=("p_bot",),
            side_conditions=(),
            conclusion_id="p_gap",
            tier="tier1-logical",
            vacuous=True,
        )
        self.assertFalse(deduce.rule_admissible_in_context(vacuous_rule, ctx))

        # Whitespace-only side conditions are ignored cleanly
        blank_sc = deduce.NativeRule(
            rule_id="r_blank",
            lean_decl="LipschitzWith.continuous",
            req_typeclasses=("MeasurableSpace[X]",),
            premise_ids=("p_iid",),
            side_conditions=("", "   "),
            conclusion_id="p_gap",
            tier="tier2-substantive",
        )
        self.assertTrue(deduce.rule_admissible_in_context(blank_sc, ctx))

    def test_native_horn_closure_multi_step_chaining_and_provenance(self):
        cat = _sample_native_catalog()
        rules = [deduce.native_rule_from_dict(r) for r in cat["rules"]]
        props = {p["pretty"]: p["id"] for p in cat["propositions"]}
        ctx_metric = deduce.native_context_from_dict(cat["contexts"][0])
        ctx_borel = deduce.native_context_from_dict(cat["contexts"][1])

        # In ctx_ml_borel_prob: p_lip, p_iid -> p_cont -> p_meas -> p_gap (3-step chain!)
        res_full = deduce.native_horn_closure(
            rules, ctx_borel, [props["Lipschitz(L, f)"], props["IID(s)"]]
        )
        self.assertEqual(
            set(res_full.closure_prop_ids),
            {
                props["Lipschitz(L, f)"],
                props["IID(s)"],
                props["Continuous(f)"],
                props["Measurable(f)"],
                props["GenGap(s) <= eps"],
            },
        )
        prov_gap = res_full.provenance[props["GenGap(s) <= eps"]]
        self.assertEqual(prov_gap["rule_id"], "r_hoeffding_gap")
        self.assertEqual(prov_gap["lean_decl"], "OpenTheory.Regions.uniformDeviation_le")
        # Exact topological 3-step chain; collapsed rule r_collapsed_bad NEVER fired!
        step_ids = [st["rule_id"] for st in prov_gap["steps"]]
        self.assertEqual(step_ids, ["r_lip_cont", "r_cont_meas", "r_hoeffding_gap"])
        self.assertNotIn("r_collapsed_bad", prov_gap["used_rules"])
        self.assertEqual(
            prov_gap["req_typeclasses"],
            ["BorelSpace[X]", "IsProbabilityMeasure[P]", "MeasurableSpace[X]", "MetricSpace[X]"],
        )

        # In ctx_ml_metric (no BorelSpace/Prob): only r_lip_cont fires, NEVER r_cont_meas or r_hoeffding_gap
        res_metric = deduce.native_horn_closure(
            rules, ctx_metric, [props["Lipschitz(L, f)"], props["IID(s)"]]
        )
        self.assertIn(props["Continuous(f)"], res_metric.closure_prop_ids)
        self.assertNotIn(props["Measurable(f)"], res_metric.closure_prop_ids)
        self.assertNotIn(props["GenGap(s) <= eps"], res_metric.closure_prop_ids)

    def test_native_backward_chain_goal_directed_and_cycle_safe(self):
        ctx = deduce.NativeContext(id="ctx_ml", active_structs=frozenset({"MetricSpace[X]"}))
        # Add cyclic rules + 30 decoys + real 2-step path p_0 -> p_1 -> p_goal
        rules = [
            deduce.NativeRule("r_cyc_1", "OpenTheory.c1", ("MetricSpace[X]",), ("p_cyc_b",), (), "p_cyc_a"),
            deduce.NativeRule("r_cyc_2", "OpenTheory.c2", ("MetricSpace[X]",), ("p_cyc_a",), (), "p_cyc_b"),
        ]
        for i in range(30):
            rules.append(
                deduce.NativeRule(f"r_decoy_{i:02d}", f"OpenTheory.d{i}", ("MetricSpace[X]",), (f"d_in_{i}",), (), f"d_out_{i}")
            )
        rules.extend([
            deduce.NativeRule("r_step_1", "LipschitzWith.continuous", ("MetricSpace[X]",), ("p_0",), (), "p_1"),
            deduce.NativeRule("r_step_2", "Continuous.measurable", ("MetricSpace[X]",), ("p_1",), (), "p_goal"),
        ])

        # Tight budget exhausts forward chaining across decoys, yet backward chaining solves in 2 steps
        fw = deduce.native_horn_closure(rules, ctx, ["p_0"], max_steps=6)
        self.assertTrue(fw.budget_exhausted)
        self.assertNotIn("p_goal", fw.closure_prop_ids)

        bw = deduce.native_backward_chain(rules, ctx, ["p_0"], "p_goal", max_steps=6)
        self.assertTrue(bw.found)
        self.assertEqual([st["rule_id"] for st in bw.steps], ["r_step_1", "r_step_2"])
        self.assertEqual(bw.steps_used, 2)

        # Unreachable cyclic target terminates cleanly without looping
        bw_cyc = deduce.native_backward_chain(rules, ctx, ["p_0"], "p_cyc_a", max_steps=16)
        self.assertFalse(bw_cyc.found)

    def test_propose_native_derivations_zero_python_tcb_and_step_plan(self):
        cat = _sample_native_catalog()
        plan = deduce.propose_native_derivations(cat, max_premise_size=2, max_steps=128)

        # Strict 0% Python TCB: never certified_by_lean=True, never stamps axioms anywhere!
        self.assertFalse(plan["trusted"])
        self.assertFalse(plan["certified_by_lean"])
        self.assertEqual(plan["mode"], "native-lean-composition-plan")
        _assert_zero_python_tcb(self, plan)

        # Verify blocked collapsed rule was explicitly surfaced and never used
        borel_ctx = next(c for c in plan["contexts"] if c["context_id"] == "ctx_ml_borel_prob")
        blocked_ids = {b["rule_id"]: b["reason"] for b in borel_ctx["blocked_rules"]}
        self.assertIn("r_collapsed_bad", blocked_ids)
        self.assertIn("collapsed_side_conditions", blocked_ids["r_collapsed_bad"])

        # Find the 3-step proposal [Lipschitz, IID] |- GenGap
        props = {p["pretty"]: p["id"] for p in cat["propositions"]}
        target_prems = sorted([props["Lipschitz(L, f)"], props["IID(s)"]])
        matches = [
            p for p in plan["proposals"]
            if p["context_id"] == "ctx_ml_borel_prob"
            and p["premise_ids"] == target_prems
            and p["conclusion_id"] == props["GenGap(s) <= eps"]
        ]
        self.assertEqual(len(matches), 1)
        prop_plan = matches[0]
        self.assertEqual(prop_plan["proof_kind"], "native-composed")
        self.assertEqual(len(prop_plan["steps"]), 3)
        for st in prop_plan["steps"]:
            self.assertEqual(
                set(st.keys()),
                {"rule_id", "lean_decl", "premise_ids", "conclusion_id", "req_typeclasses"},
            )
        self.assertTrue(prop_plan["currently_subset_minimal_candidate"])

    def test_propose_native_derivations_exact_sublists_and_honest_search_budget(self):
        # 4 props in 1 context, max_premise_size=2 -> C(4,0)+C(4,1)+C(4,2)=11 subsets, 44 total, 28 non-reflexive
        p1 = _native_prop("ctx_s", "P1", "P1", "H1", req_typeclasses=["S"])
        p2 = _native_prop("ctx_s", "P2", "P2", "H2", req_typeclasses=["S"])
        p3 = _native_prop("ctx_s", "P3", "P3", "H3", req_typeclasses=["S"])
        p4 = _native_prop("ctx_s", "P4", "P4", "H4", req_typeclasses=["S"])
        cat = {
            "schema_version": "1.0",
            "extractor": "tools/generative/SpecializeSig.lean",
            "signature_id": "sig_native_ml",
            "contexts": [{"id": "ctx_s", "parent_ids": [], "active_structs": ["S"]}],
            "claim_templates": [],
            "propositions": [p1, p2, p3, p4],
            "rules": [
                {
                    "rule_id": "r12",
                    "lean_decl": "OpenTheory.r12",
                    "context_id": "ctx_s",
                    "req_typeclasses": ["S"],
                    "premise_ids": [p1["id"]],
                    "side_conditions": [],
                    "conclusion_id": p2["id"],
                    "tier": "tier2-substantive",
                    "is_conditional": False,
                },
            ],
        }
        plan = deduce.propose_native_derivations(cat, max_premise_size=2, max_steps=64)
        c_rep = plan["contexts"][0]
        self.assertEqual(c_rep["pool_size"], 4)
        self.assertEqual(c_rep["total_candidate_space"], 44)
        self.assertEqual(c_rep["investigated_non_reflexive"], 28)
        self.assertEqual(c_rep["uninvestigated_non_reflexive"], 0)
        self.assertEqual(c_rep["proved_candidates"] + c_rep["unresolved_candidates"], 28)

        # Subset-minimality: {p1} |- p2 is minimal; {p1, p3} |- p2 is NOT minimal
        by_key = {(tuple(p["premise_ids"]), p["conclusion_id"]): p for p in plan["proposals"]}
        self.assertTrue(by_key[((p1["id"],), p2["id"])]["currently_subset_minimal_candidate"])
        self.assertFalse(
            by_key[(tuple(sorted([p1["id"], p3["id"]])), p2["id"])]["currently_subset_minimal_candidate"]
        )

        # Moore-closure merges {p1} and {p1, p2} into one class with representative [p1]
        cl_p1 = deduce.native_closure_class_id("ctx_s", [p1["id"], p2["id"]])
        cls_by_id = {c["closure_class_id"]: c for c in c_rep["closure_classes"]}
        self.assertIn(cl_p1, cls_by_id)
        self.assertEqual(cls_by_id[cl_p1]["representative_prop_ids"], [p1["id"]])
        self.assertIn(sorted([p1["id"], p2["id"]]), cls_by_id[cl_p1]["member_premise_sets"])

        # Honest search_budget recorded on every unresolved candidate
        self.assertGreater(len(plan["unresolved"]), 0)
        for u in plan["unresolved"]:
            sb = u["search_budget"]
            self.assertEqual(sb["calculus_id"], "D_native_guarded_horn_v1")
            self.assertEqual(sb["max_premise_size"], 2)
            self.assertEqual(sb["max_steps"], 64)
            self.assertGreater(sb["steps_used"], 0)
            self.assertFalse(sb["budget_exhausted"])

    def test_propose_native_derivations_caps_honestly_as_uninvestigated(self):
        cat = _sample_native_catalog()
        plan = deduce.propose_native_derivations(
            cat, max_premise_size=2, max_steps=64, max_candidates_per_ctx=5
        )
        borel_ctx = next(c for c in plan["contexts"] if c["context_id"] == "ctx_ml_borel_prob")
        self.assertEqual(borel_ctx["investigated_non_reflexive"], 5)
        self.assertGreater(borel_ctx["uninvestigated_non_reflexive"], 0)

    def test_propose_native_derivations_cli_deterministic(self):
        cat = _sample_native_catalog()
        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            cat_path = td_path / "catalog.json"
            out1 = td_path / "proposals_1.json"
            out2 = td_path / "proposals_2.json"
            cat_path.write_text(json.dumps(cat, indent=2), encoding="utf-8")

            for out_p in (out1, out2):
                proc = subprocess.run(
                    [
                        sys.executable,
                        str(ROOT / "tools" / "generative" / "deduce.py"),
                        "--native-catalog",
                        str(cat_path),
                        "--out-proposals",
                        str(out_p),
                        "--max-premises",
                        "2",
                        "--max-steps",
                        "128",
                    ],
                    capture_output=True,
                    text=True,
                    check=True,
                )
                self.assertIn("[OK]", proc.stdout)

            txt1 = out1.read_text(encoding="utf-8")
            txt2 = out2.read_text(encoding="utf-8")
            self.assertEqual(txt1, txt2)
            parsed = json.loads(txt1)
            _assert_zero_python_tcb(self, parsed)
            self.assertGreater(len(parsed["proposals"]), 0)


class HybridNativeViewsAndGateTests(unittest.TestCase):
    """Tests for multi-signature (`sig0` + `sig_native_ml`) views and `check_generative.validate_graph`."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.known_decls = check_generative.check_lean_decls.declared_names()
        cls.base_graph = gen_fixtures._make_full_pr4_fixture(cls.known_decls)

    def _build_hybrid_graph(self) -> dict:
        """Build a valid hybrid `sig0` + `sig_native_ml` Lean-certified graph fixture."""
        g = copy.deepcopy(self.base_graph)
        real_decl = next(iter(sorted(d for d in self.known_decls if d.startswith("OpenTheory."))))
        g["contexts"].extend([
            {
                "id": "ctx_ml_base",
                "signature_id": "sig_native_ml",
                "parent_ids": [],
                "active_structs": ["MetricSpace[X]"],
                "scope": "core_general",
                "instance_name": None,
                "enum_counts": {},
                "tags": ["T1"],
            },
            {
                "id": "ctx_ml_iid_borel",
                "signature_id": "sig_native_ml",
                "parent_ids": ["ctx_ml_base"],
                "active_structs": [
                    "MetricSpace[X]",
                    "MeasurableSpace[X]",
                    "BorelSpace[X]",
                    "IsProbabilityMeasure[P]",
                ],
                "scope": "core_general",
                "instance_name": None,
                "enum_counts": {},
                "tags": ["T2"],
            },
        ])

        p_lip = _native_prop(
            "ctx_ml_base",
            "Native.Lipschitz L f",
            "NativeLipschitz(L, f)",
            head="LipschitzWith",
            template=None,
            req_typeclasses=["MetricSpace[X]"],
            tags=["T1"],
        )
        p_cont = _native_prop(
            "ctx_ml_base",
            "Native.Continuous f",
            "NativeContinuous(f)",
            head="OpenTheory.Continuous",
            template=None,
            req_typeclasses=["MetricSpace[X]"],
            tags=["T1"],
        )
        p_iid = _native_prop(
            "ctx_ml_iid_borel",
            "Native.Sampling.IID s",
            "NativeIID(s)",
            head="OpenTheory.Assumptions.Sampling.IID",
            template=None,
            req_typeclasses=["IsProbabilityMeasure[P]"],
            tags=["T2"],
        )
        p_gap = _native_prop(
            "ctx_ml_iid_borel",
            "Native.GenGap s <= eps",
            "NativeGenGap(s) <= eps",
            head="OpenTheory.Regions.uniformDeviation_le",
            template="gen_gap_bound",
            req_typeclasses=["MeasurableSpace[X]", "BorelSpace[X]", "IsProbabilityMeasure[P]"],
            tags=["T3", "T4"],
        )
        g["propositions"].extend([p_lip, p_cont, p_iid, p_gap])

        cls_empty = deduce.native_closure_class_id("ctx_ml_iid_borel", [])
        cls_lip = deduce.native_closure_class_id("ctx_ml_iid_borel", [p_lip["id"], p_cont["id"]])
        cls_lip_iid = deduce.native_closure_class_id(
            "ctx_ml_iid_borel", [p_lip["id"], p_cont["id"], p_iid["id"], p_gap["id"]]
        )

        g["assumption_sets"].extend([
            {
                "id": deduce.native_assumption_set_id("ctx_ml_iid_borel", []),
                "context_id": "ctx_ml_iid_borel",
                "prop_ids": [],
                "closure_prop_ids": [],
                "closure_class_id": cls_empty,
                "consistency_status": "witnessed",
                "consistency_lean": real_decl,
                "axioms": [],
                "certified_by_lean": True,
                "tags": ["T1"],
            },
            {
                "id": deduce.native_assumption_set_id("ctx_ml_iid_borel", [p_lip["id"]]),
                "context_id": "ctx_ml_iid_borel",
                "prop_ids": [p_lip["id"]],
                "closure_prop_ids": sorted([p_lip["id"], p_cont["id"]]),
                "closure_class_id": cls_lip,
                "consistency_status": "witnessed",
                "consistency_lean": real_decl,
                "axioms": [],
                "certified_by_lean": True,
                "tags": ["T1"],
            },
            {
                "id": deduce.native_assumption_set_id("ctx_ml_iid_borel", [p_lip["id"], p_iid["id"]]),
                "context_id": "ctx_ml_iid_borel",
                "prop_ids": sorted([p_lip["id"], p_iid["id"]]),
                "closure_prop_ids": sorted([p_lip["id"], p_cont["id"], p_iid["id"], p_gap["id"]]),
                "closure_class_id": cls_lip_iid,
                "consistency_status": "witnessed",
                "consistency_lean": real_decl,
                "axioms": [],
                "certified_by_lean": True,
                "tags": ["T2"],
            },
        ])

        all_tcs = [
            "BorelSpace[X]",
            "IsProbabilityMeasure[P]",
            "MeasurableSpace[X]",
            "MetricSpace[X]",
        ]
        g["sequents"].extend([
            {
                "id": "seq_native_direct_lip_cont",
                "signature_id": "sig_native_ml",
                "context_id": "ctx_ml_iid_borel",
                "assumption_set_id": deduce.native_assumption_set_id("ctx_ml_iid_borel", [p_lip["id"]]),
                "closure_class_id": cls_lip,
                "premise_ids": [p_lip["id"]],
                "conclusion_id": p_cont["id"],
                "distinct_non_defeq_prop_premise_count": 1,
                "req_typeclasses": ["MetricSpace[X]"],
                "req_structs": ["MetricSpace[X]"],
                "is_conditional": False,
                "status": "proved-nonvacuous",
                "tier": "tier2-substantive",
                "proof": {
                    "kind": "direct-lean",
                    "lean_decl": "LipschitzWith.continuous",
                    "nonvacuous_lean_decl": real_decl,
                    "nonvacuity_kernel_certified": True,
                    "rule_id": "r_lip_cont",
                    "used_sequent_ids": [],
                    "used_library_decls": ["LipschitzWith.continuous"],
                    "axioms": ["propext"],
                    "certified_by_lean": True,
                    "comparator_credited": False,
                },
                "counterexample": None,
                "currently_subset_minimal_in_R": True,
                "currently_weakest_class_in_R": True,
                "proved_subset_minimal": False,
                "tags": ["T1", "native"],
            },
            {
                "id": "seq_native_composed_gap",
                "signature_id": "sig_native_ml",
                "context_id": "ctx_ml_iid_borel",
                "assumption_set_id": deduce.native_assumption_set_id("ctx_ml_iid_borel", [p_lip["id"], p_iid["id"]]),
                "closure_class_id": cls_lip_iid,
                "premise_ids": sorted([p_lip["id"], p_iid["id"]]),
                "side_conditions": [p_iid["id"]],
                "conclusion_id": p_gap["id"],
                "distinct_non_defeq_prop_premise_count": 2,
                "req_typeclasses": all_tcs,
                "req_structs": all_tcs,
                "is_conditional": True,
                "status": "proved-nonvacuous",
                "tier": "tier2-substantive",
                "proof": {
                    "kind": "native-composed",
                    "lean_decl": None,
                    "nonvacuous_lean_decl": real_decl,
                    "nonvacuity_kernel_certified": True,
                    "rule_id": "native_compose_2",
                    "used_sequent_ids": ["seq_native_direct_lip_cont"],
                    "used_library_decls": [
                        "LipschitzWith.continuous",
                        "OpenTheory.Regions.uniformDeviation_le",
                    ],
                    "steps": [
                        {
                            "rule_id": "r_lip_cont",
                            "lean_decl": "LipschitzWith.continuous",
                            "premise_ids": [p_lip["id"]],
                            "conclusion_id": p_cont["id"],
                            "req_typeclasses": ["MetricSpace[X]"],
                        },
                        {
                            "rule_id": "r_hoeffding_gap",
                            "lean_decl": "OpenTheory.Regions.uniformDeviation_le",
                            "premise_ids": [p_cont["id"], p_iid["id"]],
                            "conclusion_id": p_gap["id"],
                            "req_typeclasses": ["BorelSpace[X]", "IsProbabilityMeasure[P]", "MeasurableSpace[X]"],
                        },
                    ],
                    "axioms": ["Classical.choice", "Quot.sound", "propext"],
                    "certified_by_lean": True,
                    "comparator_credited": False,
                },
                "counterexample": None,
                "currently_subset_minimal_in_R": True,
                "currently_weakest_class_in_R": True,
                "proved_subset_minimal": False,
                "tags": ["T2", "T3"],
            },
            {
                "id": "seq_native_unresolved_gap_from_lip",
                "signature_id": "sig_native_ml",
                "context_id": "ctx_ml_iid_borel",
                "assumption_set_id": deduce.native_assumption_set_id("ctx_ml_iid_borel", [p_lip["id"]]),
                "closure_class_id": cls_lip,
                "premise_ids": [p_lip["id"]],
                "conclusion_id": p_gap["id"],
                "distinct_non_defeq_prop_premise_count": 1,
                "req_typeclasses": all_tcs,
                "status": "unresolved",
                "tier": "none",
                "proof": {"certified_by_lean": False},
                "counterexample": None,
                "search_budget": {
                    "calculus_id": "D_native_guarded_horn_v1",
                    "max_premise_size": 2,
                    "max_steps": 128,
                    "steps_used": 6,
                },
                "currently_subset_minimal_in_R": False,
                "currently_weakest_class_in_R": False,
                "proved_subset_minimal": False,
                "tags": ["T4"],
            },
        ])

        for cid in (cls_empty, cls_lip, cls_lip_iid):
            g["bridge_regions"].append({
                "closure_class_id": cid,
                "access_model": "samples",
                "distance_metric": "unspecified",
                "bridge_status": "bridge-open",
                "axioms": [],
                "certified_by_lean": False,
                "tags": ["T2"],
            })

        # Recompute frontiers, frontier_grid, and work queues cleanly for the extended fixture
        classes_by_id, _ = view_proj.compute_hasse_by_context(g)
        props_by_id = {p["id"]: p for p in g["propositions"]}
        frontiers = deduce.compute_frontiers(classes_by_id, g["sequents"], props_by_id)
        for f in frontiers:
            f["certified_by_lean"] = True
        fgrid = deduce.compute_frontier_grid(classes_by_id, frontiers, g["sequents"], props_by_id)
        for c in fgrid:
            c["certified_by_lean"] = True
        g["frontiers"] = frontiers
        g["frontier_grid"] = fgrid
        g["missing_minimality_queue"] = deduce.compute_missing_minimality_queue(
            g["sequents"], props_by_id, assumption_sets=g["assumption_sets"]
        )
        g["missing_witness_queue"] = deduce.compute_missing_witness_queue(g["sequents"])
        return g

    def test_views_conclusion_head_native_template_and_head_and_m1(self):
        self.assertEqual(
            view_proj.conclusion_head({"ast": {"kind": "native", "template": "gen_gap_bound", "head": "Foo"}}),
            "template:gen_gap_bound",
        )
        self.assertEqual(
            view_proj.conclusion_head({"ast": {"kind": "native", "template": None, "head": "OpenTheory.LipschitzWith"}}),
            "native:OpenTheory.LipschitzWith",
        )
        self.assertEqual(
            view_proj.conclusion_head({"ast": {"kind": "native", "template": "", "head": "OpenTheory.Continuous"}}),
            "native:OpenTheory.Continuous",
        )
        self.assertEqual(
            view_proj.conclusion_head({"ast": {"kind": "pred", "pred_name": "ContinuousXY"}}),
            "pred:ContinuousXY",
        )
        self.assertEqual(
            view_proj.conclusion_head({"ast": {"kind": "eq", "ty": "Nat"}}),
            "eq:Nat",
        )
        self.assertEqual(
            view_proj.conclusion_head({"ast": {"kind": "all", "ty": "X"}}),
            "all:X",
        )

    def test_views_hybrid_multi_signature_single_occurrence_and_hyperedges(self):
        g = self._build_hybrid_graph()
        projected = view_proj.project_all(g, strip_tags=False)

        atm = projected["assumptions-treemap.json"]
        ttm = projected["theorems-treemap.json"]
        dag = projected["assumption-lattice-dag.json"]
        pdag = projected["proof-dag.json"]

        self.assertIn("sig0 + sig_native_ml", atm["root"]["label"])
        self.assertIn("sig0 + sig_native_ml", ttm["root"]["label"])

        cids = check_generative.collect_ids_by_kind(atm["root"], "closure_class")
        self.assertEqual(len(cids), len(set(cids)))
        self.assertEqual(len(cids), atm["total_closure_classes"])

        lids = check_generative.collect_ids_by_kind(ttm["root"], "sequent_leaf")
        self.assertEqual(len(lids), len(set(lids)))
        self.assertEqual(len(lids), len(g["sequents"]))

        head_ids = check_generative.collect_ids_by_kind(ttm["root"], "conclusion_head")
        self.assertTrue(any(h.endswith(":template:gen_gap_bound") for h in head_ids))
        self.assertTrue(any(h.endswith(":native:OpenTheory.Continuous") for h in head_ids))

        # Guarded hyperedge export preserves req_typeclasses, req_structs, and is_conditional
        edges_by_seq = {e["sequent_id"]: e for e in dag["guarded_hyperedges"]}
        native_edge = edges_by_seq["seq_native_composed_gap"]
        self.assertIn("BorelSpace[X]", native_edge["req_typeclasses"])
        self.assertIn("IsProbabilityMeasure[P]", native_edge["req_structs"])
        self.assertTrue(native_edge["is_conditional"])

        # Proof DAG preserves native-composed kind and steps
        pnodes = {n["sequent_id"]: n for n in pdag["nodes"]}
        self.assertEqual(pnodes["seq_native_composed_gap"]["proof_kind"], "native-composed")
        self.assertEqual(len(pnodes["seq_native_composed_gap"]["steps"]), 2)

    def test_views_hybrid_100_percent_tag_stripping_invariance(self):
        g = self._build_hybrid_graph()
        v_raw = view_proj.project_all(g, strip_tags=False)
        v_stripped = view_proj.project_all(g, strip_tags=True)

        for fname in v_raw:
            if fname == "theorems-treemap.json":
                self.assertEqual(
                    check_generative.structural_skeleton(v_raw[fname]["root"]),
                    check_generative.structural_skeleton(v_stripped[fname]["root"]),
                )
                self.assertEqual(
                    check_generative.count_nodes_by_kind(v_raw[fname]["root"]),
                    check_generative.count_nodes_by_kind(v_stripped[fname]["root"]),
                )
            else:
                self.assertEqual(v_raw[fname], v_stripped[fname], f"Tag stripping altered {fname}")

    def test_views_deterministic_cli_roundtrip_all_17_views(self):
        g = self._build_hybrid_graph()
        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            g_path = td_path / "graph.json"
            out1 = td_path / "views_1"
            out2 = td_path / "views_2"
            g_path.write_text(json.dumps(g, indent=2), encoding="utf-8")
            view_proj.write_views(g_path, out1)
            view_proj.write_views(g_path, out2)
            for fname in check_generative.REQUIRED_VIEWS:
                t1 = (out1 / fname).read_text(encoding="utf-8")
                t2 = (out2 / fname).read_text(encoding="utf-8")
                self.assertEqual(t1, t2, f"Non-deterministic view output on {fname}")

    def test_check_generative_accepts_valid_hybrid_m1_plus_native_graph(self):
        g = self._build_hybrid_graph()
        errors, summary = check_generative.validate_graph(g, known_lean_decls=self.known_decls)
        self.assertEqual(errors, [])
        self.assertEqual(summary["contexts"], len(g["contexts"]))
        self.assertEqual(summary["leaves"], len(g["sequents"]))

    def test_check_generative_rejects_uncertified_and_malformed_native_composed_proofs(self):
        # 1. Uncertified native-composed proof
        g1 = self._build_hybrid_graph()
        s1 = next(s for s in g1["sequents"] if s["id"] == "seq_native_composed_gap")
        s1["proof"]["certified_by_lean"] = False
        errs1, _ = check_generative.validate_graph(g1, known_lean_decls=self.known_decls)
        self.assertTrue(any("certified_by_lean=true" in e for e in errs1))

        # 2. Invalid proof.kind
        g2 = self._build_hybrid_graph()
        s2 = next(s for s in g2["sequents"] if s["id"] == "seq_native_composed_gap")
        s2["proof"]["kind"] = "python-heuristic"
        errs2, _ = check_generative.validate_graph(g2, known_lean_decls=self.known_decls)
        self.assertTrue(any("proof.kind" in e for e in errs2))

        # 3. Empty steps[] in native-composed proof
        g3 = self._build_hybrid_graph()
        s3 = next(s for s in g3["sequents"] if s["id"] == "seq_native_composed_gap")
        s3["proof"]["steps"] = []
        errs3, _ = check_generative.validate_graph(g3, known_lean_decls=self.known_decls)
        self.assertTrue(any("non-empty steps[]" in e for e in errs3))

    def test_check_generative_rejects_forged_native_step_decl_and_bad_axioms(self):
        # 1. External step decl not in used_library_decls or known_lean_decls
        g1 = self._build_hybrid_graph()
        s1 = next(s for s in g1["sequents"] if s["id"] == "seq_native_composed_gap")
        s1["proof"]["steps"][0]["lean_decl"] = "Mathlib.Fake.nonexistentTheorem"
        errs1, _ = check_generative.validate_graph(g1, known_lean_decls=self.known_decls)
        self.assertTrue(any("not in used_library_decls or known_lean_decls" in e for e in errs1))

        # 2. Forged OpenTheory.* step decl rejected even if injected into used_library_decls
        g2 = self._build_hybrid_graph()
        s2 = next(s for s in g2["sequents"] if s["id"] == "seq_native_composed_gap")
        s2["proof"]["steps"][1]["lean_decl"] = "OpenTheory.Fake.forgedTheorem"
        s2["proof"]["used_library_decls"].append("OpenTheory.Fake.forgedTheorem")
        errs2, _ = check_generative.validate_graph(g2, known_lean_decls=self.known_decls)
        self.assertTrue(any("not found in formal/core/" in e for e in errs2))

        # 3. Unauthorized sorryAx axiom on native-composed proof
        g3 = self._build_hybrid_graph()
        s3 = next(s for s in g3["sequents"] if s["id"] == "seq_native_composed_gap")
        s3["proof"]["axioms"].append("sorryAx")
        errs3, _ = check_generative.validate_graph(g3, known_lean_decls=self.known_decls)
        self.assertTrue(any("sorryAx" in e for e in errs3))

    def test_check_generative_rejects_hidden_typeclass_and_side_condition_drops(self):
        # 1. Hidden typeclass drop on is_conditional=True sequent
        g1 = self._build_hybrid_graph()
        s1 = next(s for s in g1["sequents"] if s["id"] == "seq_native_composed_gap")
        s1["req_typeclasses"] = ["MetricSpace[X]"]
        s1["req_structs"] = ["MetricSpace[X]"]
        errs1, _ = check_generative.validate_graph(g1, known_lean_decls=self.known_decls)
        self.assertTrue(any("BorelSpace[X]" in e for e in errs1))

        # 2. Step requiring typeclass not active in context
        g2 = self._build_hybrid_graph()
        s2 = next(s for s in g2["sequents"] if s["id"] == "seq_native_composed_gap")
        s2["proof"]["steps"][0]["req_typeclasses"].append("QuantumOracle[X]")
        s2["req_typeclasses"].append("QuantumOracle[X]")
        s2["req_structs"].append("QuantumOracle[X]")
        errs2, _ = check_generative.validate_graph(g2, known_lean_decls=self.known_decls)
        self.assertTrue(any("QuantumOracle[X]" in e and "not active in context" in e for e in errs2))

        # 3. Collapsed side condition missing from premise_ids on is_conditional=True
        g3 = self._build_hybrid_graph()
        s3 = next(s for s in g3["sequents"] if s["id"] == "seq_native_composed_gap")
        s3["side_conditions"].append("untracked_meas_condition")
        errs3, _ = check_generative.validate_graph(g3, known_lean_decls=self.known_decls)
        self.assertTrue(any("collapsed side_conditions" in e for e in errs3))

        # 4. Native proposition whose ast.req_typeclasses exceeds min_context_id.active_structs
        g4 = self._build_hybrid_graph()
        p_native = next(p for p in g4["propositions"] if p["min_signature_id"] == "sig_native_ml")
        p_native["ast"]["req_typeclasses"].append("NonexistentStruct[X]")
        errs4, _ = check_generative.validate_graph(g4, known_lean_decls=self.known_decls)
        self.assertTrue(any("NonexistentStruct[X]" in e for e in errs4))


class FrontierSharpBracketsDagTests(unittest.TestCase):
    """Tests for strict req_typeclasses isolation, Top-Down Frontier Compression,
    Multi-Polarity Frontier Grid, [L_R, U_R] Sharp Brackets, Multi-Premise DAG Recipes,
    and 3-View Audit Toggle."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.known_decls = check_generative.check_lean_decls.declared_names()
        cls.base_graph = gen_fixtures._make_full_pr4_fixture(cls.known_decls)

    def test_strict_req_typeclasses_isolation_blocks_prop_and_rule_leakage(self):
        p_bare = _native_prop("ctx_bare_ml", "BarePred f", "BarePred(f)", head="BarePred", req_typeclasses=[])
        p_metric = _native_prop(
            "ctx_metric_ml", "Lip L f", "Lip(L, f)", head="LipschitzWith", req_typeclasses=["MetricSpace[X]"]
        )
        p_borel = _native_prop(
            "ctx_borel_ml",
            "Meas f",
            "Meas(f)",
            head="Measurable",
            req_typeclasses=["MetricSpace[X]", "BorelSpace[X]"],
        )
        cat = {
            "schema_version": "1.0",
            "extractor": "tools/generative/SpecializeSig.lean",
            "signature_id": "sig_native_ml",
            "contexts": [
                {"id": "ctx_bare_ml", "parent_ids": [], "active_structs": []},
                {"id": "ctx_metric_ml", "parent_ids": ["ctx_bare_ml"], "active_structs": ["MetricSpace[X]"]},
                {
                    "id": "ctx_borel_ml",
                    "parent_ids": ["ctx_metric_ml"],
                    "active_structs": ["MetricSpace[X]", "BorelSpace[X]"],
                },
            ],
            "propositions": [p_bare, p_metric, p_borel],
            "rules": [
                # Deliberately omits req_typeclasses on the rule itself; must STILL be blocked
                # in ctx_bare_ml and ctx_metric_ml because conclusion p_borel requires BorelSpace[X]!
                {
                    "rule_id": "r_leaky_no_rule_tc",
                    "lean_decl": "OpenTheory.LeakyRule",
                    "context_id": "ctx_bare_ml",
                    "req_typeclasses": [],
                    "premise_ids": [p_bare["id"]],
                    "side_conditions": [],
                    "conclusion_id": p_borel["id"],
                    "tier": "tier2-substantive",
                    "is_conditional": False,
                },
                {
                    "rule_id": "r_bare_to_metric",
                    "lean_decl": "OpenTheory.BareToMetric",
                    "context_id": "ctx_metric_ml",
                    "req_typeclasses": ["MetricSpace[X]"],
                    "premise_ids": [p_bare["id"]],
                    "side_conditions": [],
                    "conclusion_id": p_metric["id"],
                    "tier": "tier2-substantive",
                    "is_conditional": False,
                },
            ],
        }
        plan = deduce.propose_native_derivations(cat, max_premise_size=2, max_steps=64)
        _assert_zero_python_tcb(self, plan)

        ctx_by_id = {c["context_id"]: c for c in plan["contexts"]}
        # ctx_bare_ml must only contain p_bare (never p_metric or p_borel)
        self.assertEqual(ctx_by_id["ctx_bare_ml"]["pool_size"], 1)
        bare_blocked = {b["rule_id"]: b["reason"] for b in ctx_by_id["ctx_bare_ml"]["blocked_rules"]}
        self.assertIn("r_leaky_no_rule_tc", bare_blocked)
        self.assertIn("missing_prop_typeclasses", bare_blocked["r_leaky_no_rule_tc"])
        for cc in ctx_by_id["ctx_bare_ml"]["closure_classes"]:
            self.assertNotIn(p_metric["id"], cc["closure_prop_ids"])
            self.assertNotIn(p_borel["id"], cc["closure_prop_ids"])

        # ctx_metric_ml admits p_bare and p_metric, NEVER p_borel
        self.assertEqual(ctx_by_id["ctx_metric_ml"]["pool_size"], 2)
        metric_blocked = {b["rule_id"]: b["reason"] for b in ctx_by_id["ctx_metric_ml"]["blocked_rules"]}
        self.assertIn("r_leaky_no_rule_tc", metric_blocked)
        self.assertIn("BorelSpace[X]", metric_blocked["r_leaky_no_rule_tc"])
        for cc in ctx_by_id["ctx_metric_ml"]["closure_classes"]:
            self.assertNotIn(p_borel["id"], cc["closure_prop_ids"])

        # ctx_borel_ml has all 3 propositions and both rules admissible
        self.assertEqual(ctx_by_id["ctx_borel_ml"]["pool_size"], 3)
        self.assertEqual(ctx_by_id["ctx_borel_ml"]["admissible_rule_count"], 2)

    def test_compute_frontiers_ceiling_floor_open_and_vacuity_exclusion(self):
        props = {
            "p_a": _native_prop("ctx_f", "A", "A", head="A"),
            "p_b": _native_prop("ctx_f", "B", "B", head="B"),
            "p_c": _native_prop("ctx_f", "C", "C", head="C"),
            "p_bot": {"id": "p_bot", "ast": {"kind": "bot"}, "pretty": "⊥"},
            "p_goal": _native_prop("ctx_f", "Goal", "Goal", head="Goal", template="gen_gap"),
        }
        classes = {
            "cls_0": {
                "closure_class_id": "cls_0",
                "context_id": "ctx_f",
                "closure_prop_ids": [],
                "representative_prop_ids": [],
                "consistency_status": "witnessed",
            },
            "cls_a": {
                "closure_class_id": "cls_a",
                "context_id": "ctx_f",
                "closure_prop_ids": ["p_a"],
                "representative_prop_ids": ["p_a"],
                "consistency_status": "witnessed",
            },
            "cls_b": {
                "closure_class_id": "cls_b",
                "context_id": "ctx_f",
                "closure_prop_ids": ["p_b"],
                "representative_prop_ids": ["p_b"],
                "consistency_status": "witnessed",
            },
            "cls_ab": {
                "closure_class_id": "cls_ab",
                "context_id": "ctx_f",
                "closure_prop_ids": ["p_a", "p_b", "p_goal"],
                "representative_prop_ids": ["p_a", "p_b"],
                "consistency_status": "witnessed",
            },
            "cls_abc": {
                "closure_class_id": "cls_abc",
                "context_id": "ctx_f",
                "closure_prop_ids": ["p_a", "p_b", "p_c", "p_goal"],
                "representative_prop_ids": ["p_a", "p_b", "p_c"],
                "consistency_status": "witnessed",
            },
            "cls_bot": {
                "closure_class_id": "cls_bot",
                "context_id": "ctx_f",
                "closure_prop_ids": ["p_bot"],
                "representative_prop_ids": ["p_bot"],
                "consistency_status": "refuted-inconsistent",
            },
        }
        sequents = [
            {
                "id": "s_dis_0",
                "context_id": "ctx_f",
                "closure_class_id": "cls_0",
                "premise_ids": [],
                "conclusion_id": "p_goal",
                "status": "disproved",
                "tier": "none",
            },
            {
                "id": "s_dis_a",
                "context_id": "ctx_f",
                "closure_class_id": "cls_a",
                "premise_ids": ["p_a"],
                "conclusion_id": "p_goal",
                "status": "disproved",
                "tier": "none",
            },
            {
                "id": "s_open_b",
                "context_id": "ctx_f",
                "closure_class_id": "cls_b",
                "premise_ids": ["p_b"],
                "conclusion_id": "p_goal",
                "status": "unresolved",
                "tier": "none",
            },
            {
                "id": "s_proved_ab",
                "context_id": "ctx_f",
                "closure_class_id": "cls_ab",
                "premise_ids": ["p_a", "p_b"],
                "conclusion_id": "p_goal",
                "status": "proved-nonvacuous",
                "tier": "tier2-substantive",
            },
            {
                "id": "s_proved_abc",
                "context_id": "ctx_f",
                "closure_class_id": "cls_abc",
                "premise_ids": ["p_a", "p_b", "p_c"],
                "conclusion_id": "p_goal",
                "status": "proved-nonvacuous",
                "tier": "tier2-substantive",
            },
            {
                "id": "s_vac_bot",
                "context_id": "ctx_f",
                "closure_class_id": "cls_bot",
                "premise_ids": ["p_bot"],
                "conclusion_id": "p_goal",
                "status": "proved-vacuous",
                "tier": "tier1-logical",
            },
        ]

        frontiers = deduce.compute_frontiers(classes, sequents, props)
        _assert_zero_python_tcb(self, frontiers)
        self.assertEqual(len(frontiers), 1)
        f = frontiers[0]
        # Weakest proved class is cls_ab; cls_abc is compressed into inherited_true!
        self.assertEqual(f["true_ceiling"], ["cls_ab"])
        self.assertEqual([x["closure_class_id"] for x in f["inherited_true"]], ["cls_abc"])
        self.assertEqual(f["inherited_true"][0]["covered_by_ceiling_ids"], ["cls_ab"])
        # Strongest disproved class is cls_a; cls_0 is compressed into inherited_false!
        self.assertEqual(f["false_floor"], ["cls_a"])
        self.assertEqual([x["closure_class_id"] for x in f["inherited_false"]], ["cls_0"])
        self.assertEqual(f["inherited_false"][0]["refuted_by_floor_ids"], ["cls_a"])
        # cls_b is the exact open boundary; cls_bot is vacuous & never in true_ceiling!
        self.assertEqual(f["open_frontier"], ["cls_b"])
        self.assertEqual(f["vacuous_classes"], ["cls_bot"])
        self.assertNotIn("cls_bot", f["true_ceiling"])

    def test_compute_sharp_brackets_monotonic_propagation_and_all_five_statuses(self):
        props = {
            "p_r_up": {
                "id": "p_r_up",
                "ast": {"kind": "native", "template": "risk_upper", "head": "RiskUp"},
                "pretty": "Risk ≤ O(1/sqrt(n))",
            },
            "p_r_lo": {
                "id": "p_r_lo",
                "ast": {"kind": "native", "template": "minimax_lower", "head": "RiskLo"},
                "pretty": "Minimax risk ≥ Ω(1/n)",
            },
            "p_s_up": {
                "id": "p_s_up",
                "ast": {"kind": "native", "template": "gen_gap", "head": "SampleUp"},
                "pretty": "Sample upper O(p log p)",
            },
            "p_s_lo": {
                "id": "p_s_lo",
                "ast": {"kind": "native", "template": "gen_gap_lower", "head": "SampleLo"},
                "pretty": "Sample lower Ω(p log p)",
            },
            "p_open": {
                "id": "p_open",
                "ast": {"kind": "native", "template": "opt_error", "head": "Grokking"},
                "pretty": "Grokking transition open",
            },
        }
        classes = {
            "c0": {"closure_class_id": "c0", "context_id": "ctx_b", "closure_prop_ids": [], "consistency_status": "witnessed"},
            "c1": {"closure_class_id": "c1", "context_id": "ctx_b", "closure_prop_ids": ["a"], "consistency_status": "witnessed"},
            "c2": {"closure_class_id": "c2", "context_id": "ctx_b", "closure_prop_ids": ["a", "b"], "consistency_status": "witnessed"},
            "c3": {"closure_class_id": "c3", "context_id": "ctx_b", "closure_prop_ids": ["a", "b", "c"], "consistency_status": "witnessed"},
        }
        sequents = [
            # observable:risk -> upper on c1 (propagates DOWN to c2, c3); lower on c2 (propagates UP to c1, c0)
            {
                "id": "s_risk_up",
                "context_id": "ctx_b",
                "closure_class_id": "c1",
                "premise_ids": ["a"],
                "conclusion_id": "p_r_up",
                "status": "proved-nonvacuous",
                "tier": "tier2-substantive",
                "rate_order": "1/sqrt(n)",
            },
            {
                "id": "s_risk_lo",
                "context_id": "ctx_b",
                "closure_class_id": "c2",
                "premise_ids": ["a", "b"],
                "conclusion_id": "p_r_lo",
                "status": "proved-nonvacuous",
                "tier": "tier2-substantive",
                "rate_order": "1/n",
            },
            # observable:gen_gap -> matching upper & lower on c1 -> sealed!
            {
                "id": "s_gap_up",
                "context_id": "ctx_b",
                "closure_class_id": "c1",
                "premise_ids": ["a"],
                "conclusion_id": "p_s_up",
                "status": "proved-nonvacuous",
                "tier": "tier2-substantive",
                "rate_order": "p log p",
            },
            {
                "id": "s_gap_lo",
                "context_id": "ctx_b",
                "closure_class_id": "c1",
                "premise_ids": ["a"],
                "conclusion_id": "p_s_lo",
                "status": "proved-nonvacuous",
                "tier": "tier2-substantive",
                "rate_order": "p log p",
            },
            # observable:opt_error -> open on c1
            {
                "id": "s_opt_open",
                "context_id": "ctx_b",
                "closure_class_id": "c1",
                "premise_ids": ["a"],
                "conclusion_id": "p_open",
                "status": "uninvestigated",
                "tier": "tier3-structural",
            },
        ]

        brackets = deduce.compute_sharp_brackets(classes, sequents, props)
        _assert_zero_python_tcb(self, brackets)
        by_key = {(b["observable_head"], b["closure_class_id"]): b for b in brackets}

        # Verify downward upper & upward lower propagation on observable:risk
        self.assertEqual(by_key[("observable:risk", "c0")]["bracket_status"], "lower-only")
        self.assertTrue(by_key[("observable:risk", "c0")]["lower_bounds"][0]["inherited"])
        self.assertEqual(by_key[("observable:risk", "c0")]["lower_bounds"][0]["source_class_id"], "c2")

        self.assertEqual(by_key[("observable:risk", "c1")]["bracket_status"], "open-gap")
        self.assertEqual(by_key[("observable:risk", "c2")]["bracket_status"], "open-gap")
        self.assertTrue(by_key[("observable:risk", "c2")]["upper_bounds"][0]["inherited"])
        self.assertEqual(by_key[("observable:risk", "c2")]["upper_bounds"][0]["source_class_id"], "c1")

        self.assertEqual(by_key[("observable:risk", "c3")]["bracket_status"], "upper-only")
        self.assertTrue(by_key[("observable:risk", "c3")]["upper_bounds"][0]["inherited"])

        # Verify sealed bracket on observable:gen_gap at c1
        b_sealed = by_key[("observable:gen_gap", "c1")]
        self.assertEqual(b_sealed["bracket_status"], "sealed")
        self.assertEqual(b_sealed["sealed_rate"], "Θ(p log p)")
        self.assertEqual(by_key[("observable:gen_gap", "c0")]["bracket_status"], "lower-only")
        self.assertEqual(by_key[("observable:gen_gap", "c2")]["bracket_status"], "upper-only")

        # Verify open bracket on observable:opt_error
        self.assertEqual(by_key[("observable:opt_error", "c1")]["bracket_status"], "open")

    def test_search_dag_recipes_multi_premise_diamond_typeclasses_and_bot_exclusion(self):
        props_by_id = {
            "p_a": {"id": "p_a", "ast": {"kind": "native", "head": "A", "req_typeclasses": ["MetricSpace[X]"]}},
            "p_b": {"id": "p_b", "ast": {"kind": "native", "head": "B", "req_typeclasses": ["BorelSpace[X]"]}},
            "p_m": {"id": "p_m", "ast": {"kind": "native", "head": "M", "req_typeclasses": ["MetricSpace[X]"]}},
            "p_c": {"id": "p_c", "ast": {"kind": "native", "head": "C", "req_typeclasses": ["BorelSpace[X]"]}},
            "p_goal": {
                "id": "p_goal",
                "ast": {"kind": "native", "head": "Goal", "req_typeclasses": ["IsProbabilityMeasure[P]"]},
            },
            "p_bot": {"id": "p_bot", "ast": {"kind": "bot"}, "canonical_ast": "Bot"},
            "p_forbidden": {
                "id": "p_forbidden",
                "ast": {"kind": "native", "head": "Quantum", "req_typeclasses": ["QuantumOracle[X]"]},
            },
        }
        ctx = deduce.NativeContext(
            id="ctx_dag",
            active_structs=frozenset({"MetricSpace[X]", "BorelSpace[X]", "IsProbabilityMeasure[P]"}),
        )
        rules = [
            deduce.NativeRule("r1_a_to_m", "OpenTheory.r1", ("MetricSpace[X]",), ("p_a",), (), "p_m"),
            deduce.NativeRule(
                "r2_mb_to_c",
                "OpenTheory.r2",
                ("BorelSpace[X]",),
                ("p_m", "p_b"),
                ("p_b",),
                "p_c",
                is_conditional=True,
            ),
            deduce.NativeRule(
                "r3_mc_to_goal",
                "OpenTheory.r3",
                ("IsProbabilityMeasure[P]",),
                ("p_m", "p_c"),
                (),
                "p_goal",
            ),
            # Vacuous bot premise rule -> MUST be blocked!
            deduce.NativeRule("r_bot_prem", "OpenTheory.botExplode", (), ("p_bot",), (), "p_goal"),
            # Explicit vacuous flag -> MUST be blocked!
            deduce.NativeRule("r_vac_flag", "OpenTheory.vacRule", (), ("p_a",), (), "p_goal", vacuous=True),
            # Missing typeclass -> MUST be blocked!
            deduce.NativeRule("r_missing_tc", "OpenTheory.qRule", ("QuantumOracle[X]",), ("p_a",), (), "p_goal"),
            # Collapsed side condition -> MUST be blocked!
            deduce.NativeRule(
                "r_collapsed_sc",
                "OpenTheory.badSC",
                ("MetricSpace[X]",),
                ("p_a",),
                ("p_hidden",),
                "p_goal",
                is_conditional=True,
            ),
        ]

        res = deduce.search_dag_recipes(
            rules=rules,
            ctx=ctx,
            seed_prop_ids=["p_a", "p_b", "p_bot", "p_forbidden"],
            goal_ids=["p_goal", "p_forbidden"],
            props_by_id=props_by_id,
            max_steps=64,
        )
        _assert_zero_python_tcb(self, res)

        # Inadmissible seeds & bot seeds are explicitly rejected, never silently leaked
        rej_map = {r["prop_id"]: r["reason"] for r in res["rejected_seed_ids"]}
        self.assertEqual(rej_map["p_bot"], "vacuous_bot_seed")
        self.assertIn("QuantumOracle[X]", rej_map["p_forbidden"])

        # All 4 invalid rules are explicitly blocked
        blocked_map = {b["rule_id"]: b["reason"] for b in res["blocked_rules"]}
        self.assertEqual(blocked_map["r_bot_prem"], "vacuous_bot_rule")
        self.assertEqual(blocked_map["r_vac_flag"], "vacuous_rule")
        self.assertIn("QuantumOracle[X]", blocked_map["r_missing_tc"])
        self.assertIn("collapsed_side_conditions", blocked_map["r_collapsed_sc"])

        # Exactly 1 valid multi-premise diamond DAG recipe for p_goal
        self.assertEqual(len(res["recipes"]), 1)
        rec = res["recipes"][0]
        self.assertEqual(rec["conclusion_id"], "p_goal")
        self.assertEqual(rec["recipe_kind"], "multi-premise-dag")
        self.assertEqual(rec["input_premise_ids"], ["p_a", "p_b"])
        self.assertEqual(rec["shared_intermediates"], ["p_m"])
        self.assertEqual(rec["side_conditions"], ["p_b"])
        self.assertTrue(rec["is_conditional"])
        self.assertEqual(
            rec["req_typeclasses"],
            ["BorelSpace[X]", "IsProbabilityMeasure[P]", "MetricSpace[X]"],
        )
        self.assertEqual([st["rule_id"] for st in rec["steps"]], ["r1_a_to_m", "r2_mb_to_c", "r3_mc_to_goal"])
        self.assertEqual([st["depends_on_steps"] for st in rec["steps"]], [[], [0], [0, 1]])
        # Forbidden goal stays unresolved cleanly
        self.assertEqual([u["goal_id"] for u in res["unresolved_goals"]], ["p_forbidden"])

    def test_views_3_new_views_audit_toggle_out_dir_and_tag_invariance(self):
        # 1. Verify --out-dir CLI projects all 17 views cleanly on PR-4 fixture
        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            g_path = td_path / "pr4_graph.json"
            g_path.write_text(json.dumps(self.base_graph, indent=2), encoding="utf-8")
            out_dir = td_path / "views_out"
            proc = subprocess.run(
                [
                    sys.executable,
                    str(ROOT / "tools" / "generative" / "views.py"),
                    "--graph",
                    str(g_path),
                    "--out-dir",
                    str(out_dir),
                ],
                capture_output=True,
                text=True,
                check=True,
            )
            self.assertIn(f"Projected {len(check_generative.REQUIRED_VIEWS)} derived views", proc.stdout)
            for fname in check_generative.REQUIRED_VIEWS:
                self.assertTrue((out_dir / fname).exists(), f"Missing projected view {fname}")

            errs, summary = check_generative.validate_graph(
                self.base_graph,
                known_lean_decls=self.known_decls,
                check_views_on_disk=False,
                views_dir=out_dir,
            )
            self.assertEqual(errs, [])
            self.assertEqual(summary["views_count"], len(check_generative.REQUIRED_VIEWS))

        # 2. Verify Audit toggle leaves, substantive-by-default Markdown, and 100% tag invariance
        v_raw = view_proj.project_all(self.base_graph, strip_tags=False)
        v_strip = view_proj.project_all(self.base_graph, strip_tags=True)
        self.assertEqual(set(v_raw.keys()), check_generative.REQUIRED_VIEWS)

        ttm = v_raw["theorems-treemap.json"]
        leaves = check_generative.collect_nodes_by_kind(ttm["root"], "sequent_leaf")
        self.assertEqual(len(leaves), len(self.base_graph["sequents"]))
        self.assertTrue(any(lf["view_layer"] == "substantive" for lf in leaves))
        self.assertTrue(any(lf["view_layer"] == "audit" for lf in leaves))
        av = v_raw["audit-view.json"]
        self.assertGreater(len(av["tier1_logical_helpers"]), 0)
        self.assertGreater(len(av["vacuity_checks"]), 0)
        self.assertGreater(len(av["drop_one_minimality_countermodels"]), 0)
        self.assertEqual(av["axiom_audit"]["unauthorized_axioms"], [])
        self.assertGreater(len(av["missing_minimality_queue"]), 0)
        self.assertGreater(len(av["missing_witness_queue"]), 0)
        self.assertIn("Audit Toggle: OFF", v_raw["theorems-treemap.md"])
        self.assertIn("audit-view.md", v_raw["theorems-treemap.md"])
        cr = v_raw["composition-recipes.json"]
        self.assertTrue({"seq", "par", "scan", "reparam"} <= {c["combinator"] for c in cr["combinator_catalog"]})
        self.assertGreater(len(cr["structural_recipes"]), 0)
        self.assertGreater(len(cr["logical_nesting_edges"]), 0)
        fb = v_raw["frontier-brackets.json"]
        self.assertGreater(len(fb["frontier_grid"]), 0)
        self.assertGreaterEqual(fb["summary_counts"]["grid_covered_mixed"], 1)

        # 100% Tag-stripping invariance across ALL 17 views
        for fname in sorted(v_raw.keys()):
            if fname == "theorems-treemap.json":
                self.assertEqual(
                    check_generative.structural_skeleton(v_raw[fname]["root"]),
                    check_generative.structural_skeleton(v_strip[fname]["root"]),
                )
                self.assertEqual(v_raw[fname]["audit_toggle_summary"], v_strip[fname]["audit_toggle_summary"])
            else:
                self.assertEqual(v_raw[fname], v_strip[fname], f"Tag invariance violated on {fname}")

    def test_compute_frontier_grid_and_work_queues_zero_tcb(self):
        classes = {
            "c0": {"closure_class_id": "c0", "context_id": "ctx_g", "closure_prop_ids": [], "consistency_status": "witnessed"},
            "c1": {"closure_class_id": "c1", "context_id": "ctx_g", "closure_prop_ids": ["a"], "consistency_status": "witnessed"},
            "c2": {"closure_class_id": "c2", "context_id": "ctx_g", "closure_prop_ids": ["a", "b"], "consistency_status": "witnessed"},
        }
        props = {
            "a": _native_prop("ctx_g", "A", "A", "A"),
            "b": _native_prop("ctx_g", "B", "B", "B"),
            "p1": _native_prop("ctx_g", "Goal1", "Goal1", "Goal1", template="risk_upper"),
            "p2": _native_prop("ctx_g", "Goal2", "Goal2", "Goal2", template="risk_upper"),
            "p3": _native_prop("ctx_g", "Goal3", "Goal3", "Goal3", template="gen_gap"),
        }
        sequents = [
            {"id": "s_p1", "context_id": "ctx_g", "closure_class_id": "c1", "claim_template": "risk_upper", "premise_ids": ["a"], "conclusion_id": "p1", "status": "proved-nonvacuous", "tier": "tier2-substantive", "proof": {"lean_decl": "D1"}},
            {"id": "s_not_p2", "context_id": "ctx_g", "closure_class_id": "c2", "claim_template": "risk_upper", "premise_ids": ["a", "b"], "conclusion_id": "p2", "status": "disproved", "tier": "none"},
            {"id": "s_unwit", "context_id": "ctx_g", "closure_class_id": "c2", "claim_template": "gen_gap", "premise_ids": ["a", "b"], "conclusion_id": "p3", "status": "proved-unwitnessed", "tier": "tier2-substantive", "proof": {"lean_decl": "D3"}},
        ]
        frontiers = deduce.compute_frontiers(classes, sequents, props)
        grid = deduce.compute_frontier_grid(classes, frontiers, sequents, props)
        _assert_zero_python_tcb(self, grid)
        by_key = {(c["closure_class_id"], c["claim_template"]): c for c in grid}
        # On c0: p2 is inherited-false (from c2), p1 is open -> inherited-disproved
        self.assertEqual(by_key[("c0", "risk_upper")]["cell_status"], "inherited-disproved")
        # On c1: p1 proved AND p2 inherited-false -> legitimate covered-mixed (distinct p1 != p2!)
        self.assertEqual(by_key[("c1", "risk_upper")]["cell_status"], "covered-mixed")
        self.assertEqual(by_key[("c1", "risk_upper")]["proved_conclusions"], ["p1"])
        self.assertEqual(by_key[("c1", "risk_upper")]["inherited_false_conclusions"], ["p2"])
        # On c2: p1 inherited-true AND p2 disproved -> legitimate covered-mixed
        self.assertEqual(by_key[("c2", "risk_upper")]["cell_status"], "covered-mixed")
        # On c2 gen_gap: unwitnessed -> open-frontier
        self.assertEqual(by_key[("c2", "gen_gap")]["cell_status"], "open-frontier")

        min_q = deduce.compute_missing_minimality_queue(sequents, props)
        _assert_zero_python_tcb(self, min_q)
        self.assertEqual(len(min_q), 1)
        self.assertEqual(min_q[0]["sequent_id"], "s_p1")
        self.assertEqual(min_q[0]["remaining_to_seal_minimality"], 1)

        wit_q = deduce.compute_missing_witness_queue(sequents)
        _assert_zero_python_tcb(self, wit_q)
        self.assertEqual([w["sequent_id"] for w in wit_q], ["s_unwit"])

    def test_manifests_validation_rejects_forgeries(self):
        g_bad_ax = copy.deepcopy(self.base_graph)
        g_bad_ax["manifests"][0]["axioms"] = ["sorryAx"]
        errs1, _ = check_generative.validate_graph(g_bad_ax, known_lean_decls=self.known_decls)
        self.assertTrue(any("unauthorized axioms" in e for e in errs1), errs1)

        g_bad_inst = copy.deepcopy(self.base_graph)
        g_bad_inst["manifests"][1]["instance_name"] = ""
        errs2, _ = check_generative.validate_graph(g_bad_inst, known_lean_decls=self.known_decls)
        self.assertTrue(any("requires non-empty instance_name" in e for e in errs2), errs2)

        g_bad_ctx = copy.deepcopy(self.base_graph)
        g_bad_ctx["manifests"][0]["context_ids"].append("ctx_nonexistent_xyz")
        errs3, _ = check_generative.validate_graph(g_bad_ctx, known_lean_decls=self.known_decls)
        self.assertTrue(any("unknown context_id" in e for e in errs3), errs3)

    def test_check_generative_accepts_lean_supplied_frontiers_brackets_and_rejects_violations(self):
        # 1. Valid Lean-supplied frontiers & sharp_brackets fields in graph.json are accepted cleanly
        g_ok = copy.deepcopy(self.base_graph)
        v_init = view_proj.project_all(g_ok, strip_tags=False)
        g_ok["frontiers"] = copy.deepcopy(v_init["frontier-brackets.json"]["frontiers"])
        g_ok["sharp_brackets"] = copy.deepcopy(v_init["frontier-brackets.json"]["sharp_brackets"])
        g_ok["composition_recipes"] = copy.deepcopy(v_init["composition-recipes.json"]["structural_recipes"])
        errs_ok, _ = check_generative.validate_graph(g_ok, known_lean_decls=self.known_decls)
        self.assertEqual(errs_ok, [])

        # 2. Forged frontier soundness violation (consistent class in both true_ceiling and false_floor) -> REJECTED!
        g_bad_f = copy.deepcopy(g_ok)
        target_f = next(f for f in g_bad_f["frontiers"] if f["true_ceiling"])
        target_f["false_floor"].append(target_f["true_ceiling"][0])
        errs_f, _ = check_generative.validate_graph(g_bad_f, known_lean_decls=self.known_decls)
        self.assertTrue(any("FRONTIER SOUNDNESS VIOLATION" in e for e in errs_f))

        # 3. Forged bracket monotonicity violation (upper bound dropped on stronger class) -> REJECTED!
        g_bad_b = copy.deepcopy(g_ok)
        classes_by_id, _ = view_proj.compute_hasse_by_context(g_bad_b)
        # Find a genuine strict bracket pair Cl(u) < Cl(v) on the same (context_id, observable_head)
        target_b = None
        drop_sids: set[str] = set()
        for u in g_bad_b["sharp_brackets"]:
            u_cl = frozenset(classes_by_id[u["closure_class_id"]]["closure_prop_ids"])
            u_up = {x["sequent_id"] for x in u.get("upper_bounds", []) if x.get("sequent_id")}
            if not u_up:
                continue
            for v in g_bad_b["sharp_brackets"]:
                if (
                    v["closure_class_id"] != u["closure_class_id"]
                    and v["context_id"] == u["context_id"]
                    and v["observable_head"] == u["observable_head"]
                ):
                    v_cl = frozenset(classes_by_id[v["closure_class_id"]]["closure_prop_ids"])
                    if u_cl < v_cl:
                        target_b = v
                        drop_sids = u_up
                        break
            if target_b is not None:
                break
        self.assertIsNotNone(target_b)
        target_b["upper_bounds"] = [
            u for u in target_b.get("upper_bounds", []) if u.get("sequent_id") not in drop_sids
        ]
        if not target_b["upper_bounds"] and not target_b["lower_bounds"]:
            target_b["bracket_status"] = "open"
        elif not target_b["upper_bounds"]:
            target_b["bracket_status"] = "lower-only"
        errs_b, _ = check_generative.validate_graph(g_bad_b, known_lean_decls=self.known_decls)
        self.assertTrue(any("BRACKET MONOTONICITY VIOLATION" in e for e in errs_b))

    def test_bridge_cards_and_spec_claims_validated_and_tag_invariant(self):
        g_ok = copy.deepcopy(self.base_graph)
        decl = next(iter(sorted(self.known_decls)))
        g_ok["bridge_cards"] = [
            {
                "id": "bridge-unit-test",
                "card_path": "atlas/bridge/bridge-unit-test.md",
                "region_id": "unit-test-region",
                "bridge_status": "black-box-testable",
                "access_model": "queries",
                "distance_metric": "taskDist",
                "lean_decls": [decl],
                "axioms": ["propext"],
                "certified_by_lean": True,
            }
        ]
        g_ok["spec_claims"] = [
            {
                "id": "unit-claim",
                "card_path": "specs/claims/unit-claim.md",
                "observable": "risk",
                "domain": "sample",
                "aggregate": "meanLe",
                "assurance_level": "verified",
                "region": ["iid"],
                "region_lean": "statement",
                "atlas_cards": [],
                "sound_lean_decls": [decl],
                "lean_decls": [decl],
                "sequent_ids": [],
                "axioms": ["propext"],
                "certified_by_lean": True,
            }
        ]
        errs_ok, summary = check_generative.validate_graph(g_ok, known_lean_decls=self.known_decls)
        self.assertEqual(errs_ok, [])
        self.assertEqual(summary["bridge_cards"], 1)
        self.assertEqual(summary["spec_claims"], 1)

        # Tag invariance on bridge-overlay.json with bridge_cards & spec_claims
        v_raw = view_proj.project_all(g_ok, strip_tags=False)
        v_strip = view_proj.project_all(g_ok, strip_tags=True)
        self.assertEqual(v_raw["bridge-overlay.json"], v_strip["bridge-overlay.json"])
        self.assertEqual(len(v_raw["bridge-overlay.json"]["bridge_cards"]), 1)
        self.assertEqual(len(v_raw["bridge-overlay.json"]["spec_claims"]), 1)

        # Reject uncertified or sorryAx bridge_card
        g_bad_bc = copy.deepcopy(g_ok)
        g_bad_bc["bridge_cards"][0]["axioms"] = ["sorryAx"]
        errs_bc, _ = check_generative.validate_graph(g_bad_bc, known_lean_decls=self.known_decls)
        self.assertTrue(any("unauthorized axioms" in e for e in errs_bc), errs_bc)

        # Reject unknown lean_decl in spec_claim
        g_bad_sc = copy.deepcopy(g_ok)
        g_bad_sc["spec_claims"][0]["lean_decls"] = ["OpenTheory.DefinitelyDoesNotExist"]
        errs_sc, _ = check_generative.validate_graph(g_bad_sc, known_lean_decls=self.known_decls)
        self.assertTrue(any("DefinitelyDoesNotExist" in e for e in errs_sc), errs_sc)


class CompositionalDagDiscoveryTests(unittest.TestCase):
    """Tests for Phase 2A rule-driven multi-step compositional DAG discovery (`deduce.py --compose-dags`)."""

    def _multi_premise_catalog(self) -> dict:
        p_wp = _native_prop("ctx_iid", "WellPosedSetting(v0:Setting)", "WellPosedSetting s", "WellPosedSetting", req_typeclasses=["MeasurableSpace[X]"], tags=["T1"])
        p_pop = _native_prop("ctx_iid", "Population.Probability(Setting.population(v0:Setting))", "Population.Probability s.population", "OpenTheory.Assumptions.Population.Probability", req_typeclasses=["MeasurableSpace[X]"], tags=["T1"])
        p_det = _native_prop("ctx_iid", "Task.Deterministic(Setting.task(v0:Setting),v1:Fn)", "Task.Deterministic s.task f", "OpenTheory.Assumptions.Task.Deterministic", req_typeclasses=["MeasurableSpace[X]"], tags=["T1"])
        p_mkv = _native_prop("ctx_iid", "IsMarkovKernel(Setting.task(v0:Setting))", "IsMarkovKernel s.task", "ProbabilityTheory.IsMarkovKernel", req_typeclasses=["MeasurableSpace[X]"], tags=["T2"])
        p_law = _native_prop("ctx_iid", "IsProbabilityMeasure(Setting.law(v0:Setting))", "IsProbabilityMeasure s.law", "MeasureTheory.IsProbabilityMeasure", req_typeclasses=["MeasurableSpace[X]"], tags=["T2"])
        p_zo = _native_prop("ctx_iid", "ZeroOne(Setting.loss(v0:Setting))", "ZeroOne s.loss", "OpenTheory.Assumptions.Objective.ZeroOne", req_typeclasses=["MeasurableSpace[X]"], tags=["T1"])
        p_b01 = _native_prop("ctx_iid", "Bounded01(Setting.loss(v0:Setting))", "Bounded01 s.loss", "OpenTheory.Assumptions.Objective.Bounded01", req_typeclasses=["MeasurableSpace[X]"], tags=["T2"])
        p_iid = _native_prop("ctx_iid", "Sampling.IID(Setting.law(v0:Setting),Setting.sampling(v0:Setting))", "Sampling.IID s.law s.sampling", "OpenTheory.Assumptions.Sampling.IID", req_typeclasses=["MeasurableSpace[X]"], tags=["T2"])
        p_fin = _native_prop("ctx_iid", "FiniteClass(Setting.model(v0:Setting))", "FiniteClass s.model", "OpenTheory.Assumptions.Architecture.FiniteClass", req_typeclasses=["MeasurableSpace[X]"], tags=["T2"])
        p_le = _native_prop("ctx_iid", "LE.le(OfNat(Nat,1),v0:Nat)", "1 <= n", "LE.le", req_typeclasses=[], tags=["T3"])
        p_gap = _native_prop("ctx_iid", "uniformDeviation(v0:Setting)", "uniformDeviation s <= bound", "OpenTheory.Regions.uniformDeviation_le", template="gen_gap", req_typeclasses=["MeasurableSpace[X]"], tags=["T4"])
        p_dp = _native_prop("ctx_iid", "PureDP(v0:Fn,v1:Real)", "PureDP A eps", "OpenTheory.Generative.CoupledStabilityAndRobustness.PureDP", req_typeclasses=["MeasurableSpace[X]"], tags=["T2"])
        p_stab_spec = _native_prop("ctx_iid", "OpenTheory.Generative.CoupledStabilityAndRobustness.UniformLossStable(lam(Fn,Fn),lam(Fn,Fn),HMul(v0:Real,v1:Real))", "UniformLossStable (dp A) loss (B * eps)", "OpenTheory.Generative.CoupledStabilityAndRobustness.UniformLossStable", req_typeclasses=["MeasurableSpace[X]"], tags=["T3"])
        p_stab_gen = _native_prop("ctx_iid", "OpenTheory.Generative.CoupledStabilityAndRobustness.UniformLossStable(v0:Fn,v1:Fn,v2:Real)", "UniformLossStable A loss beta", "OpenTheory.Generative.CoupledStabilityAndRobustness.UniformLossStable", req_typeclasses=["MeasurableSpace[X]"], tags=["T3"])
        p_transfer = _native_prop("ctx_iid", "nearTransfer(v0:Fn)", "trained_learner_near_transfer", "OpenTheory.Generative.CoupledStabilityAndRobustness.trained_learner_stability_near_transfer", template="bridge_near_transfer", req_typeclasses=["MeasurableSpace[X]"], tags=["T5"])
        p_bogus_out = _native_prop("ctx_iid", "bogusArithOut(v0:Nat)", "bogusArithOut n", "OpenTheory.Bogus.arithOut", req_typeclasses=[], tags=["T6"])

        return {
            "schema_version": "1.0",
            "extractor": "tools/generative/SpecializeSig.lean",
            "signature_id": "sig_native_ml",
            "contexts": [
                {"id": "ctx_iid", "parent_ids": [], "active_structs": ["MeasurableSpace[X]"]},
            ],
            "propositions": [
                p_wp, p_pop, p_det, p_mkv, p_law, p_zo, p_b01, p_iid, p_fin, p_le, p_gap,
                p_dp, p_stab_spec, p_stab_gen, p_transfer, p_bogus_out,
            ],
            "rules": [
                {"rule_id": "r_wp_pop", "lean_decl": "OpenTheory.Generative.SettingAdapters.wellPosed_probPop_of_setting", "module": "Theory.Generative.SettingAdapters", "context_id": "ctx_iid", "claim_template": "identifiable", "tier": "tier2-substantive", "req_typeclasses": ["MeasurableSpace[X]"], "premise_ids": [p_wp["id"]], "side_conditions": [], "conclusion_id": p_pop["id"]},
                {"rule_id": "r_det_mkv", "lean_decl": "OpenTheory.Generative.SettingAdapters.deterministic_markov_of_setting", "module": "Theory.Generative.SettingAdapters", "context_id": "ctx_iid", "claim_template": "identifiable", "tier": "tier2-substantive", "req_typeclasses": ["MeasurableSpace[X]"], "premise_ids": [p_det["id"]], "side_conditions": [], "conclusion_id": p_mkv["id"]},
                {"rule_id": "r_law", "lean_decl": "OpenTheory.Regions.isProbabilityMeasure_law", "module": "Theory.Regions.Identifiability", "context_id": "ctx_iid", "claim_template": "identifiable", "tier": "tier2-substantive", "req_typeclasses": ["MeasurableSpace[X]"], "premise_ids": [p_pop["id"], p_mkv["id"]], "side_conditions": [], "conclusion_id": p_law["id"]},
                {"rule_id": "r_zo_b01", "lean_decl": "OpenTheory.Generative.SettingAdapters.zeroOne_bounded01_of_setting", "module": "Theory.Generative.SettingAdapters", "context_id": "ctx_iid", "claim_template": "risk_upper", "tier": "tier2-substantive", "req_typeclasses": ["MeasurableSpace[X]"], "premise_ids": [p_zo["id"]], "side_conditions": [], "conclusion_id": p_b01["id"]},
                {"rule_id": "r_ud", "lean_decl": "OpenTheory.Regions.uniformDeviation_le", "module": "Theory.Regions.Statistics", "context_id": "ctx_iid", "claim_template": "gen_gap", "tier": "tier2-substantive", "req_typeclasses": ["MeasurableSpace[X]"], "premise_ids": [p_law["id"], p_iid["id"], p_b01["id"], p_fin["id"], p_le["id"]], "side_conditions": [p_le["id"]], "conclusion_id": p_gap["id"]},
                {"rule_id": "r_dp_stab", "lean_decl": "OpenTheory.Generative.CoupledStabilityAndRobustness.pureDP_implies_uniformLossStable", "module": "Theory.Generative.CoupledStabilityAndRobustness", "context_id": "ctx_iid", "claim_template": "gen_gap", "tier": "tier2-substantive", "req_typeclasses": ["MeasurableSpace[X]"], "premise_ids": [p_dp["id"]], "side_conditions": [], "conclusion_id": p_stab_spec["id"]},
                {"rule_id": "r_stab_tr", "lean_decl": "OpenTheory.Bridge.Generative.TrainedTransferBridge.bridge_trained_learner_stability_near_transfer", "module": "Bridge.Generative.TrainedTransferBridge", "context_id": "ctx_iid", "claim_template": "bridge_near_transfer", "tier": "tier2-substantive", "req_typeclasses": ["MeasurableSpace[X]"], "premise_ids": [p_stab_gen["id"], p_iid["id"]], "side_conditions": [], "conclusion_id": p_transfer["id"]},
                # Boilerplate & generic arithmetic decoys that MUST NEVER chain
                {"rule_id": "r_congr", "lean_decl": "OpenTheory.Foo.bar.congr_simp", "module": "Foo", "context_id": "ctx_iid", "claim_template": "risk_upper", "tier": "tier2-substantive", "req_typeclasses": [], "premise_ids": [p_wp["id"]], "side_conditions": [], "conclusion_id": p_le["id"]},
                {"rule_id": "r_arith_prod", "lean_decl": "OpenTheory.Bogus.width_ge_one", "module": "BogusA", "context_id": "ctx_iid", "claim_template": "risk_upper", "tier": "tier2-substantive", "req_typeclasses": [], "premise_ids": [p_wp["id"]], "side_conditions": [], "conclusion_id": p_le["id"]},
                {"rule_id": "r_arith_cons", "lean_decl": "OpenTheory.Bogus.use_ge_one", "module": "BogusB", "context_id": "ctx_iid", "claim_template": "risk_upper", "tier": "tier2-substantive", "req_typeclasses": [], "premise_ids": [p_le["id"]], "side_conditions": [], "conclusion_id": p_bogus_out["id"]},
                {"rule_id": "r_trivial_and", "lean_decl": "And.left", "module": "Init", "context_id": "ctx_iid", "claim_template": "risk_upper", "tier": "tier1-logical", "req_typeclasses": [], "premise_ids": [p_wp["id"]], "side_conditions": [], "conclusion_id": p_pop["id"]},
                {"rule_id": "r_holds_mono", "lean_decl": "OpenTheory.Assumptions.Holds.mono", "module": "Assumptions.Basic", "context_id": "ctx_iid", "claim_template": "risk_upper", "tier": "tier2-substantive", "req_typeclasses": [], "premise_ids": [p_wp["id"]], "side_conditions": [], "conclusion_id": p_pop["id"]},
                {"rule_id": "r_equiv_symm", "lean_decl": "OpenTheory.Demo.equiv_symm", "module": "Demo.Equiv", "context_id": "ctx_iid", "claim_template": "identifiable", "tier": "tier1-logical", "req_typeclasses": [], "premise_ids": [p_pop["id"]], "side_conditions": [], "conclusion_id": p_law["id"]},
            ],
        }

    def test_discover_compositional_dags_multi_premise_fan_in_and_zero_tcb(self):
        cat = self._multi_premise_catalog()
        res = deduce.discover_compositional_dags(cat, max_depth=4)
        self.assertFalse(res["trusted"])
        self.assertFalse(res["certified_by_lean"])
        _assert_zero_python_tcb(self, res)
        self.assertEqual(res["selected_count"] + res["unselected_count"], res["total_dags_discovered"])

        # Must discover the 5-step multi-branch fan-in DAG ending at uniformDeviation_le (5 premises!)
        decls_lists = [[st["lean_decl"] for st in p["steps"]] for p in res["proposals"]]
        self.assertTrue(
            any(
                "OpenTheory.Regions.uniformDeviation_le" in ds
                and "OpenTheory.Regions.isProbabilityMeasure_law" in ds
                and "OpenTheory.Generative.SettingAdapters.zeroOne_bounded01_of_setting" in ds
                and len(ds) >= 4
                for ds in decls_lists
            ),
            f"Expected multi-branch fan-in DAG for uniformDeviation_le, got {decls_lists}",
        )
        # Must discover schematic specialization PureDP -> UniformLossStable -> near_transfer
        self.assertTrue(
            any(
                ds == [
                    "OpenTheory.Generative.CoupledStabilityAndRobustness.pureDP_implies_uniformLossStable",
                    "OpenTheory.Bridge.Generative.TrainedTransferBridge.bridge_trained_learner_stability_near_transfer",
                ]
                for ds in decls_lists
            ),
            f"Expected schematic specialization PureDP -> transfer, got {decls_lists}",
        )
        # Boilerplate (.congr_simp), tier1-logical (And.left / equiv_symm), Holds.* tautologies, and LE.le bridges MUST NOT appear
        for ds in decls_lists:
            self.assertFalse(
                any(
                    d.endswith(".congr_simp")
                    or d == "And.left"
                    or d.startswith("OpenTheory.Assumptions.Holds.")
                    or d == "OpenTheory.Demo.equiv_symm"
                    for d in ds
                ),
                ds,
            )
            self.assertFalse("OpenTheory.Bogus.use_ge_one" in ds, f"Generic LE.le bridge leaked: {ds}")
            self.assertGreaterEqual(len(ds), 2)
            self.assertEqual(len(ds), len(set(ds)))

    def test_discover_compositional_dags_tag_invariant_and_honest_cap(self):
        cat = self._multi_premise_catalog()
        cat_stripped = copy.deepcopy(cat)
        for p in cat_stripped["propositions"]:
            p["tags"] = []
        r1 = deduce.discover_compositional_dags(cat, max_depth=4, max_proposals=3)
        r2 = deduce.discover_compositional_dags(cat_stripped, max_depth=4, max_proposals=3)
        self.assertEqual(r1, r2)
        self.assertEqual(r1["selected_count"], 3)
        self.assertEqual(r1["unselected_count"], r1["total_dags_discovered"] - 3)
        self.assertGreater(r1["unselected_count"], 0)

    def test_check_generative_rejects_single_step_duplicate_tier1_or_reflexive_composed(self):
        known_decls = check_generative.check_lean_decls.declared_names()
        helper = HybridNativeViewsAndGateTests()
        helper.known_decls = known_decls
        helper.base_graph = gen_fixtures._make_full_pr4_fixture(known_decls)
        base_graph = helper._build_hybrid_graph()
        composed_idx = next(
            i for i, s in enumerate(base_graph["sequents"])
            if (s.get("proof") or {}).get("kind") == "native-composed"
        )
        # 1. Single-step native-composed rejected
        g1 = copy.deepcopy(base_graph)
        g1["sequents"][composed_idx]["proof"]["steps"] = g1["sequents"][composed_idx]["proof"]["steps"][:1]
        errs1, _ = check_generative.validate_graph(g1, known_lean_decls=known_decls)
        self.assertTrue(any(">= 2 steps" in e for e in errs1), errs1)

        # 2. Duplicate step lean_decls rejected
        g2 = copy.deepcopy(base_graph)
        st0 = g2["sequents"][composed_idx]["proof"]["steps"][0]
        g2["sequents"][composed_idx]["proof"]["steps"] = [st0, copy.deepcopy(st0)]
        errs2, _ = check_generative.validate_graph(g2, known_lean_decls=known_decls)
        self.assertTrue(any("duplicate step lean_decls" in e for e in errs2), errs2)

        # 3. tier1-logical native-composed rejected
        g3 = copy.deepcopy(base_graph)
        g3["sequents"][composed_idx]["tier"] = "tier1-logical"
        errs3, _ = check_generative.validate_graph(g3, known_lean_decls=known_decls)
        self.assertTrue(any("must be tier2-substantive" in e for e in errs3), errs3)

        # 4. Reflexive tautology native-composed rejected
        g4 = copy.deepcopy(base_graph)
        cid = g4["sequents"][composed_idx]["conclusion_id"]
        g4["sequents"][composed_idx]["premise_ids"] = sorted(
            set(g4["sequents"][composed_idx]["premise_ids"]) | {cid}
        )
        errs4, _ = check_generative.validate_graph(g4, known_lean_decls=known_decls)
        self.assertTrue(any("reflexive tautology" in e for e in errs4), errs4)

    def test_treemap_display_title_and_struct_cleanup(self):
        self.assertEqual(
            view_proj.format_context_display_title({"id": "ctx_setting_iid", "description": ""}, "core_general_dl"),
            "Setting i.i.d.",
        )
        self.assertEqual(
            view_proj.format_context_display_title(
                {"id": "ctx_instance_sampletask", "description": "Auto-discovered Layer 3 task instance context for SampleTask"},
                "task_instance",
            ),
            "Sample Task (Instance)",
        )
        self.assertEqual(
            view_proj.clean_display_structs([
                "MeasurableSpace α_9",
                "MeasurableSpace α_3",
                "MeasureTheory.IsProbabilityMeasure μ_1",
                "DecidablePred fun x => x ≠ 0",
                "(o : α) → (y : β) → Decidable (0 ≤ ℓ o y)",
                "BorelSpace[X]",
                "Nonempty α",
            ]),
            ["BorelSpace", "IsProbabilityMeasure", "MeasurableSpace", "Nonempty"],
        )


if __name__ == "__main__":
    unittest.main()
