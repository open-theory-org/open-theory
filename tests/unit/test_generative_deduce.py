"""Unit tests for untrusted bounded conjecture & schematic deduction engine (`tools/generative/deduce.py`)."""
from __future__ import annotations

import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools" / "generative"))

import deduce  # noqa: E402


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


if __name__ == "__main__":
    unittest.main()
