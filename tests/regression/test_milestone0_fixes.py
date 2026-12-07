"""Regression tests for Milestone 0 hygiene and soundness fixes (B1, B3, B5, LT-10, LT-12, ML-6)."""
from __future__ import annotations

import importlib.util
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools/mcp"))
from opentheory_mcp.lean_source import declarations, statement_text  # noqa: E402


def _load(name: str, rel: str):
    spec = importlib.util.spec_from_file_location(name, ROOT / rel)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


check_atlas = _load("check_atlas_m0", "tests/regression/check_atlas.py")
check_layers = _load("check_layers_m0", "tests/regression/check_layers.py")
statement_gate = _load("statement_gate_m0", "tests/regression/statement_gate.py")


class ExpandedB1AtlasClosureTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.index = {
            "SatAnalyticOn": (
                "def",
                "def SatAnalyticOn (𝕜 : Type u_1) {E : Type u_2} {F : Type u_3} "
                "[NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] "
                "[NormedAddCommGroup F] [NormedSpace 𝕜 F] (s : Set E) (f : E → F) : Prop := True",
            ),
            "SatAnalyticOn.satAnalyticAt": (
                "theorem",
                "theorem SatAnalyticOn.satAnalyticAt {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3} "
                "[NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] "
                "[NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {z : E} {s : Set E} "
                "(hU : s ∈ nhds z) (h : SatAnalyticOn 𝕜 s f) : SatAnalyticAt 𝕜 z f := sorry",
            ),
            "SatMeasureIsAddHaarMeasure": (
                "def",
                "def SatMeasureIsAddHaarMeasure {G : Type u_1} [AddGroup G] [TopologicalSpace G] "
                "[MeasurableSpace G] (μ : MeasureTheory.Measure G) : Prop := True",
            ),
            "SatMeasureIsAddHaarMeasure.satIsUnifLocDoublingMeasure": (
                "theorem",
                "theorem SatMeasureIsAddHaarMeasure.satIsUnifLocDoublingMeasure {E : Type u_1} "
                "[NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] "
                "[FiniteDimensional ℝ E] {μ : MeasureTheory.Measure E} "
                "(h : SatMeasureIsAddHaarMeasure μ) : SatIsUnifLocDoublingMeasure μ := sorry",
            ),
            "SatMeasureIsAddHaarMeasure.satIsFiniteMeasureOnCompacts": (
                "theorem",
                "theorem SatMeasureIsAddHaarMeasure.satIsFiniteMeasureOnCompacts {G : Type u_1} "
                "{inst : AddGroup G} {inst_1 : TopologicalSpace G} {inst_2 : MeasurableSpace G} "
                "{μ : MeasureTheory.Measure G} (h : SatMeasureIsAddHaarMeasure μ) : "
                "SatIsFiniteMeasureOnCompacts μ := sorry",
            ),
            "SatIsLocallyConstant": (
                "def",
                "def SatIsLocallyConstant {X : Type u_1} {Y : Type u_2} [TopologicalSpace X] "
                "(f : X → Y) : Prop := True",
            ),
            "SatIsLocallyConstant.satContinuous": (
                "theorem",
                "theorem SatIsLocallyConstant.satContinuous {X : Type u_1} {Y : Type u_2} "
                "[TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} "
                "(h : SatIsLocallyConstant f) : SatContinuous f := sorry",
            ),
            "SatContinuousOn": (
                "def",
                "def SatContinuousOn {X : Type u_1} {Y : Type u_2} [TopologicalSpace X] "
                "[TopologicalSpace Y] (s : Set X) (f : X → Y) : Prop := True",
            ),
            "SatContinuousOn.satIntegrable": (
                "theorem",
                "theorem SatContinuousOn.satIntegrable {f : ℝ → ℝ} "
                "(h : SatContinuousOn (Set.Icc (-1) 1) f) : "
                "SatIntegrable Real.measurableSpace Polynomial.Chebyshev.measureT f := sorry",
            ),
            "SatLipschitzWith": (
                "def",
                "def SatLipschitzWith {α : Type u_1} {β : Type u_2} [PseudoEMetricSpace α] "
                "[PseudoEMetricSpace β] (K : NNReal) (f : α → β) : Prop := True",
            ),
            "SatLipschitzWith.satLocallyBoundedVariationOn": (
                "theorem",
                "theorem SatLipschitzWith.satLocallyBoundedVariationOn {M : Type u_1} "
                "[PseudoEMetricSpace M] {f : ℝ → M} {C : NNReal} {s : Set ℝ} "
                "(h : SatLipschitzWith C f) : SatLocallyBoundedVariationOn s f := sorry",
            ),
            "SatFunctionSemiconj": (
                "def",
                "def SatFunctionSemiconj {α : Type u_1} {β : Type u_2} "
                "(ga : α → α) (gb : β → β) (f : α → β) : Prop := True",
            ),
            "SatFunctionSemiconj.satFunctionCommute": (
                "theorem",
                "theorem SatFunctionSemiconj.satFunctionCommute {α : Type u_1} {f : α → α} "
                "{g : α → α} (h : SatFunctionSemiconj g g f) : SatFunctionCommute g f := sorry",
            ),
        }

    def test_conditional_pred_edge_excluded_from_closure(self):
        # SatAnalyticOn -> SatAnalyticAt is conditional on `s ∈ nhds x`
        imp = {
            "id": "sat-analytic-at",
            "lean": "SatAnalyticOn.satAnalyticAt",
            "condition": ["s ∈ nhds x"],
        }
        self.assertFalse(
            check_atlas.is_unconditional_edge(
                "SatAnalyticOn", imp, self.index, generated=True
            )
        )

    def test_extra_typeclass_pred_edge_excluded_from_closure(self):
        # SatMeasureIsAddHaarMeasure -> SatIsUnifLocDoublingMeasure requires extra [FiniteDimensional ℝ E]
        imp = {
            "id": "sat-is-unif-loc-doubling-measure",
            "lean": "SatMeasureIsAddHaarMeasure.satIsUnifLocDoublingMeasure",
        }
        self.assertFalse(
            check_atlas.is_unconditional_edge(
                "SatMeasureIsAddHaarMeasure",
                imp,
                self.index,
                generated=True,
            )
        )

    def test_true_unconditional_pred_edge_preserved(self):
        # SatMeasureIsAddHaarMeasure -> SatIsFiniteMeasureOnCompacts adds no extra typeclasses or arg shifts
        imp = {
            "id": "sat-is-finite-measure-on-compacts",
            "lean": "SatMeasureIsAddHaarMeasure.satIsFiniteMeasureOnCompacts",
        }
        self.assertTrue(
            check_atlas.is_unconditional_edge(
                "SatMeasureIsAddHaarMeasure",
                imp,
                self.index,
                generated=True,
            )
        )

    def test_duplicate_typeclass_multiset_edge_excluded(self):
        # SatIsLocallyConstant needs only [TopologicalSpace X]; SatContinuous adds [TopologicalSpace Y]
        imp = {
            "id": "sat-continuous",
            "lean": "SatIsLocallyConstant.satContinuous",
        }
        self.assertFalse(
            check_atlas.is_unconditional_edge(
                "SatIsLocallyConstant",
                imp,
                self.index,
                generated=True,
            )
        )

    def test_restricted_hypothesis_and_concrete_carrier_excluded(self):
        # SatContinuousOn.satIntegrable restricts to Set.Icc (-1) 1 and f : ℝ → ℝ (Chebyshev measure)
        imp = {
            "id": "sat-integrable",
            "lean": "SatContinuousOn.satIntegrable",
        }
        self.assertFalse(
            check_atlas.is_unconditional_edge(
                "SatContinuousOn",
                imp,
                self.index,
                generated=True,
            )
        )
        # SatLipschitzWith.satLocallyBoundedVariationOn specializes carrier to ℝ
        imp_bv = {
            "id": "sat-locally-bounded-variation-on",
            "lean": "SatLipschitzWith.satLocallyBoundedVariationOn",
        }
        self.assertFalse(
            check_atlas.is_unconditional_edge(
                "SatLipschitzWith",
                imp_bv,
                self.index,
                generated=True,
            )
        )

    def test_duplicated_hyp_var_and_transformed_conclusion_and_missing_index_excluded(self):
        # SatFunctionSemiconj.satFunctionCommute restricts Semiconj f g g (repeated variable g)
        imp_dup = {
            "id": "sat-function-commute",
            "lean": "SatFunctionSemiconj.satFunctionCommute",
        }
        self.assertFalse(
            check_atlas.is_unconditional_edge(
                "SatFunctionSemiconj",
                imp_dup,
                self.index,
                generated=True,
            )
        )
        # Class-3 arg-shifting conclusion `SatDst (g ∘ f)` rejected
        fake_index = {
            "Src": ("def", "def Src {X Y : Type} (f : X → Y) : Prop := True"),
            "Edge": ("theorem", "theorem Edge {X Y : Type} (f : X → Y) (h : Src f) : Dst (id ∘ f) := sorry"),
        }
        self.assertFalse(
            check_atlas.is_unconditional_edge("Src", {"lean": "Edge"}, fake_index, generated=True)
        )
        # Fail-closed when edge declaration is missing from index
        self.assertFalse(
            check_atlas.is_unconditional_edge("Src", {"lean": "MissingEdge"}, fake_index, generated=True)
        )

    def test_rejects_domain_collapse_concrete_nat_and_dot_projection_edges(self):
        fake_index = {
            "SatMeasurable": ("", "def SatMeasurable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (f : α → β) : Prop"),
            "EdgeErgodic": ("", "theorem SatMeasurable.satErgodic {α : Type*} [MeasurableSpace α] {m : Measure α} {f : α → α} (h : SatMeasurable f) : SatErgodic m 0 f"),
            "SatStrictMono": ("", "def SatStrictMono {α β : Type*} [Preorder α] [Preorder β] (f : α → β) : Prop"),
            "EdgeNat": ("", "theorem SatStrictMono.satFilterTendsto {φ : ℕ → ℕ} (h : SatStrictMono φ) : SatFilterTendsto Filter.atTop Filter.atTop φ"),
            "SatLine": ("", "def SatLine {α : Type*} (l : Line α) : Prop"),
            "EdgeDot": ("", "theorem SatLine.satSubspace {α : Type*} (l : Line α) (h : SatLine l) : SatSubspace l.toSubspaceUnit"),
        }
        self.assertFalse(check_atlas.is_unconditional_edge("SatMeasurable", {"lean": "EdgeErgodic"}, fake_index, generated=True))
        self.assertFalse(check_atlas.is_unconditional_edge("SatStrictMono", {"lean": "EdgeNat"}, fake_index, generated=True))
        self.assertFalse(check_atlas.is_unconditional_edge("SatLine", {"lean": "EdgeDot"}, fake_index, generated=True))


class ReachabilityTests(unittest.TestCase):
    def test_all_core_files_reachable_from_opentheory_root(self):
        all_core = set((ROOT / "formal" / "core").rglob("*.lean"))
        reachable = check_layers.reachable_core_files()
        self.assertEqual(all_core - reachable, set())


class LeanSourceParserHardeningTests(unittest.TestCase):
    def test_top_level_letI_does_not_unlock_conclusion(self):
        src = (
            "theorem catoni_example (Θ : Type*) (hfin : Finite Θ) :\n"
            "    letI : Fintype Θ := @Fintype.ofFinite Θ hfin\n"
            "    ∀ π : Θ → ℝ, 0 ≤ π := by\n"
            "  intro π\n"
            "  sorry"
        )
        stmt = statement_text(src, "theorem")
        self.assertIn("∀ π : Θ → ℝ, 0 ≤ π", stmt)
        self.assertNotIn("sorry", stmt)

    def test_dot_projection_have_does_not_skip_assignment(self):
        src = "theorem dot_proj (x : Foo) : x.have = 0 := by\n  rfl\n"
        stmt = statement_text(src, "theorem")
        self.assertIn("x.have = 0", stmt)
        self.assertNotIn("rfl", stmt)

    def test_mutual_block_does_not_pop_namespace(self):
        src = (
            "namespace OpenTheory.Demo\n"
            "mutual\n"
            "def a : Nat := 0\n"
            "def b : Nat := a\n"
            "end\n"
            "theorem after_mutual : a = 0 := rfl\n"
            "end OpenTheory.Demo\n"
        )
        decls = {d.name for d in declarations(Path("Demo.lean"), src)}
        self.assertIn("OpenTheory.Demo.after_mutual", decls)

    def test_scoped_and_local_modifiers_parsed(self):
        src = (
            "namespace OpenTheory.Demo\n"
            "local def helper : Nat := 1\n"
            "scoped instance instDemo : Inhabited Nat := ⟨0⟩\n"
            "end OpenTheory.Demo\n"
        )
        decls = {d.name for d in declarations(Path("Demo.lean"), src)}
        self.assertIn("OpenTheory.Demo.helper", decls)
        self.assertIn("OpenTheory.Demo.instDemo", decls)


class StatementGateFixesTests(unittest.TestCase):
    def test_comment_boundary_and_witness_exemptions(self):
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "Sample.lean"
            p.write_text(
                "namespace OpenTheory.Generative\n"
                "/-- Docstring mentioning\n"
                "theorem fake_split : True := trivial\n"
                "-/\n"
                "theorem closure_sound (sig : Sig) (φ : RawNode 1) :\n"
                "    checkForm sig [] [] φ = true → True := by\n"
                "  intro _; trivial\n"
                "theorem metric_witness : ∃ M : CtxModel sig active, M.satisfies := ⟨m0, hm0⟩\n"
                "theorem hollow_witness : ∃ M : CtxModel sig active, True := ⟨m0, trivial⟩\n"
                "theorem hollow_eq_witness : ∃ M : CtxModel sig active, 0 = 0 := ⟨m0, rfl⟩\n"
                "theorem multiline_flag (b : Bool) : b = b := by\n  rfl\n"
                "end OpenTheory.Generative\n",
                encoding="utf-8",
            )
            scalar_defs, flag_defs, const_defs, theorems = statement_gate.scan([p])
            self.assertEqual(len(theorems), 5)
            by_name = {
                name: statement_gate.flags_for(name, header, proof, scalar_defs, flag_defs)
                for _, _, name, header, proof in theorems
            }
            self.assertEqual(by_name["closure_sound"], [])
            self.assertEqual(by_name["metric_witness"], [])
            self.assertIn("trivial-exists", by_name["hollow_witness"])
            self.assertIn("trivial-exists", by_name["hollow_eq_witness"])
            self.assertIn("flag-compiler", by_name["multiline_flag"])


if __name__ == "__main__":
    unittest.main()

