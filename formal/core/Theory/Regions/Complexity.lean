import Assumptions.Sampling
import Assumptions.Objective
import Assumptions.Architecture
import Theory.Learning.PACBayes
import StatsMLlib.LearningTheory.UniformDeviation.Confidence
import StatsMLlib.LearningTheory.Rademacher.Dudley
import StatsMLlib.LearningTheory.EmpiricalRiskMinimization.Generalization

/-! # T4 statistics through Rademacher complexity and Dudley's entropy integral

Generalization bounds of StatsMLlib (Lean-MoDS), stated on a `Setting` through the atlas primitives
of their region, as in `Regions.Statistics`. Each is the StatsMLlib endpoint with `μ = s.law`, the
loss class `s.pointLoss`, the identity observation and the dataset law
`s.sampling = sampleLaw s.law n` (`Sampling.IID`). A loss in `[0, 1]` bounds the class by `b = 1`
and its empirical norms by `c = 1`; a countable architecture makes it pointwise separable.

| Theorem | Region | Source (StatsMLlib) |
| --- | --- | --- |
| `rademacher_uniformDeviation_tail` | `IID`, `Bounded01`, `CountableClass` | `uniform_deviation_tail_bound_countable_of_empirical_le_delta` |
| `dudley_uniformDeviation_tail` | `IID`, `Bounded01`, `CountableClass` | `uniform_deviation_tail_bound_pointwiseSeparable_of_dudley_delta` |
| `approxERM_excessRisk_tail` | `IID`, `Bounded01`, `CountableClass` | `approxERM_excessRisk_tail_bound_pointwiseSeparable_of_sample_empirical_le_delta` |

The complexity terms are StatsMLlib's: `empiricalRademacherComplexity n s.pointLoss d`, the
empirical Rademacher complexity of the loss class on the dataset `d`, and `entropyIntegralTrunc`,
the truncated entropy integral of its sign symmetrization `{ℓ_θ} ∪ {-ℓ_θ}` in the empirical
`L²(d)` metric. -/

noncomputable section
open MeasureTheory ProbabilityTheory EmpiricalProcess.FunctionClass
open scoped ENNReal

namespace OpenTheory.Regions

open Assumptions

variable {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
  {n : ℕ}

/-- **T4: uniform deviation through Rademacher complexity.** On IID data with a loss in `[0, 1]`
and a countable architecture, if the empirical Rademacher complexity of the loss class is at most
`C` on every dataset, then with probability at least `1 - δ` every parameter has
`|empRisk − risk| < 2 C + √(2 log (1/δ) / n)`. -/
theorem rademacher_uniformDeviation_tail (s : Setting X Y O Θ U n) [IsProbabilityMeasure s.law]
    (hS : Sampling.IID s.law s.sampling) (hloss : Objective.Bounded01 s.loss)
    (hcount : Architecture.CountableClass s.model) (hmeas : ∀ θ, Measurable (s.pointLoss θ))
    (hn : 0 < n) {C : ℝ}
    (hC : ∀ d : Fin n → X × Y, empiricalRademacherComplexity n s.pointLoss d ≤ C)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    s.sampling {d | ∃ θ, 2 * C + Real.sqrt (2 * Real.log (1 / δ) / n) ≤
      |s.empRisk d θ - s.risk θ|} ≤ ENNReal.ofReal δ := by
  sorry

/-- **T4: uniform deviation through Dudley's entropy integral.** On IID data with a loss in
`[0, 1]` and a countable architecture, for every truncation `0 < α < 1/2`, with probability at
least `1 - δ` every parameter has `|empRisk − risk| < 2 D(d) + 3 √(2 log (2/δ) / n)`, where
`D(d) = 4 α + 12/√n · ∫_α^{1/2} √(log N(ε)) dε` and `N(ε)` is the `ε`-covering number of the sign
symmetrization of the loss class in the empirical metric of the dataset `d`. -/
theorem dudley_uniformDeviation_tail (s : Setting X Y O Θ U n) [IsProbabilityMeasure s.law]
    (hS : Sampling.IID s.law s.sampling) (hloss : Objective.Bounded01 s.loss)
    (hcount : Architecture.CountableClass s.model) (hmeas : ∀ θ, Measurable (s.pointLoss θ))
    (hn : 0 < n) {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    s.sampling {d | ∃ θ,
      2 * (4 * α + 12 / Real.sqrt n *
          entropyIntegralTrunc
            (Set.univ : Set (EmpiricalFunctionSpace (signSymmetrization s.pointLoss) d)) α (1 / 2)) +
        3 * Real.sqrt (2 * Real.log (2 / δ) / n) ≤
      |s.empRisk d θ - s.risk θ|} ≤ ENNReal.ofReal δ := by
  sorry

/-- **T4: excess risk of an approximate empirical risk minimizer.** On IID data with a loss in
`[0, 1]` and a countable architecture, let `A` return an `η`-approximate empirical risk minimizer
on every dataset, and let `C d` bound the empirical Rademacher complexity of the loss class on `d`.
Against any fixed comparator `θ⋆`, with probability at least `1 - δ`,
`risk (A d) − risk θ⋆ < 4 C d + 6 √(2 log (2/δ) / n) + η`. -/
theorem approxERM_excessRisk_tail (s : Setting X Y O Θ U n) [IsProbabilityMeasure s.law]
    (hS : Sampling.IID s.law s.sampling) (hloss : Objective.Bounded01 s.loss)
    (hcount : Architecture.CountableClass s.model) (hmeas : ∀ θ, Measurable (s.pointLoss θ))
    (hn : 0 < n) {η : ℝ} (A : (Fin n → X × Y) → Θ)
    (hA : ∀ d θ, s.empRisk d (A d) ≤ s.empRisk d θ + η)
    (C : (Fin n → X × Y) → ℝ)
    (hC : ∀ d, empiricalRademacherComplexity n s.pointLoss d ≤ C d)
    (θstar : Θ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    s.sampling {d | 4 * C d + 6 * Real.sqrt (2 * Real.log (2 / δ) / n) + η ≤
      s.risk (A d) - s.risk θstar} ≤ ENNReal.ofReal δ := by
  sorry

end OpenTheory.Regions
