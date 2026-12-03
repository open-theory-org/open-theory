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

private lemma nonempty_of_prob {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] : Nonempty α := by
  by_contra h
  have : IsEmpty α := not_nonempty_iff.mp h
  have h1 : μ Set.univ = 1 := measure_univ
  rw [Set.univ_eq_empty_iff.mpr inferInstance, measure_empty] at h1
  exact zero_ne_one h1

private lemma abs_pointLoss_le_one (s : Setting X Y O Θ U n)
    (hloss : Objective.Bounded01 s.loss) (θ : Θ) (z : X × Y) :
    |s.pointLoss θ z| ≤ 1 := by
  have ⟨h0, h1⟩ := hloss (s.model θ z.1) z.2
  rw [Setting.pointLoss, abs_of_nonneg h0]
  exact h1

private lemma pointwiseSeparable_of_countable {H 𝒳 : Type*} [Countable H] [Nonempty H]
    (F : H → 𝒳 → ℝ) : PointwiseSeparable F := by
  obtain ⟨g, hg⟩ := exists_surjective_nat H
  refine ⟨g, fun h => ?_⟩
  obtain ⟨k, hk⟩ := hg h
  refine ⟨fun _ => k, fun x => ?_⟩
  simp [hk]

private lemma totallyBounded_empiricalFunctionSpace_of_bounded {H 𝒳 : Type*} {n : ℕ}
    (hn : 0 < n) (F : H → 𝒳 → ℝ) (S : Fin n → 𝒳) {b : ℝ}
    (hF : ∀ h z, |F h z| ≤ b) :
    TotallyBounded (Set.univ : Set (EmpiricalFunctionSpace F S)) := by
  let eval : EmpiricalFunctionSpace F S → (Fin n → ℝ) := fun q k => F q.index (S k)
  let K : Set (Fin n → ℝ) := Set.univ.pi fun _ : Fin n => Set.Icc (-b) b
  have hK_tb : TotallyBounded K := (isCompact_univ_pi fun _ => isCompact_Icc).totallyBounded
  have hrange_sub : Set.range eval ⊆ K := by
    rintro _ ⟨q, rfl⟩ k _
    exact abs_le.mp (hF q.index (S k))
  have hrange_tb : TotallyBounded (Set.range eval) := hK_tb.subset hrange_sub
  have hdist_le : ∀ q₁ q₂ : EmpiricalFunctionSpace F S, dist q₁ q₂ ≤ dist (eval q₁) (eval q₂) := by
    intro q₁ q₂
    change empiricalDist S (F q₁.index) (F q₂.index) ≤ dist (eval q₁) (eval q₂)
    refine empiricalDist_le_of_abs_sub_le hn S (F q₁.index) (F q₂.index) dist_nonneg fun k => ?_
    simpa [eval, Real.dist_eq] using dist_le_pi_dist (eval q₁) (eval q₂) k
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨u, hu_fin, hu_cov⟩ := Metric.totallyBounded_iff.mp hrange_tb (ε / 2) (half_pos hε)
  let u' : Set (Fin n → ℝ) := {v ∈ u | ∃ q : EmpiricalFunctionSpace F S, eval q ∈ Metric.ball v (ε / 2)}
  have hu'_fin : u'.Finite := hu_fin.subset fun _ hv => hv.1
  have : Finite u' := hu'_fin.to_subtype
  let pick : u' → EmpiricalFunctionSpace F S := fun v => Classical.choose v.2.2
  have hpick : ∀ v : u', dist (eval (pick v)) v.1 < ε / 2 := fun v =>
    Metric.mem_ball.mp (Classical.choose_spec v.2.2)
  refine ⟨Set.range pick, Set.finite_range pick, fun q _ => ?_⟩
  have hmem : eval q ∈ ⋃ v ∈ u, Metric.ball v (ε / 2) := hu_cov ⟨q, rfl⟩
  simp only [Set.mem_iUnion, Metric.mem_ball] at hmem ⊢
  obtain ⟨v, hv, hdist⟩ := hmem
  have hv' : v ∈ u' := ⟨hv, ⟨q, Metric.mem_ball.mpr hdist⟩⟩
  refine ⟨pick ⟨v, hv'⟩, ⟨⟨v, hv'⟩, rfl⟩, ?_⟩
  calc
    dist q (pick ⟨v, hv'⟩) ≤ dist (eval q) (eval (pick ⟨v, hv'⟩)) := hdist_le q (pick ⟨v, hv'⟩)
    _ ≤ dist (eval q) v + dist v (eval (pick ⟨v, hv'⟩)) := dist_triangle _ _ _
    _ = dist (eval q) v + dist (eval (pick ⟨v, hv'⟩)) v := by rw [dist_comm v]
    _ < ε / 2 + ε / 2 := add_lt_add hdist (hpick ⟨v, hv'⟩)
    _ = ε := add_halves ε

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
  by_cases hΘ : Nonempty Θ
  · have : Nonempty Θ := hΘ
    have : Nonempty (X × Y) := nonempty_of_prob s.law
    have : Countable Θ := hcount
    have hbound : ∀ θ z, |s.pointLoss θ z| ≤ 1 := abs_pointLoss_le_one s hloss
    have htail := uniform_deviation_tail_bound_countable_of_empirical_le_delta
      (μ := s.law) hn s.pointLoss hmeas id measurable_id
      (b := 1) (C := C) (δ := δ) zero_lt_one hbound hC hδ hδ1
    rw [hS, ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hδ.le]
    refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)).trans htail
    intro d hd
    rcases hd with ⟨θ, hθ⟩
    change 2 * C + deterministicConfidenceRadius 1 δ n ≤
      uniformDeviation n s.pointLoss s.law id d
    have hrad : deterministicConfidenceRadius 1 δ n = Real.sqrt (2 * Real.log (1 / δ) / n) := by
      simp [deterministicConfidenceRadius, confidenceRadius]
    rw [hrad]
    have hle : |s.empRisk d θ - s.risk θ| ≤ uniformDeviation n s.pointLoss s.law id d :=
      riskDeviation_le_uniformDeviation
        (bddAbove_range_riskDeviation (μ := s.law) (Z := id) hn
          (fun θ' => (hmeas θ').comp measurable_id) hbound d) θ
    exact hθ.trans hle
  · have : IsEmpty Θ := not_nonempty_iff.mp hΘ
    have hempty : {d | ∃ θ, 2 * C + Real.sqrt (2 * Real.log (1 / δ) / n) ≤
        |s.empRisk d θ - s.risk θ|} = ∅ := by
      ext d
      simp
    rw [hempty, measure_empty]
    exact zero_le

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
  by_cases hΘ : Nonempty Θ
  · have : Nonempty Θ := hΘ
    have : Nonempty (X × Y) := nonempty_of_prob s.law
    have : Countable Θ := hcount
    have hbound : ∀ θ z, |s.pointLoss θ z| ≤ 1 := abs_pointLoss_le_one s hloss
    have hps : PointwiseSeparable s.pointLoss := pointwiseSeparable_of_countable s.pointLoss
    have htb : ∀ d : Fin n → X × Y,
        TotallyBounded (Set.univ : Set (EmpiricalFunctionSpace s.pointLoss d)) := fun d =>
      totallyBounded_empiricalFunctionSpace_of_bounded hn s.pointLoss d hbound
    have hnorm : ∀ (d : Fin n → X × Y) (θ : Θ), empiricalNorm d (s.pointLoss θ) ≤ 1 := fun d θ =>
      empiricalNorm_le_of_abs_le hn d (s.pointLoss θ) zero_le_one fun k => hbound θ (d k)
    have htail := uniform_deviation_tail_bound_pointwiseSeparable_of_dudley_delta
      (μ := s.law) s.pointLoss hmeas id measurable_id
      (b := 1) (c := 1) (α := α) zero_lt_one hbound hps hn hα hα2 htb hnorm hδ hδ1
    rw [hS, ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hδ.le]
    refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)).trans htail
    intro d hd
    rcases hd with ⟨θ, hθ⟩
    change 2 * dudleyEntropyEstimate s.pointLoss d (htb d) α 1 +
        3 * (1 * Real.sqrt (2 * Real.log (2 / δ) / n)) ≤
      uniformDeviation n s.pointLoss s.law id d
    rw [dudleyEntropyEstimate_eq_entropyIntegralTrunc s.pointLoss d (htb d) hα hα2.le, one_mul]
    have hle : |s.empRisk d θ - s.risk θ| ≤ uniformDeviation n s.pointLoss s.law id d :=
      riskDeviation_le_uniformDeviation
        (bddAbove_range_riskDeviation (μ := s.law) (Z := id) hn
          (fun θ' => (hmeas θ').comp measurable_id) hbound d) θ
    exact hθ.trans hle
  · have : IsEmpty Θ := not_nonempty_iff.mp hΘ
    have hempty : {d | ∃ θ,
        2 * (4 * α + 12 / Real.sqrt n *
            entropyIntegralTrunc
              (Set.univ : Set (EmpiricalFunctionSpace (signSymmetrization s.pointLoss) d)) α (1 / 2)) +
          3 * Real.sqrt (2 * Real.log (2 / δ) / n) ≤
        |s.empRisk d θ - s.risk θ|} = ∅ := by
      ext d
      simp
    rw [hempty, measure_empty]
    exact zero_le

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
  have : Nonempty Θ := ⟨θstar⟩
  have : Nonempty (X × Y) := nonempty_of_prob s.law
  have : Countable Θ := hcount
  have hbound : ∀ θ z, |s.pointLoss θ z| ≤ 1 := abs_pointLoss_le_one s hloss
  have hps : PointwiseSeparable s.pointLoss := pointwiseSeparable_of_countable s.pointLoss
  have hA' : ∀ d, IsApproxERM η n s.pointLoss d (A d) := fun d θ => hA d θ
  have htail := approxERM_excessRisk_tail_bound_pointwiseSeparable_of_sample_empirical_le_delta
    (μ := s.law) hn s.pointLoss hmeas id measurable_id C
    (b := 1) (η := η) (δ := δ) zero_lt_one hbound hps A hA' hC θstar hδ hδ1
  rw [hS, ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hδ.le]
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)).trans htail
  intro d hd
  change 4 * C d + 6 * sampleConfidenceRadius 1 δ n + η ≤
    excessRisk s.pointLoss s.law id (A d) θstar
  have hrad : sampleConfidenceRadius 1 δ n = Real.sqrt (2 * Real.log (2 / δ) / n) := by
    simp [sampleConfidenceRadius, confidenceRadius]
  rw [hrad]
  exact hd

/-! ## Concrete non-vacuity witnesses -/

section ComplexityWitnesses

private def boolIIDSetting : Setting Bool Bool Bool Bool Bool 1 where
  population := uniformOn (Set.univ : Set Bool)
  task := Kernel.deterministic id measurable_id
  sampling := StatLean.StatisticalLearning.sampleLaw
    (dataLaw (uniformOn (Set.univ : Set Bool)) (Kernel.deterministic id measurable_id)) 1
  model := fun θ x => if θ then x else !x
  algorithm :=
    { init := Measure.dirac false
      step := fun _ _ u => Measure.dirac u
      params := id }
  loss := fun o y => if o = y then 0 else 1

private lemma boolIIDSetting_prob : IsProbabilityMeasure boolIIDSetting.law := by
  change IsProbabilityMeasure
    (dataLaw (uniformOn (Set.univ : Set Bool)) (Kernel.deterministic id measurable_id))
  unfold dataLaw
  infer_instance

private lemma boolIIDSetting_bounded01 : Objective.Bounded01 boolIIDSetting.loss := by
  intro o y
  dsimp [boolIIDSetting]
  split_ifs <;> norm_num

private lemma empiricalRademacherComplexity_le_one_of_bounded01 (s : Setting X Y O Θ U n)
    [Nonempty Θ] (hloss : Objective.Bounded01 s.loss) (hn : 0 < n) (d : Fin n → X × Y) :
    empiricalRademacherComplexity n s.pointLoss d ≤ 1 := by
  unfold empiricalRademacherComplexity
  have hbound : ∀ θ z, |s.pointLoss θ z| ≤ 1 := abs_pointLoss_le_one s hloss
  have hterm : ∀ σ : Signs n,
      (⨆ θ, |(n : ℝ)⁻¹ * ∑ k : Fin n, (σ k : ℝ) * s.pointLoss θ (d k)|) ≤ 1 := by
    intro σ
    refine ciSup_le fun θ => ?_
    refine abs_normalized_fin_sum_le hn (fun k z => (σ k : ℝ) * s.pointLoss θ z) d fun k z => ?_
    have hσ : |(σ k : ℝ)| = 1 := by
      have hk := (σ k).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with h | h <;> simp [h]
    rw [abs_mul, hσ, one_mul]
    exact hbound θ z
  calc
    (Fintype.card (Signs n) : ℝ)⁻¹ *
        ∑ σ : Signs n, ⨆ θ, |(n : ℝ)⁻¹ * ∑ k : Fin n, (σ k : ℝ) * s.pointLoss θ (d k)|
      ≤ (Fintype.card (Signs n) : ℝ)⁻¹ * ∑ _σ : Signs n, (1 : ℝ) := by
        gcongr with σ _
        exact hterm σ
    _ = 1 := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-- Concrete non-vacuity witness for `rademacher_uniformDeviation_tail`:
instantiates a non-degenerate uniform Boolean IID setting (`n = 1`, two-predictor architecture,
`0-1` loss) satisfying every premise with `C = 1`, `δ = 1 / 2` and yielding the tail bound. -/
theorem rademacher_uniformDeviation_tail_witness :
    ∃ (s : Setting Bool Bool Bool Bool Bool 1) (C : ℝ),
      IsProbabilityMeasure s.law ∧
      Sampling.IID s.law s.sampling ∧
      Objective.Bounded01 s.loss ∧
      Architecture.CountableClass s.model ∧
      (∀ θ, Measurable (s.pointLoss θ)) ∧
      (∀ d, empiricalRademacherComplexity 1 s.pointLoss d ≤ C) ∧
      s.sampling {d | ∃ θ, 2 * C + Real.sqrt (2 * Real.log (1 / (1 / 2 : ℝ)) / (1 : ℕ)) ≤
        |s.empRisk d θ - s.risk θ|} ≤ ENNReal.ofReal (1 / 2) := by
  have hprob : IsProbabilityMeasure boolIIDSetting.law := boolIIDSetting_prob
  have hS : Sampling.IID boolIIDSetting.law boolIIDSetting.sampling := rfl
  have hloss : Objective.Bounded01 boolIIDSetting.loss := boolIIDSetting_bounded01
  have hcount : Architecture.CountableClass boolIIDSetting.model := inferInstanceAs (Countable Bool)
  have hmeas : ∀ θ, Measurable (boolIIDSetting.pointLoss θ) := fun _ => measurable_of_countable _
  have hC : ∀ d, empiricalRademacherComplexity 1 boolIIDSetting.pointLoss d ≤ 1 :=
    empiricalRademacherComplexity_le_one_of_bounded01 boolIIDSetting hloss Nat.zero_lt_one
  have htail := rademacher_uniformDeviation_tail boolIIDSetting hS hloss hcount hmeas
    Nat.zero_lt_one hC (δ := 1 / 2) (by norm_num) (by norm_num)
  exact ⟨boolIIDSetting, 1, hprob, hS, hloss, hcount, hmeas, hC, htail⟩

/-- Concrete non-vacuity witness for `dudley_uniformDeviation_tail`:
instantiates `boolIIDSetting` (`n = 1`) with truncation `α = 1 / 4 ∈ (0, 1 / 2)` and
confidence `δ = 1 / 2`, yielding the Dudley tail bound. -/
theorem dudley_uniformDeviation_tail_witness :
    ∃ (s : Setting Bool Bool Bool Bool Bool 1) (α : ℝ),
      IsProbabilityMeasure s.law ∧
      Sampling.IID s.law s.sampling ∧
      Objective.Bounded01 s.loss ∧
      Architecture.CountableClass s.model ∧
      (∀ θ, Measurable (s.pointLoss θ)) ∧
      α ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
      s.sampling {d | ∃ θ,
        2 * (4 * α + 12 / Real.sqrt (1 : ℕ) *
            entropyIntegralTrunc
              (Set.univ : Set (EmpiricalFunctionSpace (signSymmetrization s.pointLoss) d)) α (1 / 2)) +
          3 * Real.sqrt (2 * Real.log (2 / (1 / 2 : ℝ)) / (1 : ℕ)) ≤
        |s.empRisk d θ - s.risk θ|} ≤ ENNReal.ofReal (1 / 2) := by
  have hprob : IsProbabilityMeasure boolIIDSetting.law := boolIIDSetting_prob
  have hS : Sampling.IID boolIIDSetting.law boolIIDSetting.sampling := rfl
  have hloss : Objective.Bounded01 boolIIDSetting.loss := boolIIDSetting_bounded01
  have hcount : Architecture.CountableClass boolIIDSetting.model := inferInstanceAs (Countable Bool)
  have hmeas : ∀ θ, Measurable (boolIIDSetting.pointLoss θ) := fun _ => measurable_of_countable _
  have hα : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := by constructor <;> norm_num
  have htail := dudley_uniformDeviation_tail boolIIDSetting hS hloss hcount hmeas
    Nat.zero_lt_one hα.1 hα.2 (δ := 1 / 2) (by norm_num) (by norm_num)
  exact ⟨boolIIDSetting, 1 / 4, hprob, hS, hloss, hcount, hmeas, hα, htail⟩

/-- Concrete non-vacuity witness for `approxERM_excessRisk_tail`:
instantiates `boolIIDSetting` (`n = 1`) with an exact empirical risk minimizer (`η = 0`),
complexity bound `C d = 1`, comparator `θstar = true`, and `δ = 1 / 2`, yielding the excess-risk
tail bound. -/
theorem approxERM_excessRisk_tail_witness :
    ∃ (s : Setting Bool Bool Bool Bool Bool 1) (η : ℝ)
      (A : (Fin 1 → Bool × Bool) → Bool) (C : (Fin 1 → Bool × Bool) → ℝ)
      (θstar : Bool),
      IsProbabilityMeasure s.law ∧
      Sampling.IID s.law s.sampling ∧
      Objective.Bounded01 s.loss ∧
      Architecture.CountableClass s.model ∧
      (∀ θ, Measurable (s.pointLoss θ)) ∧
      (∀ d θ, s.empRisk d (A d) ≤ s.empRisk d θ + η) ∧
      (∀ d, empiricalRademacherComplexity 1 s.pointLoss d ≤ C d) ∧
      s.sampling {d | 4 * C d + 6 * Real.sqrt (2 * Real.log (2 / (1 / 2 : ℝ)) / (1 : ℕ)) + η ≤
        s.risk (A d) - s.risk θstar} ≤ ENNReal.ofReal (1 / 2) := by
  let A : (Fin 1 → Bool × Bool) → Bool := fun d => if (d 0).1 = (d 0).2 then true else false
  have hprob : IsProbabilityMeasure boolIIDSetting.law := boolIIDSetting_prob
  have hS : Sampling.IID boolIIDSetting.law boolIIDSetting.sampling := rfl
  have hloss : Objective.Bounded01 boolIIDSetting.loss := boolIIDSetting_bounded01
  have hcount : Architecture.CountableClass boolIIDSetting.model := inferInstanceAs (Countable Bool)
  have hmeas : ∀ θ, Measurable (boolIIDSetting.pointLoss θ) := fun _ => measurable_of_countable _
  have hA : ∀ d θ, boolIIDSetting.empRisk d (A d) ≤ boolIIDSetting.empRisk d θ + 0 := by
    intro d θ
    have h0 : boolIIDSetting.empRisk d (A d) = 0 := by
      simp only [Setting.empRisk, StatLean.StatisticalLearning.empRisk, Setting.pointLoss,
        boolIIDSetting, A, Fin.sum_univ_one]
      cases h1 : (d 0).1 <;> cases h2 : (d 0).2 <;> simp
    have hnonneg : 0 ≤ boolIIDSetting.empRisk d θ := by
      simp only [Setting.empRisk, StatLean.StatisticalLearning.empRisk, Fin.sum_univ_one,
        Nat.cast_one, inv_one, one_mul]
      exact (hloss _ _).1
    linarith
  have hC : ∀ d, empiricalRademacherComplexity 1 boolIIDSetting.pointLoss d ≤ 1 :=
    empiricalRademacherComplexity_le_one_of_bounded01 boolIIDSetting hloss Nat.zero_lt_one
  have htail := approxERM_excessRisk_tail boolIIDSetting hS hloss hcount hmeas
    Nat.zero_lt_one A hA (fun _ => 1) hC true (δ := 1 / 2) (by norm_num) (by norm_num)
  exact ⟨boolIIDSetting, 0, A, fun _ => 1, true, hprob, hS, hloss, hcount, hmeas, hA, hC, htail⟩

end ComplexityWitnesses

end OpenTheory.Regions
