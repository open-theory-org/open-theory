import Theory.Regions.ZeroOne
import Assumptions.Sampling

/-! # T5 limits: what no algorithm can beat

Pillar T5 bounds `Pillars.minimaxExcess R 𝒜 t` from below: for every algorithm of the class `𝒜`,
some setting of the region `R` has expected excess risk at least the bound after `t` steps.

* `minimaxExcess_ge_of_sampling_eq` (**Le Cam's two-point method, indistinguishable case**). Two
  settings of `R` whose datasets have the same law are the same experiment for every learner:
  the joint law of data and trained parameters is the same. If no parameter is good for both
  (their excess risks sum to at least `Δ` at every `θ`), every algorithm has expected excess
  risk at least `Δ / 2` on one of them. This is the bridge from T1 to T5: a failure of
  identifiability with a separation is a minimax lower bound.
* `minimaxExcess_ge_extrapolation` (**no learner extrapolates**). Training inputs are drawn from
  `Q` (`Sampling.Shifted`), the risk is measured on the population `P`, tasks are noiseless and
  the loss is `0-1`. Two targets that agree `Q`-almost everywhere give the same dataset law, and
  disagree on a set of `P`-mass `taskDist P f₁ f₂`; so every algorithm has expected excess risk
  at least `taskDist P f₁ f₂ / 2` on one of them. With `Q = P` (no shift) the bound vanishes, as
  it must.

Mathlib has no two-point method (its `ProbabilityTheory.minimaxRisk` comes with the Bayes lower
bound `iSup_bayesRisk_le_minimaxRisk`, for estimators of a parameter, not for the
`minimaxExcess` of a region). The averaging step here is that bound for a two-point prior,
specialised to learners and excess risk.

Hypotheses on the algorithm class: each algorithm outputs parameters with probability one
(`IsProbabilityMeasure` of the learning law); otherwise a "learner" that outputs nothing has
expected excess `0` by convention. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace OpenTheory.Regions

open Assumptions Pillars

variable {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
  {n : ℕ}

/-- The learning law depends on a setting only through its sampling and its algorithm. -/
theorem learningLaw_withAlgorithm_eq [MeasurableSpace Θ] {s₁ s₂ : Setting X Y O Θ U n}
    (hS : s₁.sampling = s₂.sampling) (A : Algorithm (Fin n → X × Y) U Θ) (t : ℕ) :
    (s₁.withAlgorithm A).learningLaw t = (s₂.withAlgorithm A).learningLaw t := by
  unfold Setting.learningLaw Setting.withAlgorithm
  rw [hS]

/-- **T5, Le Cam's two-point method (indistinguishable case).** If two settings of `R` have the
same dataset law and their excess risks sum to at least `Δ` at every parameter, then every
algorithm class whose algorithms output parameters with probability one has minimax expected
excess risk at least `Δ / 2` on `R`. -/
theorem minimaxExcess_ge_of_sampling_eq [MeasurableSpace O] [MeasurableSpace Θ]
    {R : Region X Y O Θ U n} {𝒜 : Set (Algorithm (Fin n → X × Y) U Θ)} (t : ℕ)
    {s₁ s₂ : Setting X Y O Θ U n} (h₁ : s₁ ∈ R) (h₂ : s₂ ∈ R)
    (hS : s₁.sampling = s₂.sampling) (hmeas : Measurable s₁.risk) {Δ : ℝ}
    (hsep : ∀ θ, Δ ≤ s₁.excessRisk θ + s₂.excessRisk θ)
    (hprob : ∀ A ∈ 𝒜, IsProbabilityMeasure ((s₁.withAlgorithm A).learningLaw t)) :
    ENNReal.ofReal (Δ / 2) ≤ minimaxExcess R 𝒜 t := by
  refine le_iInf₂ fun A hA => ?_
  have := hprob A hA
  set L := (s₁.withAlgorithm A).learningLaw t with hLdef
  set M := ⨆ s ∈ R, (s.withAlgorithm A).expectedExcess t
  have hE₁ : ∫⁻ z, ENNReal.ofReal (s₁.excessRisk z.2) ∂L ≤ M :=
    le_iSup₂_of_le (f := fun s _ => (s.withAlgorithm A).expectedExcess t) s₁ h₁ le_rfl
  have hE₂ : ∫⁻ z, ENNReal.ofReal (s₂.excessRisk z.2) ∂L ≤ M := by
    rw [hLdef, learningLaw_withAlgorithm_eq hS]
    exact le_iSup₂_of_le (f := fun s _ => (s.withAlgorithm A).expectedExcess t) s₂ h₂ le_rfl
  rcases le_or_gt Δ 0 with hΔ | hΔ
  · rw [ENNReal.ofReal_of_nonpos (by linarith)]
    exact zero_le
  have hm₁ : Measurable fun z : (Fin n → X × Y) × Θ => ENNReal.ofReal (s₁.excessRisk z.2) :=
    ENNReal.measurable_ofReal.comp ((hmeas.sub_const _).comp measurable_snd)
  have key : 2 * ENNReal.ofReal (Δ / 2) ≤ 2 * M := by
    calc 2 * ENNReal.ofReal (Δ / 2) = ∫⁻ _, ENNReal.ofReal Δ ∂L := by
          rw [lintegral_const, measure_univ, mul_one, ← ENNReal.ofReal_ofNat 2,
            ← ENNReal.ofReal_mul (by norm_num)]
          ring_nf
      _ ≤ ∫⁻ z, ENNReal.ofReal (s₁.excessRisk z.2) + ENNReal.ofReal (s₂.excessRisk z.2) ∂L :=
          lintegral_mono fun z => (ENNReal.ofReal_le_ofReal (hsep z.2)).trans ENNReal.ofReal_add_le
      _ = ∫⁻ z, ENNReal.ofReal (s₁.excessRisk z.2) ∂L +
            ∫⁻ z, ENNReal.ofReal (s₂.excessRisk z.2) ∂L :=
          lintegral_add_left' hm₁.aemeasurable _
      _ ≤ M + M := add_le_add hE₁ hE₂
      _ = 2 * M := (two_mul M).symm
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).mp key

/-- **T5: no learner extrapolates beyond the training inputs.** Training inputs come from `Q`
(`Sampling.Shifted`), labels from noiseless tasks, the loss is `0-1`, and two settings of `R`
differ only in their targets `f₁`, `f₂`, which agree `Q`-almost everywhere. Then every algorithm
class (outputting parameters with probability one) has minimax expected excess risk at least
half the population mass on which the targets disagree. -/
theorem minimaxExcess_ge_extrapolation [DecidableEq Y] [MeasurableSpace Θ]
    {R : Region X Y Y Θ U n} {𝒜 : Set (Algorithm (Fin n → X × Y) U Θ)} (t : ℕ)
    {s₁ s₂ : Setting X Y Y Θ U n} (h₁ : s₁ ∈ R) (h₂ : s₂ ∈ R)
    {Q : Measure X} [IsProbabilityMeasure Q]
    (hS₁ : Sampling.Shifted (dataLaw Q s₁.task) s₁.sampling)
    (hS₂ : Sampling.Shifted (dataLaw Q s₂.task) s₂.sampling)
    {f₁ f₂ : X → Y} (hf₁ : Task.Deterministic s₁.task f₁) (hf₂ : Task.Deterministic s₂.task f₂)
    (hagree : f₁ =ᵐ[Q] f₂) [IsProbabilityMeasure s₁.population]
    (hP : s₂.population = s₁.population) (hm : s₂.model = s₁.model)
    (hl₁ : Objective.ZeroOne s₁.loss) (hl₂ : Objective.ZeroOne s₂.loss)
    (hℓ : ∀ θ, Measurable (s₁.pointLoss θ)) (hmeas : Measurable s₁.risk)
    (hprob : ∀ A ∈ 𝒜, IsProbabilityMeasure ((s₁.withAlgorithm A).learningLaw t)) :
    ENNReal.ofReal ((taskDist s₁.population f₁ f₂).toReal / 2) ≤ minimaxExcess R 𝒜 t := by
  have := hf₁.isMarkovKernel
  have := hf₂.isMarkovKernel
  have : IsProbabilityMeasure s₂.population := hP ▸ inferInstance
  -- the two dataset laws coincide: the targets agree where the training inputs fall
  have hS : s₁.sampling = s₂.sampling := by
    unfold Sampling.Shifted Sampling.IID at hS₁ hS₂
    have hκ : s₁.task =ᵐ[Q] s₂.task := by
      filter_upwards [hagree] with x hx
      rw [hf₁ x, hf₂ x, hx]
    rw [hS₁, hS₂, dataLaw, dataLaw, Measure.compProd_congr hκ]
  have hloss : s₂.loss = s₁.loss := by
    unfold Objective.ZeroOne at hl₁ hl₂
    rw [hl₁, hl₂]
  have hpl : ∀ θ, s₂.pointLoss θ = s₁.pointLoss θ := fun θ => by
    funext z
    simp only [Setting.pointLoss, hm, hloss]
  refine minimaxExcess_ge_of_sampling_eq t h₁ h₂ hS hmeas (fun θ => ?_) hprob
  -- the excess risks are at least the disagreement rates, which sum to at least `taskDist`
  have r₁ := s₁.risk_eq_taskDist hf₁ hl₁ (hℓ θ)
  have r₂ := s₂.risk_eq_taskDist hf₂ hl₂ (hpl θ ▸ hℓ θ)
  rw [hP, hm] at r₂
  have hfin : ∀ g h : X → Y, taskDist s₁.population g h ≠ ⊤ :=
    fun g h => ne_top_of_le_ne_top ENNReal.one_ne_top (taskDist_le_one g h)
  have htri : (taskDist s₁.population f₁ f₂).toReal ≤
      (taskDist s₁.population (s₁.model θ) f₁).toReal +
        (taskDist s₁.population (s₁.model θ) f₂).toReal := by
    rw [← ENNReal.toReal_add (hfin _ _) (hfin _ _)]
    refine ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin _ _, hfin _ _⟩) ?_
    calc taskDist s₁.population f₁ f₂
        ≤ taskDist s₁.population f₁ (s₁.model θ) + taskDist s₁.population (s₁.model θ) f₂ :=
          taskDist_triangle _ _ _ _
      _ = _ := by rw [taskDist_comm _ f₁]
  linarith [s₁.risk_le_excessRisk hf₁ hl₁ θ, s₂.risk_le_excessRisk hf₂ hl₂ θ]

end OpenTheory.Regions
