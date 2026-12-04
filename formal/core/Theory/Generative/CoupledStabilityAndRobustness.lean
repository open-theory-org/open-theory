import Assumptions.Basic
import Assumptions.Near
import Assumptions.Sampling
import Assumptions.Generative.Contexts
import Assumptions.Generative.WellPosed
import Foundations.Probability.TotalVariation
import Foundations.Probability.Pinsker
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.ZMod.Basic

/-! # Coupled Algorithmic Stability, Trained-Learner `NearTransfer`, Differential Privacy & Softmax Calibration

Establishes three core task-agnostic quantitative families in OpenTheory's `Theory/Generative/` layer:

1. **Uniform Algorithmic Stability & Trained-Learner `NearTransfer` (closing `FOUNDATIONS.md §5.4`):**
   * `uniformStability_expected_genGap_le` (Bousquet–Elisseeff 2002): every `β`-uniformly
     loss-stable learner on `n ≥ 1` IID draws satisfies `|E_S[risk P (A S) - empRisk S (A S)]| ≤ β`,
     lifted directly to `CoupledContext` (`coupledContext_uniformStability_expected_genGap_le`).
   * Explicit finite-space optimal maximal coupling (`tvDist_eq_sum_posPart`,
     `exists_optimal_maximal_coupling`) and Hamming telescoping (`uniformStability_hamming_telescoping`).
   * Separation of **naive dataset-TV transfer** (`trained_learner_naive_tv_transfer`: `B * (n + 1) * ε`)
     from **tight stability-backed trained-learner `NearTransfer`**
     (`trained_learner_stability_near_transfer`: `(B + n * β) * ε`), its deterministic-task
     `Assumptions.taskDist` specialization (`trained_learner_stability_taskDist_transfer`), its
     KL-Pinsker lift (`trained_learner_stability_kl_transfer`), and the **sample-size-independent
     ridge / weight-decayed corollary** (`ridge_trained_learner_n_independent_near_transfer`:
     `(B + C / wd) * ε` with complete cancellation of `n`).

2. **Differential Privacy (`PureDP`) → Generalization & Stability Transfer:**
   * `pureDP_implies_uniformLossStable`: an `ε_dp`-pure-DP randomized learner with `[0, B]`-bounded
     loss induces a `B * (exp ε_dp - 1)`-uniformly loss-stable expected-loss functional.
   * `pureDP_expected_genGap_le` & `pureDP_expected_genGap_le_linear` (Dwork–Feldman–Hardt–Pitassi–
     Reingold–Roth 2015): `|E_S[E_{θ ~ A S}[risk - empRisk]]| ≤ B * (exp ε_dp - 1)` (and
     `≤ 2 * B * ε_dp` for `0 ≤ ε_dp ≤ 1`), plus `pureDP_trained_learner_near_transfer`.

3. **Objective / Evaluation Surrogate Calibration (`Δ_eval`: Softmax CE → 0–1 Risk):**
   * `softmaxEvalMixin` instantiating `Contexts.EvalMixin (Y → ℝ) Y`.
   * `softmaxCE_controls_zeroOne_margin`: `softmaxCELoss z y < log 2` forces `softmaxProb z y > 1/2`
     and strict unique argmax (`strictZeroOneLoss z y = 0`).
   * `zeroOne_le_softmaxCE_div_log2` & `zeroOne_le_softmaxCE_div_log2_tight`: exact, sharp
     surrogate calibration `strictZeroOneLoss z y ≤ softmaxCELoss z y / log 2` (attained with
     equality on `ZMod 2`).
   * `popZeroOneRisk_le_popSoftmaxCE_div_log2` & finite-space population-risk lift.

Zero `sorry`, strictly `{propext, Classical.choice, Quot.sound}`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped Classical ENNReal

namespace OpenTheory.Generative.CoupledStabilityAndRobustness

open OpenTheory.Assumptions
open OpenTheory.Probability
open OpenTheory.Generative

/-! ## Shared Finite-Measure Integration Helpers -/

section FiniteIntegrationHelpers

private lemma integrable_of_fintype {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ) :
    Integrable f μ := by
  refine Integrable.of_bound (measurable_of_countable f).aestronglyMeasurable
    (∑ x : α, |f x|) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun y _ => abs_nonneg (f y)) (Finset.mem_univ x)

private lemma nonempty_of_isProbabilityMeasure {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] : Nonempty α := by
  obtain ⟨x, _⟩ := nonempty_of_measure_ne_zero (μ := μ) (s := Set.univ)
    (by rw [measure_univ]; exact one_ne_zero)
  exact ⟨x⟩

private lemma isProbabilityMeasure_dataLaw {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) [IsProbabilityMeasure P] (κ : Kernel X Y) [IsMarkovKernel κ] :
    IsProbabilityMeasure (dataLaw P κ) := by
  unfold dataLaw
  infer_instance

private lemma integral_eq_sum_toReal {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ) :
    ∫ x, f x ∂μ = ∑ x : α, (μ {x}).toReal * f x := by
  rw [integral_fintype (integrable_of_fintype μ f)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Measure.real, smul_eq_mul]

private lemma sum_singleton_toReal_eq_one {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] :
    ∑ x : α, (μ {x}).toReal = 1 := by
  have h1 : (∫ _ : α, (1 : ℝ) ∂μ) = 1 := by
    rw [integral_const, smul_eq_mul, mul_one, Measure.real, measure_univ, ENNReal.toReal_one]
  rw [integral_eq_sum_toReal] at h1
  simpa using h1

private lemma measure_toReal_eq_sum {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (s : Set α) :
    (μ s).toReal = ∑ x : α, if x ∈ s then (μ {x}).toReal else 0 := by
  have hs : MeasurableSet s := s.toFinite.measurableSet
  have h1 : ∫ x, s.indicator (1 : α → ℝ) x ∂μ = (μ s).toReal := by
    rw [integral_indicator_one hs, Measure.real]
  rw [integral_eq_sum_toReal] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ s <;> simp [Set.indicator, hx]

private lemma measurableSingletonClass_fin_fun {n : ℕ} {Z : Type*}
    [MeasurableSpace Z] [MeasurableSingletonClass Z] :
    MeasurableSingletonClass (Fin n → Z) := by
  refine ⟨fun S => ?_⟩
  have heq : ({S} : Set (Fin n → Z)) = Set.univ.pi (fun i => {S i}) := by
    ext T
    simp [Set.mem_pi, funext_iff]
  rw [heq]
  exact MeasurableSet.univ_pi fun i => measurableSet_singleton (S i)

private lemma sampleLaw_singleton_toReal {n : ℕ} {Z : Type*}
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (P : Measure Z) [IsProbabilityMeasure P] (S : Fin n → Z) :
    (StatLean.StatisticalLearning.sampleLaw P n {S}).toReal = ∏ i : Fin n, (P {S i}).toReal := by
  have heq : ({S} : Set (Fin n → Z)) = Set.univ.pi (fun i => {S i}) := by
    ext T
    simp [Set.mem_pi, funext_iff]
  unfold StatLean.StatisticalLearning.sampleLaw
  rw [heq, Measure.pi_pi, ENNReal.toReal_prod]

private lemma integral_sampleLaw_eq_sum {n : ℕ} {Z : Type*} [Fintype Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] (P : Measure Z) [IsProbabilityMeasure P]
    (g : (Fin n → Z) → ℝ) :
    ∫ S, g S ∂(StatLean.StatisticalLearning.sampleLaw P n) =
      ∑ S : Fin n → Z, (∏ i : Fin n, (P {S i}).toReal) * g S := by
  have : MeasurableSingletonClass (Fin n → Z) := measurableSingletonClass_fin_fun
  rw [integral_eq_sum_toReal]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [sampleLaw_singleton_toReal]

private lemma sum_sampleLaw_weights_eq_one {n : ℕ} {Z : Type*} [Fintype Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] (P : Measure Z) [IsProbabilityMeasure P] :
    ∑ S : Fin n → Z, ∏ i : Fin n, (P {S i}).toReal = 1 := by
  have h1 := integral_sampleLaw_eq_sum (n := n) P (fun _ => (1 : ℝ))
  rw [integral_const, smul_eq_mul, mul_one, Measure.real, measure_univ, ENNReal.toReal_one] at h1
  simpa using h1.symm

/-- Scaled `[0, B]`-bounded integral difference bound under total variation distance. -/
theorem abs_integral_sub_le_bound_mul_tvDist {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : α → ℝ} {B : ℝ} (hf : Measurable f)
    (hbound : ∀ x, 0 ≤ f x ∧ f x ≤ B) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ B * (Probability.tvDist μ ν).toReal := by
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ
  have hB0 : 0 ≤ B := le_trans (hbound x₀).1 (hbound x₀).2
  rcases eq_or_lt_of_le hB0 with rfl | hBpos
  · have hf0 : f = fun _ => 0 := by
      funext x
      exact le_antisymm (hbound x).2 (hbound x).1
    simp [hf0]
  · have hunit := abs_integral_sub_le_tvDist_toReal μ ν (f := fun x => f x / B)
      (hf.div_const B)
      (fun x => div_nonneg (hbound x).1 hB0)
      (fun x => (div_le_one hBpos).mpr (hbound x).2)
    rw [integral_div, integral_div, ← sub_div, abs_div, abs_of_pos hBpos] at hunit
    exact (div_le_iff₀ hBpos).mp hunit |>.trans_eq (mul_comm _ _)

end FiniteIntegrationHelpers

/-! ## Section 1: Uniform Algorithmic Stability & Trained-Learner `NearTransfer` -/

section UniformStabilityAndNearTransfer

/-- Replace-one neighbor dataset obtained by replacing coordinate `i` of `S` with `z'`. -/
def ReplaceOneDataset {n : ℕ} {Z : Type*} (S : Fin n → Z) (i : Fin n) (z' : Z) : Fin n → Z :=
  Function.update S i z'

/-- **Uniform loss stability (Bousquet–Elisseeff):** replacing any single training example in `S`
changes the loss of the learned hypothesis `A S` on any test point `z` by at most `β`. -/
def UniformLossStable {n : ℕ} {Z Θ : Type*} (A : (Fin n → Z) → Θ) (loss : Θ → Z → ℝ)
    (β : ℝ) : Prop :=
  ∀ (S : Fin n → Z) (i : Fin n) (z' z : Z),
    |loss (A S) z - loss (A (Function.update S i z')) z| ≤ β

/-- Coordinate-exchange involution `(S, z') ↦ (Function.update S i z', S i)` on `(Fin n → Z) × Z`. -/
private def swapCoordEquiv {n : ℕ} {Z : Type*} (i : Fin n) :
    ((Fin n → Z) × Z) ≃ ((Fin n → Z) × Z) where
  toFun p := (Function.update p.1 i p.2, p.1 i)
  invFun p := (Function.update p.1 i p.2, p.1 i)
  left_inv p := by
    rcases p with ⟨S, z'⟩
    ext j
    · simp only [Function.update_idem, Function.update_eq_self]
    · simp only [Function.update_self]
  right_inv p := by
    rcases p with ⟨S, z'⟩
    ext j
    · simp only [Function.update_idem, Function.update_eq_self]
    · simp only [Function.update_self]

private lemma prod_weight_swapCoord {n : ℕ} {Z : Type*} (w : Z → ℝ)
    (S : Fin n → Z) (i : Fin n) (z' : Z) :
    (∏ j : Fin n, w (Function.update S i z' j)) * w (S i) =
      (∏ j : Fin n, w (S j)) * w z' := by
  rw [← Finset.mul_prod_erase Finset.univ (fun j => w (Function.update S i z' j)) (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => w (S j)) (Finset.mem_univ i)]
  have hprod :
      ∏ j ∈ Finset.univ.erase i, w (Function.update S i z' j) =
        ∏ j ∈ Finset.univ.erase i, w (S j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [Function.update_self, hprod]
  ring

/-- **Theorem 1A (Bousquet–Elisseeff Expected Generalization Gap):**
For any probability measure `P` on a finite example space `Z` and any `n ≥ 1` IID draws
`S ~ P^⊗n`, if `A` is `β`-uniformly loss-stable, then the expected generalization gap satisfies
`|E_{S ~ P^⊗n}[risk P loss (A S) - empRisk loss S (A S)]| ≤ β`. -/
theorem uniformStability_expected_genGap_le
    {Z Θ : Type*} [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {n : ℕ} (hn : 1 ≤ n)
    (P : Measure Z) [IsProbabilityMeasure P]
    (A : (Fin n → Z) → Θ) (loss : Θ → Z → ℝ) {β : ℝ}
    (hstab : UniformLossStable A loss β) :
    |∫ S, (StatLean.StatisticalLearning.risk P loss (A S) -
        StatLean.StatisticalLearning.empRisk loss S (A S))
        ∂(StatLean.StatisticalLearning.sampleLaw P n)| ≤ β := by
  let p : Z → ℝ := fun z => (P {z}).toReal
  have hp_nn : ∀ z : Z, 0 ≤ p z := fun _ => ENNReal.toReal_nonneg
  have hp_sum : ∑ z : Z, p z = 1 := sum_singleton_toReal_eq_one P
  have hw_nn : ∀ S : Fin n → Z, 0 ≤ ∏ j : Fin n, p (S j) := fun S =>
    Finset.prod_nonneg fun j _ => hp_nn (S j)
  have hw_sum : ∑ S : Fin n → Z, ∏ j : Fin n, p (S j) = 1 := sum_sampleLaw_weights_eq_one P
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hexchange : ∀ i : Fin n,
      (∑ S : Fin n → Z, (∏ j : Fin n, p (S j)) * loss (A S) (S i)) =
        ∑ S : Fin n → Z, ∑ z' : Z,
          (∏ j : Fin n, p (S j)) * p z' * loss (A (Function.update S i z')) z' := by
    intro i
    have hmul1 :
        (∑ S : Fin n → Z, (∏ j : Fin n, p (S j)) * loss (A S) (S i)) =
          ∑ S : Fin n → Z, ∑ z' : Z, (∏ j : Fin n, p (S j)) * p z' * loss (A S) (S i) := by
      refine Finset.sum_congr rfl fun S _ => ?_
      have hfactor :
          (∑ z' : Z, (∏ j : Fin n, p (S j)) * p z' * loss (A S) (S i)) =
            (∏ j : Fin n, p (S j)) * loss (A S) (S i) * ∑ z' : Z, p z' := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z' _ => by ring
      rw [hfactor, hp_sum, mul_one]
    rw [hmul1, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    rw [← Equiv.sum_comp (swapCoordEquiv i)]
    refine Finset.sum_congr rfl fun pair _ => ?_
    rcases pair with ⟨S, z'⟩
    simp only [swapCoordEquiv, Equiv.coe_fn_mk]
    rw [Function.update_self, prod_weight_swapCoord p S i z']
  have hrisk_eq :
      (∑ S : Fin n → Z, (∏ j : Fin n, p (S j)) * StatLean.StatisticalLearning.risk P loss (A S)) =
        (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ S : Fin n → Z, ∑ z' : Z,
          (∏ j : Fin n, p (S j)) * p z' * loss (A S) z' := by
    have hinner : ∀ S : Fin n → Z,
        (∏ j : Fin n, p (S j)) * StatLean.StatisticalLearning.risk P loss (A S) =
          ∑ z' : Z, (∏ j : Fin n, p (S j)) * p z' * loss (A S) z' := by
      intro S
      unfold StatLean.StatisticalLearning.risk
      rw [integral_eq_sum_toReal P, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z' _ => by dsimp only [p]; ring
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hn_ne, one_mul]
  have hemp_eq :
      (∑ S : Fin n → Z, (∏ j : Fin n, p (S j)) * StatLean.StatisticalLearning.empRisk loss S (A S)) =
        (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ S : Fin n → Z, ∑ z' : Z,
          (∏ j : Fin n, p (S j)) * p z' * loss (A (Function.update S i z')) z' := by
    have hstep1 :
        (∑ S : Fin n → Z, (∏ j : Fin n, p (S j)) * StatLean.StatisticalLearning.empRisk loss S (A S)) =
          (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ S : Fin n → Z, (∏ j : Fin n, p (S j)) * loss (A S) (S i) := by
      unfold StatLean.StatisticalLearning.empRisk
      have hre : ∀ S : Fin n → Z,
          (∏ j : Fin n, p (S j)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, loss (A S) (S i)) =
            (n : ℝ)⁻¹ * ∑ i : Fin n, (∏ j : Fin n, p (S j)) * loss (A S) (S i) := by
        intro S
        rw [← mul_assoc, mul_comm (∏ j : Fin n, p (S j)) (n : ℝ)⁻¹, mul_assoc, Finset.mul_sum]
      simp_rw [hre]
      rw [← Finset.mul_sum, Finset.sum_comm]
    rw [hstep1]
    congr 1
    refine Finset.sum_congr rfl fun i _ => hexchange i
  have hdiff :
      ∫ S, (StatLean.StatisticalLearning.risk P loss (A S) -
          StatLean.StatisticalLearning.empRisk loss S (A S))
          ∂(StatLean.StatisticalLearning.sampleLaw P n) =
        (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ S : Fin n → Z, ∑ z' : Z,
          (∏ j : Fin n, p (S j)) * p z' *
            (loss (A S) z' - loss (A (Function.update S i z')) z') := by
    rw [integral_sampleLaw_eq_sum]
    have hsplit :
        (∑ S : Fin n → Z, (∏ j : Fin n, p (S j)) *
          (StatLean.StatisticalLearning.risk P loss (A S) -
            StatLean.StatisticalLearning.empRisk loss S (A S))) =
        (∑ S : Fin n → Z, (∏ j : Fin n, p (S j)) * StatLean.StatisticalLearning.risk P loss (A S)) -
        (∑ S : Fin n → Z, (∏ j : Fin n, p (S j)) * StatLean.StatisticalLearning.empRisk loss S (A S)) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hsplit, hrisk_eq, hemp_eq, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z' _ => by ring
  rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
  have hbound_sum :
      |∑ i : Fin n, ∑ S : Fin n → Z, ∑ z' : Z,
        (∏ j : Fin n, p (S j)) * p z' *
          (loss (A S) z' - loss (A (Function.update S i z')) z')| ≤
        (n : ℝ) * β := by
    calc
      |∑ i : Fin n, ∑ S : Fin n → Z, ∑ z' : Z,
          (∏ j : Fin n, p (S j)) * p z' *
            (loss (A S) z' - loss (A (Function.update S i z')) z')|
          ≤ ∑ i : Fin n, |∑ S : Fin n → Z, ∑ z' : Z,
              (∏ j : Fin n, p (S j)) * p z' *
                (loss (A S) z' - loss (A (Function.update S i z')) z')| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, ∑ S : Fin n → Z, ∑ z' : Z,
            ((∏ j : Fin n, p (S j)) * p z') * β := by
            refine Finset.sum_le_sum fun i _ => ?_
            calc
              |∑ S : Fin n → Z, ∑ z' : Z,
                  (∏ j : Fin n, p (S j)) * p z' *
                    (loss (A S) z' - loss (A (Function.update S i z')) z')|
                  ≤ ∑ S : Fin n → Z, |∑ z' : Z,
                      (∏ j : Fin n, p (S j)) * p z' *
                        (loss (A S) z' - loss (A (Function.update S i z')) z')| :=
                    Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ S : Fin n → Z, ∑ z' : Z,
                    |(∏ j : Fin n, p (S j)) * p z' *
                      (loss (A S) z' - loss (A (Function.update S i z')) z')| :=
                    Finset.sum_le_sum fun S _ => Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ S : Fin n → Z, ∑ z' : Z,
                    ((∏ j : Fin n, p (S j)) * p z') * β := by
                    refine Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun z' _ => ?_
                    rw [abs_mul, abs_of_nonneg (mul_nonneg (hw_nn S) (hp_nn z'))]
                    exact mul_le_mul_of_nonneg_left (hstab S i z' z')
                      (mul_nonneg (hw_nn S) (hp_nn z'))
      _ = (n : ℝ) * β := by
            have hinner :
                (∑ S : Fin n → Z, ∑ z' : Z, ((∏ j : Fin n, p (S j)) * p z') * β) = β := by
              have h1 : ∀ S : Fin n → Z,
                  (∑ z' : Z, ((∏ j : Fin n, p (S j)) * p z') * β) =
                    (∏ j : Fin n, p (S j)) * β := by
                intro S
                have hre : (∑ z' : Z, ((∏ j : Fin n, p (S j)) * p z') * β) =
                    ((∏ j : Fin n, p (S j)) * β) * ∑ z' : Z, p z' := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun z' _ => by ring
                rw [hre, hp_sum, mul_one]
              simp_rw [h1]
              rw [← Finset.sum_mul, hw_sum, one_mul]
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hinner]
  calc
    (n : ℝ)⁻¹ *
        |∑ i : Fin n, ∑ S : Fin n → Z, ∑ z' : Z,
          (∏ j : Fin n, p (S j)) * p z' *
            (loss (A S) z' - loss (A (Function.update S i z')) z')|
        ≤ (n : ℝ)⁻¹ * ((n : ℝ) * β) :=
          mul_le_mul_of_nonneg_left hbound_sum (inv_nonneg.mpr hn_pos.le)
    _ = β := by rw [← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul]

/-- **CoupledContext Generalization Lift:** for any `CoupledContext` with IID sampling and
noise-conditioned uniform loss stability `∀ ω, UniformLossStable (ctx.train ω) ctx.setting.pointLoss β`,
the noise-averaged expected generalization gap is at most `β`. -/
theorem coupledContext_uniformStability_expected_genGap_le
    {X Y O Θ U Ω : Type*}
    [Fintype X] [Fintype Y] [Fintype Ω]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace Ω]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y] [MeasurableSingletonClass Ω]
    {n : ℕ} (hn : 1 ≤ n)
    (ctx : CoupledContext X Y O Θ U Ω n)
    [IsProbabilityMeasure ctx.setting.law]
    [IsProbabilityMeasure ctx.noiseLaw]
    (hiid : Sampling.IID ctx.setting.law ctx.setting.sampling)
    {β : ℝ}
    (hstab : ∀ ω : Ω, UniformLossStable (ctx.train ω) ctx.setting.pointLoss β) :
    |∫ ω, (∫ S, (ctx.setting.risk (ctx.train ω S) - ctx.setting.empRisk S (ctx.train ω S))
        ∂ctx.setting.sampling) ∂ctx.noiseLaw| ≤ β := by
  rw [integral_eq_sum_toReal ctx.noiseLaw]
  have hω_sum : ∑ ω : Ω, (ctx.noiseLaw {ω}).toReal = 1 :=
    sum_singleton_toReal_eq_one ctx.noiseLaw
  calc
    |∑ ω : Ω, (ctx.noiseLaw {ω}).toReal *
        ∫ S, (ctx.setting.risk (ctx.train ω S) - ctx.setting.empRisk S (ctx.train ω S))
          ∂ctx.setting.sampling|
        ≤ ∑ ω : Ω, |(ctx.noiseLaw {ω}).toReal *
            ∫ S, (ctx.setting.risk (ctx.train ω S) - ctx.setting.empRisk S (ctx.train ω S))
              ∂ctx.setting.sampling| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ω : Ω, (ctx.noiseLaw {ω}).toReal * β := by
          refine Finset.sum_le_sum fun ω _ => ?_
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          rw [hiid]
          exact uniformStability_expected_genGap_le hn ctx.setting.law (ctx.train ω)
            ctx.setting.pointLoss (hstab ω)
    _ = β := by rw [← Finset.sum_mul, hω_sum, one_mul]

/-! ### Hamming Telescoping & Explicit Finite-Space Optimal Maximal Coupling -/

/-- Hamming count of differing coordinates between two datasets `S, S' : Fin n → Z`. -/
def datasetHammingCount {n : ℕ} {Z : Type*} (S S' : Fin n → Z) : ℕ :=
  (Finset.univ.filter fun i : Fin n => S i ≠ S' i).card

/-- **Hamming Telescoping Lemma for Uniform Loss Stability:**
replacing `K = datasetHammingCount S S'` coordinates changes the loss on any point `z` by at
most `K * β`. -/
theorem uniformStability_hamming_telescoping {n : ℕ} {Z Θ : Type*}
    {A : (Fin n → Z) → Θ} {loss : Θ → Z → ℝ} {β : ℝ}
    (hstab : UniformLossStable A loss β)
    (S S' : Fin n → Z) (z : Z) :
    |loss (A S') z - loss (A S) z| ≤ (datasetHammingCount S S' : ℝ) * β := by
  let hybrid : ℕ → Fin n → Z := fun k i => if i.val < k then S' i else S i
  have hrec : ∀ k : ℕ, k ≤ n →
      |loss (A (hybrid k)) z - loss (A S) z| ≤
        ((Finset.univ.filter fun i : Fin n => i.val < k ∧ S i ≠ S' i).card : ℝ) * β := by
    intro k hk
    induction k with
    | zero =>
      have h0 : hybrid 0 = S := by
        funext i
        simp [hybrid]
      have hfilt : (Finset.univ.filter fun i : Fin n => i.val < 0 ∧ S i ≠ S' i) = ∅ := by
        ext i; simp
      rw [h0, hfilt]
      simp
    | succ m ih =>
      have hm_lt : m < n := hk
      have ih' := ih (Nat.le_of_lt hm_lt)
      let im : Fin n := ⟨m, hm_lt⟩
      have hstep_eq : hybrid (m + 1) = Function.update (hybrid m) im (S' im) := by
        funext j
        by_cases hj : j = im
        · subst hj
          simp [hybrid, im]
        · have hne : j.val ≠ m := fun h => hj (Fin.ext h)
          rw [Function.update_of_ne hj]
          simp only [hybrid]
          by_cases hlt : j.val < m
          · have hlt' : j.val < m + 1 := Nat.lt_succ_of_lt hlt
            simp [hlt, hlt']
          · have hlt' : ¬ (j.val < m + 1) := by omega
            simp [hlt, hlt']
      by_cases heq : S im = S' im
      · have hsame : hybrid (m + 1) = hybrid m := by
          rw [hstep_eq]
          have hcur : hybrid m im = S' im := by
            simp [hybrid, im, heq]
          rw [← hcur, Function.update_eq_self]
        have hfilt :
            (Finset.univ.filter fun i : Fin n => i.val < m + 1 ∧ S i ≠ S' i) =
              (Finset.univ.filter fun i : Fin n => i.val < m ∧ S i ≠ S' i) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hlt, hne⟩
            refine ⟨?_, hne⟩
            by_contra hge
            have hi_eq : i = im := Fin.ext (show i.val = m by omega)
            rw [hi_eq] at hne
            exact hne heq
          · rintro ⟨hlt, hne⟩
            exact ⟨Nat.lt_succ_of_lt hlt, hne⟩
        rw [hsame, hfilt]
        exact ih'
      · have hfilt :
            (Finset.univ.filter fun i : Fin n => i.val < m + 1 ∧ S i ≠ S' i) =
              insert im (Finset.univ.filter fun i : Fin n => i.val < m ∧ S i ≠ S' i) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · rintro ⟨hlt, hne⟩
            by_cases hi : i.val = m
            · left; exact Fin.ext hi
            · right; exact ⟨by omega, hne⟩
          · rintro (rfl | ⟨hlt, hne⟩)
            · exact ⟨Nat.lt_succ_self m, heq⟩
            · exact ⟨Nat.lt_succ_of_lt hlt, hne⟩
        have hnotmem : im ∉ Finset.univ.filter (fun i : Fin n => i.val < m ∧ S i ≠ S' i) := by
          simp [im]
        rw [hfilt, Finset.card_insert_of_notMem hnotmem, Nat.cast_add, Nat.cast_one, add_mul,
          one_mul]
        have hstep : |loss (A (hybrid (m + 1))) z - loss (A (hybrid m)) z| ≤ β := by
          rw [hstep_eq, abs_sub_comm]
          exact hstab (hybrid m) im (S' im) z
        calc
          |loss (A (hybrid (m + 1))) z - loss (A S) z|
              = |(loss (A (hybrid (m + 1))) z - loss (A (hybrid m)) z) +
                  (loss (A (hybrid m)) z - loss (A S) z)| := by ring_nf
          _ ≤ |loss (A (hybrid (m + 1))) z - loss (A (hybrid m)) z| +
                |loss (A (hybrid m)) z - loss (A S) z| := abs_add_le _ _
          _ ≤ β + ((Finset.univ.filter fun i : Fin n => i.val < m ∧ S i ≠ S' i).card : ℝ) * β :=
                add_le_add hstep ih'
          _ = ((Finset.univ.filter fun i : Fin n => i.val < m ∧ S i ≠ S' i).card : ℝ) * β + β :=
                add_comm _ _
  have hfinal := hrec n le_rfl
  have hn_eq : hybrid n = S' := by
    funext i
    simp [hybrid, i.isLt]
  have hfilt_n :
      (Finset.univ.filter fun i : Fin n => i.val < n ∧ S i ≠ S' i) =
        (Finset.univ.filter fun i : Fin n => S i ≠ S' i) := by
    ext i
    simp
  rw [hn_eq, hfilt_n] at hfinal
  exact hfinal

/-- Exact finite-space formula for total variation distance:
`(tvDist ρ ρ').toReal = ∑ z, ((ρ {z}).toReal - min (ρ {z}).toReal (ρ' {z}).toReal)`. -/
theorem tvDist_eq_sum_sub_min {Z : Type*} [Fintype Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] (ρ ρ' : Measure Z)
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ'] :
    (Probability.tvDist ρ ρ').toReal =
      ∑ z : Z, ((ρ {z}).toReal - min (ρ {z}).toReal (ρ' {z}).toReal) := by
  let p : Z → ℝ := fun z => (ρ {z}).toReal
  let q : Z → ℝ := fun z => (ρ' {z}).toReal
  let a : Z → ℝ := fun z => p z - min (p z) (q z)
  let b : Z → ℝ := fun z => q z - min (p z) (q z)
  have ha_nn : ∀ z, 0 ≤ a z := fun z => sub_nonneg.mpr (min_le_left _ _)
  have hb_nn : ∀ z, 0 ≤ b z := fun z => sub_nonneg.mpr (min_le_right _ _)
  have hsum_eq : ∑ z : Z, a z = ∑ z : Z, b z := by
    have hp1 : ∑ z : Z, p z = 1 := sum_singleton_toReal_eq_one ρ
    have hq1 : ∑ z : Z, q z = 1 := sum_singleton_toReal_eq_one ρ'
    dsimp only [a, b]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hp1, hq1]
  have hsub : ∀ z, p z - q z = a z - b z := fun z => by dsimp only [a, b]; ring
  apply le_antisymm
  · have htv_le : Probability.tvDist ρ ρ' ≤ ENNReal.ofReal (∑ z : Z, a z) := by
      refine iSup₂_le fun s _ => ENNReal.ofReal_le_ofReal ?_
      rw [measure_toReal_eq_sum ρ s, measure_toReal_eq_sum ρ' s]
      have hdiff :
          (∑ z : Z, if z ∈ s then p z else 0) - (∑ z : Z, if z ∈ s then q z else 0) =
            ∑ z : Z, if z ∈ s then (a z - b z) else 0 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hz : z ∈ s
        · simp [hz, hsub z]
        · simp [hz]
      change |(∑ z : Z, if z ∈ s then p z else 0) - (∑ z : Z, if z ∈ s then q z else 0)| ≤ _
      rw [hdiff, abs_le]
      constructor
      · have hle : ∑ z : Z, (if z ∈ s then (a z - b z) else 0) ≥ ∑ z : Z, -b z := by
          refine Finset.sum_le_sum fun z _ => ?_
          by_cases hz : z ∈ s
          · simp only [hz, ↓reduceIte]; linarith [ha_nn z]
          · simp only [hz, ↓reduceIte]; linarith [hb_nn z]
        rw [Finset.sum_neg_distrib, ← hsum_eq] at hle
        exact hle
      · refine Finset.sum_le_sum fun z _ => ?_
        by_cases hz : z ∈ s
        · simp only [hz, ↓reduceIte]; linarith [hb_nn z]
        · simp only [hz, ↓reduceIte]; exact ha_nn z
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top htv_le
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun z _ => ha_nn z)] at hto
  · let sPos : Set Z := {z | q z ≤ p z}
    have hsPos : MeasurableSet sPos := sPos.toFinite.measurableSet
    have heval : (ρ sPos).toReal - (ρ' sPos).toReal = ∑ z : Z, a z := by
      rw [measure_toReal_eq_sum ρ sPos, measure_toReal_eq_sum ρ' sPos, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : q z ≤ p z
      · have hmem : z ∈ sPos := hz
        simp only [hmem, ↓reduceIte, a, p, q]
        rw [min_eq_right hz]
      · have hnot : z ∉ sPos := hz
        have hlt : p z ≤ q z := le_of_not_ge hz
        simp only [hnot, ↓reduceIte, sub_self, a, p, q]
        rw [min_eq_left hlt, sub_self]
    have hle := abs_measure_real_sub_le_tvDist_toReal ρ ρ' hsPos
    rw [heval, abs_of_nonneg (Finset.sum_nonneg fun z _ => ha_nn z)] at hle
    exact hle

/-- **Explicit Optimal Maximal Coupling on Finite Spaces:**
for any two probability measures `ρ, ρ'` on a finite space `Z`, there exists an explicit joint
probability table `γ : Z × Z → ℝ` with marginals `ρ` and `ρ'` whose exact disagreement probability
`Pr_{(z, z') ~ γ}[z ≠ z']` equals `(tvDist ρ ρ').toReal`. -/
theorem exists_optimal_maximal_coupling {Z : Type*} [Fintype Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] (ρ ρ' : Measure Z)
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ'] :
    ∃ γ : Z → Z → ℝ,
      (∀ z z', 0 ≤ γ z z') ∧
      (∀ z, ∑ z' : Z, γ z z' = (ρ {z}).toReal) ∧
      (∀ z', ∑ z : Z, γ z z' = (ρ' {z'}).toReal) ∧
      (∑ z : Z, ∑ z' : Z, (if z ≠ z' then γ z z' else 0)) = (Probability.tvDist ρ ρ').toReal := by
  let p : Z → ℝ := fun z => (ρ {z}).toReal
  let q : Z → ℝ := fun z => (ρ' {z}).toReal
  let m : Z → ℝ := fun z => min (p z) (q z)
  let a : Z → ℝ := fun z => p z - m z
  let b : Z → ℝ := fun z => q z - m z
  let α : ℝ := ∑ z : Z, a z
  have hp_nn : ∀ z, 0 ≤ p z := fun _ => ENNReal.toReal_nonneg
  have hq_nn : ∀ z, 0 ≤ q z := fun _ => ENNReal.toReal_nonneg
  have hm_nn : ∀ z, 0 ≤ m z := fun z => le_min (hp_nn z) (hq_nn z)
  have ha_nn : ∀ z, 0 ≤ a z := fun z => sub_nonneg.mpr (min_le_left _ _)
  have hb_nn : ∀ z, 0 ≤ b z := fun z => sub_nonneg.mpr (min_le_right _ _)
  have hα_nn : 0 ≤ α := Finset.sum_nonneg fun z _ => ha_nn z
  have hα_tv : α = (Probability.tvDist ρ ρ').toReal := (tvDist_eq_sum_sub_min ρ ρ').symm
  have hp1 : ∑ z : Z, p z = 1 := sum_singleton_toReal_eq_one ρ
  have hq1 : ∑ z : Z, q z = 1 := sum_singleton_toReal_eq_one ρ'
  have hb_sum : ∑ z : Z, b z = α := by
    dsimp only [α, a, b]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hp1, hq1]
  have hab_zero : ∀ z, a z * b z = 0 := by
    intro z
    rcases le_total (p z) (q z) with hle | hle
    · have ha0 : a z = 0 := by dsimp only [a, m]; rw [min_eq_left hle, sub_self]
      rw [ha0, zero_mul]
    · have hb0 : b z = 0 := by dsimp only [b, m]; rw [min_eq_right hle, sub_self]
      rw [hb0, mul_zero]
  rcases eq_or_lt_of_le hα_nn with hα0 | hα_pos
  · have ha0 : ∀ z, a z = 0 := fun z =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => ha_nn y)).mp hα0.symm z (Finset.mem_univ z)
    have hb0 : ∀ z, b z = 0 := fun z =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hb_nn y)).mp
        (hb_sum.trans hα0.symm) z (Finset.mem_univ z)
    have hpq : ∀ z, p z = q z := by
      intro z
      have h1 : p z = m z := sub_eq_zero.mp (ha0 z)
      have h2 : q z = m z := sub_eq_zero.mp (hb0 z)
      exact h1.trans h2.symm
    refine ⟨fun z z' => if z = z' then p z else 0, ?_, ?_, ?_, ?_⟩
    · intro z z'
      by_cases h : z = z'
      · subst h; simp [hp_nn]
      · simp [h]
    · intro z
      have hpt : ∀ z' : Z, (if z = z' then p z else 0) = if z' = z then p z else 0 := by
        intro z'
        by_cases h : z' = z
        · subst h; simp
        · simp [h, Ne.symm h]
      simp_rw [hpt]
      simp [p]
    · intro z'
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact hpq z'
    · have h0 : ∀ z z' : Z, (if z ≠ z' then (if z = z' then p z else 0) else 0) = 0 := by
        intro z z'; by_cases h : z = z' <;> simp [h]
      simp_rw [h0]
      simp [← hα_tv, ← hα0]
  · have hα_ne : α ≠ 0 := ne_of_gt hα_pos
    refine ⟨fun z z' => (if z = z' then m z else 0) + (a z * b z') / α, ?_, ?_, ?_, ?_⟩
    · intro z z'
      refine add_nonneg ?_ (div_nonneg (mul_nonneg (ha_nn z) (hb_nn z')) hα_nn)
      by_cases h : z = z'
      · subst h; simp [hm_nn]
      · simp [h]
    · intro z
      rw [Finset.sum_add_distrib]
      have hdiag : (∑ z' : Z, if z = z' then m z else 0) = m z := by
        have hpt : ∀ z' : Z, (if z = z' then m z else 0) = if z' = z then m z else 0 := by
          intro z'
          by_cases h : z' = z
          · subst h; simp
          · simp [h, Ne.symm h]
        simp_rw [hpt]
        simp
      have hoff : (∑ z' : Z, (a z * b z') / α) = a z := by
        have hre : (∑ z' : Z, (a z * b z') / α) = (a z / α) * ∑ z' : Z, b z' := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z' _ => by ring
        rw [hre, hb_sum, div_mul_cancel₀ _ hα_ne]
      rw [hdiag, hoff]
      dsimp only [a, p]
      ring
    · intro z'
      rw [Finset.sum_add_distrib]
      have hdiag : (∑ z : Z, if z = z' then m z else 0) = m z' := by simp
      have hoff : (∑ z : Z, (a z * b z') / α) = b z' := by
        have hre : (∑ z : Z, (a z * b z') / α) = (∑ z : Z, a z) * (b z' / α) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun z _ => by ring
        rw [hre]
        change α * (b z' / α) = b z'
        rw [mul_div_cancel₀ _ hα_ne]
      rw [hdiag, hoff]
      dsimp only [b, q]
      ring
    · have hpt : ∀ z z' : Z,
          (if z ≠ z' then (if z = z' then m z else 0) + (a z * b z') / α else 0) =
            (a z * b z') / α := by
        intro z z'
        by_cases h : z = z'
        · subst h
          simp [hab_zero z]
        · simp [h]
      simp_rw [hpt]
      have htot : (∑ z : Z, ∑ z' : Z, (a z * b z') / α) = (∑ z : Z, a z) * (∑ z' : Z, b z') / α := by
        have hinner : ∀ z : Z, (∑ z' : Z, (a z * b z') / α) = (a z / α) * ∑ z' : Z, b z' := by
          intro z
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z' _ => by ring
        simp_rw [hinner, ← Finset.sum_mul]
        rw [← Finset.sum_div]
        ring
      rw [htot, hb_sum]
      change α * α / α = (Probability.tvDist ρ ρ').toReal
      rw [mul_div_cancel_right₀ _ hα_ne, hα_tv]

/-- Product-coupling identity: for any coupling table `γ` with marginals `ρ, ρ'`, the `n`-fold
product coupling `Γ(S, S') = ∏ i, γ (S i) (S' i)` has exact marginals `sampleLaw ρ n` and
`sampleLaw ρ' n`, and expected coordinate-disagreement indicator at each `i` equal to `γ`'s
disagreement probability. -/
private lemma product_coupling_properties {n : ℕ} {Z : Type*} [Fintype Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] (ρ ρ' : Measure Z)
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ']
    (γ : Z → Z → ℝ)
    (hγ_nn : ∀ z z', 0 ≤ γ z z')
    (hγ_l : ∀ z, ∑ z' : Z, γ z z' = (ρ {z}).toReal)
    (hγ_r : ∀ z', ∑ z : Z, γ z z' = (ρ' {z'}).toReal)
    (hγ_ne : ∑ z : Z, ∑ z' : Z, (if z ≠ z' then γ z z' else 0) = (Probability.tvDist ρ ρ').toReal) :
    (∀ S S' : Fin n → Z, 0 ≤ ∏ i : Fin n, γ (S i) (S' i)) ∧
    (∀ S : Fin n → Z, ∑ S' : Fin n → Z, (∏ i : Fin n, γ (S i) (S' i)) =
      ∏ i : Fin n, (ρ {S i}).toReal) ∧
    (∀ S' : Fin n → Z, ∑ S : Fin n → Z, (∏ i : Fin n, γ (S i) (S' i)) =
      ∏ i : Fin n, (ρ' {S' i}).toReal) ∧
    (∀ i : Fin n,
      (∑ S : Fin n → Z, ∑ S' : Fin n → Z,
        (∏ j : Fin n, γ (S j) (S' j)) * (if S i ≠ S' i then (1 : ℝ) else 0)) =
        (Probability.tvDist ρ ρ').toReal) := by
  have hγ_tot : ∑ p : Z × Z, γ p.1 p.2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [hγ_l]
    exact sum_singleton_toReal_eq_one ρ
  refine ⟨fun S S' => Finset.prod_nonneg fun i _ => hγ_nn (S i) (S' i), ?_, ?_, ?_⟩
  · intro S
    rw [← Fintype.prod_sum (fun (i : Fin n) (z' : Z) => γ (S i) z')]
    refine Finset.prod_congr rfl fun i _ => hγ_l (S i)
  · intro S'
    rw [← Fintype.prod_sum (fun (i : Fin n) (z : Z) => γ z (S' i))]
    refine Finset.prod_congr rfl fun i _ => hγ_r (S' i)
  · intro i
    let e : (Fin n → Z × Z) ≃ (Fin n → Z) × (Fin n → Z) :=
      { toFun := fun f => (fun j => (f j).1, fun j => (f j).2)
        invFun := fun pair j => (pair.1 j, pair.2 j)
        left_inv := fun f => by funext j; exact Prod.eta (f j)
        right_inv := fun pair => by cases pair; rfl }
    rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e]
    let g : Fin n → (Z × Z) → ℝ := fun j p =>
      if j = i then (if p.1 ≠ p.2 then γ p.1 p.2 else 0) else γ p.1 p.2
    have hpt : ∀ f : Fin n → Z × Z,
        (∏ j : Fin n, γ ((e f).1 j) ((e f).2 j)) * (if (e f).1 i ≠ (e f).2 i then (1 : ℝ) else 0) =
          ∏ j : Fin n, g j (f j) := by
      intro f
      simp only [e, Equiv.coe_fn_mk]
      rw [← Finset.mul_prod_erase Finset.univ (fun j => g j (f j)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ (fun j => γ (f j).1 (f j).2) (Finset.mem_univ i)]
      have hrest :
          ∏ j ∈ Finset.univ.erase i, g j (f j) =
            ∏ j ∈ Finset.univ.erase i, γ (f j).1 (f j).2 := by
        refine Finset.prod_congr rfl fun j hj => ?_
        simp [g, Finset.ne_of_mem_erase hj]
      rw [hrest]
      simp only [g, ↓reduceIte]
      by_cases hne : (f i).1 ≠ (f i).2 <;> simp [hne]
    simp_rw [hpt]
    rw [← Fintype.prod_sum g, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hrest : ∏ j ∈ Finset.univ.erase i, ∑ p : Z × Z, g j p = 1 := by
      refine Finset.prod_eq_one fun j hj => ?_
      have hne : j ≠ i := Finset.ne_of_mem_erase hj
      simp only [g, hne, ↓reduceIte]
      exact hγ_tot
    rw [hrest, mul_one]
    simp only [g, ↓reduceIte]
    rw [Fintype.sum_prod_type]
    exact hγ_ne

/-- **Product-Measure Total Variation Subadditivity:**
for any probability measures `ρ, ρ'` on a finite space `Z`,
`(tvDist (sampleLaw ρ n) (sampleLaw ρ' n)).toReal ≤ n * (tvDist ρ ρ').toReal`. -/
theorem tvDist_sampleLaw_le {n : ℕ} {Z : Type*} [Fintype Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] (ρ ρ' : Measure Z)
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ'] :
    (Probability.tvDist (StatLean.StatisticalLearning.sampleLaw ρ n)
      (StatLean.StatisticalLearning.sampleLaw ρ' n)).toReal ≤
      (n : ℝ) * (Probability.tvDist ρ ρ').toReal := by
  have : MeasurableSingletonClass (Fin n → Z) := measurableSingletonClass_fin_fun
  obtain ⟨γ, hγ_nn, hγ_l, hγ_r, hγ_ne⟩ := exists_optimal_maximal_coupling ρ ρ'
  obtain ⟨hΓ_nn, hΓ_l, hΓ_r, hΓ_coord⟩ :=
    product_coupling_properties (n := n) ρ ρ' γ hγ_nn hγ_l hγ_r hγ_ne
  have htv_le :
      Probability.tvDist (StatLean.StatisticalLearning.sampleLaw ρ n)
        (StatLean.StatisticalLearning.sampleLaw ρ' n) ≤
        ENNReal.ofReal ((n : ℝ) * (Probability.tvDist ρ ρ').toReal) := by
    refine iSup₂_le fun E _ => ENNReal.ofReal_le_ofReal ?_
    rw [measure_toReal_eq_sum (StatLean.StatisticalLearning.sampleLaw ρ n) E,
      measure_toReal_eq_sum (StatLean.StatisticalLearning.sampleLaw ρ' n) E]
    have hdiff :
        (∑ S : Fin n → Z, if S ∈ E then (StatLean.StatisticalLearning.sampleLaw ρ n {S}).toReal else 0) -
        (∑ S' : Fin n → Z, if S' ∈ E then (StatLean.StatisticalLearning.sampleLaw ρ' n {S'}).toReal else 0) =
          ∑ S : Fin n → Z, ∑ S' : Fin n → Z,
            (∏ j : Fin n, γ (S j) (S' j)) *
              ((if S ∈ E then (1 : ℝ) else 0) - (if S' ∈ E then (1 : ℝ) else 0)) := by
      have h1 :
          (∑ S : Fin n → Z, if S ∈ E then (StatLean.StatisticalLearning.sampleLaw ρ n {S}).toReal else 0) =
            ∑ S : Fin n → Z, ∑ S' : Fin n → Z,
              (∏ j : Fin n, γ (S j) (S' j)) * (if S ∈ E then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [sampleLaw_singleton_toReal, ← hΓ_l S, ← Finset.sum_mul]
        by_cases hS : S ∈ E <;> simp [hS]
      have h2 :
          (∑ S' : Fin n → Z, if S' ∈ E then (StatLean.StatisticalLearning.sampleLaw ρ' n {S'}).toReal else 0) =
            ∑ S : Fin n → Z, ∑ S' : Fin n → Z,
              (∏ j : Fin n, γ (S j) (S' j)) * (if S' ∈ E then (1 : ℝ) else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S' _ => ?_
        rw [sampleLaw_singleton_toReal, ← hΓ_r S', ← Finset.sum_mul]
        by_cases hS' : S' ∈ E <;> simp [hS']
      rw [h1, h2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun S' _ => by ring
    rw [hdiff]
    calc
      |∑ S : Fin n → Z, ∑ S' : Fin n → Z,
          (∏ j : Fin n, γ (S j) (S' j)) *
            ((if S ∈ E then (1 : ℝ) else 0) - (if S' ∈ E then (1 : ℝ) else 0))|
          ≤ ∑ S : Fin n → Z, ∑ S' : Fin n → Z,
              |(∏ j : Fin n, γ (S j) (S' j)) *
                ((if S ∈ E then (1 : ℝ) else 0) - (if S' ∈ E then (1 : ℝ) else 0))| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun S _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ S : Fin n → Z, ∑ S' : Fin n → Z,
            (∏ j : Fin n, γ (S j) (S' j)) *
              ∑ i : Fin n, (if S i ≠ S' i then (1 : ℝ) else 0) := by
            refine Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun S' _ => ?_
            rw [abs_mul, abs_of_nonneg (hΓ_nn S S')]
            refine mul_le_mul_of_nonneg_left ?_ (hΓ_nn S S')
            by_cases hEq : S = S'
            · subst hEq
              simp
            · have hex : ∃ i : Fin n, S i ≠ S' i := by
                by_contra hall
                push Not at hall
                exact hEq (funext hall)
              obtain ⟨i₀, hi₀⟩ := hex
              have hge1 : (1 : ℝ) ≤ ∑ i : Fin n, (if S i ≠ S' i then (1 : ℝ) else 0) := by
                have hsingle := Finset.single_le_sum
                  (f := fun i : Fin n => if S i ≠ S' i then (1 : ℝ) else 0)
                  (fun i _ => by split_ifs <;> norm_num) (Finset.mem_univ i₀)
                simpa [hi₀] using hsingle
              have hle1 : |(if S ∈ E then (1 : ℝ) else 0) - (if S' ∈ E then (1 : ℝ) else 0)| ≤ 1 := by
                by_cases h1 : S ∈ E <;> by_cases h2 : S' ∈ E <;> simp [h1, h2]
              exact hle1.trans hge1
      _ = ∑ i : Fin n, ∑ S : Fin n → Z, ∑ S' : Fin n → Z,
            (∏ j : Fin n, γ (S j) (S' j)) * (if S i ≠ S' i then (1 : ℝ) else 0) := by
            simp_rw [Finset.mul_sum]
            conv_lhs =>
              arg 2
              ext S
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
      _ = (n : ℝ) * (Probability.tvDist ρ ρ').toReal := by
            simp_rw [hΓ_coord]
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top htv_le
  rwa [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg n) ENNReal.toReal_nonneg)] at hto

/-- **Theorem 1B.1 (Naive Trained-Learner TV Transfer — `O(B (n + 1) ε)` Baseline):**
without algorithmic stability, transferring a trained learner `A` between distributions `ρ` and `ρ'`
with `(tvDist ρ ρ').toReal ≤ ε` and `[0, B]`-bounded loss degrades linearly in sample size `n` as
`B * (n + 1) * ε` (combining product-sample TV `≤ n * ε` and evaluation TV `≤ ε`). -/
theorem trained_learner_naive_tv_transfer
    {n : ℕ} {Z Θ : Type*} [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (ρ ρ' : Measure Z) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ']
    (A : (Fin n → Z) → Θ) (loss : Θ → Z → ℝ) {B ε : ℝ}
    (hbound : ∀ θ z, 0 ≤ loss θ z ∧ loss θ z ≤ B)
    (htv : (Probability.tvDist ρ ρ').toReal ≤ ε) :
    |∫ S', StatLean.StatisticalLearning.risk ρ' loss (A S')
        ∂(StatLean.StatisticalLearning.sampleLaw ρ' n) -
      ∫ S, StatLean.StatisticalLearning.risk ρ loss (A S)
        ∂(StatLean.StatisticalLearning.sampleLaw ρ n)| ≤
      B * ((n : ℝ) + 1) * ε := by
  have : MeasurableSingletonClass (Fin n → Z) := measurableSingletonClass_fin_fun
  obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure ρ
  have hB0 : 0 ≤ B := le_trans (hbound (A (fun _ => z₀)) z₀).1 (hbound (A (fun _ => z₀)) z₀).2
  have hrisk_bound : ∀ θ, 0 ≤ StatLean.StatisticalLearning.risk ρ loss θ ∧
      StatLean.StatisticalLearning.risk ρ loss θ ≤ B := by
    intro θ
    unfold StatLean.StatisticalLearning.risk
    rw [integral_eq_sum_toReal ρ]
    constructor
    · exact Finset.sum_nonneg fun z _ => mul_nonneg ENNReal.toReal_nonneg (hbound θ z).1
    · calc
        ∑ z : Z, (ρ {z}).toReal * loss θ z
            ≤ ∑ z : Z, (ρ {z}).toReal * B :=
              Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hbound θ z).2 ENNReal.toReal_nonneg
        _ = B := by rw [← Finset.sum_mul, sum_singleton_toReal_eq_one ρ, one_mul]
  have heval_shift :
      |∫ S', (StatLean.StatisticalLearning.risk ρ' loss (A S') -
          StatLean.StatisticalLearning.risk ρ loss (A S'))
          ∂(StatLean.StatisticalLearning.sampleLaw ρ' n)| ≤ B * (Probability.tvDist ρ ρ').toReal := by
    rw [integral_sampleLaw_eq_sum]
    calc
      |∑ S' : Fin n → Z, (∏ j : Fin n, (ρ' {S' j}).toReal) *
          (StatLean.StatisticalLearning.risk ρ' loss (A S') -
            StatLean.StatisticalLearning.risk ρ loss (A S'))|
          ≤ ∑ S' : Fin n → Z, |(∏ j : Fin n, (ρ' {S' j}).toReal) *
              (StatLean.StatisticalLearning.risk ρ' loss (A S') -
                StatLean.StatisticalLearning.risk ρ loss (A S'))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ S' : Fin n → Z, (∏ j : Fin n, (ρ' {S' j}).toReal) * (B * (Probability.tvDist ρ ρ').toReal) := by
            refine Finset.sum_le_sum fun S' _ => ?_
            have hw : 0 ≤ ∏ j : Fin n, (ρ' {S' j}).toReal :=
              Finset.prod_nonneg fun j _ => ENNReal.toReal_nonneg
            rw [abs_mul, abs_of_nonneg hw]
            refine mul_le_mul_of_nonneg_left ?_ hw
            rw [Probability.tvDist_comm]
            exact abs_integral_sub_le_bound_mul_tvDist ρ' ρ (measurable_of_countable _)
              (hbound (A S'))
      _ = B * (Probability.tvDist ρ ρ').toReal := by
            rw [← Finset.sum_mul, sum_sampleLaw_weights_eq_one ρ', one_mul]
  have htrain_shift :
      |∫ S', StatLean.StatisticalLearning.risk ρ loss (A S')
          ∂(StatLean.StatisticalLearning.sampleLaw ρ' n) -
        ∫ S, StatLean.StatisticalLearning.risk ρ loss (A S)
          ∂(StatLean.StatisticalLearning.sampleLaw ρ n)| ≤
        B * (n : ℝ) * (Probability.tvDist ρ ρ').toReal := by
    have h1 := abs_integral_sub_le_bound_mul_tvDist
      (StatLean.StatisticalLearning.sampleLaw ρ' n)
      (StatLean.StatisticalLearning.sampleLaw ρ n)
      (f := fun S => StatLean.StatisticalLearning.risk ρ loss (A S))
      (measurable_of_countable _) (fun S => hrisk_bound (A S))
    rw [Probability.tvDist_comm] at h1
    calc
      _ ≤ B * (Probability.tvDist (StatLean.StatisticalLearning.sampleLaw ρ n)
            (StatLean.StatisticalLearning.sampleLaw ρ' n)).toReal := h1
      _ ≤ B * ((n : ℝ) * (Probability.tvDist ρ ρ').toReal) :=
            mul_le_mul_of_nonneg_left (tvDist_sampleLaw_le ρ ρ') hB0
      _ = B * (n : ℝ) * (Probability.tvDist ρ ρ').toReal := by ring
  have hdecomp :
      (∫ S', StatLean.StatisticalLearning.risk ρ' loss (A S')
          ∂(StatLean.StatisticalLearning.sampleLaw ρ' n)) -
      (∫ S, StatLean.StatisticalLearning.risk ρ loss (A S)
          ∂(StatLean.StatisticalLearning.sampleLaw ρ n)) =
      (∫ S', (StatLean.StatisticalLearning.risk ρ' loss (A S') -
          StatLean.StatisticalLearning.risk ρ loss (A S'))
          ∂(StatLean.StatisticalLearning.sampleLaw ρ' n)) +
      ((∫ S', StatLean.StatisticalLearning.risk ρ loss (A S')
          ∂(StatLean.StatisticalLearning.sampleLaw ρ' n)) -
        (∫ S, StatLean.StatisticalLearning.risk ρ loss (A S)
          ∂(StatLean.StatisticalLearning.sampleLaw ρ n))) := by
    rw [integral_sub
      (integrable_of_fintype _ _)
      (integrable_of_fintype _ _)]
    ring
  rw [hdecomp]
  calc
    |(∫ S', (StatLean.StatisticalLearning.risk ρ' loss (A S') -
          StatLean.StatisticalLearning.risk ρ loss (A S'))
          ∂(StatLean.StatisticalLearning.sampleLaw ρ' n)) +
      ((∫ S', StatLean.StatisticalLearning.risk ρ loss (A S')
          ∂(StatLean.StatisticalLearning.sampleLaw ρ' n)) -
        (∫ S, StatLean.StatisticalLearning.risk ρ loss (A S)
          ∂(StatLean.StatisticalLearning.sampleLaw ρ n)))|
        ≤ |∫ S', (StatLean.StatisticalLearning.risk ρ' loss (A S') -
            StatLean.StatisticalLearning.risk ρ loss (A S'))
            ∂(StatLean.StatisticalLearning.sampleLaw ρ' n)| +
          |∫ S', StatLean.StatisticalLearning.risk ρ loss (A S')
            ∂(StatLean.StatisticalLearning.sampleLaw ρ' n) -
            ∫ S, StatLean.StatisticalLearning.risk ρ loss (A S)
            ∂(StatLean.StatisticalLearning.sampleLaw ρ n)| := abs_add_le _ _
    _ ≤ B * (Probability.tvDist ρ ρ').toReal + B * (n : ℝ) * (Probability.tvDist ρ ρ').toReal :=
          add_le_add heval_shift htrain_shift
    _ = B * ((n : ℝ) + 1) * (Probability.tvDist ρ ρ').toReal := by ring
    _ ≤ B * ((n : ℝ) + 1) * ε :=
          mul_le_mul_of_nonneg_left htv (mul_nonneg hB0 (by positivity))

/-- **Theorem 1B.2 (Tight Stability-Backed Trained-Learner `NearTransfer` — Closing `FOUNDATIONS.md §5.4`):**
coupling `S ~ ρ^⊗n` and `S' ~ (ρ')^⊗n` coordinatewise via the optimal maximal coupling (`E[K] = n * TV(ρ, ρ')`)
and telescoping `K` replace-one swaps via `UniformLossStable A loss β` tightens the trained-learner
transfer error from `B * (n + 1) * ε` down to **`(B + n * β) * ε`**. -/
theorem trained_learner_stability_near_transfer
    {n : ℕ} {Z Θ : Type*} [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (ρ ρ' : Measure Z) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ']
    (A : (Fin n → Z) → Θ) (loss : Θ → Z → ℝ) {B β ε : ℝ}
    (hbound : ∀ θ z, 0 ≤ loss θ z ∧ loss θ z ≤ B)
    (hstab : UniformLossStable A loss β)
    (hβ : 0 ≤ β)
    (htv : (Probability.tvDist ρ ρ').toReal ≤ ε) :
    |∫ S', StatLean.StatisticalLearning.risk ρ' loss (A S')
        ∂(StatLean.StatisticalLearning.sampleLaw ρ' n) -
      ∫ S, StatLean.StatisticalLearning.risk ρ loss (A S)
        ∂(StatLean.StatisticalLearning.sampleLaw ρ n)| ≤
      (B + (n : ℝ) * β) * ε := by
  have : MeasurableSingletonClass (Fin n → Z) := measurableSingletonClass_fin_fun
  obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure ρ
  have hB0 : 0 ≤ B := le_trans (hbound (A (fun _ => z₀)) z₀).1 (hbound (A (fun _ => z₀)) z₀).2
  obtain ⟨γ, hγ_nn, hγ_l, hγ_r, hγ_ne⟩ := exists_optimal_maximal_coupling ρ ρ'
  obtain ⟨hΓ_nn, hΓ_l, hΓ_r, hΓ_coord⟩ :=
    product_coupling_properties (n := n) ρ ρ' γ hγ_nn hγ_l hγ_r hγ_ne
  have heval_shift :
      |∫ S', (StatLean.StatisticalLearning.risk ρ' loss (A S') -
          StatLean.StatisticalLearning.risk ρ loss (A S'))
          ∂(StatLean.StatisticalLearning.sampleLaw ρ' n)| ≤ B * (Probability.tvDist ρ ρ').toReal := by
    rw [integral_sampleLaw_eq_sum]
    calc
      |∑ S' : Fin n → Z, (∏ j : Fin n, (ρ' {S' j}).toReal) *
          (StatLean.StatisticalLearning.risk ρ' loss (A S') -
            StatLean.StatisticalLearning.risk ρ loss (A S'))|
          ≤ ∑ S' : Fin n → Z, |(∏ j : Fin n, (ρ' {S' j}).toReal) *
              (StatLean.StatisticalLearning.risk ρ' loss (A S') -
                StatLean.StatisticalLearning.risk ρ loss (A S'))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ S' : Fin n → Z, (∏ j : Fin n, (ρ' {S' j}).toReal) * (B * (Probability.tvDist ρ ρ').toReal) := by
            refine Finset.sum_le_sum fun S' _ => ?_
            have hw : 0 ≤ ∏ j : Fin n, (ρ' {S' j}).toReal :=
              Finset.prod_nonneg fun j _ => ENNReal.toReal_nonneg
            rw [abs_mul, abs_of_nonneg hw]
            refine mul_le_mul_of_nonneg_left ?_ hw
            rw [Probability.tvDist_comm]
            exact abs_integral_sub_le_bound_mul_tvDist ρ' ρ (measurable_of_countable _)
              (hbound (A S'))
      _ = B * (Probability.tvDist ρ ρ').toReal := by
            rw [← Finset.sum_mul, sum_sampleLaw_weights_eq_one ρ', one_mul]
  have hrisk_stab : ∀ S S' : Fin n → Z,
      |StatLean.StatisticalLearning.risk ρ loss (A S') -
        StatLean.StatisticalLearning.risk ρ loss (A S)| ≤
        (datasetHammingCount S S' : ℝ) * β := by
    intro S S'
    unfold StatLean.StatisticalLearning.risk
    rw [integral_eq_sum_toReal ρ, integral_eq_sum_toReal ρ, ← Finset.sum_sub_distrib]
    have hre :
        ∑ z : Z, ((ρ {z}).toReal * loss (A S') z - (ρ {z}).toReal * loss (A S) z) =
          ∑ z : Z, (ρ {z}).toReal * (loss (A S') z - loss (A S) z) :=
      Finset.sum_congr rfl fun z _ => by ring
    rw [hre]
    calc
      |∑ z : Z, (ρ {z}).toReal * (loss (A S') z - loss (A S) z)|
          ≤ ∑ z : Z, |(ρ {z}).toReal * (loss (A S') z - loss (A S) z)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ z : Z, (ρ {z}).toReal * ((datasetHammingCount S S' : ℝ) * β) := by
            refine Finset.sum_le_sum fun z _ => ?_
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
            exact mul_le_mul_of_nonneg_left
              (uniformStability_hamming_telescoping hstab S S' z) ENNReal.toReal_nonneg
      _ = (datasetHammingCount S S' : ℝ) * β := by
            rw [← Finset.sum_mul, sum_singleton_toReal_eq_one ρ, one_mul]
  have htrain_shift :
      |∫ S', StatLean.StatisticalLearning.risk ρ loss (A S')
          ∂(StatLean.StatisticalLearning.sampleLaw ρ' n) -
        ∫ S, StatLean.StatisticalLearning.risk ρ loss (A S)
          ∂(StatLean.StatisticalLearning.sampleLaw ρ n)| ≤
        (n : ℝ) * β * (Probability.tvDist ρ ρ').toReal := by
    rw [integral_sampleLaw_eq_sum ρ', integral_sampleLaw_eq_sum ρ]
    have hcoupled :
        (∑ S' : Fin n → Z, (∏ j : Fin n, (ρ' {S' j}).toReal) *
            StatLean.StatisticalLearning.risk ρ loss (A S')) -
        (∑ S : Fin n → Z, (∏ j : Fin n, (ρ {S j}).toReal) *
            StatLean.StatisticalLearning.risk ρ loss (A S)) =
          ∑ S : Fin n → Z, ∑ S' : Fin n → Z,
            (∏ j : Fin n, γ (S j) (S' j)) *
              (StatLean.StatisticalLearning.risk ρ loss (A S') -
                StatLean.StatisticalLearning.risk ρ loss (A S)) := by
      have h1 :
          (∑ S' : Fin n → Z, (∏ j : Fin n, (ρ' {S' j}).toReal) *
              StatLean.StatisticalLearning.risk ρ loss (A S')) =
            ∑ S : Fin n → Z, ∑ S' : Fin n → Z,
              (∏ j : Fin n, γ (S j) (S' j)) * StatLean.StatisticalLearning.risk ρ loss (A S') := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S' _ => ?_
        rw [← hΓ_r S', Finset.sum_mul]
      have h2 :
          (∑ S : Fin n → Z, (∏ j : Fin n, (ρ {S j}).toReal) *
              StatLean.StatisticalLearning.risk ρ loss (A S)) =
            ∑ S : Fin n → Z, ∑ S' : Fin n → Z,
              (∏ j : Fin n, γ (S j) (S' j)) * StatLean.StatisticalLearning.risk ρ loss (A S) := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [← hΓ_l S, Finset.sum_mul]
      rw [h1, h2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun S' _ => by ring
    rw [hcoupled]
    have hhamming_sum : ∀ S S' : Fin n → Z,
        (datasetHammingCount S S' : ℝ) = ∑ i : Fin n, (if S i ≠ S' i then (1 : ℝ) else 0) := by
      intro S S'
      unfold datasetHammingCount
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    calc
      |∑ S : Fin n → Z, ∑ S' : Fin n → Z,
          (∏ j : Fin n, γ (S j) (S' j)) *
            (StatLean.StatisticalLearning.risk ρ loss (A S') -
              StatLean.StatisticalLearning.risk ρ loss (A S))|
          ≤ ∑ S : Fin n → Z, ∑ S' : Fin n → Z,
              |(∏ j : Fin n, γ (S j) (S' j)) *
                (StatLean.StatisticalLearning.risk ρ loss (A S') -
                  StatLean.StatisticalLearning.risk ρ loss (A S))| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun S _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ S : Fin n → Z, ∑ S' : Fin n → Z,
            (∏ j : Fin n, γ (S j) (S' j)) * ((datasetHammingCount S S' : ℝ) * β) := by
            refine Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun S' _ => ?_
            rw [abs_mul, abs_of_nonneg (hΓ_nn S S')]
            exact mul_le_mul_of_nonneg_left (hrisk_stab S S') (hΓ_nn S S')
      _ = (∑ i : Fin n, ∑ S : Fin n → Z, ∑ S' : Fin n → Z,
            (∏ j : Fin n, γ (S j) (S' j)) * (if S i ≠ S' i then (1 : ℝ) else 0)) * β := by
            have hre : ∀ S S' : Fin n → Z,
                (∏ j : Fin n, γ (S j) (S' j)) * ((datasetHammingCount S S' : ℝ) * β) =
                  (∑ i : Fin n, (∏ j : Fin n, γ (S j) (S' j)) *
                    (if S i ≠ S' i then (1 : ℝ) else 0)) * β := by
              intro S S'
              rw [hhamming_sum S S', ← mul_assoc, Finset.mul_sum]
            simp_rw [hre, ← Finset.sum_mul]
            congr 1
            conv_lhs =>
              arg 2
              ext S
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
      _ = (n : ℝ) * β * (Probability.tvDist ρ ρ').toReal := by
            simp_rw [hΓ_coord]
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
  have hdecomp :
      (∫ S', StatLean.StatisticalLearning.risk ρ' loss (A S')
          ∂(StatLean.StatisticalLearning.sampleLaw ρ' n)) -
      (∫ S, StatLean.StatisticalLearning.risk ρ loss (A S)
          ∂(StatLean.StatisticalLearning.sampleLaw ρ n)) =
      (∫ S', (StatLean.StatisticalLearning.risk ρ' loss (A S') -
          StatLean.StatisticalLearning.risk ρ loss (A S'))
          ∂(StatLean.StatisticalLearning.sampleLaw ρ' n)) +
      ((∫ S', StatLean.StatisticalLearning.risk ρ loss (A S')
          ∂(StatLean.StatisticalLearning.sampleLaw ρ' n)) -
        (∫ S, StatLean.StatisticalLearning.risk ρ loss (A S)
          ∂(StatLean.StatisticalLearning.sampleLaw ρ n))) := by
    rw [integral_sub (integrable_of_fintype _ _) (integrable_of_fintype _ _)]
    ring
  rw [hdecomp]
  calc
    |(∫ S', (StatLean.StatisticalLearning.risk ρ' loss (A S') -
          StatLean.StatisticalLearning.risk ρ loss (A S'))
          ∂(StatLean.StatisticalLearning.sampleLaw ρ' n)) +
      ((∫ S', StatLean.StatisticalLearning.risk ρ loss (A S')
          ∂(StatLean.StatisticalLearning.sampleLaw ρ' n)) -
        (∫ S, StatLean.StatisticalLearning.risk ρ loss (A S)
          ∂(StatLean.StatisticalLearning.sampleLaw ρ n)))|
        ≤ |∫ S', (StatLean.StatisticalLearning.risk ρ' loss (A S') -
            StatLean.StatisticalLearning.risk ρ loss (A S'))
            ∂(StatLean.StatisticalLearning.sampleLaw ρ' n)| +
          |∫ S', StatLean.StatisticalLearning.risk ρ loss (A S')
            ∂(StatLean.StatisticalLearning.sampleLaw ρ' n) -
            ∫ S, StatLean.StatisticalLearning.risk ρ loss (A S)
            ∂(StatLean.StatisticalLearning.sampleLaw ρ n)| := abs_add_le _ _
    _ ≤ B * (Probability.tvDist ρ ρ').toReal + (n : ℝ) * β * (Probability.tvDist ρ ρ').toReal :=
          add_le_add heval_shift htrain_shift
    _ = (B + (n : ℝ) * β) * (Probability.tvDist ρ ρ').toReal := by ring
    _ ≤ (B + (n : ℝ) * β) * ε :=
          mul_le_mul_of_nonneg_left htv (add_nonneg hB0 (mul_nonneg (Nat.cast_nonneg n) hβ))

/-- **Theorem 1B.3 (`n`-Independent Ridge / Weight-Decayed Trained-Learner `NearTransfer`):**
when algorithmic stability decays as `β = C / (n * wd)` (the canonical Bousquet–Elisseeff rate
for `wd`-strongly-convex regularized ERM / ridge regression), the sample-size factor `n` cancels
identically, yielding the completely `n`-independent transfer bound `(B + C / wd) * ε`. -/
theorem ridge_trained_learner_n_independent_near_transfer
    {n : ℕ} (hn : 1 ≤ n)
    {Z Θ : Type*} [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (ρ ρ' : Measure Z) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ']
    (A : (Fin n → Z) → Θ) (loss : Θ → Z → ℝ) {B C wd ε : ℝ}
    (hC : 0 ≤ C) (hwd : 0 < wd)
    (hbound : ∀ θ z, 0 ≤ loss θ z ∧ loss θ z ≤ B)
    (hstab : UniformLossStable A loss (C / ((n : ℝ) * wd)))
    (htv : (Probability.tvDist ρ ρ').toReal ≤ ε) :
    |∫ S', StatLean.StatisticalLearning.risk ρ' loss (A S')
        ∂(StatLean.StatisticalLearning.sampleLaw ρ' n) -
      ∫ S, StatLean.StatisticalLearning.risk ρ loss (A S)
        ∂(StatLean.StatisticalLearning.sampleLaw ρ n)| ≤
      (B + C / wd) * ε := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hwd_ne : wd ≠ 0 := ne_of_gt hwd
  have hβ_nn : 0 ≤ C / ((n : ℝ) * wd) := div_nonneg hC (mul_nonneg hn_pos.le hwd.le)
  have h := trained_learner_stability_near_transfer ρ ρ' A loss hbound hstab hβ_nn htv
  have hcancel : (n : ℝ) * (C / ((n : ℝ) * wd)) = C / wd := by
    field_simp [hn_ne, hwd_ne]
  rwa [hcancel] at h

/-- **Deterministic-task TV bridge to `Assumptions.taskDist`:**
for any two deterministic targets `f, g : X → Y` under a common probability population `P`, the
total variation distance between their induced one-example laws `dataLaw P (Kernel.deterministic f)`
and `dataLaw P (Kernel.deterministic g)` is bounded above by `Assumptions.taskDist P f g`. -/
theorem tvDist_deterministic_dataLaw_le_taskDist
    {X Y : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (P : Measure X) [IsProbabilityMeasure P] (f g : X → Y) :
    Probability.tvDist (dataLaw P (Kernel.deterministic f (measurable_of_countable f)))
      (dataLaw P (Kernel.deterministic g (measurable_of_countable g))) ≤
      taskDist P f g := by
  have heval : ∀ (h : X → Y) (E : Set (X × Y)), MeasurableSet E →
      dataLaw P (Kernel.deterministic h (measurable_of_countable h)) E =
        P {x : X | (x, h x) ∈ E} := by
    intro h E hE
    unfold dataLaw
    rw [Measure.compProd_apply hE]
    have hpt : ∀ x : X,
        Kernel.deterministic h (measurable_of_countable h) x (Prod.mk x ⁻¹' E) =
          ({x : X | (x, h x) ∈ E} : Set X).indicator 1 x := by
      intro x
      rw [Kernel.deterministic_apply' _ _ (measurable_prodMk_left hE)]
      by_cases hx : (x, h x) ∈ E
      · simp [Set.indicator, hx]
      · simp [Set.indicator, hx]
    simp_rw [hpt]
    exact lintegral_indicator_one (Set.toFinite _).measurableSet
  refine iSup₂_le fun E hE => ?_
  rw [heval f E hE, heval g E hE, measure_toReal_eq_sum P, measure_toReal_eq_sum P]
  have hdiff_le :
      |(∑ x : X, if (x, f x) ∈ E then (P {x}).toReal else 0) -
        (∑ x : X, if (x, g x) ∈ E then (P {x}).toReal else 0)| ≤
        (taskDist P f g).toReal := by
    rw [← Finset.sum_sub_distrib]
    unfold taskDist
    rw [measure_toReal_eq_sum P]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    by_cases hfg : f x = g x
    · simp [hfg]
    · have hmem : x ∈ {x : X | f x ≠ g x} := hfg
      simp only [hmem, ↓reduceIte]
      by_cases h1 : (x, f x) ∈ E <;> by_cases h2 : (x, g x) ∈ E <;>
        simp [h1, h2, ENNReal.toReal_nonneg]
  calc
    ENNReal.ofReal |(∑ x : X, if x ∈ {x : X | (x, f x) ∈ E} then (P {x}).toReal else 0) -
        (∑ x : X, if x ∈ {x : X | (x, g x) ∈ E} then (P {x}).toReal else 0)|
        ≤ ENNReal.ofReal (taskDist P f g).toReal := ENNReal.ofReal_le_ofReal hdiff_le
    _ = taskDist P f g := ENNReal.ofReal_toReal (measure_ne_top P _)

/-- **Deterministic-task `Assumptions.taskDist` Trained-Learner `NearTransfer`:**
if a real deterministic task `g` differs from an idealized formal-region target `f` on at most an
`ε`-fraction of inputs under `P` (`taskDist P f g ≤ ENNReal.ofReal ε`), then any `β`-uniformly
loss-stable learner transfers across tasks with error at most `(B + n * β) * ε`. -/
theorem trained_learner_stability_taskDist_transfer
    {n : ℕ} {X Y Θ : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (P : Measure X) [IsProbabilityMeasure P]
    (f g : X → Y) (A : (Fin n → X × Y) → Θ) (loss : Θ → X × Y → ℝ) {B β ε : ℝ}
    (hε : 0 ≤ ε)
    (hbound : ∀ θ z, 0 ≤ loss θ z ∧ loss θ z ≤ B)
    (hstab : UniformLossStable A loss β)
    (hβ : 0 ≤ β)
    (hdist : taskDist P f g ≤ ENNReal.ofReal ε) :
    |∫ S', StatLean.StatisticalLearning.risk
          (dataLaw P (Kernel.deterministic g (measurable_of_countable g))) loss (A S')
        ∂(StatLean.StatisticalLearning.sampleLaw
          (dataLaw P (Kernel.deterministic g (measurable_of_countable g))) n) -
      ∫ S, StatLean.StatisticalLearning.risk
          (dataLaw P (Kernel.deterministic f (measurable_of_countable f))) loss (A S)
        ∂(StatLean.StatisticalLearning.sampleLaw
          (dataLaw P (Kernel.deterministic f (measurable_of_countable f))) n)| ≤
      (B + (n : ℝ) * β) * ε := by
  have : IsProbabilityMeasure (dataLaw P (Kernel.deterministic f (measurable_of_countable f))) :=
    isProbabilityMeasure_dataLaw P _
  have : IsProbabilityMeasure (dataLaw P (Kernel.deterministic g (measurable_of_countable g))) :=
    isProbabilityMeasure_dataLaw P _
  have htv_enn :
      Probability.tvDist (dataLaw P (Kernel.deterministic f (measurable_of_countable f)))
        (dataLaw P (Kernel.deterministic g (measurable_of_countable g))) ≤ ENNReal.ofReal ε :=
    (tvDist_deterministic_dataLaw_le_taskDist P f g).trans hdist
  have htv :
      (Probability.tvDist (dataLaw P (Kernel.deterministic f (measurable_of_countable f)))
        (dataLaw P (Kernel.deterministic g (measurable_of_countable g)))).toReal ≤ ε := by
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top htv_enn
    rwa [ENNReal.toReal_ofReal hε] at hto
  exact trained_learner_stability_near_transfer
    (dataLaw P (Kernel.deterministic f (measurable_of_countable f)))
    (dataLaw P (Kernel.deterministic g (measurable_of_countable g)))
    A loss hbound hstab hβ htv

/-- **KL-Neighborhood Trained-Learner Transfer (via Pinsker):**
combining `trained_learner_stability_near_transfer` with `tvDist_toReal_le_sqrt_half_klDiv` lifts
stability-backed transfer directly to `InformationTheory.klDiv` neighborhoods. -/
theorem trained_learner_stability_kl_transfer
    {n : ℕ} {Z Θ : Type*} [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (ρ ρ' : Measure Z) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ']
    (A : (Fin n → Z) → Θ) (loss : Θ → Z → ℝ) {B β : ℝ}
    (hbound : ∀ θ z, 0 ≤ loss θ z ∧ loss θ z ≤ B)
    (hstab : UniformLossStable A loss β)
    (hβ : 0 ≤ β)
    (hkl : InformationTheory.klDiv ρ ρ' ≠ ⊤) :
    |∫ S', StatLean.StatisticalLearning.risk ρ' loss (A S')
        ∂(StatLean.StatisticalLearning.sampleLaw ρ' n) -
      ∫ S, StatLean.StatisticalLearning.risk ρ loss (A S)
        ∂(StatLean.StatisticalLearning.sampleLaw ρ n)| ≤
      (B + (n : ℝ) * β) * Real.sqrt ((InformationTheory.klDiv ρ ρ').toReal / 2) :=
  trained_learner_stability_near_transfer ρ ρ' A loss hbound hstab hβ
    (tvDist_toReal_le_sqrt_half_klDiv ρ ρ' hkl)

end UniformStabilityAndNearTransfer

/-! ## Section 2: Differential Privacy (`PureDP`) → Generalization & Stability Transfer -/

section DifferentialPrivacy

/-- **Pure Differential Privacy (`ε_dp`-DP):**
replacing any single example in dataset `S` changes the probability of every measurable output
event `E` by at most a multiplicative factor `exp ε_dp`. -/
def PureDP {n : ℕ} {Z Θ : Type*} [MeasurableSpace Θ]
    (A : (Fin n → Z) → Measure Θ) (ε_dp : ℝ) : Prop :=
  ∀ (S : Fin n → Z) (i : Fin n) (z' : Z) (E : Set Θ),
    MeasurableSet E →
    A S E ≤ ENNReal.ofReal (Real.exp ε_dp) * A (Function.update S i z') E

/-- **DP Implies Uniform Expected-Loss Stability:**
any `ε_dp`-differentially private randomized learner `A` (`0 ≤ ε_dp`) with `[0, B]`-bounded loss
induces a `B * (exp ε_dp - 1)`-uniformly loss-stable expected-loss functional
`L_rand (μ : Measure Θ) z = ∫ θ, loss θ z ∂μ`. -/
theorem pureDP_implies_uniformLossStable
    {n : ℕ} {Z Θ : Type*} [Fintype Θ] [MeasurableSpace Θ] [MeasurableSingletonClass Θ]
    (A : (Fin n → Z) → Measure Θ) [∀ S, IsProbabilityMeasure (A S)]
    (loss : Θ → Z → ℝ) {B ε_dp : ℝ}
    (hε : 0 ≤ ε_dp)
    (hbound : ∀ θ z, 0 ≤ loss θ z ∧ loss θ z ≤ B)
    (hdp : PureDP A ε_dp) :
    UniformLossStable A (fun (μ : Measure Θ) (z : Z) => ∫ θ, loss θ z ∂μ)
      (B * (Real.exp ε_dp - 1)) := by
  have hone_le_exp : 1 ≤ Real.exp ε_dp := Real.one_le_exp hε
  have hexp_sub_nn : 0 ≤ Real.exp ε_dp - 1 := sub_nonneg.mpr hone_le_exp
  have hsingle_dir : ∀ (S : Fin n → Z) (i : Fin n) (z' z : Z),
      (∫ θ, loss θ z ∂(A S)) - (∫ θ, loss θ z ∂(A (Function.update S i z'))) ≤
        B * (Real.exp ε_dp - 1) := by
    intro S i z' z
    rw [integral_eq_sum_toReal (A S), integral_eq_sum_toReal (A (Function.update S i z'))]
    have hpt : ∀ θ : Θ,
        (A S {θ}).toReal * loss θ z ≤
          Real.exp ε_dp * ((A (Function.update S i z') {θ}).toReal * loss θ z) := by
      intro θ
      have hdpθ := hdp S i z' {θ} (measurableSet_singleton θ)
      have hto := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hdpθ
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos ε_dp).le] at hto
      calc
        (A S {θ}).toReal * loss θ z
            ≤ (Real.exp ε_dp * (A (Function.update S i z') {θ}).toReal) * loss θ z :=
              mul_le_mul_of_nonneg_right hto (hbound θ z).1
        _ = Real.exp ε_dp * ((A (Function.update S i z') {θ}).toReal * loss θ z) := by ring
    have hsum_le :
        (∑ θ : Θ, (A S {θ}).toReal * loss θ z) ≤
          Real.exp ε_dp * ∑ θ : Θ, (A (Function.update S i z') {θ}).toReal * loss θ z := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun θ _ => hpt θ
    have hloss_le_B :
        (∑ θ : Θ, (A (Function.update S i z') {θ}).toReal * loss θ z) ≤ B := by
      calc
        ∑ θ : Θ, (A (Function.update S i z') {θ}).toReal * loss θ z
            ≤ ∑ θ : Θ, (A (Function.update S i z') {θ}).toReal * B :=
              Finset.sum_le_sum fun θ _ =>
                mul_le_mul_of_nonneg_left (hbound θ z).2 ENNReal.toReal_nonneg
        _ = B := by
              rw [← Finset.sum_mul, sum_singleton_toReal_eq_one (A (Function.update S i z')),
                one_mul]
    calc
      (∑ θ : Θ, (A S {θ}).toReal * loss θ z) -
          (∑ θ : Θ, (A (Function.update S i z') {θ}).toReal * loss θ z)
          ≤ (Real.exp ε_dp - 1) *
              ∑ θ : Θ, (A (Function.update S i z') {θ}).toReal * loss θ z := by linarith
      _ ≤ (Real.exp ε_dp - 1) * B := mul_le_mul_of_nonneg_left hloss_le_B hexp_sub_nn
      _ = B * (Real.exp ε_dp - 1) := mul_comm _ _
  intro S i z' z
  rw [abs_le]
  constructor
  · have hrev := hsingle_dir (Function.update S i z') i (S i) z
    rw [Function.update_idem, Function.update_eq_self] at hrev
    linarith
  · exact hsingle_dir S i z' z

/-- **Theorem 2A (Pure Differential Privacy Expected Generalization Gap — Dwork et al. 2015):**
for any `[0, B]`-bounded loss and `ε_dp ≥ 0`, an `ε_dp`-differentially private learner on `n ≥ 1`
IID draws satisfies
`|E_{S ~ P^⊗n}[E_{θ ~ A S}[risk P loss θ - empRisk loss S θ]]| ≤ B * (Real.exp ε_dp - 1)`. -/
theorem pureDP_expected_genGap_le
    {Z Θ : Type*} [Fintype Z] [Fintype Θ]
    [MeasurableSpace Z] [MeasurableSpace Θ]
    [MeasurableSingletonClass Z] [MeasurableSingletonClass Θ]
    {n : ℕ} (hn : 1 ≤ n)
    (P : Measure Z) [IsProbabilityMeasure P]
    (A : (Fin n → Z) → Measure Θ) [∀ S, IsProbabilityMeasure (A S)]
    (loss : Θ → Z → ℝ) {B ε_dp : ℝ}
    (hε : 0 ≤ ε_dp)
    (hbound : ∀ θ z, 0 ≤ loss θ z ∧ loss θ z ≤ B)
    (hdp : PureDP A ε_dp) :
    |∫ S, (∫ θ, (StatLean.StatisticalLearning.risk P loss θ -
          StatLean.StatisticalLearning.empRisk loss S θ) ∂(A S))
        ∂(StatLean.StatisticalLearning.sampleLaw P n)| ≤
      B * (Real.exp ε_dp - 1) := by
  let Lrand : Measure Θ → Z → ℝ := fun μ z => ∫ θ, loss θ z ∂μ
  have hstab := pureDP_implies_uniformLossStable A loss hε hbound hdp
  have hgen := uniformStability_expected_genGap_le hn P A Lrand hstab
  have hpointwise : ∀ S : Fin n → Z,
      (∫ θ, (StatLean.StatisticalLearning.risk P loss θ -
          StatLean.StatisticalLearning.empRisk loss S θ) ∂(A S)) =
        StatLean.StatisticalLearning.risk P Lrand (A S) -
          StatLean.StatisticalLearning.empRisk Lrand S (A S) := by
    intro S
    rw [integral_eq_sum_toReal (A S)]
    have hrisk :
        StatLean.StatisticalLearning.risk P Lrand (A S) =
          ∑ θ : Θ, (A S {θ}).toReal * StatLean.StatisticalLearning.risk P loss θ := by
      unfold StatLean.StatisticalLearning.risk Lrand
      rw [integral_eq_sum_toReal P]
      simp_rw [integral_eq_sum_toReal (A S), integral_eq_sum_toReal P, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun z _ => by ring
    have hemp :
        StatLean.StatisticalLearning.empRisk Lrand S (A S) =
          ∑ θ : Θ, (A S {θ}).toReal * StatLean.StatisticalLearning.empRisk loss S θ := by
      unfold StatLean.StatisticalLearning.empRisk Lrand
      simp_rw [integral_eq_sum_toReal (A S)]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun θ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hrisk, hemp, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun θ _ => by ring
  simpa only [hpointwise] using hgen

/-- Elementary convexity bound: `Real.exp x - 1 ≤ 2 * x` for all `0 ≤ x ≤ 1`. -/
private lemma exp_sub_one_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x - 1 ≤ 2 * x := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (sub_nonneg.mpr hx1) hx0 (by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at hconv
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  nlinarith

/-- **Theorem 2B (Linear Small-`ε_dp` Pure-DP Generalization Bound):**
for `0 ≤ ε_dp ≤ 1`, `pureDP_expected_genGap_le` simplifies to `2 * B * ε_dp`. -/
theorem pureDP_expected_genGap_le_linear
    {Z Θ : Type*} [Fintype Z] [Fintype Θ]
    [MeasurableSpace Z] [MeasurableSpace Θ]
    [MeasurableSingletonClass Z] [MeasurableSingletonClass Θ]
    {n : ℕ} (hn : 1 ≤ n)
    (P : Measure Z) [IsProbabilityMeasure P]
    (A : (Fin n → Z) → Measure Θ) [∀ S, IsProbabilityMeasure (A S)]
    (loss : Θ → Z → ℝ) {B ε_dp : ℝ}
    (hε0 : 0 ≤ ε_dp) (hε1 : ε_dp ≤ 1)
    (hbound : ∀ θ z, 0 ≤ loss θ z ∧ loss θ z ≤ B)
    (hdp : PureDP A ε_dp) :
    |∫ S, (∫ θ, (StatLean.StatisticalLearning.risk P loss θ -
          StatLean.StatisticalLearning.empRisk loss S θ) ∂(A S))
        ∂(StatLean.StatisticalLearning.sampleLaw P n)| ≤
      2 * B * ε_dp := by
  obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure P
  obtain ⟨θ₀⟩ := nonempty_of_isProbabilityMeasure (A (fun _ => z₀))
  have hB0 : 0 ≤ B := le_trans (hbound θ₀ z₀).1 (hbound θ₀ z₀).2
  calc
    _ ≤ B * (Real.exp ε_dp - 1) := pureDP_expected_genGap_le hn P A loss hε0 hbound hdp
    _ ≤ B * (2 * ε_dp) := mul_le_mul_of_nonneg_left (exp_sub_one_le_two_mul hε0 hε1) hB0
    _ = 2 * B * ε_dp := by ring

/-- **Pure-DP Trained-Learner `NearTransfer`:**
composing `pureDP_implies_uniformLossStable` with `trained_learner_stability_near_transfer` gives
an explicit distribution-transfer guarantee for `ε_dp`-DP randomized learners. -/
theorem pureDP_trained_learner_near_transfer
    {n : ℕ} {Z Θ : Type*} [Fintype Z] [Fintype Θ]
    [MeasurableSpace Z] [MeasurableSpace Θ]
    [MeasurableSingletonClass Z] [MeasurableSingletonClass Θ]
    (ρ ρ' : Measure Z) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ']
    (A : (Fin n → Z) → Measure Θ) [∀ S, IsProbabilityMeasure (A S)]
    (loss : Θ → Z → ℝ) {B ε_dp ε : ℝ}
    (hε : 0 ≤ ε_dp)
    (hbound : ∀ θ z, 0 ≤ loss θ z ∧ loss θ z ≤ B)
    (hdp : PureDP A ε_dp)
    (htv : (Probability.tvDist ρ ρ').toReal ≤ ε) :
    |∫ S', (∫ θ, StatLean.StatisticalLearning.risk ρ' loss θ ∂(A S'))
        ∂(StatLean.StatisticalLearning.sampleLaw ρ' n) -
      ∫ S, (∫ θ, StatLean.StatisticalLearning.risk ρ loss θ ∂(A S))
        ∂(StatLean.StatisticalLearning.sampleLaw ρ n)| ≤
      (B + (n : ℝ) * (B * (Real.exp ε_dp - 1))) * ε := by
  obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure ρ
  obtain ⟨θ₀⟩ := nonempty_of_isProbabilityMeasure (A (fun _ => z₀))
  have hB0 : 0 ≤ B := le_trans (hbound θ₀ z₀).1 (hbound θ₀ z₀).2
  let Lrand : {μ : Measure Θ // IsProbabilityMeasure μ} → Z → ℝ :=
    fun μ z => ∫ θ, loss θ z ∂μ.1
  let Aprob : (Fin n → Z) → {μ : Measure Θ // IsProbabilityMeasure μ} :=
    fun S => ⟨A S, inferInstance⟩
  have hbound' : ∀ μ z, 0 ≤ Lrand μ z ∧ Lrand μ z ≤ B := by
    intro μ z
    have : IsProbabilityMeasure μ.1 := μ.2
    dsimp only [Lrand]
    rw [integral_eq_sum_toReal μ.1]
    constructor
    · exact Finset.sum_nonneg fun θ _ => mul_nonneg ENNReal.toReal_nonneg (hbound θ z).1
    · calc
        ∑ θ : Θ, (μ.1 {θ}).toReal * loss θ z
            ≤ ∑ θ : Θ, (μ.1 {θ}).toReal * B :=
              Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (hbound θ z).2 ENNReal.toReal_nonneg
        _ = B := by rw [← Finset.sum_mul, sum_singleton_toReal_eq_one μ.1, one_mul]
  have hstab' : UniformLossStable Aprob Lrand (B * (Real.exp ε_dp - 1)) :=
    pureDP_implies_uniformLossStable A loss hε hbound hdp
  have hβ_nn : 0 ≤ B * (Real.exp ε_dp - 1) :=
    mul_nonneg hB0 (sub_nonneg.mpr (Real.one_le_exp hε))
  have htr := trained_learner_stability_near_transfer ρ ρ' Aprob Lrand hbound' hstab' hβ_nn htv
  have hfub : ∀ (ν : Measure Z) [IsProbabilityMeasure ν] (S : Fin n → Z),
      StatLean.StatisticalLearning.risk ν Lrand (Aprob S) =
        ∫ θ, StatLean.StatisticalLearning.risk ν loss θ ∂(A S) := by
    intro ν _ S
    unfold StatLean.StatisticalLearning.risk Lrand Aprob
    dsimp only
    rw [integral_eq_sum_toReal ν, integral_eq_sum_toReal (A S)]
    simp_rw [integral_eq_sum_toReal (A S), integral_eq_sum_toReal ν, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun z _ => by ring
  simpa only [hfub ρ', hfub ρ] using htr

end DifferentialPrivacy

/-! ## Section 3: Objective / Evaluation Surrogate Calibration (`Δ_eval`: Softmax CE → 0–1 Risk) -/

section SoftmaxSurrogateCalibration

/-- Softmax probability assigned to class `c` by logit vector `z : Y → ℝ`. -/
def softmaxProb {Y : Type*} [Fintype Y] (z : Y → ℝ) (c : Y) : ℝ :=
  Real.exp (z c) / ∑ k : Y, Real.exp (z k)

/-- Softmax cross-entropy loss `log (∑_k exp (z k)) - z y` on any finite label type `Y`. -/
def softmaxCELoss {Y : Type*} [Fintype Y] (z : Y → ℝ) (y : Y) : ℝ :=
  Real.log (∑ k : Y, Real.exp (z k)) - z y

/-- Strict-argmax 0–1 classification loss: `0` iff `y` strictly dominates every other logit, and
`1` otherwise (ties are counted as classification errors). -/
def strictZeroOneLoss {Y : Type*} (z : Y → ℝ) (y : Y) : ℝ :=
  if ∀ c : Y, c ≠ y → z c < z y then 0 else 1

/-- `Δ_eval` structural mixin (`Contexts.EvalMixin`) pairing softmax cross-entropy training loss
with strict 0–1 classification evaluation risk on any finite label type `Y`. -/
def softmaxEvalMixin (Y : Type*) [Fintype Y] : EvalMixin (Y → ℝ) Y where
  trainLoss := softmaxCELoss
  evalMetric := strictZeroOneLoss
  nonneg_eval z y := by
    unfold strictZeroOneLoss
    split_ifs <;> norm_num

/-- Softmax cross-entropy equals `-log (softmaxProb z y)`. -/
theorem softmaxCELoss_eq_neg_log_softmaxProb {Y : Type*} [Fintype Y] (z : Y → ℝ) (y : Y) :
    softmaxCELoss z y = -Real.log (softmaxProb z y) := by
  have hsum_pos : 0 < ∑ k : Y, Real.exp (z k) :=
    lt_of_lt_of_le (Real.exp_pos (z y))
      (Finset.single_le_sum (fun k _ => (Real.exp_pos (z k)).le) (Finset.mem_univ y))
  unfold softmaxCELoss softmaxProb
  rw [Real.log_div (ne_of_gt (Real.exp_pos (z y))) (ne_of_gt hsum_pos), Real.log_exp]
  ring

/-- Softmax cross-entropy is unconditionally nonnegative on every logit vector and label. -/
theorem softmaxCELoss_nonneg {Y : Type*} [Fintype Y] (z : Y → ℝ) (y : Y) :
    0 ≤ softmaxCELoss z y := by
  have hle : Real.exp (z y) ≤ ∑ k : Y, Real.exp (z k) :=
    Finset.single_le_sum (fun k _ => (Real.exp_pos (z k)).le) (Finset.mem_univ y)
  have hlog : z y ≤ Real.log (∑ k : Y, Real.exp (z k)) := by
    rw [← Real.log_exp (z y)]
    exact Real.log_le_log (Real.exp_pos (z y)) hle
  unfold softmaxCELoss
  linarith

/-- **Theorem 3A (Softmax Cross-Entropy Controls 0–1 Classification Margin):**
whenever `softmaxCELoss z y < Real.log 2`, the true class receives softmax probability strictly
exceeding `1 / 2`, strictly dominates every competing logit `c ≠ y`, and achieves exact zero 0–1
classification error (`strictZeroOneLoss z y = 0`). -/
theorem softmaxCE_controls_zeroOne_margin {Y : Type*} [Fintype Y] (z : Y → ℝ) (y : Y)
    (hce : softmaxCELoss z y < Real.log 2) :
    (1 / 2 : ℝ) < softmaxProb z y ∧
    (∀ c : Y, c ≠ y → z c < z y) ∧
    strictZeroOneLoss z y = 0 := by
  have hexp_pos : 0 < Real.exp (z y) := Real.exp_pos (z y)
  have hsum_pos : 0 < ∑ k : Y, Real.exp (z k) :=
    lt_of_lt_of_le hexp_pos
      (Finset.single_le_sum (fun k _ => (Real.exp_pos (z k)).le) (Finset.mem_univ y))
  have hlog_lt : Real.log (∑ k : Y, Real.exp (z k)) < Real.log (2 * Real.exp (z y)) := by
    rw [Real.log_mul (by norm_num) (ne_of_gt hexp_pos), Real.log_exp]
    unfold softmaxCELoss at hce
    linarith
  have hsum_lt : ∑ k : Y, Real.exp (z k) < 2 * Real.exp (z y) :=
    (Real.log_lt_log_iff hsum_pos (by positivity)).mp hlog_lt
  have hprob : (1 / 2 : ℝ) < softmaxProb z y := by
    unfold softmaxProb
    rw [div_lt_div_iff₀ (by norm_num) hsum_pos]
    linarith
  have hstrict : ∀ c : Y, c ≠ y → z c < z y := by
    intro c hc
    have hsub : ({y, c} : Finset Y) ⊆ Finset.univ := Finset.subset_univ _
    have htwo : Real.exp (z y) + Real.exp (z c) ≤ ∑ k : Y, Real.exp (z k) := by
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun k _ _ => (Real.exp_pos (z k)).le)
      rwa [Finset.sum_pair (Ne.symm hc)] at hle
    have hexp_lt : Real.exp (z c) < Real.exp (z y) := by linarith
    exact Real.exp_lt_exp.mp hexp_lt
  refine ⟨hprob, hstrict, ?_⟩
  unfold strictZeroOneLoss
  exact ite_eq_left hstrict

/-- **Theorem 3B (Exact Surrogate Calibration Inequality):**
for EVERY logit vector `z : Y → ℝ` and label `y : Y`, strict 0–1 classification loss is upper
bounded by `softmaxCELoss z y / Real.log 2`. -/
theorem zeroOne_le_softmaxCE_div_log2 {Y : Type*} [Fintype Y] (z : Y → ℝ) (y : Y) :
    strictZeroOneLoss z y ≤ softmaxCELoss z y / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold strictZeroOneLoss
  by_cases h : ∀ c : Y, c ≠ y → z c < z y
  · rw [ite_eq_left h]
    exact div_nonneg (softmaxCELoss_nonneg z y) hlog2.le
  · rw [ite_eq_right h]
    have hge : Real.log 2 ≤ softmaxCELoss z y := by
      by_contra hlt
      exact h (softmaxCE_controls_zeroOne_margin z y (lt_of_not_ge hlt)).2.1
    exact (one_le_div hlog2).mpr hge

/-- **Sharpness of the Calibration Constant `1 / log 2`:**
on binary classification (`ZMod 2`), uniform zero logits attain exact equality
`strictZeroOneLoss 0 0 = softmaxCELoss 0 0 / Real.log 2 = 1`, proving the constant `1 / log 2`
in `zeroOne_le_softmaxCE_div_log2` is unimprovable. -/
theorem zeroOne_le_softmaxCE_div_log2_tight :
    strictZeroOneLoss (fun _ : ZMod 2 => (0 : ℝ)) (0 : ZMod 2) =
      softmaxCELoss (fun _ : ZMod 2 => (0 : ℝ)) (0 : ZMod 2) / Real.log 2 ∧
    strictZeroOneLoss (fun _ : ZMod 2 => (0 : ℝ)) (0 : ZMod 2) = 1 := by
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have h01 : strictZeroOneLoss (fun _ : ZMod 2 => (0 : ℝ)) (0 : ZMod 2) = 1 := by
    unfold strictZeroOneLoss
    have hnot : ¬ (∀ c : ZMod 2, c ≠ 0 → (0 : ℝ) < 0) := by
      intro hall
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      exact lt_irrefl (0 : ℝ) (hall 1 h10)
    exact ite_eq_right hnot
  have hce : softmaxCELoss (fun _ : ZMod 2 => (0 : ℝ)) (0 : ZMod 2) = Real.log 2 := by
    unfold softmaxCELoss
    simp [ZMod.card]
  rw [h01, hce, div_self hlog2]
  exact ⟨rfl, rfl⟩

/-- **Theorem 3C (Population Surrogate Calibration for General Distributions):**
integrating `zeroOne_le_softmaxCE_div_log2` over ANY distribution `P` on `X × Y` bounds the
population 0–1 classification risk by the population softmax cross-entropy risk divided by `log 2`. -/
theorem popZeroOneRisk_le_popSoftmaxCE_div_log2
    {X Y : Type*} [MeasurableSpace X] [Fintype Y] [MeasurableSpace Y]
    (P : Measure (X × Y)) (f : X → Y → ℝ)
    (hint01 : Integrable (fun xy : X × Y => strictZeroOneLoss (f xy.1) xy.2) P)
    (hintCE : Integrable (fun xy : X × Y => softmaxCELoss (f xy.1) xy.2) P) :
    StatLean.StatisticalLearning.risk P (fun g xy => strictZeroOneLoss (g xy.1) xy.2) f ≤
      StatLean.StatisticalLearning.risk P (fun g xy => softmaxCELoss (g xy.1) xy.2) f /
        Real.log 2 := by
  unfold StatLean.StatisticalLearning.risk
  rw [← integral_div]
  exact integral_mono hint01 (hintCE.div_const (Real.log 2))
    fun xy => zeroOne_le_softmaxCE_div_log2 (f xy.1) xy.2

/-- **Finite-Space Population Surrogate Calibration (`EvalMixin` form, zero integrability side
conditions):** for ANY finite spaces `X, Y` and ANY finite measure `P` on `X × Y`, the `EvalMixin`
deployment risk is bounded by training softmax cross-entropy risk divided by `Real.log 2`. -/
theorem popZeroOneRisk_le_popSoftmaxCE_div_log2_fintype
    {X Y : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (P : Measure (X × Y)) [IsFiniteMeasure P] (f : X → Y → ℝ) :
    StatLean.StatisticalLearning.risk P
        (fun g xy => (softmaxEvalMixin Y).evalMetric (g xy.1) xy.2) f ≤
      StatLean.StatisticalLearning.risk P
        (fun g xy => (softmaxEvalMixin Y).trainLoss (g xy.1) xy.2) f / Real.log 2 :=
  popZeroOneRisk_le_popSoftmaxCE_div_log2 P f
    (integrable_of_fintype P _) (integrable_of_fintype P _)

end SoftmaxSurrogateCalibration

end OpenTheory.Generative.CoupledStabilityAndRobustness
