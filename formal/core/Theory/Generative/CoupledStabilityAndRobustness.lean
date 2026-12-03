import Assumptions.Basic
import Assumptions.Near
import Assumptions.Sampling
import Assumptions.Generative.Contexts
import Assumptions.Generative.WellPosed
import Assumptions.Instances.RelabelledModularAddition
import Assumptions.Instances.FoldedModularAddition
import Foundations.Probability.TotalVariation
import Foundations.Probability.Pinsker
import Theory.Generative.RelabelledModAddNeural
import Theory.Generative.ModArithArchitectures
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # Coupled Algorithmic Stability, Trained-Learner `NearTransfer`, Differential Privacy, Softmax Calibration & Adversarial Robustness

Establishes four core quantitative families extending OpenTheory's `Theory/Generative/` layer:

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
   * `popZeroOneRisk_le_popSoftmaxCE_div_log2` & finite/Task-1/Task-2 population-risk lifts.

4. **Adversarial Perturbation Robustness (`ℓ_2` & `ℓ_∞` Certified Margin Radius vs. `√2` Attack):**
   * Continuous-input forward pass `quadLogitsVec` for `QuadMLP` agreeing with `quadLogits` on
     one-hot inputs, with explicit logit perturbation bound `quadLogitsVec_fourier_perturb_le`.
   * `fourier_circuit_certified_robust_radius_task1`: explicit certified `ℓ_2` radius
     `1 / (50 * √p)` (and `ℓ_∞` radius `1 / (50 * p)`) for `fourierQuadMLP π` on Task 1 with
     strict 0% adversarial error.
   * `fourier_circuit_certified_robust_radius_task2`: compositional lifting through `foldModMatrix`
     (exact fiber `ℓ_1` row-sum `≤ p / q + 1`) to certified `ℓ_2` radius
     `1 / (50 * (p / q + 1) * √p)` on Task 2.
   * `adversarial_attack_succeeds_at_distance_sqrt2_task1` &
     `adversarial_attack_succeeds_at_distance_sqrt2_task2`: universal attack bound showing
     that EVERY clean-accurate classifier on Task 1 (`p ≥ 2`) or Task 2 (`2 ≤ q ≤ p`) suffers 100%
     adversarial error at exact `ℓ_2` perturbation distance `√2` (`ℓ_∞` distance `1`), establishing an
     open-gap certified robustness bracket `[r_cert, √2]` (`[1 / (50 * √p), √2]` on Task 1 with an
     open `O(√p)` gap, and `[1 / (50 * (p / q + 1) * √p), √2]` on Task 2 with an open
     `O((p / q + 1) √p)` / `O(p^{3/2} / q)` gap between the certified radius and the `√2` attack).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped Classical ENNReal

namespace OpenTheory.Generative.CoupledStabilityAndRobustness

open OpenTheory.Assumptions
open OpenTheory.Probability
open OpenTheory.Generative
open OpenTheory.Assumptions.Instances.RelabelledModularAddition
open OpenTheory.Assumptions.Instances.FoldedModularAddition
open OpenTheory.Generative.RelabelledModAddNeural
open OpenTheory.Generative.ModArithArchitectures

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

/-- Exact agreement with `RelabelledModAddNeural.softmaxCrossEntropyLoss` on `ZMod p`. -/
theorem softmaxCELoss_eq_relabelModAdd {p : ℕ} [NeZero p] (z : ZMod p → ℝ) (y : ZMod p) :
    softmaxCELoss z y = RelabelledModAddNeural.softmaxCrossEntropyLoss z y := by
  unfold softmaxCELoss RelabelledModAddNeural.softmaxCrossEntropyLoss
  rfl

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
conditions):** for ANY finite spaces `X, Y` and ANY finite measure `P` on `X × Y` (in particular
Task 1 on `ZMod p × ZMod p → ZMod p` and Task 2 on `ZMod p × ZMod p → ZMod q`), the `EvalMixin`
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

/-! ## Section 4: Adversarial Perturbation Robustness (`ℓ_2` / `ℓ_∞` Certified Margin Radius & `√2` Attack) -/

section AdversarialRobustness

/-- Squared Euclidean `ℓ_2` norm on `ZMod p → ℝ`. -/
def l2NormSqVec {p : ℕ} [NeZero p] (v : ZMod p → ℝ) : ℝ :=
  ∑ i : ZMod p, (v i) ^ 2

/-- Euclidean `ℓ_2` norm `√(∑ i, (v i)^2)` on `ZMod p → ℝ`. -/
def l2NormVec {p : ℕ} [NeZero p] (v : ZMod p → ℝ) : ℝ :=
  Real.sqrt (l2NormSqVec v)

/-- Continuous-input hidden layer of `QuadMLP p m` evaluated on arbitrary real input vectors
`(x, y) : (ZMod p → ℝ) × (ZMod p → ℝ)`. -/
def quadHiddenVec {p m : ℕ} [NeZero p] (θ : QuadMLP p m)
    (x y : ZMod p → ℝ) (j : Fin m) : ℝ :=
  ((∑ i : ZMod p, θ.W1 j i * x i) + (∑ i : ZMod p, θ.W2 j i * y i)) ^ 2

/-- Continuous-input output logits of `QuadMLP p m` evaluated on arbitrary real input vectors
`(x, y) : (ZMod p → ℝ) × (ZMod p → ℝ)`. -/
def quadLogitsVec {p m : ℕ} [NeZero p] (θ : QuadMLP p m)
    (x y : ZMod p → ℝ) (c : ZMod p) : ℝ :=
  ∑ j : Fin m, θ.U c j * quadHiddenVec θ x y j

/-- On clean one-hot inputs `(oneHot a, oneHot b)`, `quadLogitsVec` coincides identically with
`ModArithArchitectures.quadLogits`. -/
theorem quadLogitsVec_oneHot_eq {p m : ℕ} [NeZero p] (θ : QuadMLP p m)
    (a b c : ZMod p) :
    quadLogitsVec θ (oneHot a) (oneHot b) c = quadLogits θ (a, b) c := by
  unfold quadLogitsVec quadLogits quadHiddenVec
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [quadHidden_eq_oneHot]

private lemma fourierQuadMLP_W1_abs_le_one {p : ℕ} [NeZero p] (π : Equiv.Perm (ZMod p))
    (j : Fin (4 * p)) (i : ZMod p) :
    |(fourierQuadMLP π).W1 j i| ≤ 1 := by
  unfold fourierQuadMLP
  dsimp only
  split_ifs
  · exact Real.abs_cos_le_one _
  · exact Real.abs_sin_le_one _

private lemma fourierQuadMLP_W2_abs_le_one {p : ℕ} [NeZero p] (π : Equiv.Perm (ZMod p))
    (j : Fin (4 * p)) (i : ZMod p) :
    |(fourierQuadMLP π).W2 j i| ≤ 1 := by
  unfold fourierQuadMLP
  dsimp only
  split
  · exact Real.abs_cos_le_one _
  · rw [abs_neg]; exact Real.abs_sin_le_one _
  · exact Real.abs_sin_le_one _
  · exact Real.abs_cos_le_one _

private lemma fourierQuadMLP_U_l1_le {p : ℕ} [NeZero p] (π : Equiv.Perm (ZMod p)) (c : ZMod p) :
    ∑ j : Fin (4 * p), |(fourierQuadMLP π).U c j| ≤ (5 / 2 : ℝ) * (p : ℝ) := by
  rw [← Equiv.sum_comp (quadIdxEquiv p), Fintype.sum_prod_type]
  let S : ℝ := ∑ k' : Fin p,
    (Real.cos (fourierAngle π k' c) + Real.sin (fourierAngle π k' c))
  have hS_abs : |S| ≤ 2 * (p : ℝ) := by
    calc
      |S| ≤ ∑ k' : Fin p, |Real.cos (fourierAngle π k' c) + Real.sin (fourierAngle π k' c)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k' : Fin p, (2 : ℝ) := by
            refine Finset.sum_le_sum fun k' _ => ?_
            calc
              |Real.cos (fourierAngle π k' c) + Real.sin (fourierAngle π k' c)|
                  ≤ |Real.cos (fourierAngle π k' c)| + |Real.sin (fourierAngle π k' c)| :=
                    abs_add_le _ _
              _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)
              _ = 2 := by norm_num
      _ = 2 * (p : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have hterm : ∀ (k : Fin p) (r : Fin 4),
      |(fourierQuadMLP π).U c (quadIdxEquiv p (k, r))| ≤
        (1 / 2 : ℝ) + (if k.val = 0 ∧ r.val = 0 then (1 / 4 : ℝ) * |S| else 0) := by
    intro k r
    have hU : (fourierQuadMLP π).U c (quadIdxEquiv p (k, r)) =
        (if r.val < 2 then (1 / 2 : ℝ) * Real.cos (fourierAngle π k c)
          else (1 / 2 : ℝ) * Real.sin (fourierAngle π k c)) -
        (if k.val = 0 ∧ r.val = 0 then (1 / 4 : ℝ) * S else 0) := by
      simp [fourierQuadMLP, S]
    rw [hU]
    have hbase :
        |if r.val < 2 then (1 / 2 : ℝ) * Real.cos (fourierAngle π k c)
          else (1 / 2 : ℝ) * Real.sin (fourierAngle π k c)| ≤ (1 / 2 : ℝ) := by
      split_ifs
      · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        linarith [Real.abs_cos_le_one (fourierAngle π k c)]
      · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        linarith [Real.abs_sin_le_one (fourierAngle π k c)]
    have hcorr :
        |if k.val = 0 ∧ r.val = 0 then (1 / 4 : ℝ) * S else 0| =
          if k.val = 0 ∧ r.val = 0 then (1 / 4 : ℝ) * |S| else 0 := by
      split_ifs
      · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      · simp
    calc
      |(if r.val < 2 then (1 / 2 : ℝ) * Real.cos (fourierAngle π k c)
          else (1 / 2 : ℝ) * Real.sin (fourierAngle π k c)) -
        (if k.val = 0 ∧ r.val = 0 then (1 / 4 : ℝ) * S else 0)|
          ≤ |if r.val < 2 then (1 / 2 : ℝ) * Real.cos (fourierAngle π k c)
              else (1 / 2 : ℝ) * Real.sin (fourierAngle π k c)| +
            |if k.val = 0 ∧ r.val = 0 then (1 / 4 : ℝ) * S else 0| := abs_sub _ _
      _ ≤ (1 / 2 : ℝ) + (if k.val = 0 ∧ r.val = 0 then (1 / 4 : ℝ) * |S| else 0) := by
            rw [hcorr]
            exact add_le_add hbase le_rfl
  calc
    ∑ k : Fin p, ∑ r : Fin 4, |(fourierQuadMLP π).U c (quadIdxEquiv p (k, r))|
        ≤ ∑ k : Fin p, ∑ r : Fin 4,
            ((1 / 2 : ℝ) + (if k.val = 0 ∧ r.val = 0 then (1 / 4 : ℝ) * |S| else 0)) :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun r _ => hterm k r
    _ = 2 * (p : ℝ) + (1 / 4 : ℝ) * |S| := by
          simp_rw [Finset.sum_add_distrib]
          have hbase_sum : (∑ _k : Fin p, ∑ _r : Fin 4, (1 / 2 : ℝ)) = 2 * (p : ℝ) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
          have hcorr_sum :
              (∑ k : Fin p, ∑ r : Fin 4,
                if k.val = 0 ∧ r.val = 0 then (1 / 4 : ℝ) * |S| else 0) = (1 / 4 : ℝ) * |S| := by
            let k0 : Fin p := ⟨0, Nat.pos_of_ne_zero (NeZero.ne p)⟩
            have hinner : ∀ k : Fin p,
                (∑ r : Fin 4, if k.val = 0 ∧ r.val = 0 then (1 / 4 : ℝ) * |S| else 0) =
                  if k = k0 then (1 / 4 : ℝ) * |S| else 0 := by
              intro k
              rw [Fin.sum_univ_four]
              by_cases hk : k = k0
              · subst hk; simp [k0]
              · have hne : k.val ≠ 0 := fun hv => hk (Fin.ext hv)
                simp [hk, hne]
            simp_rw [hinner]
            simp
          rw [hbase_sum, hcorr_sum]
    _ ≤ 2 * (p : ℝ) + (1 / 4 : ℝ) * (2 * (p : ℝ)) := by linarith
    _ = (5 / 2 : ℝ) * (p : ℝ) := by ring

/-- **Quantitative Logit Perturbation Bound for `fourierQuadMLP`:**
under any additive input perturbations `(δ_a, δ_b)` with `l2NormVec δ_a ≤ r` and `l2NormVec δ_b ≤ r`,
every logit coordinate `c : ZMod p` shifts by at most
`(5 / 2) * p * (8 * √p * r + 4 * p * r^2)`. -/
theorem quadLogitsVec_fourier_perturb_le {p : ℕ} [NeZero p] (π : Equiv.Perm (ZMod p))
    (a b c : ZMod p) (δ_a δ_b : ZMod p → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hδa : l2NormVec δ_a ≤ r) (hδb : l2NormVec δ_b ≤ r) :
    |quadLogitsVec (fourierQuadMLP π) (fun i => oneHot a i + δ_a i)
        (fun i => oneHot b i + δ_b i) c -
      quadLogits (fourierQuadMLP π) (a, b) c| ≤
      (5 / 2 : ℝ) * (p : ℝ) * (4 * (2 * Real.sqrt (p : ℝ) * r) + (2 * Real.sqrt (p : ℝ) * r) ^ 2) := by
  have hdot : ∀ (w δ : ZMod p → ℝ), (∀ i, |w i| ≤ 1) →
      |∑ i : ZMod p, w i * δ i| ≤ Real.sqrt (p : ℝ) * l2NormVec δ := by
    intro w δ hw
    have hcs : (∑ i : ZMod p, w i * δ i) ^ 2 ≤
        (∑ i : ZMod p, (w i) ^ 2) * (∑ i : ZMod p, (δ i) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w δ
    have hw_sq : ∑ i : ZMod p, (w i) ^ 2 ≤ (p : ℝ) := by
      calc
        ∑ i : ZMod p, (w i) ^ 2
            ≤ ∑ _i : ZMod p, (1 : ℝ) := by
              refine Finset.sum_le_sum fun i _ => ?_
              have h1 : (w i) ^ 2 = |w i| ^ 2 := (sq_abs (w i)).symm
              rw [h1]
              nlinarith [hw i, abs_nonneg (w i)]
        _ = (p : ℝ) := by rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    have hδ_nn : 0 ≤ ∑ i : ZMod p, (δ i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (δ i)
    have hsq : (∑ i : ZMod p, w i * δ i) ^ 2 ≤ (p : ℝ) * l2NormSqVec δ :=
      hcs.trans (mul_le_mul_of_nonneg_right hw_sq hδ_nn)
    calc
      |∑ i : ZMod p, w i * δ i|
          = Real.sqrt ((∑ i : ZMod p, w i * δ i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((p : ℝ) * l2NormSqVec δ) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (p : ℝ) * l2NormVec δ := by
            unfold l2NormVec
            exact Real.sqrt_mul (Nat.cast_nonneg p) _
  let θ := fourierQuadMLP π
  let dpre : ℝ := 2 * Real.sqrt (p : ℝ) * r
  have hdpre_nn : 0 ≤ dpre := by positivity
  have hhid_diff : ∀ j : Fin (4 * p),
      |quadHiddenVec θ (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i) j -
        quadHidden θ (a, b) j| ≤ 4 * dpre + dpre ^ 2 := by
    intro j
    let u : ℝ := θ.W1 j a + θ.W2 j b
    let Δ : ℝ := (∑ i : ZMod p, θ.W1 j i * δ_a i) + (∑ i : ZMod p, θ.W2 j i * δ_b i)
    have hpre_eq :
        (∑ i : ZMod p, θ.W1 j i * (oneHot a i + δ_a i)) +
          (∑ i : ZMod p, θ.W2 j i * (oneHot b i + δ_b i)) = u + Δ := by
      have h1 : (∑ i : ZMod p, θ.W1 j i * (oneHot a i + δ_a i)) =
          θ.W1 j a + ∑ i : ZMod p, θ.W1 j i * δ_a i := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        unfold oneHot
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have h2 : (∑ i : ZMod p, θ.W2 j i * (oneHot b i + δ_b i)) =
          θ.W2 j b + ∑ i : ZMod p, θ.W2 j i * δ_b i := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        unfold oneHot
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [h1, h2]
      dsimp only [u, Δ]
      ring
    have hu_abs : |u| ≤ 2 := by
      calc
        |u| ≤ |θ.W1 j a| + |θ.W2 j b| := abs_add_le _ _
        _ ≤ 1 + 1 := add_le_add (fourierQuadMLP_W1_abs_le_one π j a)
            (fourierQuadMLP_W2_abs_le_one π j b)
        _ = 2 := by norm_num
    have hΔ_abs : |Δ| ≤ dpre := by
      calc
        |Δ| ≤ |∑ i : ZMod p, θ.W1 j i * δ_a i| + |∑ i : ZMod p, θ.W2 j i * δ_b i| :=
              abs_add_le _ _
        _ ≤ Real.sqrt (p : ℝ) * l2NormVec δ_a + Real.sqrt (p : ℝ) * l2NormVec δ_b :=
              add_le_add
                (hdot (θ.W1 j) δ_a (fourierQuadMLP_W1_abs_le_one π j))
                (hdot (θ.W2 j) δ_b (fourierQuadMLP_W2_abs_le_one π j))
        _ ≤ Real.sqrt (p : ℝ) * r + Real.sqrt (p : ℝ) * r :=
              add_le_add (mul_le_mul_of_nonneg_left hδa (Real.sqrt_nonneg _))
                (mul_le_mul_of_nonneg_left hδb (Real.sqrt_nonneg _))
        _ = dpre := by dsimp only [dpre]; ring
    unfold quadHiddenVec quadHidden
    rw [hpre_eq]
    have hsq_sub : (u + Δ) ^ 2 - u ^ 2 = 2 * u * Δ + Δ ^ 2 := by ring
    change |(u + Δ) ^ 2 - u ^ 2| ≤ 4 * dpre + dpre ^ 2
    rw [hsq_sub]
    calc
      |2 * u * Δ + Δ ^ 2|
          ≤ |2 * u * Δ| + |Δ ^ 2| := abs_add_le _ _
      _ = 2 * |u| * |Δ| + |Δ| ^ 2 := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_pow]
      _ ≤ 2 * 2 * dpre + dpre ^ 2 := by
            have h1 : 2 * |u| * |Δ| ≤ 2 * 2 * dpre := by nlinarith [abs_nonneg u, abs_nonneg Δ]
            have h2 : |Δ| ^ 2 ≤ dpre ^ 2 := by nlinarith [abs_nonneg Δ]
            linarith
      _ = 4 * dpre + dpre ^ 2 := by ring
  unfold quadLogitsVec quadLogits
  rw [← Finset.sum_sub_distrib]
  have hre :
      ∑ j : Fin (4 * p),
        (θ.U c j * quadHiddenVec θ (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i) j -
          θ.U c j * quadHidden θ (a, b) j) =
      ∑ j : Fin (4 * p),
        θ.U c j * (quadHiddenVec θ (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i) j -
          quadHidden θ (a, b) j) :=
    Finset.sum_congr rfl fun j _ => by ring
  rw [hre]
  calc
    |∑ j : Fin (4 * p),
        θ.U c j * (quadHiddenVec θ (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i) j -
          quadHidden θ (a, b) j)|
        ≤ ∑ j : Fin (4 * p),
            |θ.U c j * (quadHiddenVec θ (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i) j -
              quadHidden θ (a, b) j)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin (4 * p), |θ.U c j| * (4 * dpre + dpre ^ 2) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hhid_diff j) (abs_nonneg _)
    _ = (∑ j : Fin (4 * p), |θ.U c j|) * (4 * dpre + dpre ^ 2) := (Finset.sum_mul _ _ _).symm
    _ ≤ ((5 / 2 : ℝ) * (p : ℝ)) * (4 * dpre + dpre ^ 2) :=
          mul_le_mul_of_nonneg_right (fourierQuadMLP_U_l1_le π c) (by positivity)

/-- **Theorem 4A (`ℓ_2` Certified Adversarial Robustness Radius for Task 1):**
for every `p ≥ 1`, every token permutation `π : Equiv.Perm (ZMod p)`, every clean input `(a, b)`,
and every additive perturbation `(δ_a, δ_b)` inside the `ℓ_2` ball of radius `1 / (50 * √p)`,
`fourierQuadMLP π` strictly classifies `relabelTarget π (a, b)` with zero adversarial error
(retaining strict margin `> 0` on every competing class `c ≠ relabelTarget π (a, b)`). -/
theorem fourier_circuit_certified_robust_radius_task1 {p : ℕ} [NeZero p]
    (π : Equiv.Perm (ZMod p)) (a b : ZMod p) (δ_a δ_b : ZMod p → ℝ)
    (hδa : l2NormVec δ_a ≤ 1 / (50 * Real.sqrt (p : ℝ)))
    (hδb : l2NormVec δ_b ≤ 1 / (50 * Real.sqrt (p : ℝ))) :
    (∀ c : ZMod p, c ≠ relabelTarget π (a, b) →
      quadLogitsVec (fourierQuadMLP π)
          (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i) c <
        quadLogitsVec (fourierQuadMLP π)
          (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i) (relabelTarget π (a, b))) ∧
    strictZeroOneLoss
      (quadLogitsVec (fourierQuadMLP π)
        (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i))
      (relabelTarget π (a, b)) = 0 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have hsqrt_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hsqrt_ne : Real.sqrt (p : ℝ) ≠ 0 := ne_of_gt hsqrt_pos
  have hr_nn : 0 ≤ 1 / (50 * Real.sqrt (p : ℝ)) := by positivity
  have hdpre_eq : 2 * Real.sqrt (p : ℝ) * (1 / (50 * Real.sqrt (p : ℝ))) = 1 / 25 := by
    field_simp [hsqrt_ne]
    norm_num
  have hshift_lt : ∀ c : ZMod p,
      |quadLogitsVec (fourierQuadMLP π) (fun i => oneHot a i + δ_a i)
          (fun i => oneHot b i + δ_b i) c -
        quadLogits (fourierQuadMLP π) (a, b) c| < (p : ℝ) / 2 := by
    intro c
    have hpert := quadLogitsVec_fourier_perturb_le π a b c δ_a δ_b hr_nn hδa hδb
    rw [hdpre_eq] at hpert
    nlinarith
  have hstrict : ∀ c : ZMod p, c ≠ relabelTarget π (a, b) →
      quadLogitsVec (fourierQuadMLP π)
          (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i) c <
        quadLogitsVec (fourierQuadMLP π)
          (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i) (relabelTarget π (a, b)) := by
    intro c hc
    have hc_clean : quadLogits (fourierQuadMLP π) (a, b) c = 0 :=
      (quadMLP_exact_relabelTarget π a b).2.1 c hc
    have hy_clean : quadLogits (fourierQuadMLP π) (a, b) (relabelTarget π (a, b)) = (p : ℝ) :=
      (quadMLP_exact_relabelTarget π a b).1
    have h1 := (abs_lt.mp (hshift_lt c)).2
    have h2 := (abs_lt.mp (hshift_lt (relabelTarget π (a, b)))).1
    rw [hc_clean] at h1
    rw [hy_clean] at h2
    linarith
  refine ⟨hstrict, ?_⟩
  unfold strictZeroOneLoss
  exact ite_eq_left hstrict

/-- **`ℓ_∞` Certified Adversarial Robustness Corollary for Task 1:**
every perturbation with `∀ i, |δ_a i| ≤ 1 / (50 * p)` and `∀ i, |δ_b i| ≤ 1 / (50 * p)` lies
inside the `ℓ_2` certified ball `1 / (50 * √p)` and incurs zero adversarial error. -/
theorem fourier_circuit_certified_robust_linf_task1 {p : ℕ} [NeZero p]
    (π : Equiv.Perm (ZMod p)) (a b : ZMod p) (δ_a δ_b : ZMod p → ℝ)
    (hδa : ∀ i : ZMod p, |δ_a i| ≤ 1 / (50 * (p : ℝ)))
    (hδb : ∀ i : ZMod p, |δ_b i| ≤ 1 / (50 * (p : ℝ))) :
    strictZeroOneLoss
      (quadLogitsVec (fourierQuadMLP π)
        (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i))
      (relabelTarget π (a, b)) = 0 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have hsqrt_ne : Real.sqrt (p : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp_pos)
  have hl2_of_linf : ∀ δ : ZMod p → ℝ, (∀ i, |δ i| ≤ 1 / (50 * (p : ℝ))) →
      l2NormVec δ ≤ 1 / (50 * Real.sqrt (p : ℝ)) := by
    intro δ hδ
    unfold l2NormVec l2NormSqVec
    have hsq : ∑ i : ZMod p, (δ i) ^ 2 ≤ (1 / (50 * Real.sqrt (p : ℝ))) ^ 2 := by
      calc
        ∑ i : ZMod p, (δ i) ^ 2
            ≤ ∑ _i : ZMod p, (1 / (50 * (p : ℝ))) ^ 2 := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [← sq_abs (δ i)]
              exact pow_le_pow_left₀ (abs_nonneg _) (hδ i) 2
        _ = (p : ℝ) * (1 / (50 * (p : ℝ))) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        _ = (1 / (50 * Real.sqrt (p : ℝ))) ^ 2 := by
              rw [div_pow, div_pow, one_pow, mul_pow, mul_pow, Real.sq_sqrt hp_pos.le]
              field_simp [ne_of_gt hp_pos]
    calc
      Real.sqrt (∑ i : ZMod p, (δ i) ^ 2)
          ≤ Real.sqrt ((1 / (50 * Real.sqrt (p : ℝ))) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 1 / (50 * Real.sqrt (p : ℝ)) := Real.sqrt_sq (by positivity)
  exact (fourier_circuit_certified_robust_radius_task1 π a b δ_a δ_b
    (hl2_of_linf δ_a hδa) (hl2_of_linf δ_b hδb)).2

/-- Exact `ℓ_1` row-sum bound on the sparse Stage-2 folding matrix `foldModMatrix`:
every row `y : ZMod q` has at most `p / q + 1` ones (the exact fiber cardinality upper bound). -/
theorem foldModMatrix_row_l1_le {p q : ℕ} [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) (y : ZMod q) :
    ∑ s : ZMod p, |foldModMatrix p q π_in π_out y s| ≤ ((p / q + 1 : ℕ) : ℝ) := by
  have hpt : ∀ s : ZMod p,
      |foldModMatrix p q π_in π_out y s| =
        if ModArithArchitectures.foldMod p q (π_in.symm s) = π_out.symm y then (1 : ℝ) else 0 := by
    intro s
    unfold foldModMatrix
    have hiff : y = π_out (ModArithArchitectures.foldMod p q (π_in.symm s)) ↔
        ModArithArchitectures.foldMod p q (π_in.symm s) = π_out.symm y := by
      constructor
      · intro h; rw [h, π_out.symm_apply_apply]
      · intro h; rw [h, π_out.apply_symm_apply]
    by_cases h : y = π_out (ModArithArchitectures.foldMod p q (π_in.symm s))
    · have h2 : ModArithArchitectures.foldMod p q (π_in.symm s) = π_out.symm y := hiff.mp h
      rw [ite_eq_left h, ite_eq_left h2, abs_one]
    · have hnot : ModArithArchitectures.foldMod p q (π_in.symm s) ≠ π_out.symm y :=
        fun h' => h (hiff.mpr h')
      rw [ite_eq_right h, ite_eq_right hnot, abs_zero]
  simp_rw [hpt]
  rw [Equiv.sum_comp π_in.symm
    (fun s : ZMod p => if ModArithArchitectures.foldMod p q s = π_out.symm y then (1 : ℝ) else 0)]
  have hsum_card :
      (∑ s : ZMod p, if ModArithArchitectures.foldMod p q s = π_out.symm y then (1 : ℝ) else 0) =
        ((Finset.univ.filter (fun s : ZMod p =>
          Assumptions.Instances.FoldedModularAddition.foldMod p q s = π_out.symm y)).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    change (if Assumptions.Instances.FoldedModularAddition.foldMod p q s = π_out.symm y then (1 : ℝ) else 0) = _
    split_ifs <;> simp
  rw [hsum_card, card_foldMod_fiber p q (π_out.symm y)]
  have hnat : p / q + (if (π_out.symm y).val < p % q then 1 else 0) ≤ p / q + 1 := by
    split_ifs <;> omega
  exact_mod_cast hnat

/-- **Theorem 4B (`ℓ_2` Certified Adversarial Robustness Radius for Task 2):**
composing `fourierQuadMLP π_in` with the Stage-2 folding head `foldModHead p q π_in π_out` yields
an explicit certified `ℓ_2` robustness radius `1 / (50 * (p / q + 1) * √p)` on Task 2
(`relabelFoldTarget p q π_in π_out`), with strict 0% adversarial classification error across all
`p²` inputs. -/
theorem fourier_circuit_certified_robust_radius_task2 {p q : ℕ} [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (a b : ZMod p) (δ_a δ_b : ZMod p → ℝ)
    (hδa : l2NormVec δ_a ≤ 1 / (50 * ((p / q + 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ)))
    (hδb : l2NormVec δ_b ≤ 1 / (50 * ((p / q + 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ))) :
    (∀ y : ZMod q, y ≠ relabelFoldTarget p q π_in π_out (a, b) →
      foldModHead p q π_in π_out
          (quadLogitsVec (fourierQuadMLP π_in)
            (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i)) y <
        foldModHead p q π_in π_out
          (quadLogitsVec (fourierQuadMLP π_in)
            (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i))
          (relabelFoldTarget p q π_in π_out (a, b))) ∧
    strictZeroOneLoss
      (foldModHead p q π_in π_out
        (quadLogitsVec (fourierQuadMLP π_in)
          (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i)))
      (relabelFoldTarget p q π_in π_out (a, b)) = 0 := by
  let F : ℝ := ((p / q + 1 : ℕ) : ℝ)
  have hF_ge1 : 1 ≤ F := by
    dsimp only [F]
    exact_mod_cast (Nat.succ_le_succ (Nat.zero_le (p / q)))
  have hF_pos : 0 < F := lt_of_lt_of_le zero_lt_one hF_ge1
  have hF_ne : F ≠ 0 := ne_of_gt hF_pos
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have hsqrt_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hsqrt_ne : Real.sqrt (p : ℝ) ≠ 0 := ne_of_gt hsqrt_pos
  let r : ℝ := 1 / (50 * F * Real.sqrt (p : ℝ))
  have hr_nn : 0 ≤ r := by positivity
  have hdpre_eq : 2 * Real.sqrt (p : ℝ) * r = 1 / (25 * F) := by
    dsimp only [r]
    field_simp [hF_ne, hsqrt_ne]
    norm_num
  have hstage1_le : ∀ s : ZMod p,
      |quadLogitsVec (fourierQuadMLP π_in)
          (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i) s -
        quadLogits (fourierQuadMLP π_in) (a, b) s| ≤
        (5 / 2 : ℝ) * (p : ℝ) * (4 * (1 / (25 * F)) + (1 / (25 * F)) ^ 2) := by
    intro s
    have hpert := quadLogitsVec_fourier_perturb_le π_in a b s δ_a δ_b hr_nn hδa hδb
    rwa [hdpre_eq] at hpert
  have hstage2_lt : ∀ y : ZMod q,
      |foldModHead p q π_in π_out
          (quadLogitsVec (fourierQuadMLP π_in)
            (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i)) y -
        foldModHead p q π_in π_out (quadLogits (fourierQuadMLP π_in) (a, b)) y| < (p : ℝ) / 2 := by
    intro y
    unfold foldModHead
    rw [← Finset.sum_sub_distrib]
    have hre :
        ∑ s : ZMod p,
          (foldModMatrix p q π_in π_out y s *
              quadLogitsVec (fourierQuadMLP π_in)
                (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i) s -
            foldModMatrix p q π_in π_out y s * quadLogits (fourierQuadMLP π_in) (a, b) s) =
        ∑ s : ZMod p,
          foldModMatrix p q π_in π_out y s *
            (quadLogitsVec (fourierQuadMLP π_in)
                (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i) s -
              quadLogits (fourierQuadMLP π_in) (a, b) s) :=
      Finset.sum_congr rfl fun s _ => by ring
    rw [hre]
    have hM_nn : 0 ≤ (5 / 2 : ℝ) * (p : ℝ) * (4 * (1 / (25 * F)) + (1 / (25 * F)) ^ 2) := by
      positivity
    have hbound_y :
        |∑ s : ZMod p,
            foldModMatrix p q π_in π_out y s *
              (quadLogitsVec (fourierQuadMLP π_in)
                  (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i) s -
                quadLogits (fourierQuadMLP π_in) (a, b) s)| ≤
          F * ((5 / 2 : ℝ) * (p : ℝ) * (4 * (1 / (25 * F)) + (1 / (25 * F)) ^ 2)) := by
      calc
        |∑ s : ZMod p,
            foldModMatrix p q π_in π_out y s *
              (quadLogitsVec (fourierQuadMLP π_in)
                  (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i) s -
                quadLogits (fourierQuadMLP π_in) (a, b) s)|
            ≤ ∑ s : ZMod p,
                |foldModMatrix p q π_in π_out y s *
                  (quadLogitsVec (fourierQuadMLP π_in)
                      (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i) s -
                    quadLogits (fourierQuadMLP π_in) (a, b) s)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ s : ZMod p, |foldModMatrix p q π_in π_out y s| *
              ((5 / 2 : ℝ) * (p : ℝ) * (4 * (1 / (25 * F)) + (1 / (25 * F)) ^ 2)) := by
              refine Finset.sum_le_sum fun s _ => ?_
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (hstage1_le s) (abs_nonneg _)
        _ = (∑ s : ZMod p, |foldModMatrix p q π_in π_out y s|) *
              ((5 / 2 : ℝ) * (p : ℝ) * (4 * (1 / (25 * F)) + (1 / (25 * F)) ^ 2)) :=
              (Finset.sum_mul _ _ _).symm
        _ ≤ F * ((5 / 2 : ℝ) * (p : ℝ) * (4 * (1 / (25 * F)) + (1 / (25 * F)) ^ 2)) :=
              mul_le_mul_of_nonneg_right (foldModMatrix_row_l1_le π_in π_out y) hM_nn
    have hcoeff_lt :
        F * ((5 / 2 : ℝ) * (p : ℝ) * (4 * (1 / (25 * F)) + (1 / (25 * F)) ^ 2)) < (p : ℝ) / 2 := by
      have hsimp :
          F * ((5 / 2 : ℝ) * (p : ℝ) * (4 * (1 / (25 * F)) + (1 / (25 * F)) ^ 2)) =
            (p : ℝ) * (2 / 5 + 1 / (250 * F)) := by
        field_simp [hF_ne]
        ring
      rw [hsimp]
      have hfrac : 1 / (250 * F) ≤ 1 / 250 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      nlinarith
    exact lt_of_le_of_lt hbound_y hcoeff_lt
  have hstrict : ∀ y : ZMod q, y ≠ relabelFoldTarget p q π_in π_out (a, b) →
      foldModHead p q π_in π_out
          (quadLogitsVec (fourierQuadMLP π_in)
            (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i)) y <
        foldModHead p q π_in π_out
          (quadLogitsVec (fourierQuadMLP π_in)
            (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i))
          (relabelFoldTarget p q π_in π_out (a, b)) := by
    intro y hy
    have hy_clean :
        foldModHead p q π_in π_out (quadLogits (fourierQuadMLP π_in) (a, b)) y = 0 := by
      rw [quadMLP_foldMod_exact]; simp [hy]
    have ht_clean :
        foldModHead p q π_in π_out (quadLogits (fourierQuadMLP π_in) (a, b))
          (relabelFoldTarget p q π_in π_out (a, b)) = (p : ℝ) := by
      rw [quadMLP_foldMod_exact]; simp
    have h1 := (abs_lt.mp (hstage2_lt y)).2
    have h2 := (abs_lt.mp (hstage2_lt (relabelFoldTarget p q π_in π_out (a, b)))).1
    rw [hy_clean] at h1
    rw [ht_clean] at h2
    linarith
  refine ⟨hstrict, ?_⟩
  unfold strictZeroOneLoss
  exact ite_eq_left hstrict

/-- **Theorem 4C.1 (Universal Adversarial Attack Bound at Distance `√2` for Task 1):**
for EVERY classifier `g` that is accurate on all clean one-hot inputs of Task 1 (`p ≥ 2`) and
EVERY input `(a, b)`, there exists an explicit perturbation `(δ_a, δ_b)` with exact `ℓ_2` norm
`l2NormVec δ_a = Real.sqrt 2`, `l2NormVec δ_b = 0`, and `ℓ_∞` norm `≤ 1` that forces strict
misclassification (`strictZeroOneLoss = 1`, i.e., 100% adversarial attack success rate). -/
theorem adversarial_attack_succeeds_at_distance_sqrt2_task1 {p : ℕ} [NeZero p] (hp : 2 ≤ p)
    (π : Equiv.Perm (ZMod p))
    (g : (ZMod p → ℝ) → (ZMod p → ℝ) → (ZMod p → ℝ))
    (hclean : ∀ a b : ZMod p,
      strictZeroOneLoss (g (oneHot a) (oneHot b)) (relabelTarget π (a, b)) = 0)
    (a b : ZMod p) :
    ∃ δ_a δ_b : ZMod p → ℝ,
      l2NormVec δ_a = Real.sqrt 2 ∧
      l2NormVec δ_b = 0 ∧
      (∀ i : ZMod p, |δ_a i| ≤ 1 ∧ |δ_b i| ≤ 1) ∧
      strictZeroOneLoss
        (g (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i))
        (relabelTarget π (a, b)) = 1 := by
  let a' : ZMod p := a + 1
  have ha_ne : a' ≠ a := by
    intro h
    have h10 : (1 : ZMod p) = 0 := by
      have h' : a + 1 = a + 0 := by simpa [a'] using h
      exact add_left_cancel h'
    have hval := congrArg ZMod.val h10
    have h1val : ((1 : ℕ) : ZMod p).val = 1 := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [ZMod.val_zero] at hval
    simp only [Nat.cast_one] at h1val
    omega
  let δ_a : ZMod p → ℝ := fun i => oneHot a' i - oneHot a i
  let δ_b : ZMod p → ℝ := fun _ => 0
  refine ⟨δ_a, δ_b, ?_, ?_, ?_, ?_⟩
  · unfold l2NormVec l2NormSqVec
    change Real.sqrt (∑ i : ZMod p, (oneHot a' i - oneHot a i) ^ 2) = Real.sqrt 2
    rw [oneHot_l2Sq_dist ha_ne]
  · unfold l2NormVec l2NormSqVec
    simp [δ_b]
  · intro i
    refine ⟨?_, by simp [δ_b]⟩
    dsimp only [δ_a]
    unfold oneHot
    by_cases h1 : i = a' <;> by_cases h2 : i = a <;> simp [h1, h2, ha_ne, Ne.symm ha_ne]
  · have hadd_a : (fun i => oneHot a i + δ_a i) = oneHot a' := by
      funext i; dsimp only [δ_a]; ring
    have hadd_b : (fun i => oneHot b i + δ_b i) = oneHot b := by
      funext i; dsimp only [δ_b]; ring
    rw [hadd_a, hadd_b]
    have htarget_ne : relabelTarget π (a', b) ≠ relabelTarget π (a, b) :=
      fun heq => ha_ne (relabelTarget_right_cancel π a' a b heq)
    have hclean' := hclean a' b
    unfold strictZeroOneLoss at hclean' ⊢
    have hall' : ∀ c : ZMod p, c ≠ relabelTarget π (a', b) →
        g (oneHot a') (oneHot b) c < g (oneHot a') (oneHot b) (relabelTarget π (a', b)) := by
      by_contra hnot
      simp [hnot] at hclean'
    have hlt := hall' (relabelTarget π (a, b)) (Ne.symm htarget_ne)
    have hnot : ¬ (∀ c : ZMod p, c ≠ relabelTarget π (a, b) →
        g (oneHot a') (oneHot b) c < g (oneHot a') (oneHot b) (relabelTarget π (a, b))) := by
      intro hall
      have hlt2 := hall (relabelTarget π (a', b)) htarget_ne
      linarith
    simp [hnot]

/-- **Theorem 4C.2 (Universal Adversarial Attack Bound at Distance `√2` for Task 2):**
for EVERY classifier `g` that is accurate on all clean one-hot inputs of Task 2 (`2 ≤ q ≤ p`, in
particular `2 ≤ q < p`) and EVERY input `(a, b)`, there exists an explicit perturbation `(δ_a, δ_b)`
with exact `ℓ_2` norm `l2NormVec δ_a = Real.sqrt 2`, `l2NormVec δ_b = 0`, and `ℓ_∞` norm `≤ 1`
that forces strict misclassification (`strictZeroOneLoss = 1`, 100% adversarial attack success rate). -/
theorem adversarial_attack_succeeds_at_distance_sqrt2_task2 {p q : ℕ} [NeZero p] [NeZero q]
    (hq : 2 ≤ q) (hqp : q ≤ p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (g : (ZMod p → ℝ) → (ZMod p → ℝ) → (ZMod q → ℝ))
    (hclean : ∀ a b : ZMod p,
      strictZeroOneLoss (g (oneHot a) (oneHot b))
        (relabelFoldTarget p q π_in π_out (a, b)) = 0)
    (a b : ZMod p) :
    ∃ δ_a δ_b : ZMod p → ℝ,
      l2NormVec δ_a = Real.sqrt 2 ∧
      l2NormVec δ_b = 0 ∧
      (∀ i : ZMod p, |δ_a i| ≤ 1 ∧ |δ_b i| ≤ 1) ∧
      strictZeroOneLoss
        (g (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i))
        (relabelFoldTarget p q π_in π_out (a, b)) = 1 := by
  let s : ZMod p := π_in.symm a + π_in.symm b
  let s' : ZMod p := if ModArithArchitectures.foldMod p q s = 0 then (1 : ZMod p) else 0
  have hfold_ne : ModArithArchitectures.foldMod p q s' ≠ ModArithArchitectures.foldMod p q s := by
    by_cases hs0 : ModArithArchitectures.foldMod p q s = 0
    · simp only [s', hs0, ↓reduceIte]
      unfold ModArithArchitectures.foldMod
      have h1p : (1 : ZMod p).val = 1 := by
        have hcast : (1 : ZMod p) = ((1 : ℕ) : ZMod p) := by norm_num
        rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      rw [h1p]
      intro h10
      have hval := congrArg ZMod.val h10
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hval
      omega
    · simp only [s', hs0, ↓reduceIte]
      unfold ModArithArchitectures.foldMod
      rw [ZMod.val_zero, Nat.cast_zero]
      exact Ne.symm hs0
  let a' : ZMod p := π_in (s' - π_in.symm b)
  have hsum' : π_in.symm a' + π_in.symm b = s' := by
    dsimp only [a']
    rw [π_in.symm_apply_apply, sub_add_cancel]
  have htarget_ne :
      relabelFoldTarget p q π_in π_out (a', b) ≠ relabelFoldTarget p q π_in π_out (a, b) := by
    rw [relabelFoldTarget_eq, relabelFoldTarget_eq, hsum']
    intro heq
    exact hfold_ne (π_out.injective heq)
  have ha_ne : a' ≠ a := fun h => htarget_ne (by rw [h])
  let δ_a : ZMod p → ℝ := fun i => oneHot a' i - oneHot a i
  let δ_b : ZMod p → ℝ := fun _ => 0
  refine ⟨δ_a, δ_b, ?_, ?_, ?_, ?_⟩
  · unfold l2NormVec l2NormSqVec
    change Real.sqrt (∑ i : ZMod p, (oneHot a' i - oneHot a i) ^ 2) = Real.sqrt 2
    rw [oneHot_l2Sq_dist ha_ne]
  · unfold l2NormVec l2NormSqVec
    simp [δ_b]
  · intro i
    refine ⟨?_, by simp [δ_b]⟩
    dsimp only [δ_a]
    unfold oneHot
    by_cases h1 : i = a' <;> by_cases h2 : i = a <;> simp [h1, h2, ha_ne, Ne.symm ha_ne]
  · have hadd_a : (fun i => oneHot a i + δ_a i) = oneHot a' := by
      funext i; dsimp only [δ_a]; ring
    have hadd_b : (fun i => oneHot b i + δ_b i) = oneHot b := by
      funext i; dsimp only [δ_b]; ring
    rw [hadd_a, hadd_b]
    have hclean' := hclean a' b
    unfold strictZeroOneLoss at hclean' ⊢
    have hall' : ∀ y : ZMod q, y ≠ relabelFoldTarget p q π_in π_out (a', b) →
        g (oneHot a') (oneHot b) y <
          g (oneHot a') (oneHot b) (relabelFoldTarget p q π_in π_out (a', b)) := by
      by_contra hnot
      simp [hnot] at hclean'
    have hlt := hall' (relabelFoldTarget p q π_in π_out (a, b)) (Ne.symm htarget_ne)
    have hnot : ¬ (∀ y : ZMod q, y ≠ relabelFoldTarget p q π_in π_out (a, b) →
        g (oneHot a') (oneHot b) y <
          g (oneHot a') (oneHot b) (relabelFoldTarget p q π_in π_out (a, b))) := by
      intro hall
      have hlt2 := hall (relabelFoldTarget p q π_in π_out (a', b)) htarget_ne
      linarith
    simp [hnot]

/-- **Open-Gap Certified Adversarial Robustness Bracket `[1 / (50 √p), √2]` for Task 1:**
for every `p ≥ 2` and every `π : Equiv.Perm (ZMod p)`, `fourierQuadMLP π` achieves 0% adversarial
error everywhere inside `‖δ_a‖₂, ‖δ_b‖₂ ≤ 1 / (50 √p)`, while at `‖δ_a‖₂ = √2` adversarial attack
succeeds on 100% of inputs (establishing an open-gap certified bracket with an open `O(√p)` gap
between the certified radius and the `√2` attack). -/
theorem fourier_circuit_robustness_bracket_task1 {p : ℕ} [NeZero p] (hp : 2 ≤ p)
    (π : Equiv.Perm (ZMod p)) (a b : ZMod p) :
    (∀ δ_a δ_b : ZMod p → ℝ,
      l2NormVec δ_a ≤ 1 / (50 * Real.sqrt (p : ℝ)) →
      l2NormVec δ_b ≤ 1 / (50 * Real.sqrt (p : ℝ)) →
      strictZeroOneLoss
        (quadLogitsVec (fourierQuadMLP π)
          (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i))
        (relabelTarget π (a, b)) = 0) ∧
    (∃ δ_a δ_b : ZMod p → ℝ,
      l2NormVec δ_a = Real.sqrt 2 ∧ l2NormVec δ_b = 0 ∧
      strictZeroOneLoss
        (quadLogitsVec (fourierQuadMLP π)
          (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i))
        (relabelTarget π (a, b)) = 1) := by
  refine ⟨fun δ_a δ_b hδa hδb =>
    (fourier_circuit_certified_robust_radius_task1 π a b δ_a δ_b hδa hδb).2, ?_⟩
  have hclean : ∀ a' b' : ZMod p,
      strictZeroOneLoss (quadLogitsVec (fourierQuadMLP π) (oneHot a') (oneHot b'))
        (relabelTarget π (a', b')) = 0 := by
    intro a' b'
    unfold strictZeroOneLoss
    have hstrict : ∀ c : ZMod p, c ≠ relabelTarget π (a', b') →
        quadLogitsVec (fourierQuadMLP π) (oneHot a') (oneHot b') c <
          quadLogitsVec (fourierQuadMLP π) (oneHot a') (oneHot b') (relabelTarget π (a', b')) := by
      intro c hc
      rw [quadLogitsVec_oneHot_eq, quadLogitsVec_oneHot_eq]
      exact (quadMLP_exact_relabelTarget π a' b').2.2 c hc
    exact ite_eq_left hstrict
  obtain ⟨δ_a, δ_b, h1, h2, _, h4⟩ :=
    adversarial_attack_succeeds_at_distance_sqrt2_task1 hp π
      (quadLogitsVec (fourierQuadMLP π)) hclean a b
  exact ⟨δ_a, δ_b, h1, h2, h4⟩

/-- **Open-Gap Certified Adversarial Robustness Bracket `[1 / (50 (p/q + 1) √p), √2]` for Task 2:**
for every `2 ≤ q ≤ p` and `(π_in, π_out)`, `foldModHead ∘ fourierQuadMLP π_in` achieves 0%
adversarial error everywhere inside `‖δ_a‖₂, ‖δ_b‖₂ ≤ 1 / (50 * (p / q + 1) * √p)`, while at
`‖δ_a‖₂ = √2` adversarial attack succeeds on 100% of inputs (establishing an open-gap certified
bracket with an open `O((p / q + 1) √p)` / `O(p^{3/2} / q)` gap between the certified radius and
the `√2` attack). -/
theorem fourier_circuit_robustness_bracket_task2 {p q : ℕ} [NeZero p] [NeZero q]
    (hq : 2 ≤ q) (hqp : q ≤ p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) (a b : ZMod p) :
    (∀ δ_a δ_b : ZMod p → ℝ,
      l2NormVec δ_a ≤ 1 / (50 * ((p / q + 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ)) →
      l2NormVec δ_b ≤ 1 / (50 * ((p / q + 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ)) →
      strictZeroOneLoss
        (foldModHead p q π_in π_out
          (quadLogitsVec (fourierQuadMLP π_in)
            (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i)))
        (relabelFoldTarget p q π_in π_out (a, b)) = 0) ∧
    (∃ δ_a δ_b : ZMod p → ℝ,
      l2NormVec δ_a = Real.sqrt 2 ∧ l2NormVec δ_b = 0 ∧
      strictZeroOneLoss
        (foldModHead p q π_in π_out
          (quadLogitsVec (fourierQuadMLP π_in)
            (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i)))
        (relabelFoldTarget p q π_in π_out (a, b)) = 1) := by
  refine ⟨fun δ_a δ_b hδa hδb =>
    (fourier_circuit_certified_robust_radius_task2 π_in π_out a b δ_a δ_b hδa hδb).2, ?_⟩
  let g : (ZMod p → ℝ) → (ZMod p → ℝ) → (ZMod q → ℝ) :=
    fun x y => foldModHead p q π_in π_out (quadLogitsVec (fourierQuadMLP π_in) x y)
  have hclean : ∀ a' b' : ZMod p,
      strictZeroOneLoss (g (oneHot a') (oneHot b'))
        (relabelFoldTarget p q π_in π_out (a', b')) = 0 := by
    intro a' b'
    unfold strictZeroOneLoss
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
    have hstrict : ∀ y : ZMod q, y ≠ relabelFoldTarget p q π_in π_out (a', b') →
        g (oneHot a') (oneHot b') y <
          g (oneHot a') (oneHot b') (relabelFoldTarget p q π_in π_out (a', b')) := by
      intro y hy
      dsimp only [g]
      have hvec : quadLogitsVec (fourierQuadMLP π_in) (oneHot a') (oneHot b') =
          quadLogits (fourierQuadMLP π_in) (a', b') := by
        funext s; exact quadLogitsVec_oneHot_eq (fourierQuadMLP π_in) a' b' s
      rw [hvec, quadMLP_foldMod_exact, quadMLP_foldMod_exact]
      simp [hy, hp_pos]
    exact ite_eq_left hstrict
  obtain ⟨δ_a, δ_b, h1, h2, _, h4⟩ :=
    adversarial_attack_succeeds_at_distance_sqrt2_task2 hq hqp π_in π_out g hclean a b
  exact ⟨δ_a, δ_b, h1, h2, h4⟩

end AdversarialRobustness

end OpenTheory.Generative.CoupledStabilityAndRobustness
