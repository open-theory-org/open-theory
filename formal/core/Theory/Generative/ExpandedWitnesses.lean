import Assumptions.Generative.WellPosed
import Assumptions.Generative.Guarded
import Assumptions.Generative.Contexts
import Theory.Generative.FiniteWithoutReplacement
import Theory.Generative.EmpiricalRidgeAndSpectralGD
import Theory.Generative.CoupledStabilityAndRobustness
import Theory.Generative.ExpandedAssumptionsTheory
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Exact Premise-Matched Non-Vacuity Witnesses for General Expanded Theory

Provides kernel-checked, `Exists`-headed, exact premise-matched non-vacuity witnesses for the
task-agnostic modules `EmpiricalRidgeAndSpectralGD`, `CoupledStabilityAndRobustness`, and
`ExpandedAssumptionsTheory`:

1. **Shared Ridge-Stability & Pure-DP Helpers:**
   * Public helpers `scalarRidgeLearner`, `clippedL1IndicatorLoss`, `clippedL1IndicatorLoss_bounds`,
     and `scalarRidgeLearner_uniformLossStable` (reusable across general stability witnesses and
     task-instance witness modules).
2. **Coupled Matrix Factorization Dynamics:**
   * `witness_coupled_matrix_factor_balance_and_convergence` (non-constant exact logistic ODE flow
     + discrete balanced GD).
3. **Stability, Trained-Learner `NearTransfer`, Pure DP & Softmax Calibration:**
   * `witness_uniformStability_and_near_transfer_bool`
   * `witness_pureDP_generalization_and_transfer` (non-constant `1/2`-DP randomized mechanism)
   * `witness_softmaxCE_calibration_bool`
4. **General Finite Abelian Groups:**
   * `witness_abelian_xorHypercube_d3` (`G = (Fin 3 → ZMod 2)`)
   * `witness_abelian_prodZMod_3_5` (`G = ZMod 3 × ZMod 5`)

Zero `sorry`, zero `native_decide`, strictly standard axioms `{propext, Classical.choice, Quot.sound}`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped Classical ENNReal Matrix

namespace OpenTheory.Generative.ExpandedWitnesses

open OpenTheory.Assumptions
open OpenTheory.Generative
open OpenTheory.Generative.FiniteWithoutReplacement
open OpenTheory.Generative.EmpiricalRidgeAndSpectralGD
open OpenTheory.Generative.CoupledStabilityAndRobustness
open OpenTheory.Generative.ExpandedAssumptionsTheory
open OpenTheory.Probability

/-! ## Section 0: Shared Stability & Differential Privacy Helpers -/

/-- Clipped empirical-ridge estimator `A_ridge(S) = (∑ i, y(S i)) / (n * (1 + wd))` with
exact `1 / (n * wd)` replace-one stability on any `0-1` indicator `ind : Z → ℝ`. -/
def scalarRidgeLearner {n : ℕ} {Z : Type*} (ind : Z → Bool) (wd : ℝ)
    (S : Fin n → Z) : ℝ :=
  (∑ i : Fin n, if ind (S i) then (1 : ℝ) else 0) / ((n : ℝ) * (1 + wd))

def clippedL1IndicatorLoss {Z : Type*} (ind : Z → Bool) (θ : ℝ) (z : Z) : ℝ :=
  min |θ - (if ind z then (1 : ℝ) else 0)| 1

theorem clippedL1IndicatorLoss_bounds {Z : Type*} (ind : Z → Bool) (θ : ℝ) (z : Z) :
    0 ≤ clippedL1IndicatorLoss ind θ z ∧ clippedL1IndicatorLoss ind θ z ≤ 1 := by
  unfold clippedL1IndicatorLoss
  exact ⟨le_min (abs_nonneg _) zero_le_one, min_le_right _ _⟩

theorem scalarRidgeLearner_uniformLossStable {n : ℕ} (hn : 1 ≤ n) {Z : Type*}
    (ind : Z → Bool) {wd : ℝ} (hwd : 0 < wd) :
    UniformLossStable (scalarRidgeLearner (n := n) ind wd) (clippedL1IndicatorLoss ind)
      (1 / ((n : ℝ) * wd)) := by
  intro S i z' z
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hden_pos : 0 < (n : ℝ) * (1 + wd) := by positivity
  have hclip : ∀ a b : ℝ, |min a 1 - min b 1| ≤ |a - b| := by
    intro a b
    rw [abs_le]
    rcases le_total a 1 with ha | ha <;> rcases le_total b 1 with hb | hb
    · rw [min_eq_left ha, min_eq_left hb]
      exact ⟨neg_abs_le _, le_abs_self _⟩
    · rw [min_eq_left ha, min_eq_right hb]
      constructor <;> linarith [neg_abs_le (a - b), le_abs_self (a - b)]
    · rw [min_eq_right ha, min_eq_left hb]
      constructor <;> linarith [neg_abs_le (a - b), le_abs_self (a - b)]
    · rw [min_eq_right ha, min_eq_right hb, sub_self]
      exact ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩
  let y : ℝ := if ind z then 1 else 0
  have h1 : |clippedL1IndicatorLoss ind (scalarRidgeLearner ind wd S) z -
        clippedL1IndicatorLoss ind (scalarRidgeLearner ind wd (Function.update S i z')) z| ≤
      |scalarRidgeLearner ind wd S - scalarRidgeLearner ind wd (Function.update S i z')| := by
    calc |clippedL1IndicatorLoss ind (scalarRidgeLearner ind wd S) z -
            clippedL1IndicatorLoss ind (scalarRidgeLearner ind wd (Function.update S i z')) z|
        ≤ |(|scalarRidgeLearner ind wd S - y|) -
            (|scalarRidgeLearner ind wd (Function.update S i z') - y|)| :=
          hclip _ _
      _ ≤ |(scalarRidgeLearner ind wd S - y) -
            (scalarRidgeLearner ind wd (Function.update S i z') - y)| :=
          abs_abs_sub_abs_le_abs_sub _ _
      _ = |scalarRidgeLearner ind wd S - scalarRidgeLearner ind wd (Function.update S i z')| := by
          ring_nf
  have hsum_diff :
      (∑ j : Fin n, if ind (S j) then (1 : ℝ) else 0) -
        (∑ j : Fin n, if ind (Function.update S i z' j) then (1 : ℝ) else 0) =
      (if ind (S i) then (1 : ℝ) else 0) - (if ind z' then (1 : ℝ) else 0) := by
    rw [← Finset.sum_sub_distrib,
      Finset.sum_eq_single i
        (fun j _ hj => by simp [Function.update_of_ne hj])
        (fun hi => absurd (Finset.mem_univ i) hi)]
    simp [Function.update_self]
  have hdiff_abs :
      |scalarRidgeLearner ind wd S - scalarRidgeLearner ind wd (Function.update S i z')| ≤
        1 / ((n : ℝ) * (1 + wd)) := by
    unfold scalarRidgeLearner
    rw [← sub_div, hsum_diff, abs_div, abs_of_pos hden_pos]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hden_pos)
    by_cases h1b : ind (S i) <;> by_cases h2b : ind z' <;> simp [h1b, h2b]
  have hmono : 1 / ((n : ℝ) * (1 + wd)) ≤ 1 / ((n : ℝ) * wd) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    nlinarith
  exact h1.trans (hdiff_abs.trans hmono)

/-- Genuine non-constant `(1 / 2)`-differentially private randomized response learner on `Fin 2 → Bool`. -/
private def boolDPProb (S : Fin 2 → Bool) : ℝ :=
  1 / 2 + (if S 0 then 1 / 16 else 0) + (if S 1 then 1 / 16 else 0)

private def boolDPLearner (S : Fin 2 → Bool) : Measure Bool :=
  ENNReal.ofReal (boolDPProb S) • Measure.dirac true +
    ENNReal.ofReal (1 - boolDPProb S) • Measure.dirac false

private theorem boolDPProb_bounds (S : Fin 2 → Bool) :
    1 / 2 ≤ boolDPProb S ∧ boolDPProb S ≤ 5 / 8 := by
  unfold boolDPProb
  cases S 0 <;> cases S 1 <;> norm_num

private instance instIsProbabilityMeasureBoolDPLearner (S : Fin 2 → Bool) :
    IsProbabilityMeasure (boolDPLearner S) := by
  refine ⟨?_⟩
  have hb := boolDPProb_bounds S
  simp only [boolDPLearner, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ,
    mul_one]
  rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
  norm_num

private theorem boolDPLearner_pureDP : PureDP boolDPLearner (1 / 2 : ℝ) := by
  intro S i z' E _
  have hexp : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
    have h := Real.add_one_le_exp (1 / 2 : ℝ)
    linarith
  have hrat_t : boolDPProb S ≤ (3 / 2 : ℝ) * boolDPProb (Function.update S i z') := by
    have h1 := boolDPProb_bounds S
    have h2 := boolDPProb_bounds (Function.update S i z')
    linarith
  have hrat_f : 1 - boolDPProb S ≤ (3 / 2 : ℝ) * (1 - boolDPProb (Function.update S i z')) := by
    have h1 := boolDPProb_bounds S
    have h2 := boolDPProb_bounds (Function.update S i z')
    linarith
  have ht_le : ENNReal.ofReal (boolDPProb S) ≤
      ENNReal.ofReal (Real.exp (1 / 2 : ℝ)) *
        ENNReal.ofReal (boolDPProb (Function.update S i z')) := by
    rw [← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _))]
    have h2 := (boolDPProb_bounds (Function.update S i z')).1
    exact ENNReal.ofReal_le_ofReal (hrat_t.trans (by nlinarith))
  have hf_le : ENNReal.ofReal (1 - boolDPProb S) ≤
      ENNReal.ofReal (Real.exp (1 / 2 : ℝ)) *
        ENNReal.ofReal (1 - boolDPProb (Function.update S i z')) := by
    rw [← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _))]
    have h2 := (boolDPProb_bounds (Function.update S i z')).2
    exact ENNReal.ofReal_le_ofReal (hrat_f.trans (by nlinarith))
  simp only [boolDPLearner, Measure.add_apply, Measure.smul_apply, smul_eq_mul, mul_add]
  refine add_le_add ?_ ?_
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ht_le zero_le
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hf_le zero_le

/-! ## Section 1: Exact Premise-Matched Witness for Coupled Matrix Factorization -/

/-- **Exact Premise-Matched Witness for `matrixFactor_balance_conserved` and
`coupled_matrix_factor_balance_and_convergence`:** concrete rank-1 (`d₁ = 2, r = 1, d₂ = 2`)
orthonormal SVD pair `U = V = ![![1], ![0]]`, `σ_star = fun _ => 1`, non-constant analytic
logistic gradient flow `A_flow(t) = (1 / √(1 + exp(-2 t))) • U`,
`B_flow(t) = (1 / √(1 + exp(-2 t))) • Vᵀ`, and discrete balanced GD (`η = 1 / 2`, `ε = 1 / 4`). -/
theorem witness_coupled_matrix_factor_balance_and_convergence :
    ∃ (U : Matrix (Fin 2) (Fin 1) ℝ) (V : Matrix (Fin 2) (Fin 1) ℝ)
      (σ_star : Fin 1 → ℝ) (st₀ : TwoLayerFactorState (Fin 1))
      (A_flow : ℝ → Matrix (Fin 2) (Fin 1) ℝ) (B_flow : ℝ → Matrix (Fin 1) (Fin 2) ℝ),
      Uᵀ * U = 1 ∧
      Vᵀ * V = 1 ∧
      (∀ t : ℝ, (A_flow t)ᵀ * A_flow t - B_flow t * (B_flow t)ᵀ =
        (A_flow 0)ᵀ * A_flow 0 - B_flow 0 * (B_flow 0)ᵀ) ∧
      (∀ t : ℕ,
        (matrixFactorGDTrajectory (1 / 2) (U * Matrix.diagonal σ_star * Vᵀ)
            (U * Matrix.diagonal st₀.a, Matrix.diagonal st₀.b * Vᵀ) t).1ᵀ *
          (matrixFactorGDTrajectory (1 / 2) (U * Matrix.diagonal σ_star * Vᵀ)
            (U * Matrix.diagonal st₀.a, Matrix.diagonal st₀.b * Vᵀ) t).1 -
        (matrixFactorGDTrajectory (1 / 2) (U * Matrix.diagonal σ_star * Vᵀ)
            (U * Matrix.diagonal st₀.a, Matrix.diagonal st₀.b * Vᵀ) t).2 *
          (matrixFactorGDTrajectory (1 / 2) (U * Matrix.diagonal σ_star * Vᵀ)
            (U * Matrix.diagonal st₀.a, Matrix.diagonal st₀.b * Vᵀ) t).2ᵀ = 0) ∧
      (∀ t : ℕ,
        (Finset.univ.sup fun k : Fin 1 =>
          Nat.ceil (Real.log (Real.sqrt (σ_star k / 2) / st₀.a k) /
            Real.log (1 + (1 / 2 : ℝ) * σ_star k / 2)) + 1) +
        (Finset.univ.sup fun k : Fin 1 =>
          Nat.ceil (Real.log (σ_star k / (2 * Real.sqrt ((1 / 4 : ℝ) / ((1 : ℕ) : ℝ)))) /
            ((1 / 2 : ℝ) * σ_star k))) ≤ t →
        matFrobNormSq
          ((matrixFactorGDTrajectory (1 / 2) (U * Matrix.diagonal σ_star * Vᵀ)
              (U * Matrix.diagonal st₀.a, Matrix.diagonal st₀.b * Vᵀ) t).1 *
           (matrixFactorGDTrajectory (1 / 2) (U * Matrix.diagonal σ_star * Vᵀ)
              (U * Matrix.diagonal st₀.a, Matrix.diagonal st₀.b * Vᵀ) t).2 -
           U * Matrix.diagonal σ_star * Vᵀ) ≤ 1 / 4) := by
  let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of (fun i _ => if i = 0 then 1 else 0)
  let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of (fun i _ => if i = 0 then 1 else 0)
  let σ_star : Fin 1 → ℝ := fun _ => 1
  let st₀ : TwoLayerFactorState (Fin 1) := ⟨fun _ => 1 / 2, fun _ => 1 / 2⟩
  let aFlow : ℝ → ℝ := fun t => (Real.sqrt (1 + Real.exp (-2 * t)))⁻¹
  let A_flow : ℝ → Matrix (Fin 2) (Fin 1) ℝ := fun t => Matrix.of (fun i _ => if i = 0 then aFlow t else 0)
  let B_flow : ℝ → Matrix (Fin 1) (Fin 2) ℝ := fun t => Matrix.of (fun _ j => if j = 0 then aFlow t else 0)
  have haDeriv : ∀ t : ℝ,
      HasDerivAt aFlow (-((aFlow t * aFlow t - 1) * aFlow t)) t := by
    intro t
    have hu_pos : 0 < 1 + Real.exp (-2 * t) := by positivity
    have hsq_pos : 0 < Real.sqrt (1 + Real.exp (-2 * t)) := Real.sqrt_pos.mpr hu_pos
    have hlin : HasDerivAt (fun s : ℝ => -2 * s) (-2) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (-2 * s)) (Real.exp (-2 * t) * (-2)) t :=
      hlin.exp
    have hu : HasDerivAt (fun s : ℝ => 1 + Real.exp (-2 * s)) (Real.exp (-2 * t) * (-2)) t := by
      simpa using hexp.const_add (1 : ℝ)
    have hsqrt :
        HasDerivAt (fun s : ℝ => Real.sqrt (1 + Real.exp (-2 * s)))
          (Real.exp (-2 * t) * (-2) / (2 * Real.sqrt (1 + Real.exp (-2 * t)))) t :=
      hu.sqrt (ne_of_gt hu_pos)
    have hinv := hsqrt.inv (ne_of_gt hsq_pos)
    convert hinv using 1
    dsimp only [aFlow]
    have hsq : Real.sqrt (1 + Real.exp (-(2 * t))) ^ 2 = 1 + Real.exp (-(2 * t)) :=
      Real.sq_sqrt (by positivity)
    have hsq_ne : Real.sqrt (1 + Real.exp (-2 * t)) ≠ 0 := ne_of_gt hsq_pos
    field_simp [hsq_ne]
    rw [hsq]
    ring
  have hU : Uᵀ * U = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    change (Uᵀ * U) 0 0 = (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp [U]
  have hV : Vᵀ * V = 1 := hU
  have hA_flow : ∀ t : ℝ, ∀ i : Fin 2, ∀ j : Fin 1,
      HasDerivAt (fun s => A_flow s i j)
        (-((A_flow t * B_flow t - U * Matrix.diagonal σ_star * Vᵀ) * (B_flow t)ᵀ) i j) t := by
    intro t i j
    fin_cases i <;> fin_cases j
    · change HasDerivAt (fun s => A_flow s 0 0)
        (-((A_flow t * B_flow t - U * Matrix.diagonal σ_star * Vᵀ) * (B_flow t)ᵀ) 0 0) t
      have hval :
          (-((A_flow t * B_flow t - U * Matrix.diagonal σ_star * Vᵀ) * (B_flow t)ᵀ) 0 0) =
            -((aFlow t * aFlow t - 1) * aFlow t) := by
        simp [A_flow, B_flow, U, V, σ_star, Matrix.mul_apply]
      rw [hval]
      have hfun : (fun s => A_flow s 0 0) = aFlow := by
        funext s; simp [A_flow]
      rw [hfun]
      exact haDeriv t
    · change HasDerivAt (fun s => A_flow s 1 0)
        (-((A_flow t * B_flow t - U * Matrix.diagonal σ_star * Vᵀ) * (B_flow t)ᵀ) 1 0) t
      have hval :
          (-((A_flow t * B_flow t - U * Matrix.diagonal σ_star * Vᵀ) * (B_flow t)ᵀ) 1 0) = 0 := by
        simp [A_flow, B_flow, U, V, σ_star, Matrix.mul_apply]
      rw [hval]
      have hfun : (fun s => A_flow s 1 0) = fun _ => 0 := by
        funext s; simp [A_flow]
      rw [hfun]
      exact hasDerivAt_const t (0 : ℝ)
  have hB_flow : ∀ t : ℝ, ∀ j : Fin 1, ∀ k : Fin 2,
      HasDerivAt (fun s => B_flow s j k)
        (-((A_flow t)ᵀ * (A_flow t * B_flow t - U * Matrix.diagonal σ_star * Vᵀ)) j k) t := by
    intro t j k
    fin_cases j
    fin_cases k
    · change HasDerivAt (fun s => B_flow s 0 0)
        (-((A_flow t)ᵀ * (A_flow t * B_flow t - U * Matrix.diagonal σ_star * Vᵀ)) 0 0) t
      have hval :
          (-((A_flow t)ᵀ * (A_flow t * B_flow t - U * Matrix.diagonal σ_star * Vᵀ)) 0 0) =
            -((aFlow t * aFlow t - 1) * aFlow t) := by
        simp [A_flow, B_flow, U, V, σ_star, Matrix.mul_apply]
        ring
      rw [hval]
      have hfun : (fun s => B_flow s 0 0) = aFlow := by
        funext s; simp [B_flow]
      rw [hfun]
      exact haDeriv t
    · change HasDerivAt (fun s => B_flow s 0 1)
        (-((A_flow t)ᵀ * (A_flow t * B_flow t - U * Matrix.diagonal σ_star * Vᵀ)) 0 1) t
      have hval :
          (-((A_flow t)ᵀ * (A_flow t * B_flow t - U * Matrix.diagonal σ_star * Vᵀ)) 0 1) = 0 := by
        simp [A_flow, B_flow, U, V, σ_star, Matrix.mul_apply]
      rw [hval]
      have hfun : (fun s => B_flow s 0 1) = fun _ => 0 := by
        funext s; simp [B_flow]
      rw [hfun]
      exact hasDerivAt_const t (0 : ℝ)
  have hbal_cons := fun t => matrixFactor_balance_conserved (U * Matrix.diagonal σ_star * Vᵀ)
    A_flow B_flow hA_flow hB_flow t
  have hcpl := coupled_matrix_factor_balance_and_convergence (d₁ := 2) (r := 1) (d₂ := 2) le_rfl
    U V hU hV σ_star (η := 1 / 2) (ε := 1 / 4) st₀ (fun _ => rfl) (fun _ => zero_lt_one)
    (by norm_num) (fun _ => by norm_num [σ_star]) (fun _ => by norm_num [st₀])
    (fun _ => by norm_num [st₀, σ_star]) (by norm_num) A_flow B_flow hA_flow hB_flow
  exact ⟨U, V, σ_star, st₀, A_flow, B_flow, hU, hV, hbal_cons, hcpl.2.2.1, hcpl.2.2.2⟩

/-! ## Section 2: Exact Premise-Matched Witnesses for Stability, Pure DP & Softmax Calibration -/

/-- **Exact Premise-Matched Witness for `uniformStability_expected_genGap_le`,
`trained_learner_stability_near_transfer`, and `ridge_trained_learner_n_independent_near_transfer`:**
concrete `Z = Bool`, `n = 2`, distinct probability laws `ρ = uniformOn Set.univ` and
`ρ' = Measure.dirac true`, and the closed-form empirical ridge estimator `scalarRidgeLearner id 1`
with `1 / (n * wd)` replace-one stability (`wd = 1, B = 1`). -/
theorem witness_uniformStability_and_near_transfer_bool :
    ∃ (ρ ρ' : Measure Bool)
      (A : (Fin 2 → Bool) → ℝ)
      (loss : ℝ → Bool → ℝ),
      IsProbabilityMeasure ρ ∧
      IsProbabilityMeasure ρ' ∧
      UniformLossStable A loss (1 / ((2 : ℝ) * 1)) ∧
      |∫ S, (StatLean.StatisticalLearning.risk ρ loss (A S) -
            StatLean.StatisticalLearning.empRisk loss S (A S))
          ∂(StatLean.StatisticalLearning.sampleLaw ρ 2)| ≤ 1 / ((2 : ℝ) * 1) ∧
      |∫ S', StatLean.StatisticalLearning.risk ρ' loss (A S')
          ∂(StatLean.StatisticalLearning.sampleLaw ρ' 2) -
        ∫ S, StatLean.StatisticalLearning.risk ρ loss (A S)
          ∂(StatLean.StatisticalLearning.sampleLaw ρ 2)| ≤
        ((1 : ℝ) + (1 : ℝ) / (1 : ℝ)) * (Probability.tvDist ρ ρ').toReal := by
  let ρ : Measure Bool := uniformOn (Set.univ : Set Bool)
  let ρ' : Measure Bool := Measure.dirac true
  let A : (Fin 2 → Bool) → ℝ := scalarRidgeLearner (n := 2) id (1 : ℝ)
  let loss : ℝ → Bool → ℝ := clippedL1IndicatorLoss id
  have hρ : IsProbabilityMeasure ρ :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) ⟨true, Set.mem_univ _⟩
  have hρ' : IsProbabilityMeasure ρ' := inferInstance
  have hbound : ∀ θ z, 0 ≤ loss θ z ∧ loss θ z ≤ 1 := clippedL1IndicatorLoss_bounds id
  have hstab : UniformLossStable A loss (1 / ((2 : ℝ) * 1)) :=
    scalarRidgeLearner_uniformLossStable (n := 2) (by omega) id (by norm_num)
  have hgen := uniformStability_expected_genGap_le (n := 2) (by omega) ρ A loss hstab
  have htr := ridge_trained_learner_n_independent_near_transfer (n := 2) (by omega) ρ ρ' A loss
    (B := 1) (C := 1) (wd := 1) (ε := (Probability.tvDist ρ ρ').toReal)
    (by norm_num) (by norm_num) hbound hstab le_rfl
  exact ⟨ρ, ρ', A, loss, hρ, hρ', hstab, hgen, htr⟩

/-- **Exact Premise-Matched Witness for `zeroOne_le_softmaxCE_div_log2` and
`popZeroOneRisk_le_popSoftmaxCE_div_log2_fintype`:** concrete `Bool` classifier under uniform
measure on `Bool × Bool`, certifying both pointwise and population Softmax-CE → 0-1 surrogate
calibration together with exact tightness at zero logits on `ZMod 2`. -/
theorem witness_softmaxCE_calibration_bool :
    ∃ (P : Measure (Bool × Bool)) (f : Bool → Bool → ℝ),
      IsProbabilityMeasure P ∧
      (∀ x y, strictZeroOneLoss (f x) y ≤ softmaxCELoss (f x) y / Real.log 2) ∧
      (StatLean.StatisticalLearning.risk P
          (fun g xy => (softmaxEvalMixin Bool).evalMetric (g xy.1) xy.2) f ≤
        StatLean.StatisticalLearning.risk P
          (fun g xy => (softmaxEvalMixin Bool).trainLoss (g xy.1) xy.2) f / Real.log 2) ∧
      (strictZeroOneLoss (fun _ : ZMod 2 => (0 : ℝ)) (0 : ZMod 2) =
        softmaxCELoss (fun _ : ZMod 2 => (0 : ℝ)) (0 : ZMod 2) / Real.log 2 ∧
       strictZeroOneLoss (fun _ : ZMod 2 => (0 : ℝ)) (0 : ZMod 2) = 1) := by
  let P : Measure (Bool × Bool) := uniformOn (Set.univ : Set (Bool × Bool))
  let f : Bool → Bool → ℝ := fun x y => if x = y then 1 else 0
  have hP : IsProbabilityMeasure P :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) ⟨(true, true), Set.mem_univ _⟩
  exact ⟨P, f, hP, fun x y => zeroOne_le_softmaxCE_div_log2 (f x) y,
    popZeroOneRisk_le_popSoftmaxCE_div_log2_fintype P f,
    zeroOne_le_softmaxCE_div_log2_tight⟩

/-- **Exact Premise-Matched Witness for `pureDP_expected_genGap_le`,
`pureDP_expected_genGap_le_linear`, and `pureDP_trained_learner_near_transfer`:**
concrete non-constant `(1 / 2)`-DP randomized learner `boolDPLearner` on `Fin 2 → Bool`, certifying
`PureDP`, `B * (exp(1/2) - 1)` and linear `2 * B * (1/2)` generalization bounds, and trained-learner
`NearTransfer` between `uniformOn Set.univ` and `Measure.dirac true`. -/
theorem witness_pureDP_generalization_and_transfer :
    ∃ (ρ ρ' : Measure Bool) (A : (Fin 2 → Bool) → Measure Bool) (loss : Bool → Bool → ℝ),
      IsProbabilityMeasure ρ ∧
      IsProbabilityMeasure ρ' ∧
      PureDP A (1 / 2 : ℝ) ∧
      |∫ S, (∫ θ, (StatLean.StatisticalLearning.risk ρ loss θ -
            StatLean.StatisticalLearning.empRisk loss S θ) ∂(A S))
          ∂(StatLean.StatisticalLearning.sampleLaw ρ 2)| ≤
        (1 : ℝ) * (Real.exp (1 / 2 : ℝ) - 1) ∧
      |∫ S, (∫ θ, (StatLean.StatisticalLearning.risk ρ loss θ -
            StatLean.StatisticalLearning.empRisk loss S θ) ∂(A S))
          ∂(StatLean.StatisticalLearning.sampleLaw ρ 2)| ≤
        2 * (1 : ℝ) * (1 / 2 : ℝ) ∧
      |∫ S', (∫ θ, StatLean.StatisticalLearning.risk ρ' loss θ ∂(A S'))
          ∂(StatLean.StatisticalLearning.sampleLaw ρ' 2) -
        ∫ S, (∫ θ, StatLean.StatisticalLearning.risk ρ loss θ ∂(A S))
          ∂(StatLean.StatisticalLearning.sampleLaw ρ 2)| ≤
        ((1 : ℝ) + (2 : ℝ) * ((1 : ℝ) * (Real.exp (1 / 2 : ℝ) - 1))) *
          (Probability.tvDist ρ ρ').toReal := by
  let ρ : Measure Bool := uniformOn (Set.univ : Set Bool)
  let ρ' : Measure Bool := Measure.dirac true
  let loss : Bool → Bool → ℝ := fun θ z => if θ = z then 0 else 1
  have hρ : IsProbabilityMeasure ρ :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) ⟨true, Set.mem_univ _⟩
  have hρ' : IsProbabilityMeasure ρ' := inferInstance
  have hbound : ∀ θ z, 0 ≤ loss θ z ∧ loss θ z ≤ 1 := by
    intro θ z; dsimp only [loss]; split_ifs <;> norm_num
  have hdp : PureDP boolDPLearner (1 / 2 : ℝ) := boolDPLearner_pureDP
  have hgen := pureDP_expected_genGap_le (n := 2) (by omega) ρ boolDPLearner loss
    (by norm_num) hbound hdp
  have hlin := pureDP_expected_genGap_le_linear (n := 2) (by omega) ρ boolDPLearner loss
    (by norm_num) (by norm_num) hbound hdp
  have htr := pureDP_trained_learner_near_transfer (n := 2) ρ ρ' boolDPLearner loss
    (by norm_num) hbound hdp le_rfl
  exact ⟨ρ, ρ', boolDPLearner, loss, hρ, hρ', hdp, hgen, hlin, htr⟩

/-! ## Section 3: Exact Premise-Matched Witnesses for General Finite Abelian Groups -/

/-- **Exact Premise-Matched Witness for General Abelian Group `G = (Fin 3 → ZMod 2)` (Boolean
Hypercube XOR, `d = 3`):** certifies `|G| = 2³ = 8`, `3! ≤ |AddAut G|`, permutation
non-identifiability, and the general-group without-replacement PAC bound at `n = 16, ε = 1 / 2`. -/
theorem witness_abelian_xorHypercube_d3 :
    ∃ (π : Equiv.Perm (Fin 3 → ZMod 2))
      (S : Measure (Fin 16 → ((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) × (Fin 3 → ZMod 2))),
      Fintype.card (Fin 3 → ZMod 2) = 2 ^ 3 ∧
      Nat.factorial 3 ≤ Fintype.card (AddAut (Fin 3 → ZMod 2)) ∧
      (∃ π₁ π₂ : Equiv.Perm (Fin 3 → ZMod 2),
        π₁ ≠ π₂ ∧ relabelGroupTarget π₁ = relabelGroupTarget π₂) ∧
      Sampling.WithoutReplacement (relabelGroupTask π) S ∧
      S {d | ∃ f ∈ groupHypothesisClass (Fin 3 → ZMod 2),
          (∀ i, f (d i).1 = (d i).2) ∧
          (1 / 2 : ℝ) < disagreeFrac f (relabelGroupTarget π)} ≤
        ENNReal.ofReal
          ((((Fintype.card (Fin 3 → ZMod 2)).factorial /
              Fintype.card (AddAut (Fin 3 → ZMod 2)) : ℕ) : ℝ) *
            Real.exp (-((16 : ℕ) : ℝ) * (1 / 2 : ℝ))) := by
  let π : Equiv.Perm (Fin 3 → ZMod 2) := 1
  let S : Measure (Fin 16 → ((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) × (Fin 3 → ZMod 2)) :=
    (uniformOn {x : Fin 16 → (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2) | Function.Injective x}).bind
      (Sampling.labelled (relabelGroupTask π))
  have hcard := xorHypercube_card 3
  have haut := xorHypercube_aut_card_ge_factorial 3
  have hnonid := (xorHypercube_not_identifiable_perm (d := 3) (by omega)).2
  have hn2 : 16 ≤ Fintype.card (Fin 3 → ZMod 2) * Fintype.card (Fin 3 → ZMod 2) := by
    rw [hcard]; norm_num
  have hpac := group_withoutReplacement_pac_bound π (by omega) hn2 (S := S) rfl (ε := 1 / 2) (by norm_num)
  exact ⟨π, S, hcard, haut, hnonid, rfl, hpac⟩

/-- **Exact Premise-Matched Witness for General Abelian Product Group `G = ZMod 3 × ZMod 5`:**
certifies `|G| = 15`, `φ(3) * φ(5) ≤ |AddAut G|`, hypothesis-class quotient bound, and the
without-replacement PAC bound at `n = 25, ε = 1 / 2`. -/
theorem witness_abelian_prodZMod_3_5 :
    ∃ (π : Equiv.Perm (ZMod 3 × ZMod 5))
      (S : Measure (Fin 25 → ((ZMod 3 × ZMod 5) × (ZMod 3 × ZMod 5)) × (ZMod 3 × ZMod 5))),
      Fintype.card (ZMod 3 × ZMod 5) = 3 * 5 ∧
      Nat.totient 3 * Nat.totient 5 ≤ Fintype.card (AddAut (ZMod 3 × ZMod 5)) ∧
      Nat.card (groupHypothesisClass (ZMod 3 × ZMod 5)) * (Nat.totient 3 * Nat.totient 5) ≤
        (3 * 5).factorial ∧
      Sampling.WithoutReplacement (relabelGroupTask π) S ∧
      S {d | ∃ f ∈ groupHypothesisClass (ZMod 3 × ZMod 5),
          (∀ i, f (d i).1 = (d i).2) ∧
          (1 / 2 : ℝ) < disagreeFrac f (relabelGroupTarget π)} ≤
        ENNReal.ofReal
          ((((Fintype.card (ZMod 3 × ZMod 5)).factorial /
              Fintype.card (AddAut (ZMod 3 × ZMod 5)) : ℕ) : ℝ) *
            Real.exp (-((25 : ℕ) : ℝ) * (1 / 2 : ℝ))) := by
  let π : Equiv.Perm (ZMod 3 × ZMod 5) := 1
  let S : Measure (Fin 25 → ((ZMod 3 × ZMod 5) × (ZMod 3 × ZMod 5)) × (ZMod 3 × ZMod 5)) :=
    (uniformOn {x : Fin 25 → (ZMod 3 × ZMod 5) × (ZMod 3 × ZMod 5) | Function.Injective x}).bind
      (Sampling.labelled (relabelGroupTask π))
  have hcard := prodZMod_card 3 5
  have haut := prodZMod_aut_card_ge_totient 3 5
  have hcls := card_prodZMod_hypothesisClass_mul_le 3 5
  have hn2 : 25 ≤ Fintype.card (ZMod 3 × ZMod 5) * Fintype.card (ZMod 3 × ZMod 5) := by
    rw [hcard]; norm_num
  have hpac := group_withoutReplacement_pac_bound π (by omega) hn2 (S := S) rfl (ε := 1 / 2) (by norm_num)
  exact ⟨π, S, hcard, haut, hcls, rfl, hpac⟩

end OpenTheory.Generative.ExpandedWitnesses
