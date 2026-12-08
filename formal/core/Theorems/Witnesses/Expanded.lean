import Foundations.LinearAlgebra.Frobenius
import Objects.Setup
import Objects.Derived
import Objects.Metrics
import Assumptions.Lattice
import Assumptions.Joint
import Assumptions.World.Population
import Assumptions.World.Task
import Assumptions.World.Sampling
import Assumptions.Learner.Objective
import Assumptions.Learner.Optimizer
import Assumptions.Witnesses
import Problems.Taxonomy
import Problems.Guarantees
import Problems.Dominance
import Theorems.Optimization.SpectralGDAndEmpiricalRidge
import Theorems.Generalization.StabilityTransfer
import Theorems.Generalization.SurrogateCalibration
import Theorems.Generalization.WithoutReplacement
import Theorems.Generalization.ExpandedAssumptions
import Theorems.Generalization.GenerativeModeling

/-! # Expanded-Theory Non-Vacuity Witnesses (`Theorems/Witnesses/Expanded.lean`)

Layer 5 (`Theorems.Witnesses.Expanded`) upgrades legacy `Theory/Generative/ExpandedWitnesses.lean`
directly onto the Layer 1–5 spine (`Objects.{Setup,CoupledSetup,GenerativeSetup,AdvOnlineSetup}`,
`Assumptions.{Joint,Witnesses,Learner.Optimizer.LayerBalanced}`, `Foundations.LinearAlgebra.frobNormSq`,
`Theorems.Optimization.SpectralGDAndEmpiricalRidge`, and
`Theorems.Generalization.{StabilityTransfer,SurrogateCalibration,WithoutReplacement,
ExpandedAssumptions,GenerativeModeling}`), **pruning dominated `[Fintype]` `Fin 2 → Bool`
stability/DP duplicates in favor of general measurable-space `StabilityTransfer` witnesses**:

1. **Shared General-Space Ridge-Stability Helpers** (zero `[Fintype]`):
   `scalarRidgeLearner`, `clippedL1IndicatorLoss`, `clippedL1IndicatorLoss_bounds`, and
   `scalarRidgeLearner_uniformReplaceOneStable` targeting `Assumptions.Joint.UniformReplaceOneStable`;
2. **Coupled Matrix Factorization Dynamics Witness**:
   `witness_coupled_matrix_factor_balance_and_convergence` grounded on
   `SpectralGDAndEmpiricalRidge.{TwoLayerFactorState, matrixFactorGDTrajectory,
   matrixFactor_balance_conserved, coupled_matrix_factor_balance_and_convergence}`,
   `Assumptions.Learner.Optimizer.LayerBalanced`, and `Foundations.LinearAlgebra.frobNormSq`;
3. **General Measurable-Space Stability & Pure-DP Witnesses** (pruning `[Fintype]` `Fin 2`
   duplicates):
   `witness_general_continuous_stability_and_transfer` (on `ℝ` and `ℝ^8`),
   `witness_general_continuous_pureDP` (on `ℝ`, instantiating `pureDPGenFamily` & propagating along
   `pureDPGen_dominates_linear`), and `nonvacuous_coupledStabilityGenFamily` (on `Objects.CoupledSetup`
   via `coupledStability_dominates_fintype`);
4. **Softmax Cross-Entropy Calibration Witness** (`Objects.Setup` & `SurrogateCalibration`):
   `witness_softmaxCE_calibration_setup` certifying `HoldsNonvacuous` for BOTH
   `softmaxBochnerCalibrationFamily` and `softmaxSurrogateCalibrationFamily` (via
   `softmaxSurrogateCalibration_dominates_bochner`) plus exact `ZMod 2` tightness;
5. **General Finite Abelian Group & Without-Replacement Witnesses**:
   `witness_abelian_xorHypercube_d3` (`Fin 3 → ZMod 2`),
   `witness_abelian_prodZMod_3_5` (`ZMod 3 × ZMod 5`), and
   `nonvacuous_withoutReplacement_families` propagating `stdWithoutReplacementSetup 1` upward along
   `withoutReplacementExp_dominates_guarded` and `withoutReplacementHypergeom_dominates_exp`;
6. **Online Regret, `β`-Mixing, Generative Modeling & Group-DRO Non-Vacuity**:
   `nonvacuous_halvingAdvOnlineRegretFamily`, `nonvacuous_betaMixing_and_blockIndependent_families`,
   `nonvacuous_genSetupPinskerFamily`, `nonvacuous_groupDROPACFamily`, and unified witness
   re-exports for latent ELBO / reverse-chain diffusion / multi-distribution Group-DRO;
7. **Exported `TheoremFamily` & Kernel-Checked `Dominates` Edge** (`scalarRidgeGeneralStabilityFamily`
   dominating its `[Fintype]` specialization).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Topology
open OpenTheory.Foundations.LinearAlgebra
open OpenTheory.Objects OpenTheory.Objects.Derived OpenTheory.Objects.Metrics
open OpenTheory.Assumptions.Lattice OpenTheory.Assumptions.Joint OpenTheory.Assumptions.World
open OpenTheory.Assumptions.Learner OpenTheory.Assumptions.Witnesses
open OpenTheory.Problems
open OpenTheory.Theorems.Optimization.SpectralGDAndEmpiricalRidge
open OpenTheory.Theorems.Generalization.StabilityTransfer
open OpenTheory.Theorems.Generalization.SurrogateCalibration
open OpenTheory.Theorems.Generalization.WithoutReplacement
open OpenTheory.Theorems.Generalization.ExpandedAssumptions
open OpenTheory.Theorems.Generalization.GenerativeModeling
open scoped Classical ENNReal Matrix

namespace OpenTheory.Theorems.Witnesses.Expanded

/-! ## Section 1: Shared General-Space Ridge-Stability Helpers (Zero `[Fintype]`) -/

section SharedStabilityHelpers

/-- Clipped empirical-ridge estimator `A_ridge(S) = (∑ i, y(S i)) / (n * (1 + wd))` with
exact `1 / (n * wd)` replace-one stability on any `0-1` indicator `ind : Z → Bool` over an
arbitrary domain `Z`. -/
def scalarRidgeLearner {n : ℕ} {Z : Type*} (ind : Z → Bool) (wd : ℝ)
    (S : Fin n → Z) : ℝ :=
  (∑ i : Fin n, if ind (S i) then (1 : ℝ) else 0) / ((n : ℝ) * (1 + wd))

/-- Clipped `L¹` indicator loss `min |θ - 1_{ind z}| 1 ∈ [0, 1]`. -/
def clippedL1IndicatorLoss {Z : Type*} (ind : Z → Bool) (θ : ℝ) (z : Z) : ℝ :=
  min |θ - (if ind z then (1 : ℝ) else 0)| 1

theorem clippedL1IndicatorLoss_bounds {Z : Type*} (ind : Z → Bool) (θ : ℝ) (z : Z) :
    0 ≤ clippedL1IndicatorLoss ind θ z ∧ clippedL1IndicatorLoss ind θ z ≤ 1 := by
  unfold clippedL1IndicatorLoss
  exact ⟨le_min (abs_nonneg _) zero_le_one, min_le_right _ _⟩

/-- Exact `1 / (n * wd)` replace-one stability of `scalarRidgeLearner` targeting Layer 3
`Assumptions.Joint.UniformReplaceOneStable` on an arbitrary space `Z` (zero `[Fintype]`). -/
theorem scalarRidgeLearner_uniformReplaceOneStable {n : ℕ} (hn : 1 ≤ n) {Z : Type*}
    (ind : Z → Bool) {wd : ℝ} (hwd : 0 < wd) :
    UniformReplaceOneStable (scalarRidgeLearner (n := n) ind wd) (clippedL1IndicatorLoss ind)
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

end SharedStabilityHelpers

/-! ## Section 2: Coupled Matrix Factorization Dynamics Witness -/

section MatrixFactorWitness

/-- **Exact Premise-Matched Witness for `matrixFactor_balance_conserved` and
`coupled_matrix_factor_balance_and_convergence`:** concrete rank-1 (`d₁ = 2, r = 1, d₂ = 2`)
orthonormal SVD pair `U = V = ![![1], ![0]]`, `σ_star = fun _ => 1`, non-constant analytic
logistic gradient flow `A_flow(t) = (1 / √(1 + exp(-2 t))) • U`,
`B_flow(t) = (1 / √(1 + exp(-2 t))) • Vᵀ`, and discrete balanced GD (`η = 1 / 2`, `ε = 1 / 4`)
grounded on `Assumptions.Learner.Optimizer.LayerBalanced` and `Foundations.LinearAlgebra.frobNormSq`. -/
theorem witness_coupled_matrix_factor_balance_and_convergence :
    ∃ (U : Matrix (Fin 2) (Fin 1) ℝ) (V : Matrix (Fin 2) (Fin 1) ℝ)
      (σ_star : Fin 1 → ℝ) (st₀ : TwoLayerFactorState (Fin 1))
      (A_flow : ℝ → Matrix (Fin 2) (Fin 1) ℝ) (B_flow : ℝ → Matrix (Fin 1) (Fin 2) ℝ),
      Uᵀ * U = 1 ∧
      Vᵀ * V = 1 ∧
      (∀ t : ℝ, (A_flow t)ᵀ * A_flow t - B_flow t * (B_flow t)ᵀ =
        (A_flow 0)ᵀ * A_flow 0 - B_flow 0 * (B_flow 0)ᵀ) ∧
      (∀ t : ℕ,
        Optimizer.LayerBalanced
          (matrixFactorGDTrajectory (1 / 2) (U * Matrix.diagonal σ_star * Vᵀ)
            (U * Matrix.diagonal st₀.a, Matrix.diagonal st₀.b * Vᵀ) t).2
          (matrixFactorGDTrajectory (1 / 2) (U * Matrix.diagonal σ_star * Vᵀ)
            (U * Matrix.diagonal st₀.a, Matrix.diagonal st₀.b * Vᵀ) t).1) ∧
      (∀ t : ℕ,
        (Finset.univ.sup fun k : Fin 1 =>
          Nat.ceil (Real.log (Real.sqrt (σ_star k / 2) / st₀.a k) /
            Real.log (1 + (1 / 2 : ℝ) * σ_star k / 2)) + 1) +
        (Finset.univ.sup fun k : Fin 1 =>
          Nat.ceil (Real.log (σ_star k / (2 * Real.sqrt ((1 / 4 : ℝ) / ((1 : ℕ) : ℝ)))) /
            ((1 / 2 : ℝ) * σ_star k))) ≤ t →
        frobNormSq
          (((matrixFactorGDTrajectory (1 / 2) (U * Matrix.diagonal σ_star * Vᵀ)
              (U * Matrix.diagonal st₀.a, Matrix.diagonal st₀.b * Vᵀ) t).1 *
            (matrixFactorGDTrajectory (1 / 2) (U * Matrix.diagonal σ_star * Vᵀ)
              (U * Matrix.diagonal st₀.a, Matrix.diagonal st₀.b * Vᵀ) t).2 -
            U * Matrix.diagonal σ_star * Vᵀ : Matrix (Fin 2) (Fin 2) ℝ) : Fin 2 → Fin 2 → ℝ) ≤
          1 / 4) := by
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
  have hcpl := coupled_matrix_factor_balance_and_convergence (d₁ := 2) (r := 1) (d₂ := 2) le_rfl
    U V hU hV σ_star (η := 1 / 2) (ε := 1 / 4) st₀ (fun _ => rfl) (fun _ => zero_lt_one)
    (by norm_num) (fun _ => by norm_num [σ_star]) (fun _ => by norm_num [st₀])
    (fun _ => by norm_num [st₀, σ_star]) (by norm_num) A_flow B_flow hA_flow hB_flow
  exact ⟨U, V, σ_star, st₀, A_flow, B_flow, hU, hV, hcpl.2.1, hcpl.2.2.1, hcpl.2.2.2⟩

end MatrixFactorWitness

/-! ## Section 3: General Measurable-Space Stability & Pure-DP Witnesses (Pruning `[Fintype]` `Fin 2` Duplicates) -/

section GeneralStabilityAndDPWitnesses

/-- **General Continuous-Space Stability & Transfer Witness (`ℝ` and `ℝ^8`, Zero `[Fintype]`):**
supersedes legacy `[Fintype]` `Fin 2 → Bool` stability duplicates by grounding directly on
`Theorems.Generalization.StabilityTransfer.{continuous_real_stability_and_transfer_witness,
continuous_r8_stability_witness}`. -/
theorem witness_general_continuous_stability_and_transfer :
    (|∫ S, (StatLean.StatisticalLearning.risk (unifInterval 0) (clampedSqLossOn (id : ℝ → ℝ))
          (ridgeMeanLearnerOn (id : ℝ → ℝ) (n := 20) 2 S) -
        StatLean.StatisticalLearning.empRisk (clampedSqLossOn (id : ℝ → ℝ)) S
          (ridgeMeanLearnerOn (id : ℝ → ℝ) (n := 20) 2 S))
        ∂(StatLean.StatisticalLearning.sampleLaw (unifInterval 0) 20)| ≤ (1 / 11 : ℝ)) ∧
    (|∫ S', StatLean.StatisticalLearning.risk (unifInterval (1 / 10)) (clampedSqLossOn (id : ℝ → ℝ))
          (ridgeMeanLearnerOn (id : ℝ → ℝ) (n := 20) 2 S')
        ∂(StatLean.StatisticalLearning.sampleLaw (unifInterval (1 / 10)) 20) -
      ∫ S, StatLean.StatisticalLearning.risk (unifInterval 0) (clampedSqLossOn (id : ℝ → ℝ))
          (ridgeMeanLearnerOn (id : ℝ → ℝ) (n := 20) 2 S)
        ∂(StatLean.StatisticalLearning.sampleLaw (unifInterval 0) 20)| ≤ (31 / 110 : ℝ)) ∧
    (|∫ S, (StatLean.StatisticalLearning.risk (unifCube 8)
            (clampedSqLossOn (fun x : Fin 8 → ℝ => x 0))
            (ridgeMeanLearnerOn (fun x : Fin 8 → ℝ => x 0) (n := 20) 2 S) -
          StatLean.StatisticalLearning.empRisk (clampedSqLossOn (fun x : Fin 8 → ℝ => x 0)) S
            (ridgeMeanLearnerOn (fun x : Fin 8 → ℝ => x 0) (n := 20) 2 S))
        ∂(StatLean.StatisticalLearning.sampleLaw (unifCube 8) 20)| ≤ (1 / 11 : ℝ)) :=
  ⟨continuous_real_stability_and_transfer_witness.1,
    continuous_real_stability_and_transfer_witness.2.1,
    continuous_r8_stability_witness⟩

/-- **General Continuous-Space Pure-DP `TheoremFamily` Non-Vacuity Witness on `ℝ` (`n = 10, ε_dp = 1/2`):**
supersedes legacy `[Fintype]` `Fin 2 → Bool` Pure-DP duplicates, certifying `HoldsNonvacuous` for
BOTH `StabilityTransfer.pureDPGenFamily` (`B * (exp ε - 1)`) and `pureDPLinearGenSpec` (`2 * B * ε`)
via kernel-checked `pureDPGen_dominates_linear`. -/
theorem witness_general_continuous_pureDP :
    HoldsNonvacuous
      (pureDPGenFamily ℝ ℝ (n := 10) (by omega) (B := 1) (ε_dp := 1 / 2) (by norm_num)).region
      (pureDPGenFamily ℝ ℝ (n := 10) (by omega) (B := 1) (ε_dp := 1 / 2) (by norm_num)).conclusion ∧
    HoldsNonvacuous
      (pureDPLinearGenSpec ℝ ℝ 10 1 (1 / 2)).region
      (pureDPLinearGenSpec ℝ ℝ 10 1 (1 / 2)).conclusion := by
  let inst : PureDPInstance ℝ ℝ 10 :=
    { law := unifInterval 0
      kernel := continuousMixtureDPKernel 10
      loss := clampedSqLossOn (id : ℝ → ℝ) }
  have hclamp_cont : Continuous (fun x : ℝ => max (0 : ℝ) (min 1 x)) :=
    continuous_const.max (continuous_const.min continuous_id)
  have hmeas : Measurable (Function.uncurry (clampedSqLossOn (id : ℝ → ℝ))) :=
    (((hclamp_cont.comp continuous_fst).sub (hclamp_cont.comp continuous_snd)).pow 2).measurable
  have hmem : inst ∈ (pureDPLinearGenSpec ℝ ℝ 10 1 (1 / 2)).region :=
    ⟨isProbabilityMeasure_unifInterval 0,
      isMarkovKernel_continuousMixtureDPKernel 10,
      hmeas,
      clampedSqLossOn_bounds (id : ℝ → ℝ),
      continuousMixtureDPKernel_pureDP 10⟩
  have hdom := pureDPGen_dominates_linear ℝ ℝ (n := 10) (by omega) (B := 1)
    (ε_dp := 1 / 2) (by norm_num) (by norm_num)
  exact ⟨⟨hdom.witnessed_left ⟨inst, hmem⟩, (pureDPGenFamily ℝ ℝ (by omega) (B := 1) (by norm_num)).proved⟩,
    hdom.holdsNonvacuous ⟨inst, hmem⟩ (pureDPGenFamily ℝ ℝ (by omega) (B := 1) (by norm_num)).proved⟩

/-- **Non-Vacuity of `StabilityTransfer.coupledStabilityGenFamily` on `Objects.CoupledSetup`:**
reuses Layer 3 `Assumptions.Witnesses.stdCoupledSetup n` (`n ≥ 1`) and propagates along kernel-checked
`coupledStability_dominates_fintype` to certify `HoldsNonvacuous` for BOTH the general measurable
`coupledStabilityGenFamily` and its `[Fintype]` specialization `fintypeCoupledStabilitySpec`. -/
theorem nonvacuous_coupledStabilityGenFamily {n : ℕ} (hn : 1 ≤ n) :
    HoldsNonvacuous
      (coupledStabilityGenFamily Bool Bool Bool Bool Bool Unit hn 1 0).region
      (coupledStabilityGenFamily Bool Bool Bool Bool Bool Unit hn 1 0).conclusion ∧
    HoldsNonvacuous
      (fintypeCoupledStabilitySpec Bool Bool Bool Bool Bool Unit n 1 0).region
      (fintypeCoupledStabilitySpec Bool Bool Bool Bool Bool Unit n 1 0).conclusion := by
  have hmem : stdCoupledSetup n ∈
      (fintypeCoupledStabilitySpec Bool Bool Bool Bool Bool Unit n 1 0).region := by
    refine ⟨rfl, (stdUniformIIDSetup_wellPosed n).isProbabilityMeasure_dataLaw,
      by dsimp [stdCoupledSetup]; infer_instance, stdUniformIIDSetup_iid n,
      stdCoupledSetup_uniformLossStable n, fun θ z => ?_⟩
    have h01 : 0 ≤ pointLossReal (stdUniformIIDSetup n) θ z ∧
        pointLossReal (stdUniformIIDSetup n) θ z ≤ 1 := by
      unfold pointLossReal pointLoss stdUniformIIDSetup stdBoolZeroOneLoss
      rw [EReal.toReal_coe]
      split_ifs <;> norm_num
    change |pointLossReal (stdUniformIIDSetup n) θ z| ≤ 1
    rw [abs_of_nonneg h01.1]
    exact h01.2
  have hdom := coupledStability_dominates_fintype Bool Bool Bool Bool Bool Unit hn 1 0
  exact ⟨⟨hdom.witnessed_left ⟨stdCoupledSetup n, hmem⟩,
      (coupledStabilityGenFamily Bool Bool Bool Bool Bool Unit hn 1 0).proved⟩,
    hdom.holdsNonvacuous ⟨stdCoupledSetup n, hmem⟩
      (coupledStabilityGenFamily Bool Bool Bool Bool Bool Unit hn 1 0).proved⟩

end GeneralStabilityAndDPWitnesses

/-! ## Section 4: Softmax Cross-Entropy Calibration Witness on `Objects.Setup` -/

section SoftmaxCalibrationWitness

/-- Well-posed `BatchSetup` on `Bool` trained with `softmaxCELoss` and identity-preference logits. -/
def stdSoftmaxBoolSetup : BatchSetup Bool Bool (Bool → ℝ) Unit Unit 1 where
  world :=
    { population := uniformOn (Set.univ : Set Bool)
      task := Kernel.deterministic id measurable_id }
  sampling := StatLean.StatisticalLearning.sampleLaw
    ((uniformOn (Set.univ : Set Bool)) ⊗ₘ Kernel.deterministic id measurable_id) 1
  model := fun _ x y => if x = y then 1 else 0
  algorithm :=
    { init := Measure.dirac ()
      stateLaw := fun _ _ => Measure.dirac ()
      stateLaw_zero := fun _ => rfl
      params := id }
  loss := fun z y => (softmaxCELoss z y : EReal)

theorem stdSoftmaxBoolSetup_wellPosed : stdSoftmaxBoolSetup.WellPosed := by
  have hprobD : IsProbabilityMeasure
      ((uniformOn (Set.univ : Set Bool)) ⊗ₘ Kernel.deterministic id measurable_id) :=
    inferInstance
  refine
    { prob_population := by dsimp [stdSoftmaxBoolSetup]; infer_instance
      markov_task := by dsimp [stdSoftmaxBoolSetup]; infer_instance
      prob_sampling := by dsimp [stdSoftmaxBoolSetup]; infer_instance
      prob_init := by dsimp [stdSoftmaxBoolSetup]; infer_instance
      prob_stateLaw := fun _ _ => by dsimp [stdSoftmaxBoolSetup]; infer_instance
      meas_stateLaw := fun _ => measurable_const
      meas_params := measurable_id
      nonempty_params := ⟨()⟩
      meas_pointLoss := measurable_of_countable _
      loss_ne_bot := fun _ _ => EReal.coe_ne_bot _ }

/-- **Softmax Cross-Entropy Surrogate Calibration Witness (`Objects.Setup` + Tightness):**
certifies `HoldsNonvacuous` for BOTH `softmaxSurrogateCalibrationFamily` (`ℝ≥0∞`) and
`softmaxBochnerCalibrationFamily` (real Bochner risk, linked via
`softmaxSurrogateCalibration_dominates_bochner`) on well-posed `stdSoftmaxBoolSetup`, together
with exact tightness at zero logits on `ZMod 2`. -/
theorem witness_softmaxCE_calibration_setup :
    WellPosedWitnessed
      (softmaxBochnerCalibrationFamily Bool Bool Unit Unit ℕ (Fin 1 → Bool × Bool)).region ∧
    HoldsNonvacuous
      (softmaxSurrogateCalibrationFamily Bool Bool Unit Unit ℕ (Fin 1 → Bool × Bool)).region
      (softmaxSurrogateCalibrationFamily Bool Bool Unit Unit ℕ (Fin 1 → Bool × Bool)).conclusion ∧
    HoldsNonvacuous
      (softmaxBochnerCalibrationFamily Bool Bool Unit Unit ℕ (Fin 1 → Bool × Bool)).region
      (softmaxBochnerCalibrationFamily Bool Bool Unit Unit ℕ (Fin 1 → Bool × Bool)).conclusion ∧
    (strictZeroOneLoss (fun _ : ZMod 2 => (0 : ℝ)) (0 : ZMod 2) =
      softmaxCELoss (fun _ : ZMod 2 => (0 : ℝ)) (0 : ZMod 2) / Real.log 2 ∧
     strictZeroOneLoss (fun _ : ZMod 2 => (0 : ℝ)) (0 : ZMod 2) = 1) := by
  have hprobD : IsProbabilityMeasure (dataLaw stdSoftmaxBoolSetup) :=
    stdSoftmaxBoolSetup_wellPosed.isProbabilityMeasure_dataLaw
  have hmem : stdSoftmaxBoolSetup ∈
      (softmaxBochnerCalibrationFamily Bool Bool Unit Unit ℕ (Fin 1 → Bool × Bool)).region :=
    ⟨rfl, fun _ => ⟨Integrable.of_finite, Integrable.of_finite⟩⟩
  have hdom := softmaxSurrogateCalibration_dominates_bochner Bool Bool Unit Unit ℕ
    (Fin 1 → Bool × Bool)
  exact ⟨⟨stdSoftmaxBoolSetup, hmem, stdSoftmaxBoolSetup_wellPosed⟩,
    ⟨hdom.witnessed_left ⟨stdSoftmaxBoolSetup, hmem⟩,
      (softmaxSurrogateCalibrationFamily Bool Bool Unit Unit ℕ (Fin 1 → Bool × Bool)).proved⟩,
    hdom.holdsNonvacuous ⟨stdSoftmaxBoolSetup, hmem⟩
      (softmaxSurrogateCalibrationFamily Bool Bool Unit Unit ℕ (Fin 1 → Bool × Bool)).proved,
    zeroOne_le_softmaxCE_div_log2_tight⟩

end SoftmaxCalibrationWitness

/-! ## Section 5: General Finite Abelian Groups & Without-Replacement Non-Vacuity Witnesses -/

section AbelianAndWithoutReplacementWitnesses

/-- **Exact Premise-Matched Witness for General Abelian Group `G = (Fin 3 → ZMod 2)` (Boolean
Hypercube XOR, `d = 3`):** certifies `|G| = 2³ = 8`, `3! ≤ |AddAut G|`, permutation
non-identifiability, and `ExpandedAssumptions.group_withoutReplacement_pac_bound` at `n = 16, ε = 1 / 2`. -/
theorem witness_abelian_xorHypercube_d3 :
    ∃ (π : Equiv.Perm (Fin 3 → ZMod 2))
      (S : BatchSampling ((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) (Fin 3 → ZMod 2) 16),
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
  let S : BatchSampling ((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) (Fin 3 → ZMod 2) 16 :=
    (uniformOn {x : Fin 16 → (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2) | Function.Injective x}).bind
      (Sampling.labelled (relabelGroupTask π))
  have hcard := xorHypercube_card 3
  have haut := xorHypercube_aut_card_ge_factorial 3
  have hnonid := (xorHypercube_not_identifiable_perm (d := 3) (by omega)).2
  have hn2 : 16 ≤ Fintype.card (Fin 3 → ZMod 2) * Fintype.card (Fin 3 → ZMod 2) := by
    rw [hcard]; norm_num
  have hpac := group_withoutReplacement_pac_bound π (by omega) hn2 (S := S) rfl (1 / 2)
  exact ⟨π, S, hcard, haut, hnonid, rfl, hpac⟩

/-- **Exact Premise-Matched Witness for General Abelian Product Group `G = ZMod 3 × ZMod 5`:**
certifies `|G| = 15`, `φ(3) * φ(5) ≤ |AddAut G|`, hypothesis-class quotient bound, and
`ExpandedAssumptions.group_withoutReplacement_pac_bound` at `n = 25, ε = 1 / 2`. -/
theorem witness_abelian_prodZMod_3_5 :
    ∃ (π : Equiv.Perm (ZMod 3 × ZMod 5))
      (S : BatchSampling ((ZMod 3 × ZMod 5) × (ZMod 3 × ZMod 5)) (ZMod 3 × ZMod 5) 25),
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
  let S : BatchSampling ((ZMod 3 × ZMod 5) × (ZMod 3 × ZMod 5)) (ZMod 3 × ZMod 5) 25 :=
    (uniformOn {x : Fin 25 → (ZMod 3 × ZMod 5) × (ZMod 3 × ZMod 5) | Function.Injective x}).bind
      (Sampling.labelled (relabelGroupTask π))
  have hcard := prodZMod_card 3 5
  have haut := prodZMod_aut_card_ge_totient 3 5
  have hcls := card_prodZMod_hypothesisClass_mul_le 3 5
  have hn2 : 25 ≤ Fintype.card (ZMod 3 × ZMod 5) * Fintype.card (ZMod 3 × ZMod 5) := by
    rw [hcard]; norm_num
  have hpac := group_withoutReplacement_pac_bound π (by omega) hn2 (S := S) rfl (1 / 2)
  exact ⟨π, S, hcard, haut, hcls, rfl, hpac⟩

/-- **Non-Vacuity of the Full `WithoutReplacement` Dominance Chain (`hypergeom ⪰ exp ⪰ guarded`):**
reuses Layer 3 `Assumptions.Witnesses.stdWithoutReplacementSetup 1` and propagates upward along
kernel-checked `withoutReplacementExp_dominates_guarded` and `withoutReplacementHypergeom_dominates_exp`. -/
theorem nonvacuous_withoutReplacement_families (ε : ℝ) :
    WellPosedSequentNonVacuous
      (withoutReplacementHypergeomFamily Bool Bool Bool Bool (n := 1) le_rfl (by decide) ε).region
      (withoutReplacementHypergeomFamily Bool Bool Bool Bool (n := 1) le_rfl (by decide) ε).conclusion ∧
    WellPosedSequentNonVacuous
      (withoutReplacementExpFamily Bool Bool Bool Bool (n := 1) le_rfl (by decide) ε).region
      (withoutReplacementExpFamily Bool Bool Bool Bool (n := 1) le_rfl (by decide) ε).conclusion ∧
    WellPosedSequentNonVacuous
      (withoutReplacementGuardedExpFamily Bool Bool Bool Bool (n := 1) le_rfl (by decide) ε).region
      (withoutReplacementGuardedExpFamily Bool Bool Bool Bool (n := 1) le_rfl (by decide) ε).conclusion := by
  have hwG : WellPosedWitnessed
      (withoutReplacementGuardedExpFamily Bool Bool Bool Bool (n := 1) le_rfl (by decide) ε).region :=
    ⟨stdWithoutReplacementSetup 1,
      ⟨rfl, ⟨id, fun x => Kernel.deterministic_apply measurable_id x⟩,
        ⟨inferInstanceAs (IsMarkovKernel (Kernel.deterministic id measurable_id)),
          stdWithoutReplacementSetup_guarded (n := 1) le_rfl (by decide)⟩,
        rfl⟩,
      stdWithoutReplacementSetup_wellPosed (n := 1) le_rfl (by decide)⟩
  have hdomEG := withoutReplacementExp_dominates_guarded Bool Bool Bool Bool (n := 1) le_rfl
    (by decide) ε
  have hdomHE := withoutReplacementHypergeom_dominates_exp Bool Bool Bool Bool (n := 1) le_rfl
    (by decide) ε
  have hwE : WellPosedWitnessed
      (withoutReplacementExpFamily Bool Bool Bool Bool (n := 1) le_rfl (by decide) ε).region :=
    hwG.mono hdomEG.1
  have hwH : WellPosedWitnessed
      (withoutReplacementHypergeomFamily Bool Bool Bool Bool (n := 1) le_rfl (by decide) ε).region :=
    hwE.mono hdomHE.1
  exact ⟨WellPosedSequentNonVacuous.of_holds hwH
      (withoutReplacementHypergeomFamily Bool Bool Bool Bool (n := 1) le_rfl (by decide) ε).proved,
    WellPosedSequentNonVacuous.of_holds hwE
      (withoutReplacementExpFamily Bool Bool Bool Bool (n := 1) le_rfl (by decide) ε).proved,
    WellPosedSequentNonVacuous.of_holds hwG
      (withoutReplacementGuardedExpFamily Bool Bool Bool Bool (n := 1) le_rfl (by decide) ε).proved⟩

end AbelianAndWithoutReplacementWitnesses

/-! ## Section 6: Online Regret, `β`-Mixing, Generative Modeling & Group-DRO Non-Vacuity -/

section ExpandedAndGenerativeWitnesses

/-- **Non-Vacuity of `ExpandedAssumptions.halvingAdvOnlineRegretFamily`:**
concrete two-hypothesis class `H = {id, (!·)}` on `Bool → Bool` certifying `HoldsNonvacuous`. -/
theorem nonvacuous_halvingAdvOnlineRegretFamily (T : ℕ) :
    HoldsNonvacuous
      (halvingAdvOnlineRegretFamily ({id, fun b => !b} : Finset (Bool → Bool))
        (Finset.insert_nonempty id _) T).region
      (halvingAdvOnlineRegretFamily ({id, fun b => !b} : Finset (Bool → Bool))
        (Finset.insert_nonempty id _) T).conclusion :=
  ⟨⟨realizableAdvOnlineSetup {id, fun b => !b}, rfl⟩,
    (halvingAdvOnlineRegretFamily {id, fun b => !b} (Finset.insert_nonempty id _) T).proved⟩

/-- **Non-Vacuity of the Full Mixing Dominance Chain (`BetaMixing ⪰ BlockIndependent ⪰ IID`):**
reuses Layer 3 `Assumptions.Witnesses.stdUniformIIDSetup n` (`n ≥ 1`) and propagates upward along
kernel-checked `blockIndependent_dominates_iid` and `betaMixing_dominates_blockIndependent`. -/
theorem nonvacuous_betaMixing_and_blockIndependent_families {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) :
    WellPosedSequentNonVacuous
      (betaMixingSetupFamily Bool Bool Bool Bool hn (le_refl 1) 0 ε).region
      (betaMixingSetupFamily Bool Bool Bool Bool hn (le_refl 1) 0 ε).conclusion ∧
    WellPosedSequentNonVacuous
      (blockIndependentSetupFamily Bool Bool Bool Bool hn (le_refl 1) ε).region
      (blockIndependentSetupFamily Bool Bool Bool Bool hn (le_refl 1) ε).conclusion := by
  have hwIID : WellPosedWitnessed (IIDFiniteClassRegion Bool Bool Bool Bool n) :=
    ⟨stdUniformIIDSetup n,
      ⟨(stdUniformIIDSetup_wellPosed n).prob_population,
        ⟨id, stdUniformIIDSetup_deterministic n⟩,
        stdUniformIIDSetup_zeroOne n,
        stdUniformIIDSetup_iid n⟩,
      stdUniformIIDSetup_wellPosed n⟩
  have hdomBI := blockIndependent_dominates_iid Bool Bool Bool Bool hn ε
  have hdomMB := betaMixing_dominates_blockIndependent Bool Bool Bool Bool hn (le_refl 1) ε
  have hwB : WellPosedWitnessed
      (blockIndependentSetupFamily Bool Bool Bool Bool hn (le_refl 1) ε).region :=
    hwIID.mono hdomBI.1
  have hwM : WellPosedWitnessed
      (betaMixingSetupFamily Bool Bool Bool Bool hn (le_refl 1) 0 ε).region :=
    hwB.mono hdomMB.1
  exact ⟨WellPosedSequentNonVacuous.of_holds hwM
      (betaMixingSetupFamily Bool Bool Bool Bool hn (le_refl 1) 0 ε).proved,
    WellPosedSequentNonVacuous.of_holds hwB
      (blockIndependentSetupFamily Bool Bool Bool Bool hn (le_refl 1) ε).proved⟩

/-- **Non-Vacuity of `GenerativeModeling.genSetupPinskerFamily`:**
reuses Layer 3 `Assumptions.Witnesses.stdGenerativeSetup n` (whose generated law matches
`world.dataLaw.snd = uniformOn Set.univ`, giving `klDiv = 0 ≤ ENNReal.ofReal ε`). -/
theorem nonvacuous_genSetupPinskerFamily (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    WellPosedSequentNonVacuous
      (genSetupPinskerFamily Bool Bool Bool ℕ (Fin n → Unit × Bool) true hε).region
      (genSetupPinskerFamily Bool Bool Bool ℕ (Fin n → Unit × Bool) true hε).conclusion ∧
    HoldsNonvacuous
      (genSetupPinskerFamily Bool Bool Bool ℕ (Fin n → Unit × Bool) true hε).region
      (genSetupPinskerFamily Bool Bool Bool ℕ (Fin n → Unit × Bool) true hε).conclusion := by
  have hsnd : (stdGenerativeSetup n).world.dataLaw.snd = uniformOn (Set.univ : Set Bool) :=
    World.ofLaw_snd (uniformOn (Set.univ : Set Bool))
  have hmem : stdGenerativeSetup n ∈
      (genSetupPinskerFamily Bool Bool Bool ℕ (Fin n → Unit × Bool) true hε).region := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hsnd]; infer_instance
    · dsimp [stdGenerativeSetup]; infer_instance
    · rw [hsnd]
      change InformationTheory.klDiv (uniformOn (Set.univ : Set Bool))
          (uniformOn (Set.univ : Set Bool)) ≤ ENNReal.ofReal ε
      simp
  have hw : WellPosedWitnessed
      (genSetupPinskerFamily Bool Bool Bool ℕ (Fin n → Unit × Bool) true hε).region :=
    ⟨stdGenerativeSetup n, hmem, stdGenerativeSetup_wellPosed n⟩
  exact ⟨WellPosedSequentNonVacuous.of_holds hw
      (genSetupPinskerFamily Bool Bool Bool ℕ (Fin n → Unit × Bool) true hε).proved,
    ⟨hw.witnessed,
      (genSetupPinskerFamily Bool Bool Bool ℕ (Fin n → Unit × Bool) true hε).proved⟩⟩

/-- **Non-Vacuity of `GenerativeModeling.groupDROPACFamily` & `singleGroupHoeffdingPACSpec`:**
reuses `stdUniformIIDSetup n` via `groupDROPAC_dominates_singleGroup` (`DominatesVia`). -/
theorem nonvacuous_groupDROPACFamily {n : ℕ} {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hn : ⌈Real.log (2 * (Fintype.card Unit : ℝ) * ((Finset.univ : Finset Bool).card : ℝ) / δ) /
      (2 * ε ^ 2)⌉₊ ≤ n) :
    HoldsNonvacuous
      (groupDROPACFamily Unit Bool Bool Bool Bool Bool (n := n) Finset.univ Finset.univ_nonempty
        hε hδ hδ1 hn).region
      (groupDROPACFamily Unit Bool Bool Bool Bool Bool (n := n) Finset.univ Finset.univ_nonempty
        hε hδ hδ1 hn).conclusion ∧
    HoldsNonvacuous
      (singleGroupHoeffdingPACSpec Bool Bool Bool Bool Bool (n := n) Finset.univ ε δ).region
      (singleGroupHoeffdingPACSpec Bool Bool Bool Bool Bool (n := n) Finset.univ ε δ).conclusion := by
  have hmem : stdUniformIIDSetup n ∈
      (singleGroupHoeffdingPACSpec Bool Bool Bool Bool Bool (n := n) Finset.univ ε δ).region := by
    refine ⟨(stdUniformIIDSetup_wellPosed n).prob_population,
      (stdUniformIIDSetup_wellPosed n).markov_task,
      (stdUniformIIDSetup_wellPosed n).prob_sampling,
      stdUniformIIDSetup_iid n, fun θ _ z => ?_, fun _ _ => measurable_of_countable _⟩
    unfold pointLossReal pointLoss stdUniformIIDSetup stdBoolZeroOneLoss
    rw [EReal.toReal_coe]
    split_ifs <;> norm_num
  have hdom := groupDROPAC_dominates_singleGroup Bool Bool Bool Bool Bool (n := n)
    Finset.univ Finset.univ_nonempty hε hδ hδ1 hn
  refine ⟨⟨⟨fun _ => stdUniformIIDSetup n, hdom.1 _ hmem⟩,
      (groupDROPACFamily Unit Bool Bool Bool Bool Bool Finset.univ Finset.univ_nonempty
        hε hδ hδ1 hn).proved⟩,
    ⟨⟨stdUniformIIDSetup n, hmem⟩,
      hdom.implies_holds (groupDROPACFamily Unit Bool Bool Bool Bool Bool Finset.univ
        Finset.univ_nonempty hε hδ hδ1 hn).proved⟩⟩

end ExpandedAndGenerativeWitnesses

/-! ## Section 7: Exported `TheoremFamily` & Kernel-Checked Dominance (`General Measurable ⪰ [Fintype]`) -/

section FamiliesAndDominance

/-- General measurable-space expected generalization `TheoremFamily` for `scalarRidgeLearner`
over ANY measurable space `(Z, ρ)` (zero `[Fintype]` restriction). -/
def scalarRidgeGeneralStabilityFamily (Z : Type*) [MeasurableSpace Z]
    {n : ℕ} (hn : 1 ≤ n) (ind : Z → Bool) {wd : ℝ} (hwd : 0 < wd) :
    TheoremFamily (Measure Z) where
  region := {ρ | IsProbabilityMeasure ρ ∧ Measurable ind}
  conclusion := fun ρ =>
    |∫ S, (StatLean.StatisticalLearning.risk ρ (clippedL1IndicatorLoss ind)
            (scalarRidgeLearner ind wd S) -
          StatLean.StatisticalLearning.empRisk (clippedL1IndicatorLoss ind) S
            (scalarRidgeLearner ind wd S))
        ∂(StatLean.StatisticalLearning.sampleLaw ρ n)| ≤ 1 / ((n : ℝ) * wd)
  family := .generalization
  signature :=
    { observable := .stabilityOrPrivacy
      operator := .valueBound
      quantifier := .expectation
      modality := .upper }
  proved := by
    rintro ρ ⟨hprob, hind⟩
    have : IsProbabilityMeasure ρ := hprob
    have hbool_real : Measurable (fun b : Bool => if b then (1 : ℝ) else 0) :=
      measurable_of_countable _
    have hA_meas : Measurable (scalarRidgeLearner (n := n) ind wd) := by
      unfold scalarRidgeLearner
      exact (Finset.measurable_sum Finset.univ fun i _ =>
        hbool_real.comp (hind.comp (measurable_pi_apply i))).div_const _
    have hmeas : Measurable (fun p : (Fin n → Z) × Z =>
        clippedL1IndicatorLoss ind (scalarRidgeLearner ind wd p.1) p.2) := by
      unfold clippedL1IndicatorLoss
      have h1 : Measurable (fun p : (Fin n → Z) × Z =>
          scalarRidgeLearner ind wd p.1 - (if ind p.2 then (1 : ℝ) else 0)) :=
        (hA_meas.comp measurable_fst).sub (hbool_real.comp (hind.comp measurable_snd))
      exact (continuous_abs.measurable.comp h1).min measurable_const
    exact uniformStability_expected_genGap_le_bounded hn ρ (scalarRidgeLearner ind wd)
      (clippedL1IndicatorLoss ind) hmeas
      (fun θ z => by
        rw [abs_of_nonneg (clippedL1IndicatorLoss_bounds ind θ z).1]
        exact (clippedL1IndicatorLoss_bounds ind θ z).2)
      (scalarRidgeLearner_uniformReplaceOneStable hn ind hwd)

/-- `[Fintype]` specialization `ClaimSpec` for `scalarRidgeLearner` (drops manual `Measurable ind`). -/
def scalarRidgeFintypeStabilitySpec (Z : Type*) [Fintype Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] (n : ℕ) (ind : Z → Bool) (wd : ℝ) :
    ClaimSpec (Measure Z) where
  region := {ρ | IsProbabilityMeasure ρ}
  conclusion := fun ρ =>
    |∫ S, (StatLean.StatisticalLearning.risk ρ (clippedL1IndicatorLoss ind)
            (scalarRidgeLearner ind wd S) -
          StatLean.StatisticalLearning.empRisk (clippedL1IndicatorLoss ind) S
            (scalarRidgeLearner ind wd S))
        ∂(StatLean.StatisticalLearning.sampleLaw ρ n)| ≤ 1 / ((n : ℝ) * wd)
  family := .generalization
  signature :=
    { observable := .stabilityOrPrivacy
      operator := .valueBound
      quantifier := .expectation
      modality := .upper }

/-- **Kernel-checked dominance (`General Measurable ⪰ [Fintype]`)**: `scalarRidgeGeneralStabilityFamily`
strictly dominates its `[Fintype]` specialization on every finite measurable space. -/
theorem scalarRidgeGeneralStability_dominates_fintype (Z : Type*) [Fintype Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {n : ℕ} (hn : 1 ≤ n) (ind : Z → Bool) {wd : ℝ} (hwd : 0 < wd) :
    Dominates
      (scalarRidgeGeneralStabilityFamily Z hn ind hwd).toClaimSpec
      (scalarRidgeFintypeStabilitySpec Z n ind wd) :=
  ⟨fun _ hprob => ⟨hprob, measurable_of_countable ind⟩, fun _ _ h => h⟩

end FamiliesAndDominance

end OpenTheory.Theorems.Witnesses.Expanded
