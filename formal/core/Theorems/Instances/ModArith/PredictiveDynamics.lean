import Assumptions.Instances.ModArith
import Foundations.LinearAlgebra.Frobenius
import Objects.Setup
import Problems.Dominance
import Problems.Guarantees
import Problems.Taxonomy
import Theorems.Instances.ModArith.Architectures
import Theorems.Instances.ModArith.Dynamics
import Theorems.Instances.ModArith.RelabelledModAddNeural
import Theorems.Optimization.SpectralGDAndEmpiricalRidge
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Predictive Finite-Sample GD, Algorithmic Stability & 3-Axis Phase Diagrams for Modular Arithmetic

Grounded onto the Stage 2/3 spine (`Assumptions.Instances.ModArith`,
`Foundations.LinearAlgebra.Frobenius`, `Objects.Setup`, `Problems.TheoremFamily`,
`Theorems.Optimization.SpectralGDAndEmpiricalRidge`, and
`Theorems.Instances.ModArith.{RelabelledModAddNeural,Architectures,Dynamics}`):

1. **Exact Fourier Feature & Optimal Readout Norm Identities** (`fourierFeatureMap_normSq`,
   `fourierTask1Readout_row_inner`, `frobNormSq_fourierTask1Readout`,
   `frobNormSq_fourierTask2Readout`): `‖Φ(x)‖² = p` and `‖W*‖_F² = 1` on both Task 1 and Task 2.
2. **Finite-Sample Empirical Ridge GD, Uniform Replace-One Stability & Deterministic
   Optimization-Plus-Estimation Population Excess-Risk Decomposition**
   (`finiteSample_gd_endToEnd_task1`, `finiteSample_gd_endToEnd_task2`).
3. **Complete 3-Axis Predictive Phase Diagrams (`η`, `wd`, `a₀`)**:
   - Goldilocks weight-decay window (`wd_goldilocks_zero_error_task1_task2`) with zero 0-1 error
     on all `p²` inputs for BOTH Task 1 and Task 2.
   - Critical aligned initialization fixed point (`critical_init_exact_fixed_point`).
   - Lazy / additive NTK MSE floors (`ntk_additive_mse_floors`) and full 3-regime
     initialization-scale phase diagram (`init_scale_phase_diagram`).
4. **`Problems.TheoremFamily` & kernel-checked `Problems.Dominates` exports** over
   `Assumptions.Instances.ModArith.{relabelRegion,exactRegion,foldedRegion}`.
-/

noncomputable section

open Finset Matrix
open OpenTheory.Objects
open OpenTheory.Assumptions.Instances.ModArith
open OpenTheory.Foundations.LinearAlgebra
open OpenTheory.Problems
open OpenTheory.Theorems.Instances.ModArith.RelabelledModAddNeural
open OpenTheory.Theorems.Instances.ModArith.Architectures
open OpenTheory.Theorems.Instances.ModArith.Dynamics
open OpenTheory.Theorems.Optimization.SpectralGDAndEmpiricalRidge
open scoped Classical

namespace OpenTheory.Theorems.Instances.ModArith.PredictiveDynamics

section FourierNormIdentities

/-! ### Exact Fourier Feature & Optimal Readout Norm Identities (Task 1 & Task 2) -/

/-- Exact squared Euclidean norm of `fourierFeatureMap π x`: identically equal to `p` on every
input pair `x ∈ ZMod p × ZMod p`. -/
theorem fourierFeatureMap_normSq {p : ℕ} [NeZero p] (π : Equiv.Perm (ZMod p))
    (x : ZMod p × ZMod p) :
    ∑ i : Fin (2 * p), (fourierFeatureMap π x i) ^ 2 = (p : ℝ) := by
  rw [← Equiv.sum_comp (pairIdxEquiv p), Fintype.sum_prod_type]
  have hpair : ∀ k : Fin p,
      (∑ r : Fin 2, (fourierFeatureMap π x (pairIdxEquiv p (k, r))) ^ 2) = 1 := by
    intro k
    rw [Fin.sum_univ_two]
    unfold fourierFeatureMap
    simp only [Equiv.symm_apply_apply, Fin.val_zero, Fin.val_one, ↓reduceIte,
      show (1 : ℕ) ≠ 0 by decide]
    exact Real.cos_sq_add_sin_sq _
  simp_rw [hpair]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Exact row orthogonality of `fourierTask1Readout π`:
`⟨W*_1 c₁, W*_1 c₂⟩ = (if c₁ = c₂ then 1 / p else 0)`. -/
theorem fourierTask1Readout_row_inner {p : ℕ} [NeZero p] (π : Equiv.Perm (ZMod p))
    (c₁ c₂ : ZMod p) :
    ∑ i : Fin (2 * p), fourierTask1Readout π c₁ i * fourierTask1Readout π c₂ i =
      if c₁ = c₂ then 1 / (p : ℝ) else 0 := by
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  rw [← Equiv.sum_comp (pairIdxEquiv p), Fintype.sum_prod_type]
  have hpair : ∀ k : Fin p,
      (∑ r : Fin 2, fourierTask1Readout π c₁ (pairIdxEquiv p (k, r)) *
        fourierTask1Readout π c₂ (pairIdxEquiv p (k, r))) =
      (1 / (p : ℝ) ^ 2) * Real.cos (fourierAngle π k c₁ - fourierAngle π k c₂) := by
    intro k
    rw [Fin.sum_univ_two]
    unfold fourierTask1Readout
    simp only [Equiv.symm_apply_apply, Fin.val_zero, Fin.val_one, ↓reduceIte,
      show (1 : ℕ) ≠ 0 by decide]
    rw [Real.cos_sub]
    ring
  simp_rw [hpair, ← Finset.mul_sum]
  have hsum_cos :
      ∑ k : Fin p, Real.cos (fourierAngle π k c₁ - fourierAngle π k c₂) =
        if c₂ = c₁ then (p : ℝ) else 0 := by
    have h0 := sum_cos_fourierAngle_sub π c₁ (π 0) c₂
    rw [relabelTarget_zero_right] at h0
    have hpt : ∀ k : Fin p,
        fourierAngle π k c₁ + fourierAngle π k (π 0) - fourierAngle π k c₂ =
          fourierAngle π k c₁ - fourierAngle π k c₂ := by
      intro k; rw [fourierAngle_token_zero, add_zero]
    simp_rw [hpt] at h0
    exact h0
  rw [hsum_cos]
  by_cases h : c₁ = c₂
  · subst h; simp [hp_ne, sq]
  · have h' : c₂ ≠ c₁ := Ne.symm h
    simp [h, h']

/-- Exact Frobenius norm squared of `fourierTask1Readout π`: identically `1`. -/
theorem frobNormSq_fourierTask1Readout {p : ℕ} [NeZero p] (π : Equiv.Perm (ZMod p)) :
    frobNormSq (fourierTask1Readout π) = 1 := by
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  unfold frobNormSq
  have hrow : ∀ c : ZMod p,
      ∑ i : Fin (2 * p), (fourierTask1Readout π c i) ^ 2 = 1 / (p : ℝ) := by
    intro c
    have h := fourierTask1Readout_row_inner π c c
    simp only [↓reduceIte] at h
    simpa [sq] using h
  simp_rw [hrow]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  field_simp [hp_ne]

/-- Exact Frobenius norm squared of `fourierTask2Readout π_in π_out`: identically `1`. -/
theorem frobNormSq_fourierTask2Readout {p q : ℕ} [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) :
    frobNormSq (fourierTask2Readout π_in π_out) = 1 := by
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  unfold frobNormSq fourierTask2Readout
  have hrow : ∀ y : ZMod q,
      (∑ i : Fin (2 * p),
        (∑ c : ZMod p, foldModMatrix p q π_in π_out y c * fourierTask1Readout π_in c i) ^ 2) =
      (1 / (p : ℝ)) * ∑ c : ZMod p, (foldModMatrix p q π_in π_out y c) ^ 2 := by
    intro y
    have hexp : ∀ i : Fin (2 * p),
        (∑ c : ZMod p, foldModMatrix p q π_in π_out y c * fourierTask1Readout π_in c i) ^ 2 =
        ∑ c₁ : ZMod p, ∑ c₂ : ZMod p,
          (foldModMatrix p q π_in π_out y c₁ * foldModMatrix p q π_in π_out y c₂) *
            (fourierTask1Readout π_in c₁ i * fourierTask1Readout π_in c₂ i) := by
      intro i
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c₂ _ => by ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hswap :
        (∑ c₁ : ZMod p, ∑ i : Fin (2 * p), ∑ c₂ : ZMod p,
          (foldModMatrix p q π_in π_out y c₁ * foldModMatrix p q π_in π_out y c₂) *
            (fourierTask1Readout π_in c₁ i * fourierTask1Readout π_in c₂ i)) =
        ∑ c₁ : ZMod p, ∑ c₂ : ZMod p,
          (foldModMatrix p q π_in π_out y c₁ * foldModMatrix p q π_in π_out y c₂) *
            (∑ i : Fin (2 * p), fourierTask1Readout π_in c₁ i * fourierTask1Readout π_in c₂ i) := by
      refine Finset.sum_congr rfl fun c₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c₂ _ => (Finset.mul_sum _ _ _).symm
    rw [hswap]
    simp_rw [fourierTask1Readout_row_inner]
    have hcollapse : ∀ c₁ : ZMod p,
        (∑ c₂ : ZMod p,
          (foldModMatrix p q π_in π_out y c₁ * foldModMatrix p q π_in π_out y c₂) *
            (if c₁ = c₂ then 1 / (p : ℝ) else 0)) =
        (1 / (p : ℝ)) * (foldModMatrix p q π_in π_out y c₁) ^ 2 := by
      intro c₁
      have hpt : ∀ c₂ : ZMod p,
          (foldModMatrix p q π_in π_out y c₁ * foldModMatrix p q π_in π_out y c₂) *
            (if c₁ = c₂ then 1 / (p : ℝ) else 0) =
          if c₂ = c₁ then (1 / (p : ℝ)) * (foldModMatrix p q π_in π_out y c₁) ^ 2 else 0 := by
        intro c₂
        by_cases h : c₂ = c₁
        · subst h; simp; ring
        · have h' : c₁ ≠ c₂ := Ne.symm h; simp [h, h']
      simp_rw [hpt]
      simp
    simp_rw [hcollapse, ← Finset.mul_sum]
  simp_rw [hrow, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcol : ∀ c : ZMod p, ∑ y : ZMod q, (foldModMatrix p q π_in π_out y c) ^ 2 = 1 := by
    intro c
    unfold foldModMatrix
    have hpt : ∀ y : ZMod q,
        (if y = π_out (foldMod p q (π_in.symm c)) then (1 : ℝ) else 0) ^ 2 =
          if y = π_out (foldMod p q (π_in.symm c)) then 1 else 0 := by
      intro y
      split_ifs <;> norm_num
    simp_rw [hpt]
    simp
  simp_rw [hcol]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  field_simp [hp_ne]

end FourierNormIdentities

section FiniteSampleModArith

/-! ### Concrete Deterministic Optimization-Plus-Estimation Finite-Sample GD Instantiations -/

/-- **Task-1 (`relabelTarget π`) Deterministic Optimization-Plus-Estimation Finite-Sample Empirical
GD, Stability & Population Excess-Risk Decomposition on Fixed Fourier Features (Frozen Backbone).** -/
theorem finiteSample_gd_endToEnd_task1 {p n : ℕ} [NeZero p] (hn : 1 ≤ n)
    (π : Equiv.Perm (ZMod p)) {wd η : ℝ} (hwd : 0 < wd)
    (hη0 : 0 < η) (hη_le : η ≤ 1 / ((p : ℝ) + wd))
    (S S' : Fin n → (ZMod p × ZMod p) × (ZMod p → ℝ)) (i₀ : Fin n)
    (hdiff : ∀ i : Fin n, i ≠ i₀ → S i = S' i)
    (hS_y : ∀ i : Fin n, ∑ c : ZMod p, ((S i).2 c) ^ 2 ≤ 1)
    (hS'_y : ∀ i : Fin n, ∑ c : ZMod p, ((S' i).2 c) ^ 2 ≤ 1)
    (W₀ W_S W_S' : ZMod p → Fin (2 * p) → ℝ)
    (hopt : ∀ c j, empRidgeGrad (fourierFeatureMap π) wd S W_S c j = 0)
    (hopt' : ∀ c j, empRidgeGrad (fourierFeatureMap π) wd S' W_S' c j = 0) :
    (∀ t : ℕ,
      frobNormSq (fun c j =>
        empRidgeGDTrajectory (fourierFeatureMap π) η wd S W₀ t c j - W_S c j) ≤
      (1 - η * wd) ^ t * frobNormSq (fun c j => W₀ c j - W_S c j)) ∧
    (Real.sqrt (frobNormSq (fun c j => W_S c j - W_S' c j)) ≤
      (2 * Real.sqrt (p : ℝ) * (1 + Real.sqrt (p : ℝ) / Real.sqrt wd)) / ((n : ℝ) * wd)) ∧
    (∀ t : ℕ,
      popSqRisk (fourierFeatureMap π) (fun x c => if c = relabelTarget π x then 1 else 0)
          (empRidgeGDTrajectory (fourierFeatureMap π) η wd S W₀ t) ≤
        (3 / 2 : ℝ) *
          ((1 - η * wd) ^ t * frobNormSq (fun c j => W₀ c j - W_S c j) +
           frobNormSq (fun c j => W_S c j - (1 / (1 + wd)) * fourierTask1Readout π c j) +
           (wd / (1 + wd)) ^ 2)) := by
  have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hΦ : ∀ x : ZMod p × ZMod p, ∑ j : Fin (2 * p), (fourierFeatureMap π x j) ^ 2 ≤ (p : ℝ) :=
    fun x => le_of_eq (fourierFeatureMap_normSq π x)
  have hconv := empRidge_gd_exact_finiteSample_convergence hn (fourierFeatureMap π) hwd hp_nn hΦ
    hη0 hη_le S W₀ W_S hopt
  have hstab := empRidge_uniform_replaceOne_stability hn (fourierFeatureMap π) hwd hp_nn
    (B_y := 1) (by norm_num) hΦ hη0 hη_le S S' i₀ hdiff
    (fun i => by simpa using hS_y i) (fun i => by simpa using hS'_y i) W_S W_S' W₀ hopt hopt'
  have hdecomp := finiteSample_gd_endToEnd_popRisk_decomposition hn
    (fourierFeatureMap_isSpectralProjGram π) (fourierTask1Readout_proj π)
    (fourierTask1Readout_realizes π) hwd hp_nn hΦ hη0 hη_le S W₀ W_S hopt
  refine ⟨hconv.2.1, ?_, ?_⟩
  · have h1 :
        (2 * Real.sqrt (p : ℝ) * (1 + Real.sqrt (p : ℝ) * (1 / Real.sqrt wd))) / ((n : ℝ) * wd) =
        (2 * Real.sqrt (p : ℝ) * (1 + Real.sqrt (p : ℝ) / Real.sqrt wd)) / ((n : ℝ) * wd) := by
      ring
    exact h1 ▸ hstab.1
  · intro t
    have h := hdecomp.2.1 t
    rw [hdecomp.1, sub_zero, frobNormSq_fourierTask1Readout π, mul_one] at h
    simpa using h

/-- **Task-2 (`relabelFoldedTarget π_in π_out`) Deterministic Optimization-Plus-Estimation
Finite-Sample Empirical GD, Stability & Population Excess-Risk Decomposition on Fixed Fourier
Features (Frozen Backbone).** -/
theorem finiteSample_gd_endToEnd_task2 {p q n : ℕ} [NeZero p] [NeZero q] (hn : 1 ≤ n)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    {wd η : ℝ} (hwd : 0 < wd) (hη0 : 0 < η) (hη_le : η ≤ 1 / ((p : ℝ) + wd))
    (S S' : Fin n → (ZMod p × ZMod p) × (ZMod q → ℝ)) (i₀ : Fin n)
    (hdiff : ∀ i : Fin n, i ≠ i₀ → S i = S' i)
    (hS_y : ∀ i : Fin n, ∑ y : ZMod q, ((S i).2 y) ^ 2 ≤ 1)
    (hS'_y : ∀ i : Fin n, ∑ y : ZMod q, ((S' i).2 y) ^ 2 ≤ 1)
    (W₀ W_S W_S' : ZMod q → Fin (2 * p) → ℝ)
    (hopt : ∀ y j, empRidgeGrad (fourierFeatureMap π_in) wd S W_S y j = 0)
    (hopt' : ∀ y j, empRidgeGrad (fourierFeatureMap π_in) wd S' W_S' y j = 0) :
    (∀ t : ℕ,
      frobNormSq (fun y j =>
        empRidgeGDTrajectory (fourierFeatureMap π_in) η wd S W₀ t y j - W_S y j) ≤
      (1 - η * wd) ^ t * frobNormSq (fun y j => W₀ y j - W_S y j)) ∧
    (Real.sqrt (frobNormSq (fun y j => W_S y j - W_S' y j)) ≤
      (2 * Real.sqrt (p : ℝ) * (1 + Real.sqrt (p : ℝ) / Real.sqrt wd)) / ((n : ℝ) * wd)) ∧
    (∀ t : ℕ,
      popSqRisk (fourierFeatureMap π_in)
          (fun x y => if y = relabelFoldedTarget π_in π_out x then 1 else 0)
          (empRidgeGDTrajectory (fourierFeatureMap π_in) η wd S W₀ t) ≤
        (3 / 2 : ℝ) *
          ((1 - η * wd) ^ t * frobNormSq (fun y j => W₀ y j - W_S y j) +
           frobNormSq (fun y j => W_S y j - (1 / (1 + wd)) * fourierTask2Readout π_in π_out y j) +
           (wd / (1 + wd)) ^ 2)) := by
  have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hΦ : ∀ x : ZMod p × ZMod p, ∑ j : Fin (2 * p), (fourierFeatureMap π_in x j) ^ 2 ≤ (p : ℝ) :=
    fun x => le_of_eq (fourierFeatureMap_normSq π_in x)
  have hconv := empRidge_gd_exact_finiteSample_convergence hn (fourierFeatureMap π_in) hwd hp_nn hΦ
    hη0 hη_le S W₀ W_S hopt
  have hstab := empRidge_uniform_replaceOne_stability hn (fourierFeatureMap π_in) hwd hp_nn
    (B_y := 1) (by norm_num) hΦ hη0 hη_le S S' i₀ hdiff
    (fun i => by simpa using hS_y i) (fun i => by simpa using hS'_y i) W_S W_S' W₀ hopt hopt'
  have hdecomp := finiteSample_gd_endToEnd_popRisk_decomposition hn
    (fourierFeatureMap_isSpectralProjGram π_in) (fourierTask2Readout_proj π_in π_out)
    (fourierTask2Readout_realizes π_in π_out) hwd hp_nn hΦ hη0 hη_le S W₀ W_S hopt
  refine ⟨hconv.2.1, ?_, ?_⟩
  · have h1 :
        (2 * Real.sqrt (p : ℝ) * (1 + Real.sqrt (p : ℝ) * (1 / Real.sqrt wd))) / ((n : ℝ) * wd) =
        (2 * Real.sqrt (p : ℝ) * (1 + Real.sqrt (p : ℝ) / Real.sqrt wd)) / ((n : ℝ) * wd) := by
      ring
    exact h1 ▸ hstab.1
  · intro t
    have h := hdecomp.2.1 t
    rw [hdecomp.1, sub_zero, frobNormSq_fourierTask2Readout π_in π_out, mul_one] at h
    simpa using h

end FiniteSampleModArith

section ModArithPhaseDiagrams

/-- **Goldilocks Weight-Decay Window (`0 < wd < 1`) on BOTH Task 1 and Task 2:**
proves strictly positive signal margin `1 / (1 + wd) > 1 / 2`, exponential spurious null-space
decay `(1 - η wd)^t → 0`, AND exact zero 0-1 classification error on ALL `p²` inputs for BOTH
Task 1 (`relabelTarget π`) and Task 2 (`relabelFoldedTarget π_in π_out`) once
`t > Real.log 2 / (η * (1 + wd))`. -/
theorem wd_goldilocks_zero_error_task1_task2 {p q : ℕ} [NeZero p] [NeZero q]
    (π : Equiv.Perm (ZMod p)) (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    {η wd : ℝ} (hwd0 : 0 < wd) (hwd1 : wd < 1) (hη0 : 0 < η) (hη_lt : η * (1 + wd) < 1)
    (t : ℕ) (ht : Real.log 2 / (η * (1 + wd)) < (t : ℝ)) :
    ((1 / 2 : ℝ) < 1 / (1 + wd)) ∧
    (∀ (W₀ : ZMod p → Fin (2 * p) → ℝ) (c : ZMod p) (j : Fin (2 * p)),
      |spectralGDTrajectory (fourierFeatureMap π)
          (fun x c' => if c' = relabelTarget π x then 1 else 0) η wd W₀ t c j -
        fourierSymProj (spectralGDTrajectory (fourierFeatureMap π)
          (fun x c' => if c' = relabelTarget π x then 1 else 0) η wd W₀ t c) j| =
        (1 - η * wd) ^ t * |W₀ c j - fourierSymProj (W₀ c) j|) ∧
    (∀ x : ZMod p × ZMod p, ∀ c : ZMod p, c ≠ relabelTarget π x →
      spectralPred (fourierFeatureMap π)
        (spectralGDTrajectory (fourierFeatureMap π)
          (fun x c' => if c' = relabelTarget π x then 1 else 0) η wd (fun _ _ => 0) t) x c <
      spectralPred (fourierFeatureMap π)
        (spectralGDTrajectory (fourierFeatureMap π)
          (fun x c' => if c' = relabelTarget π x then 1 else 0) η wd (fun _ _ => 0) t) x
        (relabelTarget π x)) ∧
    (∀ x : ZMod p × ZMod p, ∀ y : ZMod q,
      y ≠ relabelFoldedTarget π_in π_out x →
      spectralPred (fourierFeatureMap π_in)
        (spectralGDTrajectory (fourierFeatureMap π_in)
          (fun x y' => if y' = relabelFoldedTarget π_in π_out x then 1 else 0)
          η wd (fun _ _ => 0) t) x y <
      spectralPred (fourierFeatureMap π_in)
        (spectralGDTrajectory (fourierFeatureMap π_in)
          (fun x y' => if y' = relabelFoldedTarget π_in π_out x then 1 else 0)
          η wd (fun _ _ => 0) t) x
        (relabelFoldedTarget π_in π_out x)) := by
  have h1wd_pos : 0 < 1 + wd := by linarith
  have hhr0 : 0 < η * (1 + wd) := mul_pos hη0 h1wd_pos
  have h1m_nn : 0 ≤ 1 - η * wd := by nlinarith
  have hG1 := fourierFeatureMap_isSpectralProjGram π
  have hG2 := fourierFeatureMap_isSpectralProjGram π_in
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ h1wd_pos]; linarith
  · intro W₀ c j
    have hnull := (spectral_gd_exact_trajectory hG1 (fourierTask1Readout_proj π)
      (fourierTask1Readout_realizes π) (η := η) (le_of_lt hwd0) W₀ t).2.1 c j
    rw [hnull, abs_mul, abs_of_nonneg (pow_nonneg h1m_nn t)]
  · refine spectral_gd_zero_class_error_after_T hG1 (relabelTarget π)
      (fourierTask1Readout_proj π) (fourierTask1Readout_realizes π) (le_of_lt hwd0) hhr0 hη_lt
      (B₀ := 1 / (1 + wd)) (by positivity) (fun _ _ => 0) ?_ t ?_
    · intro x c
      unfold spectralPred
      simp only [zero_mul, Finset.sum_const_zero, zero_sub, abs_neg]
      by_cases h : c = relabelTarget π x
      · simp only [h, ↓reduceIte, mul_one, abs_of_nonneg (show 0 ≤ 1 / (1 + wd) by positivity)]
        exact le_refl _
      · simp only [h, ↓reduceIte, mul_zero, abs_zero]
        positivity
    · have harg : 2 * (1 / (1 + wd)) * (1 + wd) / 1 = 2 := by field_simp [ne_of_gt h1wd_pos]
      rwa [harg]
  · refine spectral_gd_zero_class_error_after_T hG2
      (relabelFoldedTarget π_in π_out)
      (fourierTask2Readout_proj π_in π_out) (fourierTask2Readout_realizes π_in π_out)
      (le_of_lt hwd0) hhr0 hη_lt (B₀ := 1 / (1 + wd)) (by positivity) (fun _ _ => 0) ?_ t ?_
    · intro x y
      unfold spectralPred
      simp only [zero_mul, Finset.sum_const_zero, zero_sub, abs_neg]
      by_cases h : y = relabelFoldedTarget π_in π_out x
      · simp only [h, ↓reduceIte, mul_one, abs_of_nonneg (show 0 ≤ 1 / (1 + wd) by positivity)]
        exact le_refl _
      · simp only [h, ↓reduceIte, mul_zero, abs_zero]
        positivity
    · have harg : 2 * (1 / (1 + wd)) * (1 + wd) / 1 = 2 := by field_simp [ne_of_gt h1wd_pos]
      rwa [harg]

/-! ### Initialization-Scale 3-Regime Phase Diagram -/

/-- **Critical / Aligned Initialization Fixed-Point Theorem:**
whenever `0 ≤ s_star j` and `st₀.a j = √(s_star j) = st₀.b j`, two-layer nonlinear factor GD
is at an EXACT `0`-step fixed point (`a(t) = b(t) = √(s_star j)` for all `t : ℕ`). -/
theorem critical_init_exact_fixed_point {J : Type*} (η : ℝ) (s_star : J → ℝ)
    (st₀ : TwoLayerFactorState J) (j : J) (hs : 0 ≤ s_star j)
    (ha : st₀.a j = Real.sqrt (s_star j)) (hb : st₀.b j = Real.sqrt (s_star j)) (t : ℕ) :
    (twoLayerFactorGDTrajectory η s_star st₀ t).a j = Real.sqrt (s_star j) ∧
    (twoLayerFactorGDTrajectory η s_star st₀ t).b j = Real.sqrt (s_star j) := by
  induction t with
  | zero => exact ⟨ha, hb⟩
  | succ k ih =>
    simp only [twoLayerFactorGDTrajectory, twoLayerFactorGDStep, ih.1, ih.2]
    rw [Real.mul_self_sqrt hs, sub_self, zero_mul, mul_zero, sub_zero]
    exact ⟨rfl, rfl⟩

/-- **Lazy / Additive NTK MSE Floors on Task 1 and Task 2.** -/
theorem ntk_additive_mse_floors {p q : ℕ} [NeZero p] [NeZero q]
    (hp2 : 2 ≤ p) (hq : 2 ≤ q) (hqp : q < p)
    (π : Equiv.Perm (ZMod p)) (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) :
    (∀ u v : ZMod p → ZMod p → ℝ,
      ((p : ℝ) - 1) / (p : ℝ) ≤
        (1 / (p : ℝ) ^ 2) * ∑ a : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p,
          (u c a + v c b - oneHot (relabelTarget π (a, b)) c) ^ 2) ∧
    (∀ u v : ZMod q → ZMod p → ℝ,
      1 / (4 * (p : ℝ) ^ 2) ≤
        (1 / (p : ℝ) ^ 2) * ∑ a : ZMod p, ∑ b : ZMod p, ∑ y : ZMod q,
          (u y a + v y b - oneHot (relabelFoldedTarget π_in π_out (a, b)) y) ^ 2) ∧
    (¬ (q ∣ p) → ∀ u v : ZMod q → ZMod p → ℝ,
      ((p : ℝ) - 1) / (2 * (p : ℝ)) ≤
        (1 / (p : ℝ) ^ 2) * ∑ a : ZMod p, ∑ b : ZMod p, ∑ y : ZMod q,
          (u y a + v y b - oneHot (relabelFoldedTarget π_in π_out (a, b)) y) ^ 2) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
  refine ⟨?_, ?_, ?_⟩
  · intro u v
    have hlb := (ntk_additive_cannot_fit_modAdd hp2 π u v).1
    have hmul := mul_le_mul_of_nonneg_left hlb (show 0 ≤ 1 / (p : ℝ) ^ 2 by positivity)
    calc ((p : ℝ) - 1) / (p : ℝ)
        = (1 / (p : ℝ) ^ 2) * ((p : ℝ) * ((p : ℝ) - 1)) := by field_simp [hp_ne]
      _ ≤ (1 / (p : ℝ) ^ 2) * ∑ a : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p,
            (u c a + v c b - oneHot (relabelTarget π (a, b)) c) ^ 2 := hmul
  · intro u v
    have hrect := foldedModAdd_rect_nonadditive hq hqp π_in π_out
    let f := relabelFoldedTarget π_in π_out
    let y₀ : ZMod q := π_out 0
    let e : ZMod p → ZMod p → ℝ := fun a b => u y₀ a + v y₀ b - oneHot (f (a, b)) y₀
    have halt :
        -(e (π_in 0) (π_in 0) - e (π_in 0) (π_in (-1)) - e (π_in 1) (π_in 0) +
          e (π_in 1) (π_in (-1))) =
        oneHot (f (π_in 0, π_in 0)) y₀ - oneHot (f (π_in 0, π_in (-1))) y₀ -
          oneHot (f (π_in 1, π_in 0)) y₀ + oneHot (f (π_in 1, π_in (-1))) y₀ := by
      dsimp only [e]; ring
    have h1le : (1 : ℝ) ≤
        -(e (π_in 0) (π_in 0) - e (π_in 0) (π_in (-1)) - e (π_in 1) (π_in 0) +
          e (π_in 1) (π_in (-1))) := by
      rw [halt]; exact hrect
    have h4sq : (1 / 4 : ℝ) ≤
        (e (π_in 0) (π_in 0)) ^ 2 + (e (π_in 0) (π_in (-1))) ^ 2 +
        (e (π_in 1) (π_in 0)) ^ 2 + (e (π_in 1) (π_in (-1))) ^ 2 := by
      set x₁ := e (π_in 0) (π_in 0)
      set x₂ := -e (π_in 0) (π_in (-1))
      set x₃ := -e (π_in 1) (π_in 0)
      set x₄ := e (π_in 1) (π_in (-1))
      have hcs4 : (x₁ + x₂ + x₃ + x₄) ^ 2 ≤ 4 * (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2) := by
        have h12 : 0 ≤ (x₁ - x₂) ^ 2 := sq_nonneg _
        have h13 : 0 ≤ (x₁ - x₃) ^ 2 := sq_nonneg _
        have h14 : 0 ≤ (x₁ - x₄) ^ 2 := sq_nonneg _
        have h23 : 0 ≤ (x₂ - x₃) ^ 2 := sq_nonneg _
        have h24 : 0 ≤ (x₂ - x₄) ^ 2 := sq_nonneg _
        have h34 : 0 ≤ (x₃ - x₄) ^ 2 := sq_nonneg _
        nlinarith
      have hsum_sq_ge : (1 : ℝ) ≤ (x₁ + x₂ + x₃ + x₄) ^ 2 := by
        have hneg : -(x₁ + x₂ + x₃ + x₄) ≥ 1 := by dsimp only [x₁, x₂, x₃, x₄]; linarith
        nlinarith
      have hxeq : x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2 =
          (e (π_in 0) (π_in 0)) ^ 2 + (e (π_in 0) (π_in (-1))) ^ 2 +
          (e (π_in 1) (π_in 0)) ^ 2 + (e (π_in 1) (π_in (-1))) ^ 2 := by
        dsimp only [x₁, x₂, x₃, x₄]; ring
      linarith
    have h01_ne : (π_in 0 : ZMod p) ≠ π_in 1 := by
      intro h
      have h01 : (0 : ZMod p) = 1 := π_in.injective h
      have hval := congrArg ZMod.val h01
      have h1p : (1 : ZMod p).val = 1 := by
        have hcast : (1 : ZMod p) = ((1 : ℕ) : ZMod p) := by norm_num
        rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      rw [ZMod.val_zero, h1p] at hval
      omega
    have h0m1_ne : (π_in 0 : ZMod p) ≠ π_in (-1) := by
      intro h
      have h0m1 : (0 : ZMod p) = -1 := π_in.injective h
      have h01 : (0 : ZMod p) = 1 := by linear_combination -h0m1
      exact h01_ne (congrArg π_in h01)
    have hpair_le : ∀ a : ZMod p,
        (e a (π_in 0)) ^ 2 + (e a (π_in (-1))) ^ 2 ≤
          ∑ b : ZMod p, ∑ y : ZMod q, (u y a + v y b - oneHot (f (a, b)) y) ^ 2 := by
      intro a
      have hb_le : ∀ b : ZMod p, (e a b) ^ 2 ≤ ∑ y : ZMod q, (u y a + v y b - oneHot (f (a, b)) y) ^ 2 :=
        fun b => Finset.single_le_sum (f := fun y : ZMod q => (u y a + v y b - oneHot (f (a, b)) y) ^ 2)
          (fun y _ => sq_nonneg _) (Finset.mem_univ y₀)
      have hsub : ({π_in 0, π_in (-1)} : Finset (ZMod p)) ⊆ Finset.univ := Finset.subset_univ _
      calc (e a (π_in 0)) ^ 2 + (e a (π_in (-1))) ^ 2
          = ∑ b ∈ ({π_in 0, π_in (-1)} : Finset (ZMod p)), (e a b) ^ 2 := by
              rw [Finset.sum_pair h0m1_ne]
        _ ≤ ∑ b ∈ ({π_in 0, π_in (-1)} : Finset (ZMod p)),
              ∑ y : ZMod q, (u y a + v y b - oneHot (f (a, b)) y) ^ 2 :=
              Finset.sum_le_sum fun b _ => hb_le b
        _ ≤ ∑ b : ZMod p, ∑ y : ZMod q, (u y a + v y b - oneHot (f (a, b)) y) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have htotal : (1 / 4 : ℝ) ≤
        ∑ a : ZMod p, ∑ b : ZMod p, ∑ y : ZMod q, (u y a + v y b - oneHot (f (a, b)) y) ^ 2 := by
      have hsub : ({π_in 0, π_in 1} : Finset (ZMod p)) ⊆ Finset.univ := Finset.subset_univ _
      have h2rows :
          (∑ b : ZMod p, ∑ y : ZMod q, (u y (π_in 0) + v y b - oneHot (f (π_in 0, b)) y) ^ 2) +
          (∑ b : ZMod p, ∑ y : ZMod q, (u y (π_in 1) + v y b - oneHot (f (π_in 1, b)) y) ^ 2) ≤
          ∑ a : ZMod p, ∑ b : ZMod p, ∑ y : ZMod q, (u y a + v y b - oneHot (f (a, b)) y) ^ 2 := by
        let rowSum : ZMod p → ℝ :=
          fun a => ∑ b : ZMod p, ∑ y : ZMod q, (u y a + v y b - oneHot (f (a, b)) y) ^ 2
        change rowSum (π_in 0) + rowSum (π_in 1) ≤ ∑ a : ZMod p, rowSum a
        rw [← Finset.sum_pair h01_ne]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun _ _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      linarith [hpair_le (π_in 0), hpair_le (π_in 1)]
    have hmul := mul_le_mul_of_nonneg_left htotal (show 0 ≤ 1 / (p : ℝ) ^ 2 by positivity)
    calc 1 / (4 * (p : ℝ) ^ 2) = (1 / (p : ℝ) ^ 2) * (1 / 4) := by ring
      _ ≤ (1 / (p : ℝ) ^ 2) * ∑ a : ZMod p, ∑ b : ZMod p, ∑ y : ZMod q,
            (u y a + v y b - oneHot (f (a, b)) y) ^ 2 := hmul
  · intro hndvd u v
    have hlb := (ntk_additive_cannot_fit_foldedModAdd hq hqp hndvd π_in π_out u v).1
    have hmul := mul_le_mul_of_nonneg_left hlb (show 0 ≤ 1 / (p : ℝ) ^ 2 by positivity)
    calc ((p : ℝ) - 1) / (2 * (p : ℝ))
        = (1 / (p : ℝ) ^ 2) * ((p : ℝ) * ((p : ℝ) - 1) / 2) := by field_simp [hp_ne]
      _ ≤ (1 / (p : ℝ) ^ 2) * ∑ a : ZMod p, ∑ b : ZMod p, ∑ y : ZMod q,
            (u y a + v y b - oneHot (relabelFoldedTarget π_in π_out (a, b)) y) ^ 2 := hmul

/-- **Initialization-Scale 3-Regime Phase Diagram (`init_scale_phase_diagram`).** -/
theorem init_scale_phase_diagram {p q : ℕ} [NeZero p] [NeZero q]
    (hp2 : 2 ≤ p) (hq : 2 ≤ q) (hqp : q < p)
    (π : Equiv.Perm (ZMod p)) (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    {η a_lo a_hi ε : ℝ}
    (hη : 0 < η) (hη_le : η ≤ 1 / 2)
    (ha_lo : 0 < a_lo) (ha_lt : a_lo < a_hi) (ha_hi_sq : a_hi ^ 2 < 1 / 2)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    (∀ x : ZMod p × ZMod p,
      (∑ i : Fin (2 * p),
        balancedFourierHidden π (nonUniformBalancedInit p a_lo a_hi) x i *
          fourierFeatureMap π x i) /
      (Real.sqrt (∑ i : Fin (2 * p),
          (balancedFourierHidden π (nonUniformBalancedInit p a_lo a_hi) x i) ^ 2) *
        Real.sqrt (∑ i : Fin (2 * p), (fourierFeatureMap π x i) ^ 2)) < 1) ∧
    (∀ t : ℕ, (t : ℝ) < Real.log (Real.sqrt (1 / 2) / a_hi) / η →
      ∀ k : Fin p,
        ((twoLayerFactorGDTrajectory η (fun _ => (1 : ℝ))
          (nonUniformBalancedInit p a_lo a_hi) t).a k) ^ 2 < 1 / 2) ∧
    (∀ t : ℕ,
      Nat.ceil (Real.log (Real.sqrt (1 / 2) / a_lo) / Real.log (1 + η / 2)) + 1 +
      Nat.ceil (Real.log (1 / (2 * ε)) / η) ≤ t →
      (∀ x : ZMod p × ZMod p,
        1 - ε ≤
          (∑ i : Fin (2 * p),
            balancedFourierHidden π
              (twoLayerFactorGDTrajectory η (fun _ => (1 : ℝ))
                (nonUniformBalancedInit p a_lo a_hi) t) x i *
              fourierFeatureMap π x i) /
          (Real.sqrt (∑ i : Fin (2 * p),
              (balancedFourierHidden π
                (twoLayerFactorGDTrajectory η (fun _ => (1 : ℝ))
                  (nonUniformBalancedInit p a_lo a_hi) t) x i) ^ 2) *
            Real.sqrt (∑ i : Fin (2 * p), (fourierFeatureMap π x i) ^ 2))) ∧
      (∀ x : ZMod p × ZMod p, ∀ c : ZMod p, c ≠ relabelTarget π x →
        balancedFourierLogits π
          (twoLayerFactorGDTrajectory η (fun _ => (1 : ℝ))
            (nonUniformBalancedInit p a_lo a_hi) t) x c <
        balancedFourierLogits π
          (twoLayerFactorGDTrajectory η (fun _ => (1 : ℝ))
            (nonUniformBalancedInit p a_lo a_hi) t) x (relabelTarget π x))) ∧
    (∀ (s_star : Fin p → ℝ) (k : Fin p), 0 ≤ s_star k → ∀ t : ℕ,
      (twoLayerFactorGDTrajectory η s_star
        ⟨fun j => Real.sqrt (s_star j), fun j => Real.sqrt (s_star j)⟩ t).a k =
        Real.sqrt (s_star k)) ∧
    (∀ u v : ZMod p → ZMod p → ℝ,
      ((p : ℝ) - 1) / (p : ℝ) ≤
        (1 / (p : ℝ) ^ 2) * ∑ a : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p,
          (u c a + v c b - oneHot (relabelTarget π (a, b)) c) ^ 2) ∧
    (∀ u v : ZMod q → ZMod p → ℝ,
      1 / (4 * (p : ℝ) ^ 2) ≤
        (1 / (p : ℝ) ^ 2) * ∑ a : ZMod p, ∑ b : ZMod p, ∑ y : ZMod q,
          (u y a + v y b - oneHot (relabelFoldedTarget π_in π_out (a, b)) y) ^ 2) := by
  have hemerge := nonUniform_internal_fourier_rep_emergence_task1 hp2 π hη hη_le ha_lo ha_lt
    ha_hi_sq hε0 hε1
  have hntk := ntk_additive_mse_floors hp2 hq hqp π π_in π_out
  exact ⟨fun x => (hemerge.1 x).2.2, hemerge.2.1,
    fun t ht => ⟨hemerge.2.2.2.1 t ht, hemerge.2.2.2.2 t ht⟩,
    fun s_star k hs t => (critical_init_exact_fixed_point η s_star
      ⟨fun j => Real.sqrt (s_star j), fun j => Real.sqrt (s_star j)⟩ k hs rfl rfl t).1,
    hntk.1, hntk.2.1⟩

end ModArithPhaseDiagrams

/-! ## Section 3: `Problems.TheoremFamily` & Kernel-Checked `Problems.Dominates` Exports -/

section TheoremFamilies

variable {p q n : ℕ} [NeZero p] [NeZero q]

/-- **Theorem Family (Goldilocks Weight-Decay Window on Task 1 over `relabelRegion`)**:
for `0 < wd < 1`, `η * (1 + wd) < 1`, and `t > log 2 / (η * (1 + wd))`, spectral GD achieves
margin `> 1 / 2`, exponential null-space decay, and zero 0-1 error across all `p²` inputs. -/
def wdGoldilocksTask1Family (O Θ U : Type*) [MeasurableSpace U] (n : ℕ)
    {η wd : ℝ} (hwd0 : 0 < wd) (hwd1 : wd < 1) (hη0 : 0 < η) (hη_lt : η * (1 + wd) < 1)
    (t : ℕ) (ht : Real.log 2 / (η * (1 + wd)) < (t : ℝ)) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod p) O Θ U n) where
  region := relabelRegion p O Θ U n
  conclusion := fun s =>
    ∃ π : Equiv.Perm (ZMod p),
      s.world.task = relabelTask π ∧
      ((1 / 2 : ℝ) < 1 / (1 + wd)) ∧
      (∀ x : ZMod p × ZMod p, ∀ c : ZMod p, c ≠ relabelTarget π x →
        spectralPred (fourierFeatureMap π)
          (spectralGDTrajectory (fourierFeatureMap π)
            (fun x c' => if c' = relabelTarget π x then 1 else 0) η wd (fun _ _ => 0) t) x c <
        spectralPred (fourierFeatureMap π)
          (spectralGDTrajectory (fourierFeatureMap π)
            (fun x c' => if c' = relabelTarget π x then 1 else 0) η wd (fun _ _ => 0) t) x
          (relabelTarget π x))
  family := .optimization
  signature := ⟨.optimization, .valueBound, .existential, .exact⟩
  proved := by
    intro s hs
    obtain ⟨π, htask, _⟩ := hs.2
    have hgold := wd_goldilocks_zero_error_task1_task2 (q := p) π π (1 : Equiv.Perm (ZMod p))
      hwd0 hwd1 hη0 hη_lt t ht
    exact ⟨π, htask, hgold.1, hgold.2.2.1⟩

/-- **Theorem Family (Goldilocks Weight-Decay Window on Task 1 over `exactRegion`)**. -/
def wdGoldilocksTask1ExactFamily (O Θ U : Type*) [MeasurableSpace U] (n : ℕ)
    {η wd : ℝ} (hwd0 : 0 < wd) (hwd1 : wd < 1) (hη0 : 0 < η) (hη_lt : η * (1 + wd) < 1)
    (t : ℕ) (ht : Real.log 2 / (η * (1 + wd)) < (t : ℝ)) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod p) O Θ U n) where
  region := exactRegion p O Θ U n
  conclusion := (wdGoldilocksTask1Family (p := p) O Θ U n hwd0 hwd1 hη0 hη_lt t ht).conclusion
  family := .optimization
  signature := ⟨.optimization, .valueBound, .existential, .exact⟩
  proved := fun s hs =>
    (wdGoldilocksTask1Family (p := p) O Θ U n hwd0 hwd1 hη0 hη_lt t ht).proved s
      (exactRegion_subset_relabelRegion p O Θ U n hs)

/-- **Kernel-checked Dominance**: `relabelRegion` Goldilocks weight-decay zero-error guarantee
dominates its `exactRegion` (`π = 1`) specialization. -/
theorem wdGoldilocksTask1_dominates_exactAdd (O Θ U : Type*) [MeasurableSpace U] (n : ℕ)
    {η wd : ℝ} (hwd0 : 0 < wd) (hwd1 : wd < 1) (hη0 : 0 < η) (hη_lt : η * (1 + wd) < 1)
    (t : ℕ) (ht : Real.log 2 / (η * (1 + wd)) < (t : ℝ)) :
    Dominates
      (wdGoldilocksTask1Family (p := p) O Θ U n hwd0 hwd1 hη0 hη_lt t ht).toClaimSpec
      (wdGoldilocksTask1ExactFamily (p := p) O Θ U n hwd0 hwd1 hη0 hη_lt t ht).toClaimSpec :=
  ⟨exactRegion_subset_relabelRegion p O Θ U n, fun _ _ h => h⟩

/-- **Theorem Family (Task-1 Finite-Sample Empirical Ridge GD + Stability + Excess-Risk
Decomposition over `relabelRegion`)**. -/
def finiteSampleGDTask1Family (hn : 1 ≤ n) (O Θ U : Type*) [MeasurableSpace U]
    {wd η : ℝ} (hwd : 0 < wd) (hη0 : 0 < η) (hη_le : η ≤ 1 / ((p : ℝ) + wd)) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod p) O Θ U n) where
  region := relabelRegion p O Θ U n
  conclusion := fun s =>
    ∃ π : Equiv.Perm (ZMod p),
      s.world.task = relabelTask π ∧
      ∀ (S S' : Fin n → (ZMod p × ZMod p) × (ZMod p → ℝ)) (i₀ : Fin n),
        (∀ i : Fin n, i ≠ i₀ → S i = S' i) →
        (∀ i : Fin n, ∑ c : ZMod p, ((S i).2 c) ^ 2 ≤ 1) →
        (∀ i : Fin n, ∑ c : ZMod p, ((S' i).2 c) ^ 2 ≤ 1) →
        ∀ (W₀ W_S W_S' : ZMod p → Fin (2 * p) → ℝ),
          (∀ c j, empRidgeGrad (fourierFeatureMap π) wd S W_S c j = 0) →
          (∀ c j, empRidgeGrad (fourierFeatureMap π) wd S' W_S' c j = 0) →
          (∀ t : ℕ,
            frobNormSq (fun c j =>
              empRidgeGDTrajectory (fourierFeatureMap π) η wd S W₀ t c j - W_S c j) ≤
            (1 - η * wd) ^ t * frobNormSq (fun c j => W₀ c j - W_S c j)) ∧
          (Real.sqrt (frobNormSq (fun c j => W_S c j - W_S' c j)) ≤
            (2 * Real.sqrt (p : ℝ) * (1 + Real.sqrt (p : ℝ) / Real.sqrt wd)) / ((n : ℝ) * wd))
  family := .generalization
  signature := ⟨.populationRisk, .valueBound, .existential, .upper⟩
  proved := by
    intro s hs
    obtain ⟨π, htask, _⟩ := hs.2
    refine ⟨π, htask, fun S S' i₀ hdiff hSy hS'y W₀ W_S W_S' hopt hopt' => ?_⟩
    have h := finiteSample_gd_endToEnd_task1 hn π hwd hη0 hη_le S S' i₀ hdiff hSy hS'y
      W₀ W_S W_S' hopt hopt'
    exact ⟨h.1, h.2.1⟩

/-- **Theorem Family (Task-1 Lazy-NTK Average MSE Floor over `relabelRegion`)**. -/
def ntkAdditiveMSEFloorTask1Family (hp2 : 2 ≤ p) (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod p) O Θ U n) where
  region := relabelRegion p O Θ U n
  conclusion := fun s =>
    ∃ π : Equiv.Perm (ZMod p),
      s.world.task = relabelTask π ∧
      ∀ u v : ZMod p → ZMod p → ℝ,
        ((p : ℝ) - 1) / (p : ℝ) ≤
          (1 / (p : ℝ) ^ 2) * ∑ a : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p,
            (u c a + v c b - oneHot (relabelTarget π (a, b)) c) ^ 2
  family := .limits
  signature := ⟨.approximation, .valueBound, .existential, .lower⟩
  proved := by
    intro s hs
    obtain ⟨π, htask, _⟩ := hs.2
    refine ⟨π, htask, fun u v => ?_⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
    have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
    have hsum := (ntk_additive_cannot_fit_modAdd hp2 π u v).1
    have hmul := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 1 / (p : ℝ) ^ 2 by positivity)
    calc ((p : ℝ) - 1) / (p : ℝ)
        = (1 / (p : ℝ) ^ 2) * ((p : ℝ) * ((p : ℝ) - 1)) := by field_simp [hp_ne]
      _ ≤ (1 / (p : ℝ) ^ 2) * ∑ a : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p,
            (u c a + v c b - oneHot (relabelTarget π (a, b)) c) ^ 2 := hmul

/-- **Kernel-checked Dominance**: the unnormalized sum-of-squares Task-1 NTK additive failure
family (`Dynamics.ntkAdditiveFailureTask1Family`) directly implies the normalized average MSE
floor (`ntkAdditiveMSEFloorTask1Family`) over `relabelRegion`. -/
theorem ntkAdditiveFailureTask1_dominates_avgMSEFloor (hp2 : 2 ≤ p)
    (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    Dominates
      (ntkAdditiveFailureTask1Family (p := p) hp2 O Θ U n).toClaimSpec
      (ntkAdditiveMSEFloorTask1Family (p := p) hp2 O Θ U n).toClaimSpec := by
  refine ⟨fun _ hs => hs, fun _ _ ⟨π, htask, hsum⟩ => ⟨π, htask, fun u v => ?_⟩⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
  have hmul := mul_le_mul_of_nonneg_left (hsum u v) (show 0 ≤ 1 / (p : ℝ) ^ 2 by positivity)
  calc ((p : ℝ) - 1) / (p : ℝ)
      = (1 / (p : ℝ) ^ 2) * ((p : ℝ) * ((p : ℝ) - 1)) := by field_simp [hp_ne]
    _ ≤ (1 / (p : ℝ) ^ 2) * ∑ a : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p,
          (u c a + v c b - oneHot (relabelTarget π (a, b)) c) ^ 2 := hmul

end TheoremFamilies

end OpenTheory.Theorems.Instances.ModArith.PredictiveDynamics
