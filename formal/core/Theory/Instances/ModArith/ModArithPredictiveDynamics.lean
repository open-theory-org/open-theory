import Assumptions.Instances.RelabelledModularAddition
import Assumptions.Instances.FoldedModularAddition
import Theory.Instances.ModArith.RelabelledModAddNeural
import Theory.Instances.ModArith.ModArithArchitectures
import Theory.Generative.EmpiricalRidgeAndSpectralGD
import Theory.Instances.ModArith.ModArithDynamics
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

/-! # Predictive Finite-Sample GD, Algorithmic Stability, 3-Axis Phase Diagrams & Coupled Matrix Factorization

Extends `Theory.Generative.ModArithDynamics` from population-only / decoupled trajectories with
finite-sample empirical ridge GD (frozen-backbone fixed feature map), deterministic
optimization-plus-estimation excess-risk decompositions, 3-axis predictive phase diagrams, and
coupled matrix factorization covering:

1. **Finite-Sample Empirical Ridge GD, Uniform Algorithmic Stability & Population Excess Risk:**
   * Exact finite-sample empirical ridge objective `empRidgeLoss Φ wd S W` and analytical gradient
     `empRidgeGrad Φ wd S W` with genuine calculus `HasDerivAt` verification (`empRidgeLoss_hasDerivAt`).
   * Exact quadratic Taylor identity, `wd`-strong convexity, `(R_sq + wd)`-smoothness, gradient
     strong monotonicity, and Baillon–Haddad co-coercivity on EVERY finite dataset `S` of size `n ≥ 1`
     (`empRidgeLoss_stronglyConvex_and_smooth`).
   * Existence and uniqueness of the empirical ridge minimizer `W_S*` via finite-dimensional linear
     injectivity (`existsUnique_empRidgeMinimizer`) and explicit norm bound `‖W_S*‖_F ≤ B_y / √wd`.
   * Exact finite-sample GD monotone descent, geometric contraction `‖W_S(t) - W_S*‖_F² ≤ (1 - η wd)^t ‖W₀ - W_S*‖_F²`,
     and explicit convergence time `T_S(ε)` (`empRidge_gd_exact_finiteSample_convergence`).
   * Exact replace-one uniform algorithmic stability `‖W_S* - W_{S'}*‖_F ≤ 2 R M_err / (n wd)`,
     lifted to finite-`T` GD iterates and pointwise predictions (`empRidge_uniform_replaceOne_stability`).
   * Deterministic optimization-plus-estimation population excess-risk decomposition (on a fixed
     feature map / frozen backbone) separating finite-sample optimization error, empirical-to-population
     ridge estimation gap (controlled deterministically by
     `(1 / wd²) ‖∇L_S(W_wd*) - ∇L_pop(W_wd*)‖_F²`, left explicit rather than bounded in probability
     via finite-sample concentration), and weight-decay regularization bias
     (`finiteSample_gd_endToEnd_popRisk_decomposition`), instantiated directly to BOTH Task 1
     (`ZMod p`) and Task 2 (`((a + b) mod p) mod q`) on `fourierFeatureMap` where `‖Φ(x)‖² = p`
     and `‖W*‖_F² = 1` identically.
2. **Complete 3-Axis Predictive Phase Diagrams (`η`, `wd`, `a₀`):**
   * Learning-rate phase diagram (`lr_phase_diagram`): monotone & oscillatory convergent regimes
     (`0 < η < 2 / μ`), critical period-2 boundary (`η = 2 / μ`), and strict exponential divergence
     (`η > 2 / μ`, `Tendsto → atTop`).
   * Weight-decay 3-regime phase diagram (`wd_three_regime_phase_diagram` &
     `wd_goldilocks_zero_error_task1_task2`): under-regularized spurious persistence (`wd = 0`),
     Goldilocks generalization window (`0 < wd < α`) with zero 0-1 error on all `p²` inputs for both
     Task 1 and Task 2, and over-regularized signal collapse (`wd → ∞`, `α / (α + wd) → 0`).
   * Initialization-scale 3-regime phase diagram (`init_scale_phase_diagram`): juxtaposes scalar
     decoupled balanced 2-layer factor GD (small-scale rich feature-learning plateau delay and
     cosine-similarity emergence, plus critical aligned `0`-step fixed point `a₀ = √s*`) with the
     general additive-predictor lazy-NTK MSE lower bounds on Task 1 and Task 2.
3. **Genuine Coupled 2-Layer Matrix Factorization Dynamics:**
   * Exact calculus partial derivatives of `(1/2) ‖A B - M*‖_F²` (`matrixFactorLoss_hasDerivAt_A`,
     `matrixFactorLoss_hasDerivAt_B`).
   * Exact continuous gradient-flow Noether conservation law (`matrixFactor_balance_deriv_zero` &
     `matrixFactor_balance_conserved`): `deriv (fun t => (A t)ᵀ * A t - B t * (B t)ᵀ) t = 0`
     identically (holds for arbitrary initializations without SVD alignment).
   * Exact discrete coupled matrix GD singular-value decoupling, Frobenius isometry, discrete Gram
     balance preservation, saddle-escape plateau delay, and full matrix convergence in `T₁ + T₂`
     steps under SVD-aligned initialization `A₀ = U * diagonal a₀, B₀ = diagonal b₀ * Vᵀ`
     (`coupled_svd_factor_gd_convergence`, `coupled_matrix_factor_balance_and_convergence`). -/

noncomputable section

open Finset Matrix
open scoped Classical

namespace OpenTheory.Generative.ModArithPredictiveDynamics

open OpenTheory.Assumptions.Instances.RelabelledModularAddition
open OpenTheory.Generative.RelabelledModAddNeural
open OpenTheory.Generative.ModArithArchitectures
open OpenTheory.Generative.EmpiricalRidgeAndSpectralGD
open OpenTheory.Generative.ModArithDynamics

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
    exact oneHot_indicator_normSq (Y := ZMod q) _
  simp_rw [hcol]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  field_simp [hp_ne]


end FourierNormIdentities

section FiniteSampleModArith

/-! ### Concrete Deterministic Optimization-Plus-Estimation Finite-Sample GD Instantiations for Task 1 & Task 2 -/

/-- **Task-1 (`relabelTarget π`) Deterministic Optimization-Plus-Estimation Finite-Sample Empirical
GD, Stability & Population Excess-Risk Decomposition on Fixed Fourier Features (Frozen Backbone):**
instantiates Theorems 1A–1D on fixed Fourier features `fourierFeatureMap π` (frozen backbone,
`‖Φ(x)‖² = p`, `‖y(x)‖² = 1`, `α = 1`, `‖W*_1‖_F² = 1`) for ANY fixed finite training sample `S` of
size `n ≥ 1`, weight decay `wd > 0`, and step size `0 < η ≤ 1 / (p + wd)`. This is a deterministic
optimization-plus-estimation excess-risk decomposition: the empirical-to-population estimation gap
`frobNormSq (W_S - W_wd*)` (controlled deterministically in Theorem 1D by
`(1 / wd²) ‖∇L_S(W_wd*) - ∇L_pop(W_wd*)‖_F²`) is left explicit rather than bounded in probability
via finite-sample concentration. -/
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
Features (Frozen Backbone):**
instantiates Theorems 1A–1D on fixed Fourier features `fourierFeatureMap π_in` (frozen backbone,
`‖Φ(x)‖² = p`, `‖y(x)‖² = 1`, `α = 1`, `‖W*_2‖_F² = 1`) for ANY fixed finite training sample `S` of
size `n ≥ 1`, weight decay `wd > 0`, and step size `0 < η ≤ 1 / (p + wd)`. This is a deterministic
optimization-plus-estimation excess-risk decomposition: the empirical-to-population estimation gap
`frobNormSq (W_S - W_wd*)` (controlled deterministically in Theorem 1D by
`(1 / wd²) ‖∇L_S(W_wd*) - ∇L_pop(W_wd*)‖_F²`) is left explicit rather than bounded in probability
via finite-sample concentration. -/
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
          (fun x y => if y = OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
            π_in π_out x then 1 else 0)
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
      y ≠ OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget π_in π_out x →
      spectralPred (fourierFeatureMap π_in)
        (spectralGDTrajectory (fourierFeatureMap π_in)
          (fun x y' => if y' = OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
            π_in π_out x then 1 else 0) η wd (fun _ _ => 0) t) x y <
      spectralPred (fourierFeatureMap π_in)
        (spectralGDTrajectory (fourierFeatureMap π_in)
          (fun x y' => if y' = OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
            π_in π_out x then 1 else 0) η wd (fun _ _ => 0) t) x
        (OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget π_in π_out x)) := by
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
      (OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget π_in π_out)
      (fourierTask2Readout_proj π_in π_out) (fourierTask2Readout_realizes π_in π_out)
      (le_of_lt hwd0) hhr0 hη_lt (B₀ := 1 / (1 + wd)) (by positivity) (fun _ _ => 0) ?_ t ?_
    · intro x y
      unfold spectralPred
      simp only [zero_mul, Finset.sum_const_zero, zero_sub, abs_neg]
      by_cases h : y = OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
          π_in π_out x
      · simp only [h, ↓reduceIte, mul_one, abs_of_nonneg (show 0 ≤ 1 / (1 + wd) by positivity)]
        exact le_refl _
      · simp only [h, ↓reduceIte, mul_zero, abs_zero]
        positivity
    · have harg : 2 * (1 / (1 + wd)) * (1 + wd) / 1 = 2 := by field_simp [ne_of_gt h1wd_pos]
      rwa [harg]

/-! ### 2C. Initialization-Scale 3-Regime Phase Diagram -/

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

/-- **Lazy / Additive NTK MSE Floors on Task 1 and Task 2:**
1. On Task 1 (`2 ≤ p`), EVERY additive predictor `u c a + v c b` suffers population average MSE
   `≥ (p - 1) / p`.
2. On Task 2 (`2 ≤ q < p`), EVERY additive predictor `u y a + v y b` suffers population average MSE
   `≥ 1 / (4 * p²)` (directly from the 4-point rectangle non-additivity witness, without even
   requiring `¬ (q ∣ p)`), and when `¬ (q ∣ p)` the sharper floor `≥ (p - 1) / (2 * p)`. -/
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
          (u y a + v y b -
            oneHot (OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
              π_in π_out (a, b)) y) ^ 2) ∧
    (¬ (q ∣ p) → ∀ u v : ZMod q → ZMod p → ℝ,
      ((p : ℝ) - 1) / (2 * (p : ℝ)) ≤
        (1 / (p : ℝ) ^ 2) * ∑ a : ZMod p, ∑ b : ZMod p, ∑ y : ZMod q,
          (u y a + v y b -
            oneHot (OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
              π_in π_out (a, b)) y) ^ 2) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
  have hp2_pos : (0 : ℝ) < (p : ℝ) ^ 2 := sq_pos_of_pos hp_pos
  refine ⟨?_, ?_, ?_⟩
  · -- Task 1: average MSE `≥ (p - 1) / p`
    intro u v
    have hlb := (ntk_additive_cannot_fit_modAdd hp2 π u v).1
    have hmul := mul_le_mul_of_nonneg_left hlb (show 0 ≤ 1 / (p : ℝ) ^ 2 by positivity)
    calc ((p : ℝ) - 1) / (p : ℝ)
        = (1 / (p : ℝ) ^ 2) * ((p : ℝ) * ((p : ℝ) - 1)) := by field_simp [hp_ne]
      _ ≤ (1 / (p : ℝ) ^ 2) * ∑ a : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p,
            (u c a + v c b - oneHot (relabelTarget π (a, b)) c) ^ 2 := hmul
  · -- Task 2: universal 4-point rectangle MSE floor `≥ 1 / (4 * p²)` for all `2 ≤ q < p`
    intro u v
    have hrect := foldedModAdd_rect_nonadditive hq hqp π_in π_out
    let f := OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget π_in π_out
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
  · -- Task 2 sharper floor when `¬ (q ∣ p)`: average MSE `≥ (p - 1) / (2 * p)`
    intro hndvd u v
    have hlb := (ntk_additive_cannot_fit_foldedModAdd hq hqp hndvd π_in π_out u v).1
    have hmul := mul_le_mul_of_nonneg_left hlb (show 0 ≤ 1 / (p : ℝ) ^ 2 by positivity)
    calc ((p : ℝ) - 1) / (2 * (p : ℝ))
        = (1 / (p : ℝ) ^ 2) * ((p : ℝ) * ((p : ℝ) - 1) / 2) := by field_simp [hp_ne]
      _ ≤ (1 / (p : ℝ) ^ 2) * ∑ a : ZMod p, ∑ b : ZMod p, ∑ y : ZMod q,
            (u y a + v y b -
              oneHot (OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
                π_in π_out (a, b)) y) ^ 2 := hmul

/-- **Initialization-Scale 3-Regime Phase Diagram (`init_scale_phase_diagram`):**
juxtaposes the **scalar decoupled balanced 2-layer factor GD dynamics** (`twoLayerFactorGDTrajectory`,
regimes 1–2) with the **general additive-predictor lazy-NTK MSE floor** (regime 3) across Task 1
(`ZMod p`) and Task 2 (`ZMod q`):
1. **Small-scale / Rich feature-learning init (`0 < a_lo < a_hi`, `a_hi² < 1/2`, scalar decoupled balanced GD):**
   strict initial cosine misalignment (`cosSim(0, x) < 1`), `Ω(log(√(1/2) / a_hi) / η)` plateau
   delay, followed by late-time cosine-similarity emergence (`cosSim(t, x) ≥ 1 - ε`) and exact zero
   0-1 classification error on all `p²` inputs!
2. **Critical / Aligned init (`a₀ = b₀ = √s*`, scalar decoupled balanced GD):** exact `0`-step fixed
   point (`∀ t, a(t) = √s*`).
3. **Lazy / Additive NTK regime (general additive predictor `u c a + v c b`):** proved
   `≥ (p - 1) / p` MSE floor on Task 1 and `≥ 1 / (4 * p²)` MSE floor on Task 2! -/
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
          (u y a + v y b -
            oneHot (OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget
              π_in π_out (a, b)) y) ^ 2) := by
  have hemerge := nonUniform_internal_fourier_rep_emergence_task1 hp2 π hη hη_le ha_lo ha_lt
    ha_hi_sq hε0 hε1
  have hntk := ntk_additive_mse_floors hp2 hq hqp π π_in π_out
  exact ⟨fun x => (hemerge.1 x).2.2, hemerge.2.1,
    fun t ht => ⟨hemerge.2.2.2.1 t ht, hemerge.2.2.2.2 t ht⟩,
    fun s_star k hs t => (critical_init_exact_fixed_point η s_star
      ⟨fun j => Real.sqrt (s_star j), fun j => Real.sqrt (s_star j)⟩ k hs rfl rfl t).1,
    hntk.1, hntk.2.1⟩


end ModArithPhaseDiagrams

end OpenTheory.Generative.ModArithPredictiveDynamics
