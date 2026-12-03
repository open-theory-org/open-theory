import Assumptions.Instances.RelabelledModularAddition
import Assumptions.Instances.FoldedModularAddition
import Theory.Generative.RelabelledModAddNeural
import Theory.Generative.ModArithArchitectures
import Theory.Generative.ModArithDynamics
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
open OpenTheory.Generative.ModArithDynamics

/-! ## Section 0: Shared Frobenius Geometry, Exponential-Rate & Fourier Norm Helpers -/

section SharedGeometry

variable {X Y J : Type*} [Fintype Y] [Fintype J]

/-- Frobenius inner product on matrix-shaped functions `Y → J → ℝ`. -/
def frobInner (A B : Y → J → ℝ) : ℝ :=
  ∑ y : Y, ∑ j : J, A y j * B y j

/-- Squared Frobenius norm on matrix-shaped functions `Y → J → ℝ`. -/
def frobNormSq (A : Y → J → ℝ) : ℝ :=
  ∑ y : Y, ∑ j : J, (A y j) ^ 2

theorem frobNormSq_nonneg (A : Y → J → ℝ) : 0 ≤ frobNormSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem frobNormSq_eq_zero_iff (A : Y → J → ℝ) : frobNormSq A = 0 ↔ A = 0 := by
  constructor
  · intro h
    funext y j
    have hy := (Finset.sum_eq_zero_iff_of_nonneg (fun y' _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp h y (Finset.mem_univ y)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ => sq_nonneg (A y j'))).mp hy
      j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hj
  · rintro rfl
    unfold frobNormSq
    simp

theorem frobInner_self (A : Y → J → ℝ) : frobInner A A = frobNormSq A := by
  unfold frobInner frobNormSq
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun j _ => (sq (A y j)).symm

theorem frobInner_comm (A B : Y → J → ℝ) : frobInner A B = frobInner B A := by
  unfold frobInner
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem frobNormSq_sub_eq (A B : Y → J → ℝ) :
    frobNormSq (fun y j => A y j - B y j) =
      frobNormSq A - 2 * frobInner A B + frobNormSq B := by
  unfold frobNormSq frobInner
  have hpt : ∀ y : Y, ∀ j : J, (A y j - B y j) ^ 2 =
      (A y j) ^ 2 - 2 * (A y j * B y j) + (B y j) ^ 2 := fun y j => by ring
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

theorem frobNormSq_add_eq (A B : Y → J → ℝ) :
    frobNormSq (fun y j => A y j + B y j) =
      frobNormSq A + 2 * frobInner A B + frobNormSq B := by
  unfold frobNormSq frobInner
  have hpt : ∀ y : Y, ∀ j : J, (A y j + B y j) ^ 2 =
      (A y j) ^ 2 + 2 * (A y j * B y j) + (B y j) ^ 2 := fun y j => by ring
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]

theorem frobNormSq_smul (c : ℝ) (A : Y → J → ℝ) :
    frobNormSq (fun y j => c * A y j) = c ^ 2 * frobNormSq A := by
  unfold frobNormSq
  simp_rw [mul_pow, ← Finset.mul_sum]

theorem frobInner_smul_left (c : ℝ) (A B : Y → J → ℝ) :
    frobInner (fun y j => c * A y j) B = c * frobInner A B := by
  unfold frobInner
  simp_rw [mul_assoc, ← Finset.mul_sum]

theorem frobInner_smul_right (c : ℝ) (A B : Y → J → ℝ) :
    frobInner A (fun y j => c * B y j) = c * frobInner A B := by
  rw [frobInner_comm, frobInner_smul_left, frobInner_comm]

theorem frobInner_sub_left (A B C : Y → J → ℝ) :
    frobInner (fun y j => A y j - B y j) C = frobInner A C - frobInner B C := by
  unfold frobInner
  simp_rw [sub_mul, Finset.sum_sub_distrib]

theorem frobInner_sub_right (A B C : Y → J → ℝ) :
    frobInner A (fun y j => B y j - C y j) = frobInner A B - frobInner A C := by
  rw [frobInner_comm, frobInner_sub_left, frobInner_comm B A, frobInner_comm C A]

/-- Cauchy–Schwarz inequality for Frobenius inner product on `Y → J → ℝ`. -/
theorem frobInner_sq_le (A B : Y → J → ℝ) :
    (frobInner A B) ^ 2 ≤ frobNormSq A * frobNormSq B := by
  unfold frobInner frobNormSq
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : Y × J => A p.1 p.2)
    (fun p : Y × J => B p.1 p.2)

theorem abs_frobInner_le (A B : Y → J → ℝ) :
    |frobInner A B| ≤ Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq B) := by
  have hsq : |frobInner A B| ^ 2 ≤ (Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq B)) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt (frobNormSq_nonneg A), Real.sq_sqrt (frobNormSq_nonneg B)]
    exact frobInner_sq_le A B
  have hrhs_nn : 0 ≤ Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq B) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith [abs_nonneg (frobInner A B)]

theorem frobInner_le_sqrt_mul_sqrt (A B : Y → J → ℝ) :
    frobInner A B ≤ Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq B) :=
  le_trans (le_abs_self _) (abs_frobInner_le A B)

/-- Triangle inequality for the Frobenius norm `Real.sqrt (frobNormSq ·)`. -/
theorem sqrt_frobNormSq_add_le (A B : Y → J → ℝ) :
    Real.sqrt (frobNormSq (fun y j => A y j + B y j)) ≤
      Real.sqrt (frobNormSq A) + Real.sqrt (frobNormSq B) := by
  have hnn : 0 ≤ Real.sqrt (frobNormSq A) + Real.sqrt (frobNormSq B) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [← Real.sqrt_sq hnn]
  refine Real.sqrt_le_sqrt ?_
  rw [frobNormSq_add_eq, add_sq, Real.sq_sqrt (frobNormSq_nonneg A),
    Real.sq_sqrt (frobNormSq_nonneg B)]
  have hcs := frobInner_le_sqrt_mul_sqrt A B
  linarith

theorem sqrt_frobNormSq_sub_le (A B : Y → J → ℝ) :
    Real.sqrt (frobNormSq (fun y j => A y j - B y j)) ≤
      Real.sqrt (frobNormSq A) + Real.sqrt (frobNormSq B) := by
  have hneg : frobNormSq (fun y j => -B y j) = frobNormSq B := by
    unfold frobNormSq; simp
  have hsub : (fun y j => A y j - B y j) = (fun y j => A y j + (-B y j)) := by
    funext y j; ring
  rw [hsub]
  simpa [hneg] using sqrt_frobNormSq_add_le A (fun y j => -B y j)

theorem sqrt_frobNormSq_triangle (A B C : Y → J → ℝ) :
    Real.sqrt (frobNormSq (fun y j => A y j - C y j)) ≤
      Real.sqrt (frobNormSq (fun y j => A y j - B y j)) +
      Real.sqrt (frobNormSq (fun y j => B y j - C y j)) := by
  have hsplit : (fun y j => A y j - C y j) =
      fun y j => (A y j - B y j) + (B y j - C y j) := by
    funext y j; ring
  rw [hsplit]
  exact sqrt_frobNormSq_add_le (fun y j => A y j - B y j) (fun y j => B y j - C y j)

theorem frobNormSq_outer (u : Y → ℝ) (v : J → ℝ) :
    frobNormSq (fun y j => u y * v j) = (∑ y : Y, (u y) ^ 2) * (∑ j : J, (v j) ^ 2) := by
  unfold frobNormSq
  simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]

/-- Pointwise prediction squared-norm bound via Cauchy–Schwarz:
`∑ c, ⟨W c, Φ x⟩² ≤ R_sq * ‖W‖_F²` whenever `‖Φ x‖² ≤ R_sq`. -/
theorem spectralPred_sq_sum_le (Φ : X → J → ℝ) (W : Y → J → ℝ) (x : X) {R_sq : ℝ}
    (hΦ : ∑ j : J, (Φ x j) ^ 2 ≤ R_sq) :
    ∑ c : Y, (spectralPred Φ W x c) ^ 2 ≤ R_sq * frobNormSq W := by
  unfold spectralPred frobNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset J) (fun j => W c j) (fun j => Φ x j)
  have hnn : 0 ≤ ∑ j : J, (W c j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc (∑ j : J, W c j * Φ x j) ^ 2
      ≤ (∑ j : J, (W c j) ^ 2) * (∑ j : J, (Φ x j) ^ 2) := hcs
    _ ≤ (∑ j : J, (W c j) ^ 2) * R_sq := mul_le_mul_of_nonneg_left hΦ hnn
    _ = R_sq * ∑ j : J, (W c j) ^ 2 := mul_comm _ _

/-- Single-coordinate prediction error bound:
`|⟨W c, Φ x⟩| ≤ √R_sq * √(‖W‖_F²)`. -/
theorem abs_spectralPred_le (Φ : X → J → ℝ) (W : Y → J → ℝ) (x : X) (c : Y) {R_sq : ℝ}
    (hR : 0 ≤ R_sq) (hΦ : ∑ j : J, (Φ x j) ^ 2 ≤ R_sq) :
    |spectralPred Φ W x c| ≤ Real.sqrt R_sq * Real.sqrt (frobNormSq W) := by
  have hterm : (spectralPred Φ W x c) ^ 2 ≤ ∑ c' : Y, (spectralPred Φ W x c') ^ 2 :=
    Finset.single_le_sum (fun c' _ => sq_nonneg (spectralPred Φ W x c')) (Finset.mem_univ c)
  have hsq : |spectralPred Φ W x c| ^ 2 ≤ (Real.sqrt R_sq * Real.sqrt (frobNormSq W)) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt hR, Real.sq_sqrt (frobNormSq_nonneg W)]
    exact le_trans hterm (spectralPred_sq_sum_le Φ W x hΦ)
  have hrhs_nn : 0 ≤ Real.sqrt R_sq * Real.sqrt (frobNormSq W) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith [abs_nonneg (spectralPred Φ W x c)]

/-- Three-term squared Frobenius triangle inequality:
`‖A + B + C‖_F² ≤ 3 * (‖A‖_F² + ‖B‖_F² + ‖C‖_F²)`. -/
theorem frobNormSq_three_add_le (A B C : Y → J → ℝ) :
    frobNormSq (fun y j => A y j + B y j + C y j) ≤
      3 * (frobNormSq A + frobNormSq B + frobNormSq C) := by
  unfold frobNormSq
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 : 0 ≤ (A y j - B y j) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (B y j - C y j) ^ 2 := sq_nonneg _
  have h3 : 0 ≤ (C y j - A y j) ^ 2 := sq_nonneg _
  nlinarith

/-- Exponential decay helper valid on the full closed interval `0 < r ≤ 1`:
`t ≥ log(R₀ / δ) / r` implies `(1 - r)^t * R₀ ≤ δ`. -/
private theorem one_sub_pow_mul_le_of_log_le {r R₀ δ : ℝ} {t : ℕ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hR : 0 ≤ R₀) (hδ : 0 < δ)
    (ht : Real.log (R₀ / δ) / r ≤ (t : ℝ)) :
    (1 - r) ^ t * R₀ ≤ δ := by
  by_cases hR0 : R₀ = 0
  · rw [hR0, mul_zero]; exact le_of_lt hδ
  · have hRpos : 0 < R₀ := lt_of_le_of_ne hR (Ne.symm hR0)
    have h1mr_nn : 0 ≤ 1 - r := by linarith
    have h1mr_exp : 1 - r ≤ Real.exp (-r) := by
      linarith [Real.add_one_le_exp (-r)]
    have hpow : (1 - r) ^ t ≤ Real.exp (-(r * (t : ℝ))) := by
      calc (1 - r) ^ t
          ≤ (Real.exp (-r)) ^ t := pow_le_pow_left₀ h1mr_nn h1mr_exp t
        _ = Real.exp ((t : ℝ) * (-r)) := (Real.exp_nat_mul (-r) t).symm
        _ = Real.exp (-(r * (t : ℝ))) := by congr 1; ring
    have hrt : Real.log (R₀ / δ) ≤ r * (t : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left ht (le_of_lt hr0)
      rwa [mul_div_cancel₀ _ (ne_of_gt hr0)] at h1
    have hexp_le : Real.exp (-(r * (t : ℝ))) ≤ δ / R₀ := by
      calc Real.exp (-(r * (t : ℝ)))
          ≤ Real.exp (-Real.log (R₀ / δ)) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (Real.log (δ / R₀)) := by
            congr 1
            rw [Real.log_div (ne_of_gt hRpos) (ne_of_gt hδ),
              Real.log_div (ne_of_gt hδ) (ne_of_gt hRpos)]
            ring
        _ = δ / R₀ := Real.exp_log (div_pos hδ hRpos)
    calc (1 - r) ^ t * R₀
        ≤ Real.exp (-(r * (t : ℝ))) * R₀ := mul_le_mul_of_nonneg_right hpow (le_of_lt hRpos)
      _ ≤ (δ / R₀) * R₀ := mul_le_mul_of_nonneg_right hexp_le (le_of_lt hRpos)
      _ = δ := div_mul_cancel₀ δ (ne_of_gt hRpos)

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

/-- Exact squared norm of any one-hot vector over a finite label set `Y`: identically `1`. -/
theorem oneHot_indicator_normSq {Y : Type*} [Fintype Y] [DecidableEq Y] (y : Y) :
    ∑ c : Y, (if c = y then (1 : ℝ) else 0) ^ 2 = 1 := by
  have hpt : ∀ c : Y, (if c = y then (1 : ℝ) else 0) ^ 2 = if c = y then 1 else 0 := by
    intro c; split_ifs <;> norm_num
  simp_rw [hpt]
  simp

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

end SharedGeometry

/-! ## Section 1: Finite-Sample Empirical Ridge GD, Uniform Algorithmic Stability & Population Risk -/

section FiniteSampleRidgeGD

variable {X Y J : Type*} [Fintype Y] [Fintype J]

/-- Exact finite-sample empirical `L₂`-regularized squared loss on dataset
`S : Fin n → X × (Y → ℝ)` with feature map `Φ : X → J → ℝ` and weight decay `wd`. -/
def empRidgeLoss {n : ℕ} (Φ : X → J → ℝ) (wd : ℝ)
    (S : Fin n → X × (Y → ℝ)) (W : Y → J → ℝ) : ℝ :=
  (1 / (2 * (n : ℝ))) *
    (∑ i : Fin n, ∑ c : Y, (spectralPred Φ W (S i).1 c - (S i).2 c) ^ 2) +
  (wd / 2) * frobNormSq W

/-- Exact analytical gradient of `empRidgeLoss Φ wd S` with respect to readout `W`. -/
def empRidgeGrad {n : ℕ} (Φ : X → J → ℝ) (wd : ℝ)
    (S : Fin n → X × (Y → ℝ)) (W : Y → J → ℝ) (c : Y) (j : J) : ℝ :=
  (1 / (n : ℝ)) * (∑ i : Fin n, (spectralPred Φ W (S i).1 c - (S i).2 c) * Φ (S i).1 j) +
    wd * W c j

/-- One finite-sample empirical gradient-descent step on `empRidgeLoss Φ wd S`. -/
def empRidgeGDStep {n : ℕ} (Φ : X → J → ℝ) (η wd : ℝ)
    (S : Fin n → X × (Y → ℝ)) (W : Y → J → ℝ) : Y → J → ℝ :=
  fun c j => W c j - η * empRidgeGrad Φ wd S W c j

/-- `t`-step finite-sample empirical GD trajectory from initialization `W₀`. -/
def empRidgeGDTrajectory {n : ℕ} (Φ : X → J → ℝ) (η wd : ℝ)
    (S : Fin n → X × (Y → ℝ)) (W₀ : Y → J → ℝ) : ℕ → (Y → J → ℝ)
  | 0 => W₀
  | t + 1 => empRidgeGDStep Φ η wd S (empRidgeGDTrajectory Φ η wd S W₀ t)

/-- Unregularized population squared risk over a finite input space `X`. -/
def popSqRisk [Fintype X] (Φ : X → J → ℝ) (T : X → Y → ℝ) (W : Y → J → ℝ) : ℝ :=
  (1 / (2 * (Fintype.card X : ℝ))) * ∑ x : X, ∑ y : Y, (spectralPred Φ W x y - T x y) ^ 2

/-- **Genuine Calculus Verification of `empRidgeGrad`:** for every coordinate `(c₀, j₀)`,
`empRidgeGrad Φ wd S W c₀ j₀` is the exact real derivative of `empRidgeLoss Φ wd S` with
respect to `W c₀ j₀`. -/
theorem empRidgeLoss_hasDerivAt {n : ℕ} (Φ : X → J → ℝ) (wd : ℝ)
    (S : Fin n → X × (Y → ℝ)) (W : Y → J → ℝ) (c₀ : Y) (j₀ : J) :
    HasDerivAt
      (fun t : ℝ => empRidgeLoss Φ wd S (fun c j => if c = c₀ ∧ j = j₀ then t else W c j))
      (empRidgeGrad Φ wd S W c₀ j₀)
      (W c₀ j₀) := by
  let W_of : ℝ → Y → J → ℝ := fun t c j => if c = c₀ ∧ j = j₀ then t else W c j
  have hW_eq : W_of (W c₀ j₀) = W := by
    funext c j
    by_cases h : c = c₀ ∧ j = j₀ <;> simp [W_of, h]
  have hpred_deriv : ∀ (x : X) (c : Y),
      HasDerivAt (fun t : ℝ => spectralPred Φ (W_of t) x c)
        (if c = c₀ then Φ x j₀ else 0) (W c₀ j₀) := by
    intro x c
    unfold spectralPred
    have hterm : ∀ j ∈ (Finset.univ : Finset J),
        HasDerivAt (fun t : ℝ => W_of t c j * Φ x j)
          ((if c = c₀ ∧ j = j₀ then (1 : ℝ) else 0) * Φ x j) (W c₀ j₀) := by
      intro j _
      by_cases h : c = c₀ ∧ j = j₀
      · rcases h with ⟨rfl, rfl⟩
        simp only [W_of, and_self, ↓reduceIte, one_mul]
        simpa using (hasDerivAt_id (W c j)).mul_const (Φ x j)
      · simp only [W_of, h, ↓reduceIte, zero_mul]
        exact hasDerivAt_const (W c₀ j₀) (W c j * Φ x j)
    have hsum := HasDerivAt.fun_sum hterm
    have hval : (∑ j : J, (if c = c₀ ∧ j = j₀ then (1 : ℝ) else 0) * Φ x j) =
        if c = c₀ then Φ x j₀ else 0 := by
      by_cases hc : c = c₀ <;> simp [hc]
    rwa [hval] at hsum
  have hdata_deriv :
      HasDerivAt
        (fun t : ℝ => (1 / (2 * (n : ℝ))) *
          ∑ i : Fin n, ∑ c : Y, (spectralPred Φ (W_of t) (S i).1 c - (S i).2 c) ^ 2)
        ((1 / (n : ℝ)) *
          ∑ i : Fin n, (spectralPred Φ W (S i).1 c₀ - (S i).2 c₀) * Φ (S i).1 j₀)
        (W c₀ j₀) := by
    have hinner : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        HasDerivAt (fun t : ℝ => ∑ c : Y, (spectralPred Φ (W_of t) (S i).1 c - (S i).2 c) ^ 2)
          (2 * (spectralPred Φ W (S i).1 c₀ - (S i).2 c₀) * Φ (S i).1 j₀) (W c₀ j₀) := by
      intro i _
      have hcterm : ∀ c ∈ (Finset.univ : Finset Y),
          HasDerivAt (fun t : ℝ => (spectralPred Φ (W_of t) (S i).1 c - (S i).2 c) ^ 2)
            (2 * (spectralPred Φ W (S i).1 c - (S i).2 c) * (if c = c₀ then Φ (S i).1 j₀ else 0))
            (W c₀ j₀) := by
        intro c _
        have hpow := ((hpred_deriv (S i).1 c).sub_const ((S i).2 c)).fun_pow 2
        have hval : spectralPred Φ (W_of (W c₀ j₀)) (S i).1 c = spectralPred Φ W (S i).1 c := by
          rw [hW_eq]
        rw [hval] at hpow
        simpa [Nat.cast_ofNat, pow_one, mul_assoc] using hpow
      have hsum := HasDerivAt.fun_sum hcterm
      have hsimp : (∑ c : Y, 2 * (spectralPred Φ W (S i).1 c - (S i).2 c) *
          (if c = c₀ then Φ (S i).1 j₀ else 0)) =
          2 * (spectralPred Φ W (S i).1 c₀ - (S i).2 c₀) * Φ (S i).1 j₀ := by
        have hpt : ∀ c : Y,
            2 * (spectralPred Φ W (S i).1 c - (S i).2 c) * (if c = c₀ then Φ (S i).1 j₀ else 0) =
              if c = c₀ then 2 * (spectralPred Φ W (S i).1 c₀ - (S i).2 c₀) * Φ (S i).1 j₀
              else 0 := by
          intro c; by_cases hc : c = c₀ <;> simp [hc]
        simp_rw [hpt]
        simp
      rwa [hsimp] at hsum
    have htot := (HasDerivAt.fun_sum hinner).const_mul (1 / (2 * (n : ℝ)))
    have hsimp : (1 / (2 * (n : ℝ))) *
        (∑ i : Fin n, 2 * (spectralPred Φ W (S i).1 c₀ - (S i).2 c₀) * Φ (S i).1 j₀) =
        (1 / (n : ℝ)) * ∑ i : Fin n, (spectralPred Φ W (S i).1 c₀ - (S i).2 c₀) * Φ (S i).1 j₀ := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rwa [hsimp] at htot
  have hreg_deriv :
      HasDerivAt
        (fun t : ℝ => (wd / 2) * frobNormSq (W_of t))
        (wd * W c₀ j₀) (W c₀ j₀) := by
    unfold frobNormSq
    have hc : ∀ c ∈ (Finset.univ : Finset Y),
        HasDerivAt (fun t : ℝ => ∑ j : J, (W_of t c j) ^ 2)
          (if c = c₀ then 2 * W c₀ j₀ else 0) (W c₀ j₀) := by
      intro c _
      have hj : ∀ j ∈ (Finset.univ : Finset J),
          HasDerivAt (fun t : ℝ => (W_of t c j) ^ 2)
            (if c = c₀ ∧ j = j₀ then 2 * W c₀ j₀ else 0) (W c₀ j₀) := by
        intro j _
        by_cases h : c = c₀ ∧ j = j₀
        · rcases h with ⟨rfl, rfl⟩
          simp only [W_of, and_self, ↓reduceIte]
          simpa [Nat.cast_ofNat, pow_one] using (hasDerivAt_id (W c j)).fun_pow 2
        · simp only [W_of, h, ↓reduceIte]
          exact hasDerivAt_const (W c₀ j₀) ((W c j) ^ 2)
      have hsum := HasDerivAt.fun_sum hj
      have hsimp : (∑ j : J, if c = c₀ ∧ j = j₀ then 2 * W c₀ j₀ else 0) =
          if c = c₀ then 2 * W c₀ j₀ else 0 := by
        by_cases hc0 : c = c₀ <;> simp [hc0]
      rwa [hsimp] at hsum
    have htot := (HasDerivAt.fun_sum hc).const_mul (wd / 2)
    have hsimp : (wd / 2) * (∑ c : Y, if c = c₀ then 2 * W c₀ j₀ else 0) = wd * W c₀ j₀ := by
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    rwa [hsimp] at htot
  unfold empRidgeLoss empRidgeGrad
  exact hdata_deriv.add hreg_deriv

/-- **Exact Quadratic Taylor Identity for `empRidgeLoss`:** holds identically for every dataset `S`
and every pair of weight matrices `W, W'`. -/
theorem empRidgeLoss_exact_quadratic_identity {n : ℕ} (Φ : X → J → ℝ) (wd : ℝ)
    (S : Fin n → X × (Y → ℝ)) (W W' : Y → J → ℝ) :
    empRidgeLoss Φ wd S W' - empRidgeLoss Φ wd S W -
        frobInner (empRidgeGrad Φ wd S W) (fun c j => W' c j - W c j) =
      (1 / (2 * (n : ℝ))) *
        (∑ i : Fin n, ∑ c : Y, (spectralPred Φ (fun c' j => W' c' j - W c' j) (S i).1 c) ^ 2) +
      (wd / 2) * frobNormSq (fun c j => W' c j - W c j) := by
  let Δ : Y → J → ℝ := fun c j => W' c j - W c j
  have hpred_split : ∀ (i : Fin n) (c : Y),
      spectralPred Φ W' (S i).1 c - (S i).2 c =
        spectralPred Φ Δ (S i).1 c + (spectralPred Φ W (S i).1 c - (S i).2 c) := by
    intro i c
    unfold spectralPred
    have h1 : (∑ j : J, W' c j * Φ (S i).1 j) - (∑ j : J, W c j * Φ (S i).1 j) =
        ∑ j : J, Δ c j * Φ (S i).1 j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by dsimp only [Δ]; ring
    linarith
  have hdata_diff :
      (1 / (2 * (n : ℝ))) * (∑ i : Fin n, ∑ c : Y, (spectralPred Φ W' (S i).1 c - (S i).2 c) ^ 2) -
      (1 / (2 * (n : ℝ))) * (∑ i : Fin n, ∑ c : Y, (spectralPred Φ W (S i).1 c - (S i).2 c) ^ 2) =
      (1 / (2 * (n : ℝ))) * (∑ i : Fin n, ∑ c : Y, (spectralPred Φ Δ (S i).1 c) ^ 2) +
      (1 / (n : ℝ)) * (∑ i : Fin n, ∑ c : Y,
        (spectralPred Φ W (S i).1 c - (S i).2 c) * spectralPred Φ Δ (S i).1 c) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hpt : ∀ i : Fin n,
        (∑ c : Y, (spectralPred Φ W' (S i).1 c - (S i).2 c) ^ 2) -
        (∑ c : Y, (spectralPred Φ W (S i).1 c - (S i).2 c) ^ 2) =
        (∑ c : Y, (spectralPred Φ Δ (S i).1 c) ^ 2) +
        2 * (∑ c : Y, (spectralPred Φ W (S i).1 c - (S i).2 c) * spectralPred Φ Δ (S i).1 c) := by
      intro i
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => by rw [hpred_split i c]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hgrad_inner :
      frobInner (empRidgeGrad Φ wd S W) Δ =
      (1 / (n : ℝ)) * (∑ i : Fin n, ∑ c : Y,
        (spectralPred Φ W (S i).1 c - (S i).2 c) * spectralPred Φ Δ (S i).1 c) +
      wd * frobInner W Δ := by
    unfold frobInner empRidgeGrad
    have hsplit : ∀ c : Y, ∀ j : J,
        ((1 / (n : ℝ)) * (∑ i : Fin n, (spectralPred Φ W (S i).1 c - (S i).2 c) * Φ (S i).1 j) +
          wd * W c j) * Δ c j =
        (1 / (n : ℝ)) * (∑ i : Fin n, (spectralPred Φ W (S i).1 c - (S i).2 c) * (Δ c j * Φ (S i).1 j)) +
          wd * (W c j * Δ c j) := by
      intro c j
      rw [add_mul, mul_assoc, Finset.sum_mul]
      congr 1
      · congr 1; refine Finset.sum_congr rfl fun i _ => by ring
      · ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    congr 1
    have hc_eq : ∀ c : Y,
        (∑ j : J, ∑ i : Fin n, (spectralPred Φ W (S i).1 c - (S i).2 c) * (Δ c j * Φ (S i).1 j)) =
        ∑ i : Fin n, (spectralPred Φ W (S i).1 c - (S i).2 c) * spectralPred Φ Δ (S i).1 c := by
      intro c
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold spectralPred
      rw [Finset.mul_sum]
    simp_rw [hc_eq]
    exact Finset.sum_comm
  have hreg_diff :
      (wd / 2) * frobNormSq W' - (wd / 2) * frobNormSq W =
      (wd / 2) * frobNormSq Δ + wd * frobInner W Δ := by
    unfold frobNormSq frobInner
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hpt : ∀ c : Y,
        (∑ j : J, (W' c j) ^ 2) - (∑ j : J, (W c j) ^ 2) =
        (∑ j : J, (Δ c j) ^ 2) + 2 * (∑ j : J, W c j * Δ c j) := by
      intro c
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by dsimp only [Δ]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  unfold empRidgeLoss
  linarith

/-- **Theorem 1A (`empRidgeLoss_stronglyConvex_and_smooth`):**
for EVERY finite dataset `S` of size `n ≥ 1`, weight decay `wd > 0`, and bounded feature map
`‖Φ(x)‖² ≤ R_sq` (`0 ≤ R_sq`), `empRidgeLoss Φ wd S` is simultaneously:
1. **`wd`-strongly convex**,
2. **`(R_sq + wd)`-smooth**,
3. **`wd`-strongly monotone** in its gradient, AND
4. **`(1 / (R_sq + wd))`-co-coercive** (Baillon–Haddad) in its gradient. -/
theorem empRidgeLoss_stronglyConvex_and_smooth {n : ℕ} (hn : 1 ≤ n)
    (Φ : X → J → ℝ) {wd R_sq : ℝ} (hwd : 0 < wd) (hR : 0 ≤ R_sq)
    (hΦ : ∀ x : X, ∑ j : J, (Φ x j) ^ 2 ≤ R_sq)
    (S : Fin n → X × (Y → ℝ)) (W W' : Y → J → ℝ) :
    ((wd / 2) * frobNormSq (fun c j => W' c j - W c j) ≤
      empRidgeLoss Φ wd S W' - empRidgeLoss Φ wd S W -
        frobInner (empRidgeGrad Φ wd S W) (fun c j => W' c j - W c j)) ∧
    (empRidgeLoss Φ wd S W' - empRidgeLoss Φ wd S W -
        frobInner (empRidgeGrad Φ wd S W) (fun c j => W' c j - W c j) ≤
      ((R_sq + wd) / 2) * frobNormSq (fun c j => W' c j - W c j)) ∧
    (wd * frobNormSq (fun c j => W' c j - W c j) ≤
      frobInner (fun c j => empRidgeGrad Φ wd S W' c j - empRidgeGrad Φ wd S W c j)
        (fun c j => W' c j - W c j)) ∧
    ((1 / (R_sq + wd)) *
        frobNormSq (fun c j => empRidgeGrad Φ wd S W' c j - empRidgeGrad Φ wd S W c j) ≤
      frobInner (fun c j => empRidgeGrad Φ wd S W' c j - empRidgeGrad Φ wd S W c j)
        (fun c j => W' c j - W c j)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hL_pos : 0 < R_sq + wd := by linarith
  have hsc : ∀ A B : Y → J → ℝ,
      (wd / 2) * frobNormSq (fun c j => B c j - A c j) ≤
        empRidgeLoss Φ wd S B - empRidgeLoss Φ wd S A -
          frobInner (empRidgeGrad Φ wd S A) (fun c j => B c j - A c j) := by
    intro A B
    rw [empRidgeLoss_exact_quadratic_identity]
    have hdata_nn : 0 ≤ (1 / (2 * (n : ℝ))) *
        (∑ i : Fin n, ∑ c : Y, (spectralPred Φ (fun c' j => B c' j - A c' j) (S i).1 c) ^ 2) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    linarith
  have hsm : ∀ A B : Y → J → ℝ,
      empRidgeLoss Φ wd S B - empRidgeLoss Φ wd S A -
          frobInner (empRidgeGrad Φ wd S A) (fun c j => B c j - A c j) ≤
        ((R_sq + wd) / 2) * frobNormSq (fun c j => B c j - A c j) := by
    intro A B
    rw [empRidgeLoss_exact_quadratic_identity]
    have hsum_le :
        (∑ i : Fin n, ∑ c : Y, (spectralPred Φ (fun c' j => B c' j - A c' j) (S i).1 c) ^ 2) ≤
        (n : ℝ) * (R_sq * frobNormSq (fun c j => B c j - A c j)) := by
      calc (∑ i : Fin n, ∑ c : Y, (spectralPred Φ (fun c' j => B c' j - A c' j) (S i).1 c) ^ 2)
          ≤ ∑ _i : Fin n, (R_sq * frobNormSq (fun c j => B c j - A c j)) :=
            Finset.sum_le_sum fun i _ => spectralPred_sq_sum_le Φ _ (S i).1 (hΦ (S i).1)
        _ = (n : ℝ) * (R_sq * frobNormSq (fun c j => B c j - A c j)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hdata_le :
        (1 / (2 * (n : ℝ))) *
          (∑ i : Fin n, ∑ c : Y, (spectralPred Φ (fun c' j => B c' j - A c' j) (S i).1 c) ^ 2) ≤
        (R_sq / 2) * frobNormSq (fun c j => B c j - A c j) := by
      calc (1 / (2 * (n : ℝ))) * _
          ≤ (1 / (2 * (n : ℝ))) * ((n : ℝ) * (R_sq * frobNormSq (fun c j => B c j - A c j))) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = (R_sq / 2) * frobNormSq (fun c j => B c j - A c j) := by
            field_simp [hn_ne]
    linarith
  have hmono : wd * frobNormSq (fun c j => W' c j - W c j) ≤
      frobInner (fun c j => empRidgeGrad Φ wd S W' c j - empRidgeGrad Φ wd S W c j)
        (fun c j => W' c j - W c j) := by
    have h1 := hsc W W'
    have h2 := hsc W' W
    have hsym_norm : frobNormSq (fun c j => W c j - W' c j) =
        frobNormSq (fun c j => W' c j - W c j) := by
      unfold frobNormSq
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => by ring
    have hsym_in : frobInner (empRidgeGrad Φ wd S W') (fun c j => W c j - W' c j) =
        -frobInner (empRidgeGrad Φ wd S W') (fun c j => W' c j - W c j) := by
      unfold frobInner
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsym_norm, hsym_in] at h2
    rw [frobInner_sub_left]
    linarith
  -- Baillon–Haddad co-coercivity from convexity + `(R_sq + wd)`-smoothness
  have hbh : ∀ A B : Y → J → ℝ,
      (1 / (2 * (R_sq + wd))) *
        frobNormSq (fun c j => empRidgeGrad Φ wd S B c j - empRidgeGrad Φ wd S A c j) ≤
      empRidgeLoss Φ wd S B - empRidgeLoss Φ wd S A -
        frobInner (empRidgeGrad Φ wd S A) (fun c j => B c j - A c j) := by
    intro A B
    let g : Y → J → ℝ := fun c j => empRidgeGrad Φ wd S B c j - empRidgeGrad Φ wd S A c j
    let U : Y → J → ℝ := fun c j => B c j - (1 / (R_sq + wd)) * g c j
    have hlow := hsc A U
    have hup := hsm B U
    have hUB : (fun c j => U c j - B c j) = fun c j => -(1 / (R_sq + wd)) * g c j := by
      funext c j; dsimp only [U]; ring
    have hUA : (fun c j => U c j - A c j) =
        fun c j => (B c j - A c j) - (1 / (R_sq + wd)) * g c j := by
      funext c j; dsimp only [U]; ring
    have hlow_nn : 0 ≤ (wd / 2) * frobNormSq (fun c j => U c j - A c j) :=
      mul_nonneg (by linarith) (frobNormSq_nonneg _)
    have hin_UA : frobInner (empRidgeGrad Φ wd S A) (fun c j => U c j - A c j) =
        frobInner (empRidgeGrad Φ wd S A) (fun c j => B c j - A c j) -
        (1 / (R_sq + wd)) * frobInner (empRidgeGrad Φ wd S A) g := by
      rw [hUA, frobInner_sub_right, frobInner_smul_right]
    have hin_UB : frobInner (empRidgeGrad Φ wd S B) (fun c j => U c j - B c j) =
        -(1 / (R_sq + wd)) * frobInner (empRidgeGrad Φ wd S B) g := by
      rw [hUB, frobInner_smul_right]
    have hnorm_UB : frobNormSq (fun c j => U c j - B c j) =
        (1 / (R_sq + wd)) ^ 2 * frobNormSq g := by
      rw [hUB, frobNormSq_smul]; ring
    rw [hin_UA] at hlow
    rw [hin_UB, hnorm_UB] at hup
    have hg_sq : frobInner (empRidgeGrad Φ wd S B) g - frobInner (empRidgeGrad Φ wd S A) g =
        frobNormSq g := by
      rw [← frobInner_sub_left]
      exact frobInner_self g
    have hcoef : ((R_sq + wd) / 2) * ((1 / (R_sq + wd)) ^ 2 * frobNormSq g) =
        (1 / (2 * (R_sq + wd))) * frobNormSq g := by
      field_simp [ne_of_gt hL_pos]
    have hcomb : (1 / (R_sq + wd)) * frobNormSq g - (1 / (2 * (R_sq + wd))) * frobNormSq g ≤
        empRidgeLoss Φ wd S B - empRidgeLoss Φ wd S A -
          frobInner (empRidgeGrad Φ wd S A) (fun c j => B c j - A c j) := by
      have hsub_in : (1 / (R_sq + wd)) * frobInner (empRidgeGrad Φ wd S B) g -
          (1 / (R_sq + wd)) * frobInner (empRidgeGrad Φ wd S A) g =
          (1 / (R_sq + wd)) * frobNormSq g := by
        rw [← mul_sub, hg_sq]
      linarith
    have hhalf : (1 / (R_sq + wd)) * frobNormSq g - (1 / (2 * (R_sq + wd))) * frobNormSq g =
        (1 / (2 * (R_sq + wd))) * frobNormSq g := by
      field_simp [ne_of_gt hL_pos]; ring
    linarith
  have hcoco : (1 / (R_sq + wd)) *
      frobNormSq (fun c j => empRidgeGrad Φ wd S W' c j - empRidgeGrad Φ wd S W c j) ≤
      frobInner (fun c j => empRidgeGrad Φ wd S W' c j - empRidgeGrad Φ wd S W c j)
        (fun c j => W' c j - W c j) := by
    have h1 := hbh W W'
    have h2 := hbh W' W
    have hsym_g : frobNormSq (fun c j => empRidgeGrad Φ wd S W c j - empRidgeGrad Φ wd S W' c j) =
        frobNormSq (fun c j => empRidgeGrad Φ wd S W' c j - empRidgeGrad Φ wd S W c j) := by
      unfold frobNormSq
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => by ring
    have hsym_in : frobInner (empRidgeGrad Φ wd S W') (fun c j => W c j - W' c j) =
        -frobInner (empRidgeGrad Φ wd S W') (fun c j => W' c j - W c j) := by
      unfold frobInner
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsym_g, hsym_in] at h2
    rw [frobInner_sub_left]
    have hadd : (1 / (2 * (R_sq + wd))) *
          frobNormSq (fun c j => empRidgeGrad Φ wd S W' c j - empRidgeGrad Φ wd S W c j) +
        (1 / (2 * (R_sq + wd))) *
          frobNormSq (fun c j => empRidgeGrad Φ wd S W' c j - empRidgeGrad Φ wd S W c j) =
        (1 / (R_sq + wd)) *
          frobNormSq (fun c j => empRidgeGrad Φ wd S W' c j - empRidgeGrad Φ wd S W c j) := by
      rw [← add_mul]
      congr 1
      field_simp [ne_of_gt hL_pos]; ring
    linarith
  exact ⟨hsc W W', hsm W W', hmono, hcoco⟩

/-- **Existence and Uniqueness of the Empirical Ridge Minimizer (`existsUnique_empRidgeMinimizer`):**
for EVERY finite sample `S : Fin n → X × (Y → ℝ)` (`n ≥ 1`) and `wd > 0`, there exists a UNIQUE
readout matrix `W_star : Y → J → ℝ` with `empRidgeGrad Φ wd S W_star = 0`, and it is the unique
global minimizer of `empRidgeLoss Φ wd S`. -/
theorem existsUnique_empRidgeMinimizer {n : ℕ} (hn : 1 ≤ n)
    (Φ : X → J → ℝ) {wd : ℝ} (hwd : 0 < wd) (S : Fin n → X × (Y → ℝ)) :
    ∃! W_star : Y → J → ℝ,
      (∀ c j, empRidgeGrad Φ wd S W_star c j = 0) ∧
      (∀ W : Y → J → ℝ, empRidgeLoss Φ wd S W_star ≤ empRidgeLoss Φ wd S W) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  -- Linear Hessian endomorphism `H : (Y → J → ℝ) →ₗ[ℝ] (Y → J → ℝ)`
  let H : (Y → J → ℝ) →ₗ[ℝ] (Y → J → ℝ) :=
    { toFun := fun W c j =>
        (1 / (n : ℝ)) * (∑ i : Fin n, spectralPred Φ W (S i).1 c * Φ (S i).1 j) + wd * W c j
      map_add' := fun A B => by
        funext c j
        simp only [Pi.add_apply]
        have hpred : ∀ i : Fin n,
            spectralPred Φ (A + B) (S i).1 c =
              spectralPred Φ A (S i).1 c + spectralPred Φ B (S i).1 c := by
          intro i; unfold spectralPred
          exact Eq.trans (Finset.sum_congr rfl fun j _ => add_mul (A c j) (B c j) (Φ (S i).1 j))
            Finset.sum_add_distrib
        simp_rw [hpred, add_mul, Finset.sum_add_distrib]
        ring
      map_smul' := fun r A => by
        funext c j
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hpred : ∀ i : Fin n,
            spectralPred Φ (r • A) (S i).1 c = r * spectralPred Φ A (S i).1 c := by
          intro i; unfold spectralPred
          exact Eq.trans (Finset.sum_congr rfl fun j _ => mul_assoc r (A c j) (Φ (S i).1 j))
            (Finset.mul_sum _ _ _).symm
        simp_rw [hpred, mul_assoc, ← Finset.mul_sum]
        ring }
  have hH_inj : Function.Injective H := by
    rw [injective_iff_map_eq_zero]
    intro W hW
    have hinner0 : frobInner (H W) W = 0 := by
      unfold frobInner
      refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun j _ => ?_
      have hcj := congrFun (congrFun hW c) j
      simp [hcj]
    have hinner_eq : frobInner (H W) W =
        (1 / (n : ℝ)) * (∑ i : Fin n, ∑ c : Y, (spectralPred Φ W (S i).1 c) ^ 2) +
          wd * frobNormSq W := by
      unfold frobInner frobNormSq
      have hHW : ∀ c j, H W c j =
          (1 / (n : ℝ)) * (∑ i : Fin n, spectralPred Φ W (S i).1 c * Φ (S i).1 j) + wd * W c j :=
        fun _ _ => rfl
      simp_rw [hHW]
      have hpt : ∀ c : Y, ∀ j : J,
          ((1 / (n : ℝ)) * (∑ i : Fin n, spectralPred Φ W (S i).1 c * Φ (S i).1 j) +
            wd * W c j) * W c j =
          (1 / (n : ℝ)) * (∑ i : Fin n, spectralPred Φ W (S i).1 c * (W c j * Φ (S i).1 j)) +
            wd * (W c j) ^ 2 := by
        intro c j
        rw [add_mul, mul_assoc, Finset.sum_mul]
        congr 1
        · congr 1; refine Finset.sum_congr rfl fun i _ => by ring
        · ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      congr 1
      have hc_eq : ∀ c : Y,
          (∑ j : J, ∑ i : Fin n, spectralPred Φ W (S i).1 c * (W c j * Φ (S i).1 j)) =
          ∑ i : Fin n, (spectralPred Φ W (S i).1 c) ^ 2 := by
        intro c
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum]
        unfold spectralPred
        ring
      simp_rw [hc_eq]
      exact Finset.sum_comm
    have hdata_nn : 0 ≤ (1 / (n : ℝ)) * (∑ i : Fin n, ∑ c : Y, (spectralPred Φ W (S i).1 c) ^ 2) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hnorm0 : frobNormSq W = 0 := by nlinarith [frobNormSq_nonneg W]
    exact (frobNormSq_eq_zero_iff W).mp hnorm0
  have hH_surj : Function.Surjective H := LinearMap.injective_iff_surjective.mp hH_inj
  let rhs : Y → J → ℝ := fun c j => (1 / (n : ℝ)) * ∑ i : Fin n, (S i).2 c * Φ (S i).1 j
  obtain ⟨W_star, hW_star⟩ := hH_surj rhs
  have hgrad0 : ∀ c j, empRidgeGrad Φ wd S W_star c j = 0 := by
    intro c j
    have hcj := congrFun (congrFun hW_star c) j
    unfold empRidgeGrad
    have hsub :
        (∑ i : Fin n, (spectralPred Φ W_star (S i).1 c - (S i).2 c) * Φ (S i).1 j) =
        (∑ i : Fin n, spectralPred Φ W_star (S i).1 c * Φ (S i).1 j) -
          (∑ i : Fin n, (S i).2 c * Φ (S i).1 j) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
    rw [hsub]
    change (1 / (n : ℝ)) * (∑ i : Fin n, spectralPred Φ W_star (S i).1 c * Φ (S i).1 j) +
        wd * W_star c j = (1 / (n : ℝ)) * ∑ i : Fin n, (S i).2 c * Φ (S i).1 j at hcj
    linarith
  have hmin : ∀ W : Y → J → ℝ, empRidgeLoss Φ wd S W_star ≤ empRidgeLoss Φ wd S W := by
    intro W
    have hq := empRidgeLoss_exact_quadratic_identity Φ wd S W_star W
    have hin0 : frobInner (empRidgeGrad Φ wd S W_star) (fun c j => W c j - W_star c j) = 0 := by
      unfold frobInner
      refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun j _ => by rw [hgrad0 c j, zero_mul]
    have hdata_nn : 0 ≤ (1 / (2 * (n : ℝ))) *
        (∑ i : Fin n, ∑ c : Y, (spectralPred Φ (fun c' j => W c' j - W_star c' j) (S i).1 c) ^ 2) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hreg_nn : 0 ≤ (wd / 2) * frobNormSq (fun c j => W c j - W_star c j) :=
      mul_nonneg (by linarith) (frobNormSq_nonneg _)
    linarith
  refine ⟨W_star, ⟨hgrad0, hmin⟩, ?_⟩
  intro W' ⟨hgrad', _⟩
  have hq := empRidgeLoss_exact_quadratic_identity Φ wd S W_star W'
  have hq' := empRidgeLoss_exact_quadratic_identity Φ wd S W' W_star
  have hin1 : frobInner (empRidgeGrad Φ wd S W_star) (fun c j => W' c j - W_star c j) = 0 := by
    unfold frobInner
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun j _ => by rw [hgrad0 c j, zero_mul]
  have hin2 : frobInner (empRidgeGrad Φ wd S W') (fun c j => W_star c j - W' c j) = 0 := by
    unfold frobInner
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun j _ => by rw [hgrad' c j, zero_mul]
  have hdata_nn1 : 0 ≤ (1 / (2 * (n : ℝ))) *
      (∑ i : Fin n, ∑ c : Y, (spectralPred Φ (fun c' j => W' c' j - W_star c' j) (S i).1 c) ^ 2) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hdata_nn2 : 0 ≤ (1 / (2 * (n : ℝ))) *
      (∑ i : Fin n, ∑ c : Y, (spectralPred Φ (fun c' j => W_star c' j - W' c' j) (S i).1 c) ^ 2) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hsym : frobNormSq (fun c j => W_star c j - W' c j) =
      frobNormSq (fun c j => W' c j - W_star c j) := by
    unfold frobNormSq
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => by ring
  have hnorm0 : frobNormSq (fun c j => W' c j - W_star c j) = 0 := by
    nlinarith [frobNormSq_nonneg (fun c j => W' c j - W_star c j)]
  have hdiff0 := (frobNormSq_eq_zero_iff (fun c j => W' c j - W_star c j)).mp hnorm0
  funext c j
  have hcj := congrFun (congrFun hdiff0 c) j
  exact sub_eq_zero.mp hcj

/-- **Exact Empirical Ridge Minimizer Norm Bound:**
if `∀ i, ‖(S i).2‖² ≤ B_y²` (`0 ≤ B_y`), then the empirical ridge minimizer `W_S*` satisfies
`‖W_S*‖_F² ≤ B_y² / wd` and `‖W_S*‖_F ≤ B_y / √wd`. -/
theorem empRidgeMinimizer_norm_bound {n : ℕ} (hn : 1 ≤ n)
    (Φ : X → J → ℝ) {wd B_y : ℝ} (hwd : 0 < wd) (hBy : 0 ≤ B_y)
    (S : Fin n → X × (Y → ℝ)) (hS_y : ∀ i : Fin n, ∑ c : Y, ((S i).2 c) ^ 2 ≤ B_y ^ 2)
    (W_star : Y → J → ℝ) (hopt : ∀ c j, empRidgeGrad Φ wd S W_star c j = 0) :
    frobNormSq W_star ≤ B_y ^ 2 / wd ∧
    Real.sqrt (frobNormSq W_star) ≤ B_y / Real.sqrt wd := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hmin : empRidgeLoss Φ wd S W_star ≤ empRidgeLoss Φ wd S (fun _ _ => 0) := by
    have hq := empRidgeLoss_exact_quadratic_identity Φ wd S W_star (fun _ _ => 0)
    have hin0 : frobInner (empRidgeGrad Φ wd S W_star) (fun c j => (0 : ℝ) - W_star c j) = 0 := by
      unfold frobInner
      refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun j _ => by rw [hopt c j, zero_mul]
    have hdata_nn : 0 ≤ (1 / (2 * (n : ℝ))) *
        (∑ i : Fin n, ∑ c : Y, (spectralPred Φ (fun c' j => (0 : ℝ) - W_star c' j) (S i).1 c) ^ 2) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hreg_nn : 0 ≤ (wd / 2) * frobNormSq (fun c j => (0 : ℝ) - W_star c j) :=
      mul_nonneg (by linarith) (frobNormSq_nonneg _)
    linarith
  have hlow : (wd / 2) * frobNormSq W_star ≤ empRidgeLoss Φ wd S W_star := by
    unfold empRidgeLoss
    have hdata_nn : 0 ≤ (1 / (2 * (n : ℝ))) *
        (∑ i : Fin n, ∑ c : Y, (spectralPred Φ W_star (S i).1 c - (S i).2 c) ^ 2) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    linarith
  have hzero_le : empRidgeLoss Φ wd S (fun _ _ => 0) ≤ B_y ^ 2 / 2 := by
    unfold empRidgeLoss frobNormSq spectralPred
    simp only [zero_mul, Finset.sum_const_zero, zero_sub, neg_sq, mul_zero, add_zero, zero_pow two_ne_zero]
    have hsum_le : (∑ i : Fin n, ∑ c : Y, ((S i).2 c) ^ 2) ≤ (n : ℝ) * B_y ^ 2 := by
      calc (∑ i : Fin n, ∑ c : Y, ((S i).2 c) ^ 2)
          ≤ ∑ _i : Fin n, B_y ^ 2 := Finset.sum_le_sum fun i _ => hS_y i
        _ = (n : ℝ) * B_y ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc (1 / (2 * (n : ℝ))) * (∑ i : Fin n, ∑ c : Y, ((S i).2 c) ^ 2)
        ≤ (1 / (2 * (n : ℝ))) * ((n : ℝ) * B_y ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = B_y ^ 2 / 2 := by field_simp [hn_ne]
  have hsq : frobNormSq W_star ≤ B_y ^ 2 / wd := by
    rw [le_div_iff₀ hwd]
    linarith
  refine ⟨hsq, ?_⟩
  calc Real.sqrt (frobNormSq W_star)
      ≤ Real.sqrt (B_y ^ 2 / wd) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (B_y ^ 2) / Real.sqrt wd := Real.sqrt_div (sq_nonneg B_y) wd
    _ = B_y / Real.sqrt wd := by rw [Real.sqrt_sq hBy]

/-- **Theorem 1B (`empRidge_gd_exact_finiteSample_convergence`):**
for ANY finite training dataset `S : Fin n → X × (Y → ℝ)` (`n ≥ 1`), ANY initialization `W₀`,
bounded features `‖Φ(x)‖² ≤ R_sq`, weight decay `wd > 0`, step size `0 < η ≤ 1 / (R_sq + wd)`,
and empirical ridge minimizer `W_star` (`empRidgeGrad Φ wd S W_star = 0`), finite-sample empirical
GD `W_{t+1} = W_t - η ∇L_S(W_t)` satisfies:
1. **Monotone empirical loss descent:** `L_S(W_{t+1}) ≤ L_S(W_t) - (η/2) ‖∇L_S(W_t)‖_F² ≤ L_S(W_t)`,
2. **Exact geometric contraction to `W_star`:** `‖W_t - W_star‖_F² ≤ (1 - η wd)^t ‖W₀ - W_star‖_F²`,
3. **Exact finite-sample convergence time `T_S(ε)`:** for any `ε > 0` and
   `t ≥ log(‖W₀ - W_star‖_F² / ε) / (η wd)`, BOTH `‖W_t - W_star‖_F² ≤ ε` AND
   `L_S(W_t) - L_S(W_star) ≤ ((R_sq + wd) / 2) * ε`. -/
theorem empRidge_gd_exact_finiteSample_convergence {n : ℕ} (hn : 1 ≤ n)
    (Φ : X → J → ℝ) {wd R_sq η : ℝ} (hwd : 0 < wd) (hR : 0 ≤ R_sq)
    (hΦ : ∀ x : X, ∑ j : J, (Φ x j) ^ 2 ≤ R_sq)
    (hη0 : 0 < η) (hη_le : η ≤ 1 / (R_sq + wd))
    (S : Fin n → X × (Y → ℝ)) (W₀ W_star : Y → J → ℝ)
    (hopt : ∀ c j, empRidgeGrad Φ wd S W_star c j = 0) :
    (∀ t : ℕ,
      empRidgeLoss Φ wd S (empRidgeGDTrajectory Φ η wd S W₀ (t + 1)) ≤
        empRidgeLoss Φ wd S (empRidgeGDTrajectory Φ η wd S W₀ t)) ∧
    (∀ t : ℕ,
      frobNormSq (fun c j => empRidgeGDTrajectory Φ η wd S W₀ t c j - W_star c j) ≤
        (1 - η * wd) ^ t * frobNormSq (fun c j => W₀ c j - W_star c j)) ∧
    (∀ (ε : ℝ) (t : ℕ), 0 < ε →
      Real.log (frobNormSq (fun c j => W₀ c j - W_star c j) / ε) / (η * wd) ≤ (t : ℝ) →
      frobNormSq (fun c j => empRidgeGDTrajectory Φ η wd S W₀ t c j - W_star c j) ≤ ε ∧
      empRidgeLoss Φ wd S (empRidgeGDTrajectory Φ η wd S W₀ t) -
        empRidgeLoss Φ wd S W_star ≤ ((R_sq + wd) / 2) * ε) := by
  have hL_pos : 0 < R_sq + wd := by linarith
  have hηL : η * (R_sq + wd) ≤ 1 := (le_div_iff₀ hL_pos).mp hη_le
  have hηwd_pos : 0 < η * wd := mul_pos hη0 hwd
  have hηwd_le1 : η * wd ≤ 1 := by nlinarith
  have h1m_nn : 0 ≤ 1 - η * wd := by linarith
  -- Part 1: Monotone empirical loss descent
  have hdesc : ∀ t : ℕ,
      empRidgeLoss Φ wd S (empRidgeGDTrajectory Φ η wd S W₀ (t + 1)) ≤
        empRidgeLoss Φ wd S (empRidgeGDTrajectory Φ η wd S W₀ t) := by
    intro t
    set W := empRidgeGDTrajectory Φ η wd S W₀ t
    set g := empRidgeGrad Φ wd S W
    have hsm := (empRidgeLoss_stronglyConvex_and_smooth hn Φ hwd hR hΦ S W
      (empRidgeGDStep Φ η wd S W)).2.1
    have hdiff : (fun c j => empRidgeGDStep Φ η wd S W c j - W c j) = fun c j => (-η) * g c j := by
      funext c j; unfold empRidgeGDStep; ring
    rw [hdiff, frobInner_smul_right, frobInner_self, frobNormSq_smul] at hsm
    have hquad_le : (-η) * frobNormSq g + ((R_sq + wd) / 2) * ((-η) ^ 2 * frobNormSq g) ≤ 0 := by
      have hfac : (-η) * frobNormSq g + ((R_sq + wd) / 2) * ((-η) ^ 2 * frobNormSq g) =
          -η * (1 - η * (R_sq + wd) / 2) * frobNormSq g := by ring
      rw [hfac]
      have h1 : 0 ≤ 1 - η * (R_sq + wd) / 2 := by linarith
      have h2 : 0 ≤ η * (1 - η * (R_sq + wd) / 2) := mul_nonneg (le_of_lt hη0) h1
      nlinarith [frobNormSq_nonneg g]
    change empRidgeLoss Φ wd S (empRidgeGDStep Φ η wd S W) ≤ empRidgeLoss Φ wd S W
    linarith
  -- Part 2: Exact geometric contraction to `W_star`
  have hstep_contract : ∀ W : Y → J → ℝ,
      frobNormSq (fun c j => empRidgeGDStep Φ η wd S W c j - W_star c j) ≤
        (1 - η * wd) * frobNormSq (fun c j => W c j - W_star c j) := by
    intro W
    set g := empRidgeGrad Φ wd S W
    have hg_eq : (fun c j => empRidgeGrad Φ wd S W c j - empRidgeGrad Φ wd S W_star c j) = g := by
      funext c j; rw [hopt c j, sub_zero]
    have hscs := empRidgeLoss_stronglyConvex_and_smooth hn Φ hwd hR hΦ S W_star W
    have hmono : wd * frobNormSq (fun c j => W c j - W_star c j) ≤
        frobInner g (fun c j => W c j - W_star c j) := by
      simpa [hg_eq] using hscs.2.2.1
    have hcoco : (1 / (R_sq + wd)) * frobNormSq g ≤
        frobInner g (fun c j => W c j - W_star c j) := by
      simpa [hg_eq] using hscs.2.2.2
    have hinner_nn : 0 ≤ frobInner g (fun c j => W c j - W_star c j) :=
      le_trans (mul_nonneg (le_of_lt hwd) (frobNormSq_nonneg _)) hmono
    have hη2g : η ^ 2 * frobNormSq g ≤ η * frobInner g (fun c j => W c j - W_star c j) := by
      have h1 : frobNormSq g ≤ (R_sq + wd) * frobInner g (fun c j => W c j - W_star c j) := by
        have hmul := mul_le_mul_of_nonneg_left hcoco (le_of_lt hL_pos)
        rwa [← mul_assoc, mul_one_div_cancel (ne_of_gt hL_pos), one_mul] at hmul
      calc η ^ 2 * frobNormSq g
          ≤ η ^ 2 * ((R_sq + wd) * frobInner g (fun c j => W c j - W_star c j)) :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg η)
        _ = η * (η * (R_sq + wd)) * frobInner g (fun c j => W c j - W_star c j) := by ring
        _ ≤ η * 1 * frobInner g (fun c j => W c j - W_star c j) := by
            have h2 : η * (η * (R_sq + wd)) ≤ η * 1 := mul_le_mul_of_nonneg_left hηL (le_of_lt hη0)
            exact mul_le_mul_of_nonneg_right h2 hinner_nn
        _ = η * frobInner g (fun c j => W c j - W_star c j) := by ring
    have hexp :
        frobNormSq (fun c j => empRidgeGDStep Φ η wd S W c j - W_star c j) =
        frobNormSq (fun c j => W c j - W_star c j) -
          2 * η * frobInner g (fun c j => W c j - W_star c j) +
          η ^ 2 * frobNormSq g := by
      have hsplit : (fun c j => empRidgeGDStep Φ η wd S W c j - W_star c j) =
          fun c j => (W c j - W_star c j) - η * g c j := by
        funext c j; unfold empRidgeGDStep; ring
      rw [hsplit, frobNormSq_sub_eq, frobInner_smul_right, frobNormSq_smul, frobInner_comm]
      ring
    rw [hexp]
    have hηmono : η * (wd * frobNormSq (fun c j => W c j - W_star c j)) ≤
        η * frobInner g (fun c j => W c j - W_star c j) :=
      mul_le_mul_of_nonneg_left hmono (le_of_lt hη0)
    linarith
  have hcontract : ∀ t : ℕ,
      frobNormSq (fun c j => empRidgeGDTrajectory Φ η wd S W₀ t c j - W_star c j) ≤
        (1 - η * wd) ^ t * frobNormSq (fun c j => W₀ c j - W_star c j) := by
    intro t
    induction t with
    | zero => simp [empRidgeGDTrajectory]
    | succ k ih =>
      simp only [empRidgeGDTrajectory]
      calc frobNormSq (fun c j =>
              empRidgeGDStep Φ η wd S (empRidgeGDTrajectory Φ η wd S W₀ k) c j - W_star c j)
          ≤ (1 - η * wd) *
              frobNormSq (fun c j => empRidgeGDTrajectory Φ η wd S W₀ k c j - W_star c j) :=
            hstep_contract _
        _ ≤ (1 - η * wd) *
              ((1 - η * wd) ^ k * frobNormSq (fun c j => W₀ c j - W_star c j)) :=
            mul_le_mul_of_nonneg_left ih h1m_nn
        _ = (1 - η * wd) ^ (k + 1) * frobNormSq (fun c j => W₀ c j - W_star c j) := by
            rw [pow_succ', mul_assoc]
  -- Part 3: Convergence time `T_S(ε)` and empirical excess loss bound
  refine ⟨hdesc, hcontract, ?_⟩
  intro ε t hε ht
  have hdist : frobNormSq (fun c j => empRidgeGDTrajectory Φ η wd S W₀ t c j - W_star c j) ≤ ε :=
    le_trans (hcontract t) (one_sub_pow_mul_le_of_log_le hηwd_pos hηwd_le1 (frobNormSq_nonneg _) hε ht)
  refine ⟨hdist, ?_⟩
  have hsm := (empRidgeLoss_stronglyConvex_and_smooth hn Φ hwd hR hΦ S W_star
    (empRidgeGDTrajectory Φ η wd S W₀ t)).2.1
  have hin0 : frobInner (empRidgeGrad Φ wd S W_star)
      (fun c j => empRidgeGDTrajectory Φ η wd S W₀ t c j - W_star c j) = 0 := by
    unfold frobInner
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun j _ => by rw [hopt c j, zero_mul]
  rw [hin0, sub_zero] at hsm
  exact le_trans hsm (mul_le_mul_of_nonneg_left hdist (by linarith))

/-- **Theorem 1C (`empRidge_uniform_replaceOne_stability`):**
for ANY two neighboring datasets `S, S' : Fin n → X × (Y → ℝ)` (`n ≥ 1`) differing at a single
index `i₀ : Fin n`, with bounded features `‖Φ(x)‖² ≤ R_sq` and bounded targets `‖y‖² ≤ B_y²`,
weight decay `wd > 0`, and step size `0 < η ≤ 1 / (R_sq + wd)`, letting
`R = √R_sq` and `M_err = B_y + R * (B_y / √wd)`:
1. **Exact replace-one empirical-minimizer stability:**
   `‖W_S* - W_{S'}*‖_F ≤ (2 * R * M_err) / (n * wd)`.
2. **Finite-`T` GD iterate stability (for ANY `W₀` and ANY `T : ℕ`):**
   `‖W_S(T) - W_{S'}(T)‖_F ≤ (2 * R * M_err) / (n * wd) + 2 * √((1 - η wd)^T) * (‖W₀‖_F + B_y / √wd)`.
3. **Pointwise prediction stability:** for every test point `x : X` and class `c : Y`,
   `|⟨W_S(T) c, Φ x⟩ - ⟨W_{S'}(T) c, Φ x⟩| ≤ R * ‖W_S(T) - W_{S'}(T)‖_F`. -/
theorem empRidge_uniform_replaceOne_stability {n : ℕ} (hn : 1 ≤ n)
    (Φ : X → J → ℝ) {wd R_sq B_y η : ℝ} (hwd : 0 < wd) (hR : 0 ≤ R_sq) (hBy : 0 ≤ B_y)
    (hΦ : ∀ x : X, ∑ j : J, (Φ x j) ^ 2 ≤ R_sq)
    (hη0 : 0 < η) (hη_le : η ≤ 1 / (R_sq + wd))
    (S S' : Fin n → X × (Y → ℝ)) (i₀ : Fin n) (hdiff : ∀ i : Fin n, i ≠ i₀ → S i = S' i)
    (hS_y : ∀ i : Fin n, ∑ c : Y, ((S i).2 c) ^ 2 ≤ B_y ^ 2)
    (hS'_y : ∀ i : Fin n, ∑ c : Y, ((S' i).2 c) ^ 2 ≤ B_y ^ 2)
    (W_S W_S' W₀ : Y → J → ℝ)
    (hopt : ∀ c j, empRidgeGrad Φ wd S W_S c j = 0)
    (hopt' : ∀ c j, empRidgeGrad Φ wd S' W_S' c j = 0) :
    (Real.sqrt (frobNormSq (fun c j => W_S c j - W_S' c j)) ≤
      (2 * Real.sqrt R_sq * (B_y + Real.sqrt R_sq * (B_y / Real.sqrt wd))) / ((n : ℝ) * wd)) ∧
    (∀ T : ℕ,
      Real.sqrt (frobNormSq (fun c j =>
        empRidgeGDTrajectory Φ η wd S W₀ T c j - empRidgeGDTrajectory Φ η wd S' W₀ T c j)) ≤
      (2 * Real.sqrt R_sq * (B_y + Real.sqrt R_sq * (B_y / Real.sqrt wd))) / ((n : ℝ) * wd) +
        2 * Real.sqrt ((1 - η * wd) ^ T) * (Real.sqrt (frobNormSq W₀) + B_y / Real.sqrt wd)) ∧
    (∀ (T : ℕ) (x : X) (c : Y),
      |spectralPred Φ (empRidgeGDTrajectory Φ η wd S W₀ T) x c -
        spectralPred Φ (empRidgeGDTrajectory Φ η wd S' W₀ T) x c| ≤
      Real.sqrt R_sq *
        ((2 * Real.sqrt R_sq * (B_y + Real.sqrt R_sq * (B_y / Real.sqrt wd))) / ((n : ℝ) * wd) +
          2 * Real.sqrt ((1 - η * wd) ^ T) * (Real.sqrt (frobNormSq W₀) + B_y / Real.sqrt wd))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  set R : ℝ := Real.sqrt R_sq
  set M_err : ℝ := B_y + R * (B_y / Real.sqrt wd)
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hM_nn : 0 ≤ M_err := add_nonneg hBy (mul_nonneg hR_nn (div_nonneg hBy (Real.sqrt_nonneg _)))
  have hW_bd := empRidgeMinimizer_norm_bound hn Φ hwd hBy S hS_y W_S hopt
  have hW'_bd := empRidgeMinimizer_norm_bound hn Φ hwd hBy S' hS'_y W_S' hopt'
  -- Bound single-example residual norm `√(∑ c, (⟨W_S' c, Φ x⟩ - y c)²) ≤ M_err`
  have hres_bd : ∀ (x : X) (y : Y → ℝ), (∑ c : Y, (y c) ^ 2 ≤ B_y ^ 2) →
      Real.sqrt (∑ c : Y, (spectralPred Φ W_S' x c - y c) ^ 2) ≤ M_err := by
    intro x y hy
    have hpred_sq : ∑ c : Y, (spectralPred Φ W_S' x c) ^ 2 ≤ (R * (B_y / Real.sqrt wd)) ^ 2 := by
      calc ∑ c : Y, (spectralPred Φ W_S' x c) ^ 2
          ≤ R_sq * frobNormSq W_S' := spectralPred_sq_sum_le Φ W_S' x (hΦ x)
        _ ≤ R_sq * (B_y ^ 2 / wd) := mul_le_mul_of_nonneg_left hW'_bd.1 hR
        _ = (R * (B_y / Real.sqrt wd)) ^ 2 := by
            rw [mul_pow, div_pow, Real.sq_sqrt hR, Real.sq_sqrt (le_of_lt hwd)]
    have hpred_norm : Real.sqrt (∑ c : Y, (spectralPred Φ W_S' x c) ^ 2) ≤
        R * (B_y / Real.sqrt wd) := by
      have hrhs_nn : 0 ≤ R * (B_y / Real.sqrt wd) :=
        mul_nonneg hR_nn (div_nonneg hBy (Real.sqrt_nonneg _))
      calc Real.sqrt (∑ c : Y, (spectralPred Φ W_S' x c) ^ 2)
          ≤ Real.sqrt ((R * (B_y / Real.sqrt wd)) ^ 2) := Real.sqrt_le_sqrt hpred_sq
        _ = R * (B_y / Real.sqrt wd) := Real.sqrt_sq hrhs_nn
    have hy_norm : Real.sqrt (∑ c : Y, (y c) ^ 2) ≤ B_y := by
      calc Real.sqrt (∑ c : Y, (y c) ^ 2) ≤ Real.sqrt (B_y ^ 2) := Real.sqrt_le_sqrt hy
        _ = B_y := Real.sqrt_sq hBy
    -- Minkowski triangle inequality on `Y → ℝ` via Cauchy–Schwarz
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Y)
      (fun c => spectralPred Φ W_S' x c) (fun c => y c)
    have hsum_nn1 : 0 ≤ ∑ c : Y, (spectralPred Φ W_S' x c) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsum_nn2 : 0 ≤ ∑ c : Y, (y c) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hcross : -(∑ c : Y, spectralPred Φ W_S' x c * y c) ≤
        Real.sqrt (∑ c : Y, (spectralPred Φ W_S' x c) ^ 2) * Real.sqrt (∑ c : Y, (y c) ^ 2) := by
      have hsq_in : (∑ c : Y, spectralPred Φ W_S' x c * y c) ^ 2 ≤
          (Real.sqrt (∑ c : Y, (spectralPred Φ W_S' x c) ^ 2) * Real.sqrt (∑ c : Y, (y c) ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hsum_nn1, Real.sq_sqrt hsum_nn2]
        exact hcs
      have hnn := mul_nonneg (Real.sqrt_nonneg (∑ c : Y, (spectralPred Φ W_S' x c) ^ 2))
        (Real.sqrt_nonneg (∑ c : Y, (y c) ^ 2))
      nlinarith
    have htri_sq : ∑ c : Y, (spectralPred Φ W_S' x c - y c) ^ 2 ≤
        (Real.sqrt (∑ c : Y, (spectralPred Φ W_S' x c) ^ 2) + Real.sqrt (∑ c : Y, (y c) ^ 2)) ^ 2 := by
      have hexp : (∑ c : Y, (spectralPred Φ W_S' x c - y c) ^ 2) =
          (∑ c : Y, (spectralPred Φ W_S' x c) ^ 2) -
          2 * (∑ c : Y, spectralPred Φ W_S' x c * y c) +
          (∑ c : Y, (y c) ^ 2) := by
        have hpt : ∀ c : Y, (spectralPred Φ W_S' x c - y c) ^ 2 =
            (spectralPred Φ W_S' x c) ^ 2 - 2 * (spectralPred Φ W_S' x c * y c) + (y c) ^ 2 :=
          fun _ => by ring
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hexp, add_sq, Real.sq_sqrt hsum_nn1, Real.sq_sqrt hsum_nn2]
      linarith
    have htri : Real.sqrt (∑ c : Y, (spectralPred Φ W_S' x c - y c) ^ 2) ≤
        Real.sqrt (∑ c : Y, (spectralPred Φ W_S' x c) ^ 2) + Real.sqrt (∑ c : Y, (y c) ^ 2) := by
      calc Real.sqrt (∑ c : Y, (spectralPred Φ W_S' x c - y c) ^ 2)
          ≤ Real.sqrt ((Real.sqrt (∑ c : Y, (spectralPred Φ W_S' x c) ^ 2) +
              Real.sqrt (∑ c : Y, (y c) ^ 2)) ^ 2) := Real.sqrt_le_sqrt htri_sq
        _ = Real.sqrt (∑ c : Y, (spectralPred Φ W_S' x c) ^ 2) + Real.sqrt (∑ c : Y, (y c) ^ 2) :=
            Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    dsimp only [M_err]
    linarith
  -- Part 1: Exact replace-one minimizer stability
  set D : Y → J → ℝ := fun c j => empRidgeGrad Φ wd S' W_S' c j - empRidgeGrad Φ wd S W_S' c j
  have hD_eq : ∀ c j, D c j =
      (1 / (n : ℝ)) *
        ((spectralPred Φ W_S' (S' i₀).1 c - (S' i₀).2 c) * Φ (S' i₀).1 j -
         (spectralPred Φ W_S' (S i₀).1 c - (S i₀).2 c) * Φ (S i₀).1 j) := by
    intro c j
    dsimp only [D]
    unfold empRidgeGrad
    have hsum_sub :
        (∑ i : Fin n, (spectralPred Φ W_S' (S' i).1 c - (S' i).2 c) * Φ (S' i).1 j) -
        (∑ i : Fin n, (spectralPred Φ W_S' (S i).1 c - (S i).2 c) * Φ (S i).1 j) =
        (spectralPred Φ W_S' (S' i₀).1 c - (S' i₀).2 c) * Φ (S' i₀).1 j -
        (spectralPred Φ W_S' (S i₀).1 c - (S i₀).2 c) * Φ (S i₀).1 j := by
      rw [← Finset.sum_sub_distrib]
      have hpt : ∀ i : Fin n,
          (spectralPred Φ W_S' (S' i).1 c - (S' i).2 c) * Φ (S' i).1 j -
            (spectralPred Φ W_S' (S i).1 c - (S i).2 c) * Φ (S i).1 j =
          if i = i₀ then
            (spectralPred Φ W_S' (S' i₀).1 c - (S' i₀).2 c) * Φ (S' i₀).1 j -
              (spectralPred Φ W_S' (S i₀).1 c - (S i₀).2 c) * Φ (S i₀).1 j
          else 0 := by
        intro i
        by_cases hi : i = i₀
        · subst hi; simp
        · rw [hdiff i hi]; simp [hi]
      rw [Finset.sum_congr rfl fun i _ => hpt i]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hmul : (1 / (n : ℝ)) *
          (∑ i : Fin n, (spectralPred Φ W_S' (S' i).1 c - (S' i).2 c) * Φ (S' i).1 j) -
        (1 / (n : ℝ)) *
          (∑ i : Fin n, (spectralPred Φ W_S' (S i).1 c - (S i).2 c) * Φ (S i).1 j) =
        (1 / (n : ℝ)) *
          ((spectralPred Φ W_S' (S' i₀).1 c - (S' i₀).2 c) * Φ (S' i₀).1 j -
           (spectralPred Φ W_S' (S i₀).1 c - (S i₀).2 c) * Φ (S i₀).1 j) := by
      rw [← mul_sub, hsum_sub]
    linarith
  let U₁ : Y → J → ℝ := fun c j => (spectralPred Φ W_S' (S' i₀).1 c - (S' i₀).2 c) * Φ (S' i₀).1 j
  let U₂ : Y → J → ℝ := fun c j => (spectralPred Φ W_S' (S i₀).1 c - (S i₀).2 c) * Φ (S i₀).1 j
  have hU₁_bd : Real.sqrt (frobNormSq U₁) ≤ M_err * R := by
    have h1 := frobNormSq_outer (fun c => spectralPred Φ W_S' (S' i₀).1 c - (S' i₀).2 c) (Φ (S' i₀).1)
    change Real.sqrt (frobNormSq (fun c j =>
        (spectralPred Φ W_S' (S' i₀).1 c - (S' i₀).2 c) * Φ (S' i₀).1 j)) ≤ M_err * R
    rw [h1, Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact mul_le_mul (hres_bd (S' i₀).1 (S' i₀).2 (hS'_y i₀)) (Real.sqrt_le_sqrt (hΦ (S' i₀).1))
      (Real.sqrt_nonneg _) hM_nn
  have hU₂_bd : Real.sqrt (frobNormSq U₂) ≤ M_err * R := by
    have h1 := frobNormSq_outer (fun c => spectralPred Φ W_S' (S i₀).1 c - (S i₀).2 c) (Φ (S i₀).1)
    change Real.sqrt (frobNormSq (fun c j =>
        (spectralPred Φ W_S' (S i₀).1 c - (S i₀).2 c) * Φ (S i₀).1 j)) ≤ M_err * R
    rw [h1, Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact mul_le_mul (hres_bd (S i₀).1 (S i₀).2 (hS_y i₀)) (Real.sqrt_le_sqrt (hΦ (S i₀).1))
      (Real.sqrt_nonneg _) hM_nn
  have hD_norm : Real.sqrt (frobNormSq D) ≤ (2 * R * M_err) / (n : ℝ) := by
    have hD_fun : D = fun c j => (1 / (n : ℝ)) * (U₁ c j - U₂ c j) := by
      funext c j; exact hD_eq c j
    rw [hD_fun, frobNormSq_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hsub := sqrt_frobNormSq_sub_le U₁ U₂
    calc (1 / (n : ℝ)) * Real.sqrt (frobNormSq (fun c j => U₁ c j - U₂ c j))
        ≤ (1 / (n : ℝ)) * (Real.sqrt (frobNormSq U₁) + Real.sqrt (frobNormSq U₂)) :=
          mul_le_mul_of_nonneg_left hsub (by positivity)
      _ ≤ (1 / (n : ℝ)) * (M_err * R + M_err * R) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (2 * R * M_err) / (n : ℝ) := by ring
  have hstab_min :
      Real.sqrt (frobNormSq (fun c j => W_S c j - W_S' c j)) ≤
        (2 * R * M_err) / ((n : ℝ) * wd) := by
    have hmono := (empRidgeLoss_stronglyConvex_and_smooth hn Φ hwd hR hΦ S W_S' W_S).2.2.1
    have hg_swap : (fun c j => empRidgeGrad Φ wd S W_S c j - empRidgeGrad Φ wd S W_S' c j) = D := by
      funext c j; dsimp only [D]; rw [hopt c j, hopt' c j]
    rw [hg_swap] at hmono
    have hcs := frobInner_le_sqrt_mul_sqrt D (fun c j => W_S c j - W_S' c j)
    have hchain : wd * frobNormSq (fun c j => W_S c j - W_S' c j) ≤
        ((2 * R * M_err) / (n : ℝ)) * Real.sqrt (frobNormSq (fun c j => W_S c j - W_S' c j)) := by
      calc wd * frobNormSq (fun c j => W_S c j - W_S' c j)
          ≤ frobInner D (fun c j => W_S c j - W_S' c j) := hmono
        _ ≤ Real.sqrt (frobNormSq D) * Real.sqrt (frobNormSq (fun c j => W_S c j - W_S' c j)) := hcs
        _ ≤ ((2 * R * M_err) / (n : ℝ)) * Real.sqrt (frobNormSq (fun c j => W_S c j - W_S' c j)) :=
            mul_le_mul_of_nonneg_right hD_norm (Real.sqrt_nonneg _)
    set δ : ℝ := Real.sqrt (frobNormSq (fun c j => W_S c j - W_S' c j))
    have hδ_nn : 0 ≤ δ := Real.sqrt_nonneg _
    have hδ_sq : frobNormSq (fun c j => W_S c j - W_S' c j) = δ ^ 2 :=
      (Real.sq_sqrt (frobNormSq_nonneg _)).symm
    rw [hδ_sq] at hchain
    by_cases hδ0 : δ = 0
    · rw [hδ0]; positivity
    · have hδ_pos : 0 < δ := lt_of_le_of_ne hδ_nn (Ne.symm hδ0)
      have hwdδ : wd * δ ≤ (2 * R * M_err) / (n : ℝ) := by nlinarith
      rw [le_div_iff₀ (mul_pos hn_pos hwd)]
      have hmul := mul_le_mul_of_nonneg_left hwdδ (le_of_lt hn_pos)
      rw [mul_div_cancel₀ _ (ne_of_gt hn_pos)] at hmul
      linarith
  -- Part 2: Lift stability to finite-`T` GD iterates
  have hconv := empRidge_gd_exact_finiteSample_convergence hn Φ hwd hR hΦ hη0 hη_le S W₀ W_S hopt
  have hconv' := empRidge_gd_exact_finiteSample_convergence hn Φ hwd hR hΦ hη0 hη_le S' W₀ W_S' hopt'
  have hηwd_le1 : η * wd ≤ 1 := by
    have hL_pos : 0 < R_sq + wd := by linarith
    have hηL : η * (R_sq + wd) ≤ 1 := (le_div_iff₀ hL_pos).mp hη_le
    nlinarith
  have h1m_nn : 0 ≤ 1 - η * wd := by linarith
  have hstab_T : ∀ T : ℕ,
      Real.sqrt (frobNormSq (fun c j =>
        empRidgeGDTrajectory Φ η wd S W₀ T c j - empRidgeGDTrajectory Φ η wd S' W₀ T c j)) ≤
      (2 * R * M_err) / ((n : ℝ) * wd) +
        2 * Real.sqrt ((1 - η * wd) ^ T) * (Real.sqrt (frobNormSq W₀) + B_y / Real.sqrt wd) := by
    intro T
    set W_T := empRidgeGDTrajectory Φ η wd S W₀ T
    set W'_T := empRidgeGDTrajectory Φ η wd S' W₀ T
    have htri1 := sqrt_frobNormSq_triangle W_T W_S W'_T
    have htri2 := sqrt_frobNormSq_triangle W_S W_S' W'_T
    have hsym' : frobNormSq (fun c j => W_S' c j - W'_T c j) =
        frobNormSq (fun c j => W'_T c j - W_S' c j) := by
      unfold frobNormSq
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => by ring
    have hopt_T : Real.sqrt (frobNormSq (fun c j => W_T c j - W_S c j)) ≤
        Real.sqrt ((1 - η * wd) ^ T) * (Real.sqrt (frobNormSq W₀) + B_y / Real.sqrt wd) := by
      calc Real.sqrt (frobNormSq (fun c j => W_T c j - W_S c j))
          ≤ Real.sqrt ((1 - η * wd) ^ T * frobNormSq (fun c j => W₀ c j - W_S c j)) :=
            Real.sqrt_le_sqrt (hconv.2.1 T)
        _ = Real.sqrt ((1 - η * wd) ^ T) * Real.sqrt (frobNormSq (fun c j => W₀ c j - W_S c j)) :=
            Real.sqrt_mul (pow_nonneg h1m_nn T) _
        _ ≤ Real.sqrt ((1 - η * wd) ^ T) * (Real.sqrt (frobNormSq W₀) + Real.sqrt (frobNormSq W_S)) :=
            mul_le_mul_of_nonneg_left (sqrt_frobNormSq_sub_le W₀ W_S) (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt ((1 - η * wd) ^ T) * (Real.sqrt (frobNormSq W₀) + B_y / Real.sqrt wd) :=
            mul_le_mul_of_nonneg_left (by linarith [hW_bd.2]) (Real.sqrt_nonneg _)
    have hopt'_T : Real.sqrt (frobNormSq (fun c j => W_S' c j - W'_T c j)) ≤
        Real.sqrt ((1 - η * wd) ^ T) * (Real.sqrt (frobNormSq W₀) + B_y / Real.sqrt wd) := by
      rw [hsym']
      calc Real.sqrt (frobNormSq (fun c j => W'_T c j - W_S' c j))
          ≤ Real.sqrt ((1 - η * wd) ^ T * frobNormSq (fun c j => W₀ c j - W_S' c j)) :=
            Real.sqrt_le_sqrt (hconv'.2.1 T)
        _ = Real.sqrt ((1 - η * wd) ^ T) * Real.sqrt (frobNormSq (fun c j => W₀ c j - W_S' c j)) :=
            Real.sqrt_mul (pow_nonneg h1m_nn T) _
        _ ≤ Real.sqrt ((1 - η * wd) ^ T) * (Real.sqrt (frobNormSq W₀) + Real.sqrt (frobNormSq W_S')) :=
            mul_le_mul_of_nonneg_left (sqrt_frobNormSq_sub_le W₀ W_S') (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt ((1 - η * wd) ^ T) * (Real.sqrt (frobNormSq W₀) + B_y / Real.sqrt wd) :=
            mul_le_mul_of_nonneg_left (by linarith [hW'_bd.2]) (Real.sqrt_nonneg _)
    linarith
  refine ⟨hstab_min, hstab_T, ?_⟩
  -- Part 3: Pointwise prediction stability
  intro T x c
  have hsub_pred :
      spectralPred Φ (empRidgeGDTrajectory Φ η wd S W₀ T) x c -
      spectralPred Φ (empRidgeGDTrajectory Φ η wd S' W₀ T) x c =
      spectralPred Φ (fun c' j =>
        empRidgeGDTrajectory Φ η wd S W₀ T c' j - empRidgeGDTrajectory Φ η wd S' W₀ T c' j) x c := by
    unfold spectralPred
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsub_pred]
  exact le_trans (abs_spectralPred_le Φ _ x c hR (hΦ x)) (mul_le_mul_of_nonneg_left (hstab_T T) hR_nn)

/-- Exact population risk formula under `SpectralProjGram Φ P α`:
`popSqRisk Φ T W = (α / 2) * ‖P(W - W*)‖_F² ≤ (α / 2) * ‖W - W*‖_F²` for EVERY `W : Y → J → ℝ`
(without requiring `W` to be `P`-aligned!). -/
theorem popSqRisk_le_spectral_sqDist [Fintype X] {Φ : X → J → ℝ} {P : (J → ℝ) → (J → ℝ)} {α : ℝ}
    (hG : SpectralProjGram Φ P α)
    {T : X → Y → ℝ} {W_star : Y → J → ℝ}
    (hreal : ∀ x y, T x y = spectralPred Φ W_star x y) (W : Y → J → ℝ) :
    popSqRisk Φ T W_star = 0 ∧
    popSqRisk Φ T W ≤ (α / 2) * frobNormSq (fun y j => W y j - W_star y j) := by
  have hzero : popSqRisk Φ T W_star = 0 := by
    unfold popSqRisk
    have hsum0 : (∑ x : X, ∑ y : Y, (spectralPred Φ W_star x y - T x y) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by rw [hreal x y]; ring
    rw [hsum0, mul_zero]
  refine ⟨hzero, ?_⟩
  -- Step 1: Prove orthogonal-projection contraction `∑ j, (P v j)² ≤ ∑ j, (v j)²` from `SpectralProjGram`
  have hP_norm_le : ∀ v : J → ℝ, (∑ j : J, (P v j) ^ 2) ≤ ∑ j : J, (v j) ^ 2 := by
    intro v
    have hgram_self : ∀ u : J → ℝ,
        (1 / (Fintype.card X : ℝ)) * (∑ x : X, (∑ j : J, v j * Φ x j) * (∑ j' : J, u j' * Φ x j')) =
        α * ∑ j' : J, P v j' * u j' := by
      intro u
      have hswap :
          (∑ x : X, (∑ j : J, v j * Φ x j) * (∑ j' : J, u j' * Φ x j')) =
          ∑ j' : J, u j' * (∑ x : X, (∑ j : J, v j * Φ x j) * Φ x j') := by
        calc (∑ x : X, (∑ j : J, v j * Φ x j) * (∑ j' : J, u j' * Φ x j'))
            = ∑ x : X, ∑ j' : J, u j' * ((∑ j : J, v j * Φ x j) * Φ x j') := by
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j' _ => by ring
          _ = ∑ j' : J, ∑ x : X, u j' * ((∑ j : J, v j * Φ x j) * Φ x j') := Finset.sum_comm
          _ = ∑ j' : J, u j' * (∑ x : X, (∑ j : J, v j * Φ x j) * Φ x j') :=
                Finset.sum_congr rfl fun j' _ => (Finset.mul_sum _ _ _).symm
      rw [hswap, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j' _ => ?_
      have hg := hG.gram_eq v j'
      calc (1 / (Fintype.card X : ℝ)) * (u j' * ∑ x : X, (∑ j : J, v j * Φ x j) * Φ x j')
          = u j' * ((1 / (Fintype.card X : ℝ)) * ∑ x : X, (∑ j : J, v j * Φ x j) * Φ x j') := by
            ring
        _ = u j' * (α * P v j') := by rw [hg]
        _ = α * (P v j' * u j') := by ring
    have heq1 := hgram_self v
    have heq2 := hgram_self (P v)
    have hpred_eq :
        (∑ x : X, (∑ j : J, v j * Φ x j) * (∑ j' : J, P v j' * Φ x j')) =
        ∑ x : X, (∑ j : J, v j * Φ x j) * (∑ j' : J, v j' * Φ x j') := by
      refine Finset.sum_congr rfl fun x _ => by rw [hG.pred_proj v x]
    rw [hpred_eq, heq1] at heq2
    have hα_ne : α ≠ 0 := ne_of_gt hG.alpha_pos
    have hinner_eq : (∑ j : J, P v j * v j) = ∑ j : J, (P v j) ^ 2 := by
      have hmul := mul_left_cancel₀ hα_ne heq2
      simpa [sq] using hmul
    have hdiff_nn : 0 ≤ ∑ j : J, (v j - P v j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : (∑ j : J, (v j - P v j) ^ 2) =
        (∑ j : J, (v j) ^ 2) - 2 * (∑ j : J, P v j * v j) + (∑ j : J, (P v j) ^ 2) := by
      have hpt : ∀ j : J, (v j - P v j) ^ 2 = (v j) ^ 2 - 2 * (P v j * v j) + (P v j) ^ 2 :=
        fun _ => by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith
  -- Step 2: Evaluate `popSqRisk Φ T W` via `SpectralProjGram`
  let Δ : Y → J → ℝ := fun y j => W y j - W_star y j
  have hpop_eq : popSqRisk Φ T W = (α / 2) * ∑ y : Y, ∑ j : J, (P (Δ y) j) ^ 2 := by
    unfold popSqRisk
    have hdiff : ∀ x y, spectralPred Φ W x y - T x y = spectralPred Φ Δ x y := by
      intro x y
      rw [hreal x y]
      unfold spectralPred
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by dsimp only [Δ]; ring
    simp_rw [hdiff]
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hsq : (∑ x : X, (spectralPred Φ Δ x y) ^ 2) =
        ∑ x : X, (∑ j : J, Δ y j * Φ x j) * (∑ j' : J, P (Δ y) j' * Φ x j') := by
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold spectralPred
      rw [hG.pred_proj (Δ y) x, sq]
    have hswap :
        (∑ x : X, (∑ j : J, Δ y j * Φ x j) * (∑ j' : J, P (Δ y) j' * Φ x j')) =
        ∑ j' : J, P (Δ y) j' * (∑ x : X, (∑ j : J, Δ y j * Φ x j) * Φ x j') := by
      calc (∑ x : X, (∑ j : J, Δ y j * Φ x j) * (∑ j' : J, P (Δ y) j' * Φ x j'))
          = ∑ x : X, ∑ j' : J, P (Δ y) j' * ((∑ j : J, Δ y j * Φ x j) * Φ x j') := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j' _ => by ring
        _ = ∑ j' : J, ∑ x : X, P (Δ y) j' * ((∑ j : J, Δ y j * Φ x j) * Φ x j') := Finset.sum_comm
        _ = ∑ j' : J, P (Δ y) j' * (∑ x : X, (∑ j : J, Δ y j * Φ x j) * Φ x j') :=
              Finset.sum_congr rfl fun j' _ => (Finset.mul_sum _ _ _).symm
    rw [hsq, hswap]
    have hterm : (1 / (Fintype.card X : ℝ)) *
        (∑ j' : J, P (Δ y) j' * (∑ x : X, (∑ j : J, Δ y j * Φ x j) * Φ x j')) =
        α * ∑ j' : J, (P (Δ y) j') ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j' _ => ?_
      have hg := hG.gram_eq (Δ y) j'
      calc (1 / (Fintype.card X : ℝ)) * (P (Δ y) j' * ∑ x : X, (∑ j : J, Δ y j * Φ x j) * Φ x j')
          = P (Δ y) j' * ((1 / (Fintype.card X : ℝ)) * ∑ x : X, (∑ j : J, Δ y j * Φ x j) * Φ x j') := by
            ring
        _ = P (Δ y) j' * (α * P (Δ y) j') := by rw [hg]
        _ = α * (P (Δ y) j') ^ 2 := by ring
    calc (1 / (2 * (Fintype.card X : ℝ))) *
          (∑ j' : J, P (Δ y) j' * (∑ x : X, (∑ j : J, Δ y j * Φ x j) * Φ x j'))
        = (1 / 2 : ℝ) * ((1 / (Fintype.card X : ℝ)) *
            ∑ j' : J, P (Δ y) j' * (∑ x : X, (∑ j : J, Δ y j * Φ x j) * Φ x j')) := by ring
      _ = (1 / 2 : ℝ) * (α * ∑ j' : J, (P (Δ y) j') ^ 2) := by rw [hterm]
      _ = (α / 2) * ∑ j' : J, (P (Δ y) j') ^ 2 := by ring
  rw [hpop_eq]
  unfold frobNormSq
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hP_norm_le (Δ y))
    (by linarith [hG.alpha_pos])

/-- **Theorem 1D (`finiteSample_gd_endToEnd_popRisk_decomposition`, Fixed Feature Map / Frozen Backbone):**
for ANY fixed finite training sample `S : Fin n → X × (Y → ℝ)` (`n ≥ 1`), ANY initialization `W₀`,
ANY step `t : ℕ`, bounded fixed feature map `Φ` (frozen backbone, `‖Φ(x)‖² ≤ R_sq`) satisfying
`SpectralProjGram Φ P α`, weight decay `wd > 0`, and step size `0 < η ≤ 1 / (R_sq + wd)`, letting
`W_wd* = (α / (α + wd)) • W*` be the population ridge minimizer and `W_S*` be the empirical ridge
minimizer (`empRidgeGrad Φ wd S W_S* = 0`), proves the **deterministic 3-term
optimization-plus-estimation population excess-risk decomposition** (holding pointwise for every
fixed sample `S`, leaving the empirical-to-population estimation gap `frobNormSq (W_S - W_wd*)`
and gradient-deviation term `(1 / wd²) ‖∇L_S(W_wd*) - ∇L_pop(W_wd*)‖_F²` explicit rather than
bounding them in probability via finite-sample concentration):
1. **Optimal population risk vanishes:** `popSqRisk Φ T W* = 0`.
2. **Deterministic 3-term optimization-plus-estimation excess-risk decomposition (keeping the
   empirical-to-population estimation gap `frobNormSq (W_S - W_wd*)` explicit):**
   `popSqRisk Φ T (W_S(t)) - popSqRisk Φ T W* ≤ (3 α / 2) * ((1 - η wd)^t ‖W₀ - W_S*‖_F² + ‖W_S* - W_wd*‖_F² + (wd / (α + wd))² ‖W*‖_F²)`
   explicitly separating: (i) finite-sample optimization error `O((1 - η wd)^t)`, (ii) the explicit
   empirical-to-population ridge estimation gap `frobNormSq (W_S - W_wd*)` (left explicit rather
   than bounded in probability or expectation via finite-sample concentration), and
   (iii) weight-decay regularization bias `O(wd²)`.
3. **Explicit deterministic gradient-deviation control of the estimation gap at `W_wd*`:**
   `‖W_S* - W_wd*‖_F² ≤ (1 / wd²) * ‖∇L_S(W_wd*) - ∇L_pop(W_wd*)‖_F²`
   (left explicit rather than bounded in probability via finite-sample concentration). -/
theorem finiteSample_gd_endToEnd_popRisk_decomposition [Fintype X] {n : ℕ} (hn : 1 ≤ n)
    {Φ : X → J → ℝ} {P : (J → ℝ) → (J → ℝ)} {α : ℝ}
    (hG : SpectralProjGram Φ P α)
    {T : X → Y → ℝ} {W_star : Y → J → ℝ}
    (hWstar_P : ∀ y : Y, P (W_star y) = W_star y)
    (hreal : ∀ x y, T x y = spectralPred Φ W_star x y)
    {wd R_sq η : ℝ} (hwd : 0 < wd) (hR : 0 ≤ R_sq)
    (hΦ : ∀ x : X, ∑ j : J, (Φ x j) ^ 2 ≤ R_sq)
    (hη0 : 0 < η) (hη_le : η ≤ 1 / (R_sq + wd))
    (S : Fin n → X × (Y → ℝ)) (W₀ W_S : Y → J → ℝ)
    (hopt : ∀ c j, empRidgeGrad Φ wd S W_S c j = 0) :
    popSqRisk Φ T W_star = 0 ∧
    (∀ t : ℕ,
      popSqRisk Φ T (empRidgeGDTrajectory Φ η wd S W₀ t) - popSqRisk Φ T W_star ≤
        (3 * α / 2) *
          ((1 - η * wd) ^ t * frobNormSq (fun c j => W₀ c j - W_S c j) +
           frobNormSq (fun c j => W_S c j - (α / (α + wd)) * W_star c j) +
           (wd / (α + wd)) ^ 2 * frobNormSq W_star)) ∧
    (frobNormSq (fun c j => W_S c j - (α / (α + wd)) * W_star c j) ≤
      (1 / wd ^ 2) *
        frobNormSq (fun c j =>
          empRidgeGrad Φ wd S (fun y k => (α / (α + wd)) * W_star y k) c j -
          spectralGrad Φ T wd (fun y k => (α / (α + wd)) * W_star y k) c j)) := by
  have hα_pos : 0 < α := hG.alpha_pos
  have hαwd_pos : 0 < α + wd := by linarith
  have hαwd_ne : α + wd ≠ 0 := ne_of_gt hαwd_pos
  let W_wd : Y → J → ℝ := fun y j => (α / (α + wd)) * W_star y j
  have hpop0 := (popSqRisk_le_spectral_sqDist hG hreal W_star).1
  have hconv := empRidge_gd_exact_finiteSample_convergence hn Φ hwd hR hΦ hη0 hη_le S W₀ W_S hopt
  -- Regularization bias exact identity: `‖W_wd - W*‖_F² = (wd / (α + wd))² * ‖W*‖_F²`
  have hbias : frobNormSq (fun c j => W_wd c j - W_star c j) =
      (wd / (α + wd)) ^ 2 * frobNormSq W_star := by
    have hfun : (fun c j => W_wd c j - W_star c j) = fun c j => (-(wd / (α + wd))) * W_star c j := by
      funext c j
      dsimp only [W_wd]
      field_simp [hαwd_ne]
      ring
    rw [hfun, frobNormSq_smul, neg_sq]
  -- Population gradient vanishes at `W_wd`
  have hpop_grad0 : ∀ c j, spectralGrad Φ T wd W_wd c j = 0 := by
    intro c j
    rw [spectralGrad_eq_proj hG hWstar_P hreal wd W_wd c j]
    have hP_wd : P (W_wd c) = W_wd c := by
      have h1 := hG.proj_linear (α / (α + wd)) 0 (W_star c) (W_star c)
      have harg : (fun k => (α / (α + wd)) * W_star c k + 0 * W_star c k) = W_wd c := by
        funext k; dsimp only [W_wd]; ring
      rw [harg, hWstar_P c] at h1
      funext k
      have hk := congrFun h1 k
      dsimp only [W_wd]
      linarith
    rw [hP_wd]
    dsimp only [W_wd]
    field_simp [hαwd_ne]
    ring
  -- Empirical-to-population ridge gap bound via strong monotonicity
  have hgap : frobNormSq (fun c j => W_S c j - W_wd c j) ≤
      (1 / wd ^ 2) *
        frobNormSq (fun c j => empRidgeGrad Φ wd S W_wd c j - spectralGrad Φ T wd W_wd c j) := by
    have hmono := (empRidgeLoss_stronglyConvex_and_smooth hn Φ hwd hR hΦ S W_S W_wd).2.2.1
    have hsym_norm : frobNormSq (fun c j => W_wd c j - W_S c j) =
        frobNormSq (fun c j => W_S c j - W_wd c j) := by
      unfold frobNormSq
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => by ring
    have hg_eq : (fun c j => empRidgeGrad Φ wd S W_wd c j - empRidgeGrad Φ wd S W_S c j) =
        fun c j => empRidgeGrad Φ wd S W_wd c j - spectralGrad Φ T wd W_wd c j := by
      funext c j; rw [hopt c j, hpop_grad0 c j]
    rw [hsym_norm, hg_eq] at hmono
    have hcs := frobInner_le_sqrt_mul_sqrt
      (fun c j => empRidgeGrad Φ wd S W_wd c j - spectralGrad Φ T wd W_wd c j)
      (fun c j => W_wd c j - W_S c j)
    rw [hsym_norm] at hcs
    set g_diff : Y → J → ℝ := fun c j => empRidgeGrad Φ wd S W_wd c j - spectralGrad Φ T wd W_wd c j
    set δ : ℝ := Real.sqrt (frobNormSq (fun c j => W_S c j - W_wd c j))
    have hδ_nn : 0 ≤ δ := Real.sqrt_nonneg _
    have hδ_sq : frobNormSq (fun c j => W_S c j - W_wd c j) = δ ^ 2 :=
      (Real.sq_sqrt (frobNormSq_nonneg _)).symm
    have hchain : wd * δ ^ 2 ≤ Real.sqrt (frobNormSq g_diff) * δ := by
      rw [← hδ_sq]; exact le_trans hmono hcs
    have hwd_δ : wd * δ ≤ Real.sqrt (frobNormSq g_diff) := by
      by_cases hδ0 : δ = 0
      · rw [hδ0, mul_zero]; exact Real.sqrt_nonneg _
      · have hδ_pos : 0 < δ := lt_of_le_of_ne hδ_nn (Ne.symm hδ0)
        nlinarith
    have hsq_le : (wd * δ) ^ 2 ≤ frobNormSq g_diff := by
      calc (wd * δ) ^ 2 ≤ (Real.sqrt (frobNormSq g_diff)) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (le_of_lt hwd) hδ_nn) hwd_δ 2
        _ = frobNormSq g_diff := Real.sq_sqrt (frobNormSq_nonneg _)
    rw [hδ_sq]
    have hwd2_pos : 0 < wd ^ 2 := sq_pos_of_pos hwd
    calc δ ^ 2 = (1 / wd ^ 2) * (wd * δ) ^ 2 := by field_simp [ne_of_gt hwd]
      _ ≤ (1 / wd ^ 2) * frobNormSq g_diff := mul_le_mul_of_nonneg_left hsq_le (by positivity)
  refine ⟨hpop0, ?_, hgap⟩
  intro t
  set W_t := empRidgeGDTrajectory Φ η wd S W₀ t
  have hpop_le := (popSqRisk_le_spectral_sqDist hG hreal W_t).2
  have hsplit : (fun c j => W_t c j - W_star c j) =
      fun c j => (W_t c j - W_S c j) + (W_S c j - W_wd c j) + (W_wd c j - W_star c j) := by
    funext c j; ring
  have h3 := frobNormSq_three_add_le
    (fun c j => W_t c j - W_S c j)
    (fun c j => W_S c j - W_wd c j)
    (fun c j => W_wd c j - W_star c j)
  rw [← hsplit, hbias] at h3
  have hopt_t := hconv.2.1 t
  rw [hpop0, sub_zero]
  calc popSqRisk Φ T W_t
      ≤ (α / 2) * frobNormSq (fun c j => W_t c j - W_star c j) := hpop_le
    _ ≤ (α / 2) * (3 * (frobNormSq (fun c j => W_t c j - W_S c j) +
          frobNormSq (fun c j => W_S c j - W_wd c j) +
          (wd / (α + wd)) ^ 2 * frobNormSq W_star)) :=
        mul_le_mul_of_nonneg_left h3 (by linarith)
    _ ≤ (α / 2) * (3 * ((1 - η * wd) ^ t * frobNormSq (fun c j => W₀ c j - W_S c j) +
          frobNormSq (fun c j => W_S c j - W_wd c j) +
          (wd / (α + wd)) ^ 2 * frobNormSq W_star)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) (by linarith)
    _ = (3 * α / 2) * ((1 - η * wd) ^ t * frobNormSq (fun c j => W₀ c j - W_S c j) +
          frobNormSq (fun c j => W_S c j - W_wd c j) +
          (wd / (α + wd)) ^ 2 * frobNormSq W_star) := by ring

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

end FiniteSampleRidgeGD

/-! ## Section 2: Complete 3-Axis Predictive Phase Diagrams (`η`, `wd`, `a₀`) -/

section PhaseDiagrams

/-! ### 2A. Learning-Rate Stability vs. Divergence Phase Diagram -/

/-- **Learning-Rate Stability, Critical Oscillation & Divergence Phase Diagram (`lr_phase_diagram`):**
under `SpectralProjGram Φ P α`, `wd ≥ 0`, and `μ = α + wd > 0`, characterizes the exact global
behavior of spectral GD across all three learning-rate regimes for arbitrary initialization `W₀`:
1. **Convergent regime (`0 < η < 2 / μ`):** `|1 - η μ| < 1`, exact geometric decay
   `|e(t)| = |1 - η μ|^t |e(0)|`, and `|e(t)| → 0` as `t → ∞`.
2. **Critical boundary (`η = 2 / μ`):** constant amplitude `|e(t)| = |e(0)|` for all `t`, never
   converging to `0` whenever `e(0) ≠ 0`.
3. **Divergent regime (`η > 2 / μ`):** `|1 - η μ| > 1` and strict exponential divergence
   `Filter.Tendsto (fun t => |e(t)|) Filter.atTop Filter.atTop` whenever `e(0) ≠ 0`. -/
theorem lr_phase_diagram {X Y J : Type*} [Fintype X] [Fintype Y] [Fintype J]
    {Φ : X → J → ℝ} {P : (J → ℝ) → (J → ℝ)} {α : ℝ}
    (hG : SpectralProjGram Φ P α)
    {T : X → Y → ℝ} {W_star : Y → J → ℝ}
    (hWstar_P : ∀ y : Y, P (W_star y) = W_star y)
    (hreal : ∀ x y, T x y = spectralPred Φ W_star x y)
    {wd : ℝ} (hwd : 0 ≤ wd) (W₀ : Y → J → ℝ) :
    (∀ η : ℝ, 0 < η → η < 2 / (α + wd) →
      |1 - η * (α + wd)| < 1 ∧
      (∀ (t : ℕ) (y : Y) (j : J),
        |P (spectralGDTrajectory Φ T η wd W₀ t y) j - (α / (α + wd)) * W_star y j| =
          |1 - η * (α + wd)| ^ t * |P (W₀ y) j - (α / (α + wd)) * W_star y j|) ∧
      (∀ (y : Y) (j : J),
        Filter.Tendsto
          (fun t : ℕ => |P (spectralGDTrajectory Φ T η wd W₀ t y) j - (α / (α + wd)) * W_star y j|)
          Filter.atTop (nhds 0))) ∧
    (∀ (t : ℕ) (y : Y) (j : J),
      |P (spectralGDTrajectory Φ T (2 / (α + wd)) wd W₀ t y) j - (α / (α + wd)) * W_star y j| =
        |P (W₀ y) j - (α / (α + wd)) * W_star y j| ∧
      (P (W₀ y) j ≠ (α / (α + wd)) * W_star y j →
        ¬ Filter.Tendsto
          (fun k : ℕ =>
            |P (spectralGDTrajectory Φ T (2 / (α + wd)) wd W₀ k y) j - (α / (α + wd)) * W_star y j|)
          Filter.atTop (nhds 0))) ∧
    (∀ η : ℝ, 2 / (α + wd) < η →
      1 < |1 - η * (α + wd)| ∧
      (∀ (y : Y) (j : J), P (W₀ y) j ≠ (α / (α + wd)) * W_star y j →
        Filter.Tendsto
          (fun t : ℕ => |P (spectralGDTrajectory Φ T η wd W₀ t y) j - (α / (α + wd)) * W_star y j|)
          Filter.atTop Filter.atTop)) := by
  have hμ_pos : 0 < α + wd := by linarith [hG.alpha_pos]
  have hμ_ne : α + wd ≠ 0 := ne_of_gt hμ_pos
  have herr_abs : ∀ (η : ℝ) (t : ℕ) (y : Y) (j : J),
      |P (spectralGDTrajectory Φ T η wd W₀ t y) j - (α / (α + wd)) * W_star y j| =
        |1 - η * (α + wd)| ^ t * |P (W₀ y) j - (α / (α + wd)) * W_star y j| := by
    intro η t y j
    have htraj := (spectral_gd_exact_trajectory hG hWstar_P hreal (η := η) hwd W₀ t).1 y j
    rw [htraj, abs_mul, abs_pow]
  refine ⟨?_, ?_, ?_⟩
  · -- Regime I: Convergent (`0 < η < 2 / μ`)
    intro η hη0 hη_lt
    have hημ_pos : 0 < η * (α + wd) := mul_pos hη0 hμ_pos
    have hημ_lt2 : η * (α + wd) < 2 := (lt_div_iff₀ hμ_pos).mp hη_lt
    have hr_lt1 : |1 - η * (α + wd)| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    refine ⟨hr_lt1, fun t y j => herr_abs η t y j, ?_⟩
    intro y j
    have hfun : (fun t : ℕ =>
        |P (spectralGDTrajectory Φ T η wd W₀ t y) j - (α / (α + wd)) * W_star y j|) =
        fun t : ℕ => |1 - η * (α + wd)| ^ t * |P (W₀ y) j - (α / (α + wd)) * W_star y j| :=
      funext fun t => herr_abs η t y j
    rw [hfun]
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg (1 - η * (α + wd))) hr_lt1
    simpa [zero_mul] using hpow.mul_const |P (W₀ y) j - (α / (α + wd)) * W_star y j|
  · -- Regime II: Critical boundary (`η = 2 / μ`)
    have hcrit : 1 - (2 / (α + wd)) * (α + wd) = -1 := by
      rw [div_mul_cancel₀ _ hμ_ne]; norm_num
    have habs_crit : |1 - (2 / (α + wd)) * (α + wd)| = 1 := by rw [hcrit]; norm_num
    intro t y j
    have hconst : ∀ k : ℕ,
        |P (spectralGDTrajectory Φ T (2 / (α + wd)) wd W₀ k y) j - (α / (α + wd)) * W_star y j| =
          |P (W₀ y) j - (α / (α + wd)) * W_star y j| := by
      intro k
      rw [herr_abs (2 / (α + wd)) k y j, habs_crit, one_pow, one_mul]
    refine ⟨hconst t, ?_⟩
    intro hne htend
    have hfun : (fun k : ℕ =>
        |P (spectralGDTrajectory Φ T (2 / (α + wd)) wd W₀ k y) j - (α / (α + wd)) * W_star y j|) =
        fun _ : ℕ => |P (W₀ y) j - (α / (α + wd)) * W_star y j| := funext hconst
    rw [hfun, tendsto_const_nhds_iff] at htend
    exact hne (sub_eq_zero.mp (abs_eq_zero.mp htend))
  · -- Regime III: Divergent (`η > 2 / μ`)
    intro η hη_gt
    have hημ_gt2 : 2 < η * (α + wd) := (div_lt_iff₀ hμ_pos).mp hη_gt
    have hr_gt1 : 1 < |1 - η * (α + wd)| := by
      rw [abs_of_neg (by linarith)]; linarith
    refine ⟨hr_gt1, ?_⟩
    intro y j hne
    have hfun : (fun t : ℕ =>
        |P (spectralGDTrajectory Φ T η wd W₀ t y) j - (α / (α + wd)) * W_star y j|) =
        fun t : ℕ => |1 - η * (α + wd)| ^ t * |P (W₀ y) j - (α / (α + wd)) * W_star y j| :=
      funext fun t => herr_abs η t y j
    rw [hfun]
    have he0_pos : 0 < |P (W₀ y) j - (α / (α + wd)) * W_star y j| :=
      abs_pos.mpr (sub_ne_zero.mpr hne)
    exact (tendsto_pow_atTop_atTop_of_one_lt hr_gt1).atTop_mul_const he0_pos

/-- **Fine-Grained Learning-Rate Sub-Regimes (`lr_phase_monotone_vs_oscillatory`):**
refines `lr_phase_diagram` with:
1. Monotone non-oscillatory decay for `0 < η ≤ 1 / μ`,
2. Sign-alternating oscillatory convergence for `1 / μ < η < 2 / μ`,
3. Exact period-2 oscillation `e(t + 2) = e(t)` at `η = 2 / μ`,
4. Explicit unboundedness `∀ M, ∃ T, ∀ t ≥ T, M ≤ |e(t)|` for `η > 2 / μ`. -/
theorem lr_phase_monotone_vs_oscillatory {X Y J : Type*} [Fintype X] [Fintype Y] [Fintype J]
    {Φ : X → J → ℝ} {P : (J → ℝ) → (J → ℝ)} {α : ℝ}
    (hG : SpectralProjGram Φ P α)
    {T : X → Y → ℝ} {W_star : Y → J → ℝ}
    (hWstar_P : ∀ y : Y, P (W_star y) = W_star y)
    (hreal : ∀ x y, T x y = spectralPred Φ W_star x y)
    {wd : ℝ} (hwd : 0 ≤ wd) (W₀ : Y → J → ℝ) :
    (∀ η : ℝ, 0 < η → η ≤ 1 / (α + wd) → ∀ (t : ℕ) (y : Y) (j : J),
      0 ≤ (P (spectralGDTrajectory Φ T η wd W₀ t y) j - (α / (α + wd)) * W_star y j) *
        (P (W₀ y) j - (α / (α + wd)) * W_star y j)) ∧
    (∀ η : ℝ, 1 / (α + wd) < η → η < 2 / (α + wd) → ∀ (t : ℕ) (y : Y) (j : J),
      (P (spectralGDTrajectory Φ T η wd W₀ (t + 1) y) j - (α / (α + wd)) * W_star y j) *
        (P (spectralGDTrajectory Φ T η wd W₀ t y) j - (α / (α + wd)) * W_star y j) ≤ 0) ∧
    (∀ (t : ℕ) (y : Y) (j : J),
      P (spectralGDTrajectory Φ T (2 / (α + wd)) wd W₀ (t + 2) y) j =
        P (spectralGDTrajectory Φ T (2 / (α + wd)) wd W₀ t y) j) ∧
    (∀ η : ℝ, 2 / (α + wd) < η → ∀ (y : Y) (j : J),
      P (W₀ y) j ≠ (α / (α + wd)) * W_star y j →
      ∀ M : ℝ, ∃ N : ℕ, ∀ t : ℕ, N ≤ t →
        M ≤ |P (spectralGDTrajectory Φ T η wd W₀ t y) j - (α / (α + wd)) * W_star y j|) := by
  have hμ_pos : 0 < α + wd := by linarith [hG.alpha_pos]
  have hμ_ne : α + wd ≠ 0 := ne_of_gt hμ_pos
  have hpd := lr_phase_diagram hG hWstar_P hreal hwd W₀
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro η _ hη_le t y j
    have hημ_le : η * (α + wd) ≤ 1 := (le_div_iff₀ hμ_pos).mp hη_le
    have htraj := (spectral_gd_exact_trajectory hG hWstar_P hreal (η := η) hwd W₀ t).1 y j
    rw [htraj]
    have hsq : ((1 - η * (α + wd)) ^ t * (P (W₀ y) j - (α / (α + wd)) * W_star y j)) *
        (P (W₀ y) j - (α / (α + wd)) * W_star y j) =
        (1 - η * (α + wd)) ^ t * (P (W₀ y) j - (α / (α + wd)) * W_star y j) ^ 2 := by ring
    rw [hsq]
    exact mul_nonneg (pow_nonneg (by linarith) t) (sq_nonneg _)
  · intro η hη_gt _ t y j
    have hημ_gt : 1 < η * (α + wd) := (div_lt_iff₀ hμ_pos).mp hη_gt
    have ht1 := (spectral_gd_exact_trajectory hG hWstar_P hreal (η := η) hwd W₀ (t + 1)).1 y j
    have ht0 := (spectral_gd_exact_trajectory hG hWstar_P hreal (η := η) hwd W₀ t).1 y j
    rw [ht1, ht0, pow_succ']
    have hfac : ((1 - η * (α + wd)) * (1 - η * (α + wd)) ^ t *
          (P (W₀ y) j - (α / (α + wd)) * W_star y j)) *
        ((1 - η * (α + wd)) ^ t * (P (W₀ y) j - (α / (α + wd)) * W_star y j)) =
        (1 - η * (α + wd)) *
          (((1 - η * (α + wd)) ^ t * (P (W₀ y) j - (α / (α + wd)) * W_star y j)) ^ 2) := by ring
    rw [hfac]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  · intro t y j
    have ht2 := (spectral_gd_exact_trajectory hG hWstar_P hreal (η := 2 / (α + wd)) hwd W₀ (t + 2)).1 y j
    have ht0 := (spectral_gd_exact_trajectory hG hWstar_P hreal (η := 2 / (α + wd)) hwd W₀ t).1 y j
    have hcrit : 1 - (2 / (α + wd)) * (α + wd) = -1 := by rw [div_mul_cancel₀ _ hμ_ne]; norm_num
    rw [hcrit] at ht2 ht0
    have hpow2 : (-1 : ℝ) ^ (t + 2) = (-1 : ℝ) ^ t := by rw [pow_add]; norm_num
    rw [hpow2] at ht2
    linarith
  · intro η hη_gt y j hne M
    have htend := (hpd.2.2 η hη_gt).2 y j hne
    exact Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp htend M)

/-- **Single-Purpose Learning-Rate Stability Convergence Theorem (`spectral_gd_converges_of_lr_stable`):**
under `SpectralProjGram Φ P α`, `0 ≤ wd`, and a stable learning rate `0 < η < 2 / (α + wd)`,
every projected spectral GD coordinate converges to the ridge fixed point `(α / (α + wd)) * W_star`.
Dropping the hypothesis `η < 2 / (α + wd)` genuinely refutes this conclusion (witnessed by
`ExpandedWitnesses.countermodel_drop_lr_stability_bound`). -/
theorem spectral_gd_converges_of_lr_stable {X Y J : Type*} [Fintype X] [Fintype Y] [Fintype J]
    {Φ : X → J → ℝ} {P : (J → ℝ) → (J → ℝ)} {α : ℝ}
    (hG : SpectralProjGram Φ P α)
    {T : X → Y → ℝ} {W_star : Y → J → ℝ}
    (hWstar_P : ∀ y : Y, P (W_star y) = W_star y)
    (hreal : ∀ x y, T x y = spectralPred Φ W_star x y)
    {wd η : ℝ} (hwd : 0 ≤ wd) (hη0 : 0 < η) (hη_lt : η < 2 / (α + wd))
    (W₀ : Y → J → ℝ) (y : Y) (j : J) :
    Filter.Tendsto
      (fun t : ℕ =>
        |P (spectralGDTrajectory Φ T η wd W₀ t y) j - (α / (α + wd)) * W_star y j|)
      Filter.atTop (nhds 0) :=
  ((lr_phase_diagram hG hWstar_P hreal hwd W₀).1 η hη0 hη_lt).2.2 y j

/-- **Single-Purpose Learning-Rate Instability Divergence Theorem (`spectral_gd_diverges_of_lr_unstable`):**
under `SpectralProjGram Φ P α`, `0 ≤ wd`, an unstable learning rate `2 / (α + wd) < η`, and a
nonzero initial projected error `P (W₀ y) j ≠ (α / (α + wd)) * W_star y j`, the projected error
diverges exponentially to `+∞` (`Filter.Tendsto (fun t => |e(t)|) Filter.atTop Filter.atTop`).
Provides a distinct declaration pairing with `spectral_gd_converges_of_lr_stable` for a
non-self-referential learning-rate stability bracket. -/
theorem spectral_gd_diverges_of_lr_unstable {X Y J : Type*} [Fintype X] [Fintype Y] [Fintype J]
    {Φ : X → J → ℝ} {P : (J → ℝ) → (J → ℝ)} {α : ℝ}
    (hG : SpectralProjGram Φ P α)
    {T : X → Y → ℝ} {W_star : Y → J → ℝ}
    (hWstar_P : ∀ y : Y, P (W_star y) = W_star y)
    (hreal : ∀ x y, T x y = spectralPred Φ W_star x y)
    {wd η : ℝ} (hwd : 0 ≤ wd) (hη_gt : 2 / (α + wd) < η)
    (W₀ : Y → J → ℝ) (y : Y) (j : J)
    (hne : P (W₀ y) j ≠ (α / (α + wd)) * W_star y j) :
    Filter.Tendsto
      (fun t : ℕ =>
        |P (spectralGDTrajectory Φ T η wd W₀ t y) j - (α / (α + wd)) * W_star y j|)
      Filter.atTop Filter.atTop :=
  ((lr_phase_diagram hG hWstar_P hreal hwd W₀).2.2 η hη_gt).2 y j hne

/-! ### 2B. Weight-Decay 3-Regime Phase Diagram -/

/-- **Weight-Decay 3-Regime Phase Diagram (`wd_three_regime_phase_diagram`):**
under `SpectralProjGram Φ P α`, proves ALL THREE weight-decay regimes simultaneously:
1. **Regime I (`wd = 0` — Under-regularized / Memorization):** null-space spurious components
   NEVER decay under spectral GD (`W(t) - P(W(t)) = W₀ - P(W₀)` for all `t`), AND zero-gradient
   spurious coordinates NEVER decay under Adam (`θ(t) = θ(0)` for all `t`).
2. **Regime II (`0 < wd < α` — Goldilocks Generalization Window):** strictly positive signal
   retention `α / (α + wd) > 1 / 2`, AND every spurious null-space component decays exponentially
   at rate `(1 - η wd)^t → 0` for `0 < η < 1 / (α + wd)`.
3. **Regime III (`wd` large — Over-regularized Signal Collapse):** for any threshold `0 < τ < 1`
   and `wd > α * (1 / τ - 1)`, signal shrinks strictly below `τ` (`α / (α + wd) < τ` and
   `‖W_wd*‖_F² ≤ τ² ‖W*‖_F²`), with asymptotic collapse `α / (α + wd) → 0` as `wd → ∞`. -/
theorem wd_three_regime_phase_diagram {X Y J : Type*} [Fintype X] [Fintype Y] [Fintype J]
    {Φ : X → J → ℝ} {P : (J → ℝ) → (J → ℝ)} {α : ℝ}
    (hG : SpectralProjGram Φ P α)
    {T : X → Y → ℝ} {W_star : Y → J → ℝ}
    (hWstar_P : ∀ y : Y, P (W_star y) = W_star y)
    (hreal : ∀ x y, T x y = spectralPred Φ W_star x y) :
    (∀ (η : ℝ) (W₀ : Y → J → ℝ) (t : ℕ) (y : Y) (j : J),
      spectralGDTrajectory Φ T η 0 W₀ t y j - P (spectralGDTrajectory Φ T η 0 W₀ t y) j =
        W₀ y j - P (W₀ y) j) ∧
    (∀ (η β₁ β₂ ε : ℝ) (grad : ℕ → (J → ℝ) → (J → ℝ)) (ast₀ : VecAdamState J) (j : J),
      (∀ t w, grad t w j = 0) → ast₀.m1 j = 0 → ast₀.v2 j = 0 → ∀ t : ℕ,
      (vecAdamTrajectory η β₁ β₂ ε grad ast₀ t).params j = ast₀.params j) ∧
    (∀ wd : ℝ, 0 < wd → wd < α →
      (1 / 2 : ℝ) < α / (α + wd) ∧
      (∀ (η : ℝ) (W₀ : Y → J → ℝ), 0 < η → η * (α + wd) < 1 → ∀ (y : Y) (j : J),
        Filter.Tendsto
          (fun t : ℕ =>
            |spectralGDTrajectory Φ T η wd W₀ t y j - P (spectralGDTrajectory Φ T η wd W₀ t y) j|)
          Filter.atTop (nhds 0))) ∧
    (∀ τ wd : ℝ, 0 < τ → τ < 1 → α * (1 / τ - 1) < wd →
      α / (α + wd) < τ ∧
      frobNormSq (fun y j => (α / (α + wd)) * W_star y j) ≤ τ ^ 2 * frobNormSq W_star) ∧
    Filter.Tendsto (fun wd : ℝ => α / (α + wd)) Filter.atTop (nhds 0) := by
  have hα_pos : 0 < α := hG.alpha_pos
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Regime I (GD, `wd = 0`): exact spurious-mode persistence
    intro η W₀ t y j
    have hnull := (spectral_gd_exact_trajectory hG hWstar_P hreal (η := η) (le_refl 0) W₀ t).2.1 y j
    simpa using hnull
  · -- Regime I (Adam, `wd = 0`): exact spurious-mode persistence
    intro η β₁ β₂ ε grad ast₀ j hzg hm0 hv0 t
    exact adam_spurious_mode_persistence η β₁ β₂ ε grad ast₀ j hzg hm0 hv0 t
  · -- Regime II (`0 < wd < α`): Goldilocks margin `> 1/2` and exponential null-space decay
    intro wd hwd0 hwd_lt
    have hαwd_pos : 0 < α + wd := by linarith
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ hαwd_pos]; linarith
    · intro η W₀ hη0 hη_lt y j
      have hηwd_pos : 0 < η * wd := mul_pos hη0 hwd0
      have hηwd_lt1 : η * wd < 1 := by nlinarith
      have h1m_nn : 0 ≤ 1 - η * wd := by linarith
      have h1m_lt1 : 1 - η * wd < 1 := by linarith
      have hfun : (fun t : ℕ =>
          |spectralGDTrajectory Φ T η wd W₀ t y j - P (spectralGDTrajectory Φ T η wd W₀ t y) j|) =
          fun t : ℕ => (1 - η * wd) ^ t * |W₀ y j - P (W₀ y) j| := by
        funext t
        have hnull := (spectral_gd_exact_trajectory hG hWstar_P hreal (η := η) (le_of_lt hwd0) W₀ t).2.1 y j
        rw [hnull, abs_mul, abs_of_nonneg (pow_nonneg h1m_nn t)]
      rw [hfun]
      have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one h1m_nn h1m_lt1
      simpa [zero_mul] using hpow.mul_const |W₀ y j - P (W₀ y) j|
  · -- Regime III (large `wd`): quantitative signal collapse below threshold `τ`
    intro τ wd hτ0 hτ1 hwd_gt
    have h1τ_pos : 0 < 1 / τ - 1 := by
      have hgt1 : 1 < 1 / τ := (lt_div_iff₀ hτ0).mpr (by linarith)
      linarith
    have hwd_pos : 0 < wd := lt_trans (mul_pos hα_pos h1τ_pos) hwd_gt
    have hαwd_pos : 0 < α + wd := by linarith
    have hratio : α / (α + wd) < τ := by
      rw [div_lt_iff₀ hαwd_pos]
      have hmul : α * (1 - τ) < τ * wd := by
        have h1 := mul_lt_mul_of_pos_left hwd_gt hτ0
        have h2 : τ * (α * (1 / τ - 1)) = α * (1 - τ) := by field_simp [ne_of_gt hτ0]
        linarith
      linarith
    refine ⟨hratio, ?_⟩
    rw [frobNormSq_smul]
    have hsq : (α / (α + wd)) ^ 2 ≤ τ ^ 2 :=
      pow_le_pow_left₀ (div_nonneg (le_of_lt hα_pos) (le_of_lt hαwd_pos)) (le_of_lt hratio) 2
    exact mul_le_mul_of_nonneg_right hsq (frobNormSq_nonneg W_star)
  · -- Regime III asymptotic collapse: `α / (α + wd) → 0` as `wd → ∞`
    have hadd : Filter.Tendsto (fun wd : ℝ => α + wd) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_left Filter.atTop α Filter.tendsto_id
    have hinv : Filter.Tendsto (fun wd : ℝ => (α + wd)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hadd
    have hmul : Filter.Tendsto (fun wd : ℝ => α * (α + wd)⁻¹) Filter.atTop (nhds (α * 0)) :=
      hinv.const_mul α
    simpa [div_eq_mul_inv] using hmul

/-- **Single-Purpose Weight-Decay Null-Space Decay Theorem (`spectral_gd_nullspace_decays_of_wd_pos`):**
under `SpectralProjGram Φ P α`, strictly positive weight decay `0 < wd`, and step size
`0 < η`, `η * (α + wd) < 1`, every spurious null-space component `W(t) - P(W(t))` of spectral GD
decays exponentially to `0` as `t → ∞`. Dropping the hypothesis `0 < wd` (setting `wd = 0`)
genuinely refutes this conclusion (witnessed by
`ExpandedWitnesses.countermodel_drop_weight_decay_positive`). -/
theorem spectral_gd_nullspace_decays_of_wd_pos {X Y J : Type*} [Fintype X] [Fintype Y] [Fintype J]
    {Φ : X → J → ℝ} {P : (J → ℝ) → (J → ℝ)} {α : ℝ}
    (hG : SpectralProjGram Φ P α)
    {T : X → Y → ℝ} {W_star : Y → J → ℝ}
    (hWstar_P : ∀ y : Y, P (W_star y) = W_star y)
    (hreal : ∀ x y, T x y = spectralPred Φ W_star x y)
    {wd η : ℝ} (hwd : 0 < wd) (hη0 : 0 < η) (hη_lt : η * (α + wd) < 1)
    (W₀ : Y → J → ℝ) (y : Y) (j : J) :
    Filter.Tendsto
      (fun t : ℕ =>
        |spectralGDTrajectory Φ T η wd W₀ t y j - P (spectralGDTrajectory Φ T η wd W₀ t y) j|)
      Filter.atTop (nhds 0) := by
  have hα_pos : 0 < α := hG.alpha_pos
  have hηwd_pos : 0 < η * wd := mul_pos hη0 hwd
  have hηwd_lt1 : η * wd < 1 := by nlinarith
  have h1m_nn : 0 ≤ 1 - η * wd := by linarith
  have h1m_lt1 : 1 - η * wd < 1 := by linarith
  have hfun : (fun t : ℕ =>
      |spectralGDTrajectory Φ T η wd W₀ t y j - P (spectralGDTrajectory Φ T η wd W₀ t y) j|) =
      fun t : ℕ => (1 - η * wd) ^ t * |W₀ y j - P (W₀ y) j| := by
    funext t
    have hnull := (spectral_gd_exact_trajectory hG hWstar_P hreal (η := η) (le_of_lt hwd) W₀ t).2.1 y j
    rw [hnull, abs_mul, abs_of_nonneg (pow_nonneg h1m_nn t)]
  rw [hfun]
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one h1m_nn h1m_lt1
  simpa [zero_mul] using hpow.mul_const |W₀ y j - P (W₀ y) j|

/-- **Single-Purpose Large Weight-Decay Logit-Margin / Signal-Amplitude Collapse Theorem
(`wd_signal_margin_collapses_of_large_wd`):**
under `SpectralProjGram Φ P α`, for any threshold `0 < τ < 1` and `wd > α * (1 / τ - 1)`, the
ridge-shrunk signal amplitude satisfies `α / (α + wd) < τ` (and `‖W_wd*‖_F² ≤ τ² ‖W*‖_F²`), with
asymptotic collapse `Filter.Tendsto (fun wd => α / (α + wd)) Filter.atTop (nhds 0)`.

**Honesty Note:** on noiseless one-hot targets, scaling all class logits by any strictly positive
factor `α / (α + wd) > 0` preserves argmax (so noiseless 0–1 classification error remains `0` for
every finite `wd > 0`); this is strictly a **logit-margin / signal-amplitude collapse** bound, NOT
a noiseless 0–1 error collapse! -/
theorem wd_signal_margin_collapses_of_large_wd {X Y J : Type*} [Fintype X] [Fintype Y] [Fintype J]
    {Φ : X → J → ℝ} {P : (J → ℝ) → (J → ℝ)} {α : ℝ}
    (hG : SpectralProjGram Φ P α)
    {T : X → Y → ℝ} {W_star : Y → J → ℝ}
    (hWstar_P : ∀ y : Y, P (W_star y) = W_star y)
    (hreal : ∀ x y, T x y = spectralPred Φ W_star x y)
    {τ wd : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hwd_gt : α * (1 / τ - 1) < wd) :
    α / (α + wd) < τ ∧
    frobNormSq (fun y j => (α / (α + wd)) * W_star y j) ≤ τ ^ 2 * frobNormSq W_star ∧
    Filter.Tendsto (fun wd' : ℝ => α / (α + wd')) Filter.atTop (nhds 0) := by
  have h3 := wd_three_regime_phase_diagram hG hWstar_P hreal
  have hcol := h3.2.2.2.1 τ wd hτ0 hτ1 hwd_gt
  exact ⟨hcol.1, hcol.2, h3.2.2.2.2⟩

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

end PhaseDiagrams

/-! ## Section 3: Genuine Coupled 2-Layer Matrix Factorization Dynamics -/

section CoupledMatrixFactorization

open scoped Matrix.Norms.Elementwise

/-- Squared Frobenius norm of a real matrix `M : Matrix (Fin m) (Fin n) ℝ`. -/
def matFrobNormSq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, (M i j) ^ 2

/-- Coupled 2-layer matrix factorization squared loss `(1 / 2) * ‖A * B - M_star‖_F²`. -/
def matrixFactorLoss {d₁ r d₂ : ℕ} (M_star : Matrix (Fin d₁) (Fin d₂) ℝ)
    (A : Matrix (Fin d₁) (Fin r) ℝ) (B : Matrix (Fin r) (Fin d₂) ℝ) : ℝ :=
  (1 / 2 : ℝ) * matFrobNormSq (A * B - M_star)

/-- One coupled 2-layer matrix factorization gradient-descent step on `matrixFactorLoss M_star`:
`A_{t+1} = A_t - η • ((A_t * B_t - M_star) * B_tᵀ)`,
`B_{t+1} = B_t - η • (A_tᵀ * (A_t * B_t - M_star))`. -/
def matrixFactorGDStep {d₁ r d₂ : ℕ} (η : ℝ) (M_star : Matrix (Fin d₁) (Fin d₂) ℝ)
    (AB : Matrix (Fin d₁) (Fin r) ℝ × Matrix (Fin r) (Fin d₂) ℝ) :
    Matrix (Fin d₁) (Fin r) ℝ × Matrix (Fin r) (Fin d₂) ℝ :=
  let R := AB.1 * AB.2 - M_star
  (AB.1 - η • (R * AB.2ᵀ), AB.2 - η • (AB.1ᵀ * R))

/-- Multi-step coupled 2-layer matrix factorization GD trajectory. -/
def matrixFactorGDTrajectory {d₁ r d₂ : ℕ} (η : ℝ) (M_star : Matrix (Fin d₁) (Fin d₂) ℝ)
    (AB₀ : Matrix (Fin d₁) (Fin r) ℝ × Matrix (Fin r) (Fin d₂) ℝ) :
    ℕ → Matrix (Fin d₁) (Fin r) ℝ × Matrix (Fin r) (Fin d₂) ℝ
  | 0 => AB₀
  | t + 1 => matrixFactorGDStep η M_star (matrixFactorGDTrajectory η M_star AB₀ t)

theorem matFrobNormSq_eq_trace {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    matFrobNormSq M = Matrix.trace (Mᵀ * M) := by
  unfold matFrobNormSq
  rw [Matrix.trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

/-- **Genuine Calculus Partial Derivative of `matrixFactorLoss` w.r.t. `A i₀ s₀`:**
equals `((A * B - M_star) * Bᵀ) i₀ s₀`. -/
theorem matrixFactorLoss_hasDerivAt_A {d₁ r d₂ : ℕ} (M_star : Matrix (Fin d₁) (Fin d₂) ℝ)
    (A : Matrix (Fin d₁) (Fin r) ℝ) (B : Matrix (Fin r) (Fin d₂) ℝ)
    (i₀ : Fin d₁) (s₀ : Fin r) :
    HasDerivAt
      (fun x : ℝ => matrixFactorLoss M_star
        (Matrix.of fun i s => if i = i₀ ∧ s = s₀ then x else A i s) B)
      (((A * B - M_star) * Bᵀ) i₀ s₀)
      (A i₀ s₀) := by
  let A_of : ℝ → Matrix (Fin d₁) (Fin r) ℝ :=
    fun x => Matrix.of fun i s => if i = i₀ ∧ s = s₀ then x else A i s
  have hA_eq : A_of (A i₀ s₀) = A := by
    ext i s; by_cases h : i = i₀ ∧ s = s₀ <;> simp [A_of, h]
  have hmul_deriv : ∀ (i : Fin d₁) (k : Fin d₂),
      HasDerivAt (fun x : ℝ => (A_of x * B - M_star) i k)
        (if i = i₀ then B s₀ k else 0) (A i₀ s₀) := by
    intro i k
    have hfun : (fun x : ℝ => (A_of x * B - M_star) i k) =
        fun x : ℝ => (∑ s : Fin r, A_of x i s * B s k) - M_star i k := by
      funext x; simp [Matrix.mul_apply]
    rw [hfun]
    have hterm : ∀ s ∈ (Finset.univ : Finset (Fin r)),
        HasDerivAt (fun x : ℝ => A_of x i s * B s k)
          ((if i = i₀ ∧ s = s₀ then (1 : ℝ) else 0) * B s k) (A i₀ s₀) := by
      intro s _
      by_cases h : i = i₀ ∧ s = s₀
      · rcases h with ⟨rfl, rfl⟩
        simp only [A_of, Matrix.of_apply, and_self, ↓reduceIte, one_mul]
        simpa using (hasDerivAt_id (A i s)).mul_const (B s k)
      · simp only [A_of, Matrix.of_apply, h, ↓reduceIte, zero_mul]
        exact hasDerivAt_const (A i₀ s₀) (A i s * B s k)
    have hsum := (HasDerivAt.fun_sum hterm).sub_const (M_star i k)
    have hval : (∑ s : Fin r, (if i = i₀ ∧ s = s₀ then (1 : ℝ) else 0) * B s k) =
        if i = i₀ then B s₀ k else 0 := by
      by_cases hi : i = i₀ <;> simp [hi]
    rwa [hval] at hsum
  have hrow_deriv : ∀ i ∈ (Finset.univ : Finset (Fin d₁)),
      HasDerivAt (fun x : ℝ => ∑ k : Fin d₂, ((A_of x * B - M_star) i k) ^ 2)
        (if i = i₀ then 2 * (((A * B - M_star) * Bᵀ) i₀ s₀) else 0) (A i₀ s₀) := by
    intro i _
    have hk : ∀ k ∈ (Finset.univ : Finset (Fin d₂)),
        HasDerivAt (fun x : ℝ => ((A_of x * B - M_star) i k) ^ 2)
          (2 * (A * B - M_star) i k * (if i = i₀ then B s₀ k else 0)) (A i₀ s₀) := by
      intro k _
      have hp := (hmul_deriv i k).fun_pow 2
      have hv : (A_of (A i₀ s₀) * B - M_star) i k = (A * B - M_star) i k := by rw [hA_eq]
      rw [hv] at hp
      simpa [Nat.cast_ofNat, pow_one, mul_assoc] using hp
    have hsum := HasDerivAt.fun_sum hk
    have hval : (∑ k : Fin d₂, 2 * (A * B - M_star) i k * (if i = i₀ then B s₀ k else 0)) =
        if i = i₀ then 2 * (((A * B - M_star) * Bᵀ) i₀ s₀) else 0 := by
      by_cases hi : i = i₀
      · subst hi
        simp only [↓reduceIte, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      · simp [hi]
    rwa [hval] at hsum
  unfold matrixFactorLoss matFrobNormSq
  have htot := (HasDerivAt.fun_sum hrow_deriv).const_mul (1 / 2 : ℝ)
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at htot
  have hhalf : (1 / 2 : ℝ) * (2 * (((A * B - M_star) * Bᵀ) i₀ s₀)) =
      ((A * B - M_star) * Bᵀ) i₀ s₀ := by ring
  rwa [hhalf] at htot

/-- **Genuine Calculus Partial Derivative of `matrixFactorLoss` w.r.t. `B s₀ k₀`:**
equals `(Aᵀ * (A * B - M_star)) s₀ k₀`. -/
theorem matrixFactorLoss_hasDerivAt_B {d₁ r d₂ : ℕ} (M_star : Matrix (Fin d₁) (Fin d₂) ℝ)
    (A : Matrix (Fin d₁) (Fin r) ℝ) (B : Matrix (Fin r) (Fin d₂) ℝ)
    (s₀ : Fin r) (k₀ : Fin d₂) :
    HasDerivAt
      (fun x : ℝ => matrixFactorLoss M_star A
        (Matrix.of fun s k => if s = s₀ ∧ k = k₀ then x else B s k))
      ((Aᵀ * (A * B - M_star)) s₀ k₀)
      (B s₀ k₀) := by
  let B_of : ℝ → Matrix (Fin r) (Fin d₂) ℝ :=
    fun x => Matrix.of fun s k => if s = s₀ ∧ k = k₀ then x else B s k
  have hB_eq : B_of (B s₀ k₀) = B := by
    ext s k; by_cases h : s = s₀ ∧ k = k₀ <;> simp [B_of, h]
  have hmul_deriv : ∀ (i : Fin d₁) (k : Fin d₂),
      HasDerivAt (fun x : ℝ => (A * B_of x - M_star) i k)
        (if k = k₀ then A i s₀ else 0) (B s₀ k₀) := by
    intro i k
    have hfun : (fun x : ℝ => (A * B_of x - M_star) i k) =
        fun x : ℝ => (∑ s : Fin r, A i s * B_of x s k) - M_star i k := by
      funext x; simp [Matrix.mul_apply]
    rw [hfun]
    have hterm : ∀ s ∈ (Finset.univ : Finset (Fin r)),
        HasDerivAt (fun x : ℝ => A i s * B_of x s k)
          (A i s * (if s = s₀ ∧ k = k₀ then (1 : ℝ) else 0)) (B s₀ k₀) := by
      intro s _
      by_cases h : s = s₀ ∧ k = k₀
      · rcases h with ⟨rfl, rfl⟩
        simp only [B_of, Matrix.of_apply, and_self, ↓reduceIte, mul_one]
        simpa using (hasDerivAt_id (B s k)).const_mul (A i s)
      · simp only [B_of, Matrix.of_apply, h, ↓reduceIte, mul_zero]
        exact hasDerivAt_const (B s₀ k₀) (A i s * B s k)
    have hsum := (HasDerivAt.fun_sum hterm).sub_const (M_star i k)
    have hval : (∑ s : Fin r, A i s * (if s = s₀ ∧ k = k₀ then (1 : ℝ) else 0)) =
        if k = k₀ then A i s₀ else 0 := by
      by_cases hk : k = k₀ <;> simp [hk]
    rwa [hval] at hsum
  have hrow_deriv : ∀ i ∈ (Finset.univ : Finset (Fin d₁)),
      HasDerivAt (fun x : ℝ => ∑ k : Fin d₂, ((A * B_of x - M_star) i k) ^ 2)
        (2 * A i s₀ * (A * B - M_star) i k₀) (B s₀ k₀) := by
    intro i _
    have hk : ∀ k ∈ (Finset.univ : Finset (Fin d₂)),
        HasDerivAt (fun x : ℝ => ((A * B_of x - M_star) i k) ^ 2)
          (2 * (A * B - M_star) i k * (if k = k₀ then A i s₀ else 0)) (B s₀ k₀) := by
      intro k _
      have hp := (hmul_deriv i k).fun_pow 2
      have hv : (A * B_of (B s₀ k₀) - M_star) i k = (A * B - M_star) i k := by rw [hB_eq]
      rw [hv] at hp
      simpa [Nat.cast_ofNat, pow_one, mul_assoc] using hp
    have hsum := HasDerivAt.fun_sum hk
    have hval : (∑ k : Fin d₂, 2 * (A * B - M_star) i k * (if k = k₀ then A i s₀ else 0)) =
        2 * A i s₀ * (A * B - M_star) i k₀ := by
      have hpt : ∀ k : Fin d₂,
          2 * (A * B - M_star) i k * (if k = k₀ then A i s₀ else 0) =
            if k = k₀ then 2 * A i s₀ * (A * B - M_star) i k₀ else 0 := by
        intro k; by_cases hk0 : k = k₀ <;> simp [hk0]; ring
      simp_rw [hpt]
      simp
    rwa [hval] at hsum
  unfold matrixFactorLoss matFrobNormSq
  have htot := (HasDerivAt.fun_sum hrow_deriv).const_mul (1 / 2 : ℝ)
  have hval : (1 / 2 : ℝ) * (∑ i : Fin d₁, 2 * A i s₀ * (A * B - M_star) i k₀) =
      (Aᵀ * (A * B - M_star)) s₀ k₀ := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rwa [hval] at htot

/-- **Theorem 3A (`matrixFactor_balance_deriv_zero` — Exact Noether Conservation Law for
Continuous Coupled 2-Layer Gradient Flow):**
along the coupled 2-layer matrix factorization gradient flow
`A'(t) = -((A t * B t - M_star) * (B t)ᵀ)`, `B'(t) = -((A t)ᵀ * (A t * B t - M_star))`,
the Gram balance matrix `G(t) = (A t)ᵀ * A t - B t * (B t)ᵀ` has **IDENTICALLY ZERO DERIVATIVE**:
1. Matrix-valued `HasDerivAt (fun s => (A s)ᵀ * A s - B s * (B s)ᵀ) 0 t`,
2. Matrix-valued `deriv (fun s => (A s)ᵀ * A s - B s * (B s)ᵀ) t = 0`,
3. Entrywise `∀ j k, deriv (fun s => ((A s)ᵀ * A s - B s * (B s)ᵀ) j k) t = 0`. -/
theorem matrixFactor_balance_deriv_zero {d₁ r d₂ : ℕ}
    (M_star : Matrix (Fin d₁) (Fin d₂) ℝ)
    (A : ℝ → Matrix (Fin d₁) (Fin r) ℝ)
    (B : ℝ → Matrix (Fin r) (Fin d₂) ℝ) (t : ℝ)
    (hA : ∀ i : Fin d₁, ∀ j : Fin r,
      HasDerivAt (fun s => A s i j) (-((A t * B t - M_star) * (B t)ᵀ) i j) t)
    (hB : ∀ j : Fin r, ∀ k : Fin d₂,
      HasDerivAt (fun s => B s j k) (-((A t)ᵀ * (A t * B t - M_star)) j k) t) :
    HasDerivAt (fun s => (A s)ᵀ * A s - B s * (B s)ᵀ) 0 t ∧
    deriv (fun s => (A s)ᵀ * A s - B s * (B s)ᵀ) t = 0 ∧
    (∀ j k : Fin r, deriv (fun s => ((A s)ᵀ * A s - B s * (B s)ᵀ) j k) t = 0) := by
  set R : Matrix (Fin d₁) (Fin d₂) ℝ := A t * B t - M_star
  have hentry : ∀ j k : Fin r,
      HasDerivAt (fun s => ((A s)ᵀ * A s - B s * (B s)ᵀ) j k) 0 t := by
    intro j k
    have hfun : (fun s => ((A s)ᵀ * A s - B s * (B s)ᵀ) j k) =
        fun s => (∑ i : Fin d₁, A s i j * A s i k) - (∑ l : Fin d₂, B s j l * B s k l) := by
      funext s
      simp [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [hfun]
    have h1 : HasDerivAt (fun s => ∑ i : Fin d₁, A s i j * A s i k)
        (∑ i : Fin d₁, (-(R * (B t)ᵀ) i j * A t i k + A t i j * (-(R * (B t)ᵀ) i k))) t :=
      HasDerivAt.fun_sum fun i _ => (hA i j).mul (hA i k)
    have h2 : HasDerivAt (fun s => ∑ l : Fin d₂, B s j l * B s k l)
        (∑ l : Fin d₂, (-((A t)ᵀ * R) j l * B t k l + B t j l * (-((A t)ᵀ * R) k l))) t :=
      HasDerivAt.fun_sum fun l _ => (hB j l).mul (hB k l)
    have hsub := h1.sub h2
    -- Show the two derivative sums are algebraically identical
    have hsum1_eq :
        (∑ i : Fin d₁, (-(R * (B t)ᵀ) i j * A t i k + A t i j * (-(R * (B t)ᵀ) i k))) =
        -(∑ l : Fin d₂, ∑ i : Fin d₁, R i l * B t j l * A t i k) -
        (∑ l : Fin d₂, ∑ i : Fin d₁, A t i j * R i l * B t k l) := by
      rw [Finset.sum_add_distrib]
      have ha : (∑ i : Fin d₁, -(R * (B t)ᵀ) i j * A t i k) =
          -(∑ l : Fin d₂, ∑ i : Fin d₁, R i l * B t j l * A t i k) := by
        have hpt : ∀ i : Fin d₁, -(R * (B t)ᵀ) i j * A t i k =
            -(∑ l : Fin d₂, R i l * B t j l * A t i k) := by
          intro i
          simp only [Matrix.mul_apply, Matrix.transpose_apply, neg_mul, Finset.sum_mul]
        simp_rw [hpt, Finset.sum_neg_distrib]
        congr 1
        exact Finset.sum_comm
      have hb : (∑ i : Fin d₁, A t i j * (-(R * (B t)ᵀ) i k)) =
          -(∑ l : Fin d₂, ∑ i : Fin d₁, A t i j * R i l * B t k l) := by
        have hpt : ∀ i : Fin d₁, A t i j * (-(R * (B t)ᵀ) i k) =
            -(∑ l : Fin d₂, A t i j * R i l * B t k l) := by
          intro i
          simp only [Matrix.mul_apply, Matrix.transpose_apply, mul_neg, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun l _ => by ring
        simp_rw [hpt, Finset.sum_neg_distrib]
        congr 1
        exact Finset.sum_comm
      rw [ha, hb]; ring
    have hsum2_eq :
        (∑ l : Fin d₂, (-((A t)ᵀ * R) j l * B t k l + B t j l * (-((A t)ᵀ * R) k l))) =
        -(∑ l : Fin d₂, ∑ i : Fin d₁, A t i j * R i l * B t k l) -
        (∑ l : Fin d₂, ∑ i : Fin d₁, R i l * B t j l * A t i k) := by
      rw [Finset.sum_add_distrib]
      have ha : (∑ l : Fin d₂, -((A t)ᵀ * R) j l * B t k l) =
          -(∑ l : Fin d₂, ∑ i : Fin d₁, A t i j * R i l * B t k l) := by
        have hpt : ∀ l : Fin d₂, -((A t)ᵀ * R) j l * B t k l =
            -(∑ i : Fin d₁, A t i j * R i l * B t k l) := by
          intro l
          simp only [Matrix.mul_apply, Matrix.transpose_apply, neg_mul, Finset.sum_mul]
        simp_rw [hpt, Finset.sum_neg_distrib]
      have hb : (∑ l : Fin d₂, B t j l * (-((A t)ᵀ * R) k l)) =
          -(∑ l : Fin d₂, ∑ i : Fin d₁, R i l * B t j l * A t i k) := by
        have hpt : ∀ l : Fin d₂, B t j l * (-((A t)ᵀ * R) k l) =
            -(∑ i : Fin d₁, R i l * B t j l * A t i k) := by
          intro l
          simp only [Matrix.mul_apply, Matrix.transpose_apply, mul_neg, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ => by ring
        simp_rw [hpt, Finset.sum_neg_distrib]
      rw [ha, hb]; ring
    have hzero :
        (∑ i : Fin d₁, (-(R * (B t)ᵀ) i j * A t i k + A t i j * (-(R * (B t)ᵀ) i k))) -
        (∑ l : Fin d₂, (-((A t)ᵀ * R) j l * B t k l + B t j l * (-((A t)ᵀ * R) k l))) = 0 := by
      rw [hsum1_eq, hsum2_eq]; ring
    rwa [hzero] at hsub
  have hmat : HasDerivAt (fun s => (A s)ᵀ * A s - B s * (B s)ᵀ) 0 t := by
    exact hasDerivAt_pi.mpr fun j => hasDerivAt_pi.mpr fun k => hentry j k
  exact ⟨hmat, hmat.deriv, fun j k => (hentry j k).deriv⟩

/-- **Global Noether Conservation of Gram Balance (`matrixFactor_balance_conserved`):**
if `(A, B)` solves the coupled 2-layer gradient flow ODE for all `t : ℝ`, then
`(A t)ᵀ * A t - B t * (B t)ᵀ = (A 0)ᵀ * A 0 - B 0 * (B 0)ᵀ` identically for every `t : ℝ`. -/
theorem matrixFactor_balance_conserved {d₁ r d₂ : ℕ}
    (M_star : Matrix (Fin d₁) (Fin d₂) ℝ)
    (A : ℝ → Matrix (Fin d₁) (Fin r) ℝ)
    (B : ℝ → Matrix (Fin r) (Fin d₂) ℝ)
    (hA : ∀ t : ℝ, ∀ i : Fin d₁, ∀ j : Fin r,
      HasDerivAt (fun s => A s i j) (-((A t * B t - M_star) * (B t)ᵀ) i j) t)
    (hB : ∀ t : ℝ, ∀ j : Fin r, ∀ k : Fin d₂,
      HasDerivAt (fun s => B s j k) (-((A t)ᵀ * (A t * B t - M_star)) j k) t)
    (t : ℝ) :
    (A t)ᵀ * A t - B t * (B t)ᵀ = (A 0)ᵀ * A 0 - B 0 * (B 0)ᵀ := by
  have hdiff : Differentiable ℝ (fun s => (A s)ᵀ * A s - B s * (B s)ᵀ) := fun s =>
    (matrixFactor_balance_deriv_zero M_star A B s (hA s) (hB s)).1.differentiableAt
  have hderiv : ∀ s : ℝ, deriv (fun u => (A u)ᵀ * A u - B u * (B u)ᵀ) s = 0 := fun s =>
    (matrixFactor_balance_deriv_zero M_star A B s (hA s) (hB s)).2.1
  exact is_const_of_deriv_eq_zero hdiff hderiv t 0

/-- **Exact Coupled Matrix-GD Singular-Value Decoupling & Frobenius Isometry
(`matrixFactor_svd_exact_decoupling`):**
for target `M_star = U * diagonal σ_star * Vᵀ` with orthonormal factors (`Uᵀ * U = 1`, `Vᵀ * V = 1`)
and SVD-aligned initialization `A₀ = U * diagonal st₀.a`, `B₀ = diagonal st₀.b * Vᵀ`, running the
FULL COUPLED MATRIX GD updates `A_{t+1} = A_t - η (A_t B_t - M*) B_tᵀ`,
`B_{t+1} = B_t - η A_tᵀ (A_t B_t - M*)` satisfies for EVERY step `t : ℕ`:
1. **Exact coupled trajectory decoupling:**
   `matrixFactorGDTrajectory η M_star (A₀, B₀) t = (U * diagonal (traj t).a, diagonal (traj t).b * Vᵀ)`.
2. **Exact Frobenius error isometry:**
   `‖A(t) * B(t) - M_star‖_F² = ∑ k : Fin r, ((traj t).a k * (traj t).b k - σ_star k)²`.
3. **Exact discrete Gram balance & cubic recurrence under balanced init (`st₀.a = st₀.b`):**
   `(A t)ᵀ * A t - B t * (B t)ᵀ = 0` AND
   `(traj (t + 1)).a k = (traj t).a k + η * (traj t).a k * (σ_star k - ((traj t).a k)²)`. -/
theorem matrixFactor_svd_exact_decoupling {d₁ r d₂ : ℕ}
    (U : Matrix (Fin d₁) (Fin r) ℝ) (V : Matrix (Fin d₂) (Fin r) ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (σ_star : Fin r → ℝ) (η : ℝ) (st₀ : TwoLayerFactorState (Fin r)) (t : ℕ) :
    (matrixFactorGDTrajectory η (U * Matrix.diagonal σ_star * Vᵀ)
        (U * Matrix.diagonal st₀.a, Matrix.diagonal st₀.b * Vᵀ) t =
      (U * Matrix.diagonal (twoLayerFactorGDTrajectory η σ_star st₀ t).a,
       Matrix.diagonal (twoLayerFactorGDTrajectory η σ_star st₀ t).b * Vᵀ)) ∧
    (matFrobNormSq
        ((matrixFactorGDTrajectory η (U * Matrix.diagonal σ_star * Vᵀ)
            (U * Matrix.diagonal st₀.a, Matrix.diagonal st₀.b * Vᵀ) t).1 *
         (matrixFactorGDTrajectory η (U * Matrix.diagonal σ_star * Vᵀ)
            (U * Matrix.diagonal st₀.a, Matrix.diagonal st₀.b * Vᵀ) t).2 -
         U * Matrix.diagonal σ_star * Vᵀ) =
      ∑ k : Fin r,
        ((twoLayerFactorGDTrajectory η σ_star st₀ t).a k *
          (twoLayerFactorGDTrajectory η σ_star st₀ t).b k - σ_star k) ^ 2) ∧
    ((∀ k : Fin r, st₀.a k = st₀.b k) →
      (matrixFactorGDTrajectory η (U * Matrix.diagonal σ_star * Vᵀ)
          (U * Matrix.diagonal st₀.a, Matrix.diagonal st₀.b * Vᵀ) t).1ᵀ *
        (matrixFactorGDTrajectory η (U * Matrix.diagonal σ_star * Vᵀ)
          (U * Matrix.diagonal st₀.a, Matrix.diagonal st₀.b * Vᵀ) t).1 -
      (matrixFactorGDTrajectory η (U * Matrix.diagonal σ_star * Vᵀ)
          (U * Matrix.diagonal st₀.a, Matrix.diagonal st₀.b * Vᵀ) t).2 *
        (matrixFactorGDTrajectory η (U * Matrix.diagonal σ_star * Vᵀ)
          (U * Matrix.diagonal st₀.a, Matrix.diagonal st₀.b * Vᵀ) t).2ᵀ = 0 ∧
      ∀ k : Fin r,
        (twoLayerFactorGDTrajectory η σ_star st₀ (t + 1)).a k =
          (twoLayerFactorGDTrajectory η σ_star st₀ t).a k +
            η * (twoLayerFactorGDTrajectory η σ_star st₀ t).a k *
              (σ_star k - ((twoLayerFactorGDTrajectory η σ_star st₀ t).a k) ^ 2)) := by
  set M_star : Matrix (Fin d₁) (Fin d₂) ℝ := U * Matrix.diagonal σ_star * Vᵀ
  have hstep : ∀ st : TwoLayerFactorState (Fin r),
      matrixFactorGDStep η M_star (U * Matrix.diagonal st.a, Matrix.diagonal st.b * Vᵀ) =
        (U * Matrix.diagonal (twoLayerFactorGDStep η σ_star st).a,
         Matrix.diagonal (twoLayerFactorGDStep η σ_star st).b * Vᵀ) := by
    intro st
    have hAB : (U * Matrix.diagonal st.a) * (Matrix.diagonal st.b * Vᵀ) =
        U * Matrix.diagonal (fun k => st.a k * st.b k) * Vᵀ := by
      rw [Matrix.mul_assoc U (Matrix.diagonal st.a), ← Matrix.mul_assoc (Matrix.diagonal st.a),
        Matrix.diagonal_mul_diagonal, Matrix.mul_assoc]
    have hR : (U * Matrix.diagonal st.a) * (Matrix.diagonal st.b * Vᵀ) - M_star =
        U * Matrix.diagonal (fun k => st.a k * st.b k - σ_star k) * Vᵀ := by
      rw [hAB]
      dsimp only [M_star]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
    have hRBt : ((U * Matrix.diagonal st.a) * (Matrix.diagonal st.b * Vᵀ) - M_star) *
        (Matrix.diagonal st.b * Vᵀ)ᵀ =
        U * Matrix.diagonal (fun k => (st.a k * st.b k - σ_star k) * st.b k) := by
      rw [hR, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose]
      calc (U * Matrix.diagonal (fun k => st.a k * st.b k - σ_star k) * Vᵀ) *
              (V * Matrix.diagonal st.b)
          = U * Matrix.diagonal (fun k => st.a k * st.b k - σ_star k) * (Vᵀ * V) *
              Matrix.diagonal st.b := by simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun k => st.a k * st.b k - σ_star k) * Matrix.diagonal st.b) := by
              rw [hV, Matrix.mul_one, Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun k => (st.a k * st.b k - σ_star k) * st.b k) := by
              rw [Matrix.diagonal_mul_diagonal]
    have hAtR : (U * Matrix.diagonal st.a)ᵀ *
        ((U * Matrix.diagonal st.a) * (Matrix.diagonal st.b * Vᵀ) - M_star) =
        Matrix.diagonal (fun k => (st.a k * st.b k - σ_star k) * st.a k) * Vᵀ := by
      rw [hR, Matrix.transpose_mul, Matrix.diagonal_transpose]
      calc (Matrix.diagonal st.a * Uᵀ) *
              (U * Matrix.diagonal (fun k => st.a k * st.b k - σ_star k) * Vᵀ)
          = Matrix.diagonal st.a * (Uᵀ * U) *
              Matrix.diagonal (fun k => st.a k * st.b k - σ_star k) * Vᵀ := by
              simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal st.a * Matrix.diagonal (fun k => st.a k * st.b k - σ_star k)) * Vᵀ := by
              rw [hU, Matrix.mul_one]
        _ = Matrix.diagonal (fun k => (st.a k * st.b k - σ_star k) * st.a k) * Vᵀ := by
              rw [Matrix.diagonal_mul_diagonal]
              congr 1; ext i j
              by_cases h : i = j <;> simp [h, mul_comm]
    unfold matrixFactorGDStep
    dsimp only
    rw [hRBt, hAtR]
    ext i j
    · simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal,
        twoLayerFactorGDStep]
      ring
    · simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_mul,
        twoLayerFactorGDStep]
      ring
  have hdec : ∀ k : ℕ,
      matrixFactorGDTrajectory η M_star (U * Matrix.diagonal st₀.a, Matrix.diagonal st₀.b * Vᵀ) k =
        (U * Matrix.diagonal (twoLayerFactorGDTrajectory η σ_star st₀ k).a,
         Matrix.diagonal (twoLayerFactorGDTrajectory η σ_star st₀ k).b * Vᵀ) := by
    intro k
    induction k with
    | zero => rfl
    | succ m ih =>
      simp only [matrixFactorGDTrajectory, twoLayerFactorGDTrajectory, ih]
      exact hstep _
  have hdt := hdec t
  refine ⟨hdt, ?_, ?_⟩
  · -- Exact Frobenius isometry via `Matrix.trace`
    rw [hdt]
    set st := twoLayerFactorGDTrajectory η σ_star st₀ t
    set d : Fin r → ℝ := fun k => st.a k * st.b k - σ_star k
    have hR : (U * Matrix.diagonal st.a) * (Matrix.diagonal st.b * Vᵀ) - M_star =
        U * Matrix.diagonal d * Vᵀ := by
      have hAB : (U * Matrix.diagonal st.a) * (Matrix.diagonal st.b * Vᵀ) =
          U * Matrix.diagonal (fun k => st.a k * st.b k) * Vᵀ := by
        rw [Matrix.mul_assoc U (Matrix.diagonal st.a), ← Matrix.mul_assoc (Matrix.diagonal st.a),
          Matrix.diagonal_mul_diagonal, Matrix.mul_assoc]
      rw [hAB]
      dsimp only [M_star, d]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
    rw [hR, matFrobNormSq_eq_trace]
    have hGram : (U * Matrix.diagonal d * Vᵀ)ᵀ * (U * Matrix.diagonal d * Vᵀ) =
        V * Matrix.diagonal (fun k => (d k) ^ 2) * Vᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.diagonal_transpose]
      calc (V * (Matrix.diagonal d * Uᵀ)) * (U * Matrix.diagonal d * Vᵀ)
          = V * Matrix.diagonal d * (Uᵀ * U) * Matrix.diagonal d * Vᵀ := by
              simp only [Matrix.mul_assoc]
        _ = V * (Matrix.diagonal d * Matrix.diagonal d) * Vᵀ := by
              rw [hU, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
        _ = V * Matrix.diagonal (fun k => (d k) ^ 2) * Vᵀ := by
              rw [Matrix.diagonal_mul_diagonal]
              simp only [sq]
    rw [hGram, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul, Matrix.trace_diagonal]
  · -- Discrete Gram balance & cubic recurrence under balanced init
    intro hbal
    rw [hdt]
    set st := twoLayerFactorGDTrajectory η σ_star st₀ t
    have hab : ∀ k : Fin r, st.a k = st.b k := fun k =>
      (balanced_init_preserved η σ_star st₀ k (hbal k) t).1
    have hAtA : (U * Matrix.diagonal st.a)ᵀ * (U * Matrix.diagonal st.a) =
        Matrix.diagonal (fun k => (st.a k) ^ 2) := by
      rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
      calc (Matrix.diagonal st.a * Uᵀ) * (U * Matrix.diagonal st.a)
          = Matrix.diagonal st.a * (Uᵀ * U) * Matrix.diagonal st.a := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal st.a * Matrix.diagonal st.a := by rw [hU, Matrix.mul_one]
        _ = Matrix.diagonal (fun k => (st.a k) ^ 2) := by
              rw [Matrix.diagonal_mul_diagonal]; simp only [sq]
    have hBBt : (Matrix.diagonal st.b * Vᵀ) * (Matrix.diagonal st.b * Vᵀ)ᵀ =
        Matrix.diagonal (fun k => (st.b k) ^ 2) := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose]
      calc (Matrix.diagonal st.b * Vᵀ) * (V * Matrix.diagonal st.b)
          = Matrix.diagonal st.b * (Vᵀ * V) * Matrix.diagonal st.b := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal st.b * Matrix.diagonal st.b := by rw [hV, Matrix.mul_one]
        _ = Matrix.diagonal (fun k => (st.b k) ^ 2) := by
              rw [Matrix.diagonal_mul_diagonal]; simp only [sq]
    have hdiag_eq : Matrix.diagonal (fun k => (st.a k) ^ 2) =
        Matrix.diagonal (fun k => (st.b k) ^ 2) := by
      congr 1; funext k; rw [hab k]
    refine ⟨by rw [hAtA, hBBt, hdiag_eq, sub_self], fun k => ?_⟩
    exact (balanced_init_preserved η σ_star st₀ k (hbal k) t).2

/-- **Theorem 3B (`coupled_svd_factor_gd_convergence` — Discrete Coupled 2-Layer Matrix Factorization
Convergence in `T₁ + T₂` Steps under SVD-Aligned Initialization):**
assumes **SVD-aligned initialization** `A₀ = U * diagonal st₀.a`, `B₀ = diagonal st₀.b * Vᵀ`
matched to target `M_star = U * diagonal σ_star * Vᵀ` with orthonormal singular vectors
(`Uᵀ * U = 1`, `Vᵀ * V = 1`), positive singular values `σ_star : Fin r → ℝ` (`1 ≤ r`), step size
`0 < η` with `η * σ_star k ≤ 1 / 2`, balanced small initialization `st₀.a k = st₀.b k`,
`0 < st₀.a k`, `(st₀.a k)² < σ_star k / 2`, and precision `0 < ε` (contrast continuous-time
Noether balance `matrixFactor_balance_conserved`, which holds for general non-aligned
initializations). Letting:
* `T₁ := Finset.univ.sup (fun k => ⌈log(√(σ*_k / 2) / a₀_k) / log(1 + η σ*_k / 2)⌉₊ + 1)`
* `T₂ := Finset.univ.sup (fun k => ⌈log(σ*_k / (2 √(ε / r))) / (η σ*_k)⌉₊)`

proves for the FULL COUPLED MATRIX GD trajectory `(A(t), B(t))` from `(A₀, B₀)`:
1. **Exact discrete Gram balance for all `t`:** `(A t)ᵀ * A t - B t * (B t)ᵀ = 0`.
2. **Saddle-escape plateau delay lower bound:** for every mode `k` and every
   `t < log(√(σ*_k / 2) / a₀_k) / (η σ*_k)`, `(σ*_k / 2)² ≤ ‖A(t) B(t) - M*‖_F²`.
3. **Full coupled matrix convergence (`t ≥ T₁ + T₂`):**
   `‖A(t) B(t) - M*‖_F² ≤ ε` AND `matrixFactorLoss M* (A t) (B t) ≤ ε / 2`. -/
theorem coupled_svd_factor_gd_convergence {d₁ r d₂ : ℕ} (hr : 1 ≤ r)
    (U : Matrix (Fin d₁) (Fin r) ℝ) (V : Matrix (Fin d₂) (Fin r) ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (σ_star : Fin r → ℝ) {η ε : ℝ} (st₀ : TwoLayerFactorState (Fin r))
    (hbal : ∀ k : Fin r, st₀.a k = st₀.b k)
    (hσ : ∀ k : Fin r, 0 < σ_star k)
    (hη : 0 < η) (hησ : ∀ k : Fin r, η * σ_star k ≤ 1 / 2)
    (ha0_pos : ∀ k : Fin r, 0 < st₀.a k)
    (ha0_small : ∀ k : Fin r, (st₀.a k) ^ 2 < σ_star k / 2)
    (hε : 0 < ε) :
    (∀ t : ℕ,
      (matrixFactorGDTrajectory η (U * Matrix.diagonal σ_star * Vᵀ)
          (U * Matrix.diagonal st₀.a, Matrix.diagonal st₀.b * Vᵀ) t).1ᵀ *
        (matrixFactorGDTrajectory η (U * Matrix.diagonal σ_star * Vᵀ)
          (U * Matrix.diagonal st₀.a, Matrix.diagonal st₀.b * Vᵀ) t).1 -
      (matrixFactorGDTrajectory η (U * Matrix.diagonal σ_star * Vᵀ)
          (U * Matrix.diagonal st₀.a, Matrix.diagonal st₀.b * Vᵀ) t).2 *
        (matrixFactorGDTrajectory η (U * Matrix.diagonal σ_star * Vᵀ)
          (U * Matrix.diagonal st₀.a, Matrix.diagonal st₀.b * Vᵀ) t).2ᵀ = 0) ∧
    (∀ (k : Fin r) (t : ℕ),
      (t : ℝ) < Real.log (Real.sqrt (σ_star k / 2) / st₀.a k) / (η * σ_star k) →
      (σ_star k / 2) ^ 2 ≤
        matFrobNormSq
          ((matrixFactorGDTrajectory η (U * Matrix.diagonal σ_star * Vᵀ)
              (U * Matrix.diagonal st₀.a, Matrix.diagonal st₀.b * Vᵀ) t).1 *
           (matrixFactorGDTrajectory η (U * Matrix.diagonal σ_star * Vᵀ)
              (U * Matrix.diagonal st₀.a, Matrix.diagonal st₀.b * Vᵀ) t).2 -
           U * Matrix.diagonal σ_star * Vᵀ)) ∧
    (∀ t : ℕ,
      (Finset.univ.sup fun k : Fin r =>
        Nat.ceil (Real.log (Real.sqrt (σ_star k / 2) / st₀.a k) /
          Real.log (1 + η * σ_star k / 2)) + 1) +
      (Finset.univ.sup fun k : Fin r =>
        Nat.ceil (Real.log (σ_star k / (2 * Real.sqrt (ε / (r : ℝ)))) / (η * σ_star k))) ≤ t →
      matFrobNormSq
          ((matrixFactorGDTrajectory η (U * Matrix.diagonal σ_star * Vᵀ)
              (U * Matrix.diagonal st₀.a, Matrix.diagonal st₀.b * Vᵀ) t).1 *
           (matrixFactorGDTrajectory η (U * Matrix.diagonal σ_star * Vᵀ)
              (U * Matrix.diagonal st₀.a, Matrix.diagonal st₀.b * Vᵀ) t).2 -
           U * Matrix.diagonal σ_star * Vᵀ) ≤ ε ∧
      matrixFactorLoss (U * Matrix.diagonal σ_star * Vᵀ)
          (matrixFactorGDTrajectory η (U * Matrix.diagonal σ_star * Vᵀ)
            (U * Matrix.diagonal st₀.a, Matrix.diagonal st₀.b * Vᵀ) t).1
          (matrixFactorGDTrajectory η (U * Matrix.diagonal σ_star * Vᵀ)
            (U * Matrix.diagonal st₀.a, Matrix.diagonal st₀.b * Vᵀ) t).2 ≤ ε / 2) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hr
  have hεr_pos : 0 < ε / (r : ℝ) := div_pos hε hr_pos
  have hδ_pos : 0 < Real.sqrt (ε / (r : ℝ)) := Real.sqrt_pos.mpr hεr_pos
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Exact discrete Gram balance for all `t`
    intro t
    exact ((matrixFactor_svd_exact_decoupling U V hU hV σ_star η st₀ t).2.2 hbal).1
  · -- Part 2: Saddle-escape plateau delay lower bound on full matrix Frobenius error
    intro k t ht
    have hdec := matrixFactor_svd_exact_decoupling U V hU hV σ_star η st₀ t
    rw [hdec.2.1]
    have hcore := balanced_twoLayer_escape_and_convergence_time st₀ k (hbal k) (hσ k) hη (hησ k)
      (ha0_pos k) (ha0_small k) hδ_pos
    have hlt := hcore.1 t ht
    have hbal_t := (balanced_init_preserved η σ_star st₀ k (hbal k) t).1
    have hterm_ge : (σ_star k / 2) ^ 2 ≤
        ((twoLayerFactorGDTrajectory η σ_star st₀ t).a k *
          (twoLayerFactorGDTrajectory η σ_star st₀ t).b k - σ_star k) ^ 2 := by
      rw [← hbal_t, ← sq]
      have hgap : σ_star k / 2 < σ_star k - ((twoLayerFactorGDTrajectory η σ_star st₀ t).a k) ^ 2 := by
        linarith
      have hpos : 0 < σ_star k / 2 := by linarith [hσ k]
      nlinarith
    exact le_trans hterm_ge
      (Finset.single_le_sum
        (f := fun j : Fin r =>
          ((twoLayerFactorGDTrajectory η σ_star st₀ t).a j *
            (twoLayerFactorGDTrajectory η σ_star st₀ t).b j - σ_star j) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ k))
  · -- Part 3: Full matrix convergence in `T₁ + T₂` steps
    intro t ht
    have hdec := matrixFactor_svd_exact_decoupling U V hU hV σ_star η st₀ t
    have hmode_sq : ∀ k : Fin r,
        ((twoLayerFactorGDTrajectory η σ_star st₀ t).a k *
          (twoLayerFactorGDTrajectory η σ_star st₀ t).b k - σ_star k) ^ 2 ≤ ε / (r : ℝ) := by
      intro k
      have hcore := balanced_twoLayer_escape_and_convergence_time st₀ k (hbal k) (hσ k) hη (hησ k)
        (ha0_pos k) (ha0_small k) hδ_pos
      have hle1 : Nat.ceil (Real.log (Real.sqrt (σ_star k / 2) / st₀.a k) /
            Real.log (1 + η * σ_star k / 2)) + 1 ≤
          Finset.univ.sup (fun j : Fin r =>
            Nat.ceil (Real.log (Real.sqrt (σ_star j / 2) / st₀.a j) /
              Real.log (1 + η * σ_star j / 2)) + 1) :=
        Finset.le_sup
          (f := fun j : Fin r =>
            Nat.ceil (Real.log (Real.sqrt (σ_star j / 2) / st₀.a j) /
              Real.log (1 + η * σ_star j / 2)) + 1)
          (Finset.mem_univ k)
      have hle2 : Nat.ceil (Real.log (σ_star k / (2 * Real.sqrt (ε / (r : ℝ)))) / (η * σ_star k)) ≤
          Finset.univ.sup (fun j : Fin r =>
            Nat.ceil (Real.log (σ_star j / (2 * Real.sqrt (ε / (r : ℝ)))) / (η * σ_star j))) :=
        Finset.le_sup
          (f := fun j : Fin r =>
            Nat.ceil (Real.log (σ_star j / (2 * Real.sqrt (ε / (r : ℝ)))) / (η * σ_star j)))
          (Finset.mem_univ k)
      have habs := hcore.2.2.2 t (by omega)
      calc ((twoLayerFactorGDTrajectory η σ_star st₀ t).a k *
              (twoLayerFactorGDTrajectory η σ_star st₀ t).b k - σ_star k) ^ 2
          = |(twoLayerFactorGDTrajectory η σ_star st₀ t).a k *
              (twoLayerFactorGDTrajectory η σ_star st₀ t).b k - σ_star k| ^ 2 := (sq_abs _).symm
        _ ≤ (Real.sqrt (ε / (r : ℝ))) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = ε / (r : ℝ) := Real.sq_sqrt (le_of_lt hεr_pos)
    have hfrob_le :
        matFrobNormSq
          ((matrixFactorGDTrajectory η (U * Matrix.diagonal σ_star * Vᵀ)
              (U * Matrix.diagonal st₀.a, Matrix.diagonal st₀.b * Vᵀ) t).1 *
           (matrixFactorGDTrajectory η (U * Matrix.diagonal σ_star * Vᵀ)
              (U * Matrix.diagonal st₀.a, Matrix.diagonal st₀.b * Vᵀ) t).2 -
           U * Matrix.diagonal σ_star * Vᵀ) ≤ ε := by
      rw [hdec.2.1]
      calc (∑ k : Fin r,
              ((twoLayerFactorGDTrajectory η σ_star st₀ t).a k *
                (twoLayerFactorGDTrajectory η σ_star st₀ t).b k - σ_star k) ^ 2)
          ≤ ∑ _k : Fin r, (ε / (r : ℝ)) := Finset.sum_le_sum fun k _ => hmode_sq k
        _ = (r : ℝ) * (ε / (r : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ε := mul_div_cancel₀ ε (ne_of_gt hr_pos)
    refine ⟨hfrob_le, ?_⟩
    unfold matrixFactorLoss
    linarith

/-- **Theorem 3C (`coupled_matrix_factor_balance_and_convergence`):**
combines the **general** continuous-time Noether balance conservation law
(`deriv (Aᵀ A - B Bᵀ) = 0`, valid for arbitrary initializations without SVD alignment) and the
discrete-time coupled 2-layer matrix-factorization GD convergence under **SVD-aligned balanced
initialization** `A₀ = U * diagonal st₀.a, B₀ = diagonal st₀.b * Vᵀ`
(`‖A(t) B(t) - M*‖_F² ≤ ε` in `T₁ + T₂` steps with exact discrete Gram balance
`(A t)ᵀ A t - B t (B t)ᵀ = 0`). -/
theorem coupled_matrix_factor_balance_and_convergence {d₁ r d₂ : ℕ} (hr : 1 ≤ r)
    (U : Matrix (Fin d₁) (Fin r) ℝ) (V : Matrix (Fin d₂) (Fin r) ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (σ_star : Fin r → ℝ) {η ε : ℝ} (st₀ : TwoLayerFactorState (Fin r))
    (hbal : ∀ k : Fin r, st₀.a k = st₀.b k)
    (hσ : ∀ k : Fin r, 0 < σ_star k)
    (hη : 0 < η) (hησ : ∀ k : Fin r, η * σ_star k ≤ 1 / 2)
    (ha0_pos : ∀ k : Fin r, 0 < st₀.a k)
    (ha0_small : ∀ k : Fin r, (st₀.a k) ^ 2 < σ_star k / 2)
    (hε : 0 < ε)
    (A_flow : ℝ → Matrix (Fin d₁) (Fin r) ℝ)
    (B_flow : ℝ → Matrix (Fin r) (Fin d₂) ℝ)
    (hA_flow : ∀ t : ℝ, ∀ i : Fin d₁, ∀ j : Fin r,
      HasDerivAt (fun s => A_flow s i j)
        (-((A_flow t * B_flow t - U * Matrix.diagonal σ_star * Vᵀ) * (B_flow t)ᵀ) i j) t)
    (hB_flow : ∀ t : ℝ, ∀ j : Fin r, ∀ k : Fin d₂,
      HasDerivAt (fun s => B_flow s j k)
        (-((A_flow t)ᵀ * (A_flow t * B_flow t - U * Matrix.diagonal σ_star * Vᵀ)) j k) t) :
    (∀ t : ℝ, deriv (fun s => (A_flow s)ᵀ * A_flow s - B_flow s * (B_flow s)ᵀ) t = 0) ∧
    (∀ t : ℝ, (A_flow t)ᵀ * A_flow t - B_flow t * (B_flow t)ᵀ =
      (A_flow 0)ᵀ * A_flow 0 - B_flow 0 * (B_flow 0)ᵀ) ∧
    (∀ t : ℕ,
      (matrixFactorGDTrajectory η (U * Matrix.diagonal σ_star * Vᵀ)
          (U * Matrix.diagonal st₀.a, Matrix.diagonal st₀.b * Vᵀ) t).1ᵀ *
        (matrixFactorGDTrajectory η (U * Matrix.diagonal σ_star * Vᵀ)
          (U * Matrix.diagonal st₀.a, Matrix.diagonal st₀.b * Vᵀ) t).1 -
      (matrixFactorGDTrajectory η (U * Matrix.diagonal σ_star * Vᵀ)
          (U * Matrix.diagonal st₀.a, Matrix.diagonal st₀.b * Vᵀ) t).2 *
        (matrixFactorGDTrajectory η (U * Matrix.diagonal σ_star * Vᵀ)
          (U * Matrix.diagonal st₀.a, Matrix.diagonal st₀.b * Vᵀ) t).2ᵀ = 0) ∧
    (∀ t : ℕ,
      (Finset.univ.sup fun k : Fin r =>
        Nat.ceil (Real.log (Real.sqrt (σ_star k / 2) / st₀.a k) /
          Real.log (1 + η * σ_star k / 2)) + 1) +
      (Finset.univ.sup fun k : Fin r =>
        Nat.ceil (Real.log (σ_star k / (2 * Real.sqrt (ε / (r : ℝ)))) / (η * σ_star k))) ≤ t →
      matFrobNormSq
          ((matrixFactorGDTrajectory η (U * Matrix.diagonal σ_star * Vᵀ)
              (U * Matrix.diagonal st₀.a, Matrix.diagonal st₀.b * Vᵀ) t).1 *
           (matrixFactorGDTrajectory η (U * Matrix.diagonal σ_star * Vᵀ)
              (U * Matrix.diagonal st₀.a, Matrix.diagonal st₀.b * Vᵀ) t).2 -
           U * Matrix.diagonal σ_star * Vᵀ) ≤ ε) := by
  have hconv := coupled_svd_factor_gd_convergence hr U V hU hV σ_star st₀ hbal hσ hη hησ
    ha0_pos ha0_small hε
  exact ⟨fun t => (matrixFactor_balance_deriv_zero _ A_flow B_flow t (hA_flow t) (hB_flow t)).2.1,
    fun t => matrixFactor_balance_conserved _ A_flow B_flow hA_flow hB_flow t,
    hconv.1, fun t ht => (hconv.2.2 t ht).1⟩

end CoupledMatrixFactorization

end OpenTheory.Generative.ModArithPredictiveDynamics
