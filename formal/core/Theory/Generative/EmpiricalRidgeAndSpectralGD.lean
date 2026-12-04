import Assumptions.Generative.Optimizers
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Task-Agnostic Empirical Ridge GD, Spectral Dynamics, Phase Diagrams & Coupled Matrix Factorization

Task-agnostic finite-feature learning-dynamics engine shared across general deep-learning theory,
generalized trained-learner bridge certificates, and task instances:

1. **General Spectral GD Engine (`GeneralSpectralEngine`):**
   * Linear readout predictions `spectralPred`, population `L₂`-regularized squared loss
     `spectralLoss`, exact analytical gradient `spectralGrad`, projection-Gram regularity
     `SpectralProjGram`, and geometric contraction rates.
2. **Momentum-SGD & Adaptive Optimizer Separation (`MomentumAndAdamWDynamics`):**
   * Momentum-SGD companion contraction (`spectralMomentumStep`, `spectralMomentumTrajectory`),
     `VecAdamState` (coordinate-wise `J → ℝ` specialization of
     `Assumptions.Generative.Optimizers.AdamWState` / `Foundations.Optimization.Optimizers`),
     AdamW vs. Adam spurious-mode decay separation, and sign-AdamW finite-time convergence.
3. **Nonlinear Balanced 2-Layer Factor Dynamics (`NonlinearTwoLayerEmergence`):**
   * `TwoLayerFactorState`, nonconvex `factorModeLoss`, exact balance preservation, small-init
     saddle-escape plateau delay, and Phase-2 geometric convergence.
4. **Shared Frobenius Geometry & Finite-Sample Empirical Ridge GD (`SharedGeometry`,
   `FiniteSampleRidgeGD`):**
   * `frobInner`, `frobNormSq`, `empRidgeLoss`, `empRidgeGrad`, `HasDerivAt`, strong convexity
     and smoothness, existence/uniqueness of `empRidgeMinimizer`, norm bounds, exact finite-sample
     GD convergence, uniform replace-one algorithmic stability, and deterministic optimization-plus-
     estimation population excess-risk decomposition.
5. **Predictive Phase Diagrams (`PhaseDiagrams`):**
   * Learning-rate stability / period-2 critical / divergence phase diagram (`lr_phase_diagram`)
     and 3-regime weight-decay phase diagram (`wd_three_regime_phase_diagram`).
6. **Coupled 2-Layer Matrix Factorization Dynamics (`CoupledMatrixFactorization`):**
   * Exact calculus partial derivatives, continuous gradient-flow Noether balance conservation
     (`matrixFactor_balance_conserved`), and discrete SVD-aligned coupled convergence
     (`coupled_matrix_factor_balance_and_convergence`).

Zero task-specific imports, zero `sorry`, strictly `{propext, Classical.choice, Quot.sound}`.
-/

noncomputable section

open Finset Matrix
open scoped Classical

namespace OpenTheory.Generative.EmpiricalRidgeAndSpectralGD

/-! ## Section 1: Exponential Decay Helpers & General Spectral GD Engine -/

/-- Reusable exponential-rate helper: for `0 < r < 1`, `0 ≤ R₀`, `0 < δ`,
`t ≥ log(R₀ / δ) / r` implies `(1 - r)^t * R₀ ≤ δ`. -/
theorem one_sub_pow_mul_le_of_log {r R₀ δ : ℝ} {t : ℕ}
    (hr0 : 0 < r) (hr1 : r < 1) (hR : 0 ≤ R₀) (hδ : 0 < δ)
    (ht : Real.log (R₀ / δ) / r ≤ (t : ℝ)) :
    (1 - r) ^ t * R₀ ≤ δ := by
  by_cases hR0 : R₀ = 0
  · rw [hR0, mul_zero]; exact le_of_lt hδ
  · have hRpos : 0 < R₀ := lt_of_le_of_ne hR (Ne.symm hR0)
    have h1mr_nn : 0 ≤ 1 - r := by linarith
    have h1mr_exp : 1 - r ≤ Real.exp (-r) := by
      have h := Real.add_one_le_exp (-r)
      linarith
    have hpow : (1 - r) ^ t ≤ Real.exp (-(r * (t : ℝ))) := by
      calc (1 - r) ^ t
          ≤ (Real.exp (-r)) ^ t := pow_le_pow_left₀ h1mr_nn h1mr_exp t
        _ = Real.exp ((t : ℝ) * (-r)) := (Real.exp_nat_mul (-r) t).symm
        _ = Real.exp (-(r * (t : ℝ))) := by congr 1; ring
    have hrt : Real.log (R₀ / δ) ≤ r * (t : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left ht (le_of_lt hr0)
      rw [mul_div_cancel₀ _ (ne_of_gt hr0)] at h1
      exact h1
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

/-- Strict version of `one_sub_pow_mul_le_of_log`: `log(R₀ / δ) / r < t` implies `(1 - r)^t * R₀ < δ`. -/
theorem one_sub_pow_mul_lt_of_log {r R₀ δ : ℝ} {t : ℕ}
    (hr0 : 0 < r) (hr1 : r < 1) (hR : 0 ≤ R₀) (hδ : 0 < δ)
    (ht : Real.log (R₀ / δ) / r < (t : ℝ)) :
    (1 - r) ^ t * R₀ < δ := by
  by_cases hR0 : R₀ = 0
  · rw [hR0, mul_zero]; exact hδ
  · have hRpos : 0 < R₀ := lt_of_le_of_ne hR (Ne.symm hR0)
    have h1mr_nn : 0 ≤ 1 - r := by linarith
    have h1mr_exp : 1 - r ≤ Real.exp (-r) := by
      have h := Real.add_one_le_exp (-r)
      linarith
    have hpow : (1 - r) ^ t ≤ Real.exp (-(r * (t : ℝ))) := by
      calc (1 - r) ^ t
          ≤ (Real.exp (-r)) ^ t := pow_le_pow_left₀ h1mr_nn h1mr_exp t
        _ = Real.exp ((t : ℝ) * (-r)) := (Real.exp_nat_mul (-r) t).symm
        _ = Real.exp (-(r * (t : ℝ))) := by congr 1; ring
    have hrt : Real.log (R₀ / δ) < r * (t : ℝ) := by
      have h1 := mul_lt_mul_of_pos_left ht hr0
      rw [mul_div_cancel₀ _ (ne_of_gt hr0)] at h1
      exact h1
    have hexp_lt : Real.exp (-(r * (t : ℝ))) < δ / R₀ := by
      calc Real.exp (-(r * (t : ℝ)))
          < Real.exp (-Real.log (R₀ / δ)) := Real.exp_lt_exp.mpr (by linarith)
        _ = Real.exp (Real.log (δ / R₀)) := by
            congr 1
            rw [Real.log_div (ne_of_gt hRpos) (ne_of_gt hδ),
              Real.log_div (ne_of_gt hδ) (ne_of_gt hRpos)]
            ring
        _ = δ / R₀ := Real.exp_log (div_pos hδ hRpos)
    calc (1 - r) ^ t * R₀
        ≤ Real.exp (-(r * (t : ℝ))) * R₀ := mul_le_mul_of_nonneg_right hpow (le_of_lt hRpos)
      _ < (δ / R₀) * R₀ := mul_lt_mul_of_pos_right hexp_lt hRpos
      _ = δ := div_mul_cancel₀ δ (ne_of_gt hRpos)

section GeneralSpectralEngine

variable {X Y J : Type*} [Fintype X] [Fintype Y] [Fintype J]

/-- Linear readout prediction `⟨W y, Φ x⟩`. -/
def spectralPred (Φ : X → J → ℝ) (W : Y → J → ℝ) (x : X) (y : Y) : ℝ :=
  ∑ j : J, W y j * Φ x j

/-- Population `L₂`-regularized squared loss of linear readout `W` on feature map `Φ`. -/
def spectralLoss (Φ : X → J → ℝ) (T : X → Y → ℝ) (wd : ℝ) (W : Y → J → ℝ) : ℝ :=
  (1 / (2 * (Fintype.card X : ℝ))) *
    (∑ x : X, ∑ y : Y, (spectralPred Φ W x y - T x y) ^ 2) +
    (wd / 2) * ∑ y : Y, ∑ j : J, (W y j) ^ 2

/-- Exact analytical gradient of `spectralLoss Φ T wd` with respect to readout matrix `W`. -/
def spectralGrad (Φ : X → J → ℝ) (T : X → Y → ℝ) (wd : ℝ) (W : Y → J → ℝ) (y : Y) (j : J) : ℝ :=
  (1 / (Fintype.card X : ℝ)) * (∑ x : X, (spectralPred Φ W x y - T x y) * Φ x j) + wd * W y j

/-- **Calculus verification of `spectralGrad`:** for every coordinate `(y₀, j₀)`, `spectralGrad` is
the genuine real derivative of `spectralLoss Φ T wd` with respect to `W y₀ j₀`. -/
theorem spectralLoss_hasDerivAt (Φ : X → J → ℝ) (T : X → Y → ℝ) (wd : ℝ) (W : Y → J → ℝ)
    (y₀ : Y) (j₀ : J) :
    HasDerivAt
      (fun t : ℝ => spectralLoss Φ T wd (fun y j => if y = y₀ ∧ j = j₀ then t else W y j))
      (spectralGrad Φ T wd W y₀ j₀)
      (W y₀ j₀) := by
  let W_of : ℝ → Y → J → ℝ := fun t y j => if y = y₀ ∧ j = j₀ then t else W y j
  have hW_eq : W_of (W y₀ j₀) = W := by
    funext y j
    by_cases h : y = y₀ ∧ j = j₀ <;> simp [W_of, h]
  have hpred_deriv : ∀ (x : X) (y : Y),
      HasDerivAt (fun t : ℝ => spectralPred Φ (W_of t) x y)
        (if y = y₀ then Φ x j₀ else 0) (W y₀ j₀) := by
    intro x y
    unfold spectralPred
    have hterm : ∀ j ∈ (Finset.univ : Finset J),
        HasDerivAt (fun t : ℝ => W_of t y j * Φ x j)
          ((if y = y₀ ∧ j = j₀ then (1 : ℝ) else 0) * Φ x j) (W y₀ j₀) := by
      intro j _
      by_cases h : y = y₀ ∧ j = j₀
      · rcases h with ⟨rfl, rfl⟩
        simp only [W_of, and_self, ↓reduceIte, one_mul]
        simpa using (hasDerivAt_id (W y j)).mul_const (Φ x j)
      · simp only [W_of, h, ↓reduceIte, zero_mul]
        exact hasDerivAt_const (W y₀ j₀) (W y j * Φ x j)
    have hsum := HasDerivAt.fun_sum hterm
    have hval : (∑ j : J, (if y = y₀ ∧ j = j₀ then (1 : ℝ) else 0) * Φ x j) =
        if y = y₀ then Φ x j₀ else 0 := by
      by_cases hy : y = y₀ <;> simp [hy]
    rwa [hval] at hsum
  have hdata_deriv :
      HasDerivAt
        (fun t : ℝ => (1 / (2 * (Fintype.card X : ℝ))) *
          ∑ x : X, ∑ y : Y, (spectralPred Φ (W_of t) x y - T x y) ^ 2)
        ((1 / (Fintype.card X : ℝ)) *
          ∑ x : X, (spectralPred Φ W x y₀ - T x y₀) * Φ x j₀)
        (W y₀ j₀) := by
    have hinner : ∀ x ∈ (Finset.univ : Finset X),
        HasDerivAt (fun t : ℝ => ∑ y : Y, (spectralPred Φ (W_of t) x y - T x y) ^ 2)
          (2 * (spectralPred Φ W x y₀ - T x y₀) * Φ x j₀) (W y₀ j₀) := by
      intro x _
      have hyterm : ∀ y ∈ (Finset.univ : Finset Y),
          HasDerivAt (fun t : ℝ => (spectralPred Φ (W_of t) x y - T x y) ^ 2)
            (2 * (spectralPred Φ W x y - T x y) * (if y = y₀ then Φ x j₀ else 0)) (W y₀ j₀) := by
        intro y _
        have hpow := ((hpred_deriv x y).sub_const (T x y)).fun_pow 2
        have hval : spectralPred Φ (W_of (W y₀ j₀)) x y = spectralPred Φ W x y := by rw [hW_eq]
        rw [hval] at hpow
        simpa [Nat.cast_ofNat, pow_one, mul_assoc] using hpow
      have hsum := HasDerivAt.fun_sum hyterm
      have hsimp : (∑ y : Y, 2 * (spectralPred Φ W x y - T x y) *
          (if y = y₀ then Φ x j₀ else 0)) =
          2 * (spectralPred Φ W x y₀ - T x y₀) * Φ x j₀ := by
        have hpt : ∀ y : Y,
            2 * (spectralPred Φ W x y - T x y) * (if y = y₀ then Φ x j₀ else 0) =
              if y = y₀ then 2 * (spectralPred Φ W x y₀ - T x y₀) * Φ x j₀ else 0 := by
          intro y
          by_cases hy : y = y₀ <;> simp [hy]
        simp_rw [hpt]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rwa [hsimp] at hsum
    have htot := (HasDerivAt.fun_sum hinner).const_mul (1 / (2 * (Fintype.card X : ℝ)))
    have hsimp : (1 / (2 * (Fintype.card X : ℝ))) *
        (∑ x : X, 2 * (spectralPred Φ W x y₀ - T x y₀) * Φ x j₀) =
        (1 / (Fintype.card X : ℝ)) * ∑ x : X, (spectralPred Φ W x y₀ - T x y₀) * Φ x j₀ := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    rwa [hsimp] at htot
  have hreg_deriv :
      HasDerivAt
        (fun t : ℝ => (wd / 2) * ∑ y : Y, ∑ j : J, (W_of t y j) ^ 2)
        (wd * W y₀ j₀) (W y₀ j₀) := by
    have hy : ∀ y ∈ (Finset.univ : Finset Y),
        HasDerivAt (fun t : ℝ => ∑ j : J, (W_of t y j) ^ 2)
          (if y = y₀ then 2 * W y₀ j₀ else 0) (W y₀ j₀) := by
      intro y _
      have hj : ∀ j ∈ (Finset.univ : Finset J),
          HasDerivAt (fun t : ℝ => (W_of t y j) ^ 2)
            (if y = y₀ ∧ j = j₀ then 2 * W y₀ j₀ else 0) (W y₀ j₀) := by
        intro j _
        by_cases h : y = y₀ ∧ j = j₀
        · rcases h with ⟨rfl, rfl⟩
          simp only [W_of, and_self, ↓reduceIte]
          simpa [Nat.cast_ofNat, pow_one] using (hasDerivAt_id (W y j)).fun_pow 2
        · simp only [W_of, h, ↓reduceIte]
          exact hasDerivAt_const (W y₀ j₀) ((W y j) ^ 2)
      have hsum := HasDerivAt.fun_sum hj
      have hsimp : (∑ j : J, if y = y₀ ∧ j = j₀ then 2 * W y₀ j₀ else 0) =
          if y = y₀ then 2 * W y₀ j₀ else 0 := by
        by_cases hy0 : y = y₀ <;> simp [hy0]
      rwa [hsimp] at hsum
    have htot := (HasDerivAt.fun_sum hy).const_mul (wd / 2)
    have hsimp : (wd / 2) * (∑ y : Y, if y = y₀ then 2 * W y₀ j₀ else 0) = wd * W y₀ j₀ := by
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    rwa [hsimp] at htot
  unfold spectralLoss spectralGrad
  exact hdata_deriv.add hreg_deriv

/-- One gradient descent step on `spectralLoss Φ T wd`. -/
def spectralGDStep (Φ : X → J → ℝ) (T : X → Y → ℝ) (η wd : ℝ) (W : Y → J → ℝ) : Y → J → ℝ :=
  fun y j => W y j - η * spectralGrad Φ T wd W y j

/-- Multi-step GD trajectory on `spectralLoss Φ T wd` from arbitrary initialization `W₀`. -/
def spectralGDTrajectory (Φ : X → J → ℝ) (T : X → Y → ℝ) (η wd : ℝ) (W₀ : Y → J → ℝ) :
    ℕ → (Y → J → ℝ)
  | 0 => W₀
  | t + 1 => spectralGDStep Φ T η wd (spectralGDTrajectory Φ T η wd W₀ t)

/-- Structural specification of an orthogonal-projection spectral feature Gram operator:
`(1 / |X|) ∑_x ⟨v, Φ x⟩ Φ x = α • P v`, where `P` is a linear symmetric idempotent projection
preserving all feature inner products `⟨P v, Φ x⟩ = ⟨v, Φ x⟩` (specializing to orthonormal
features when `P = id`). -/
structure SpectralProjGram (Φ : X → J → ℝ) (P : (J → ℝ) → (J → ℝ)) (α : ℝ) : Prop where
  alpha_pos : 0 < α
  proj_idem : ∀ v : J → ℝ, P (P v) = P v
  proj_linear : ∀ (a b : ℝ) (u v : J → ℝ),
    P (fun j => a * u j + b * v j) = fun j => a * P u j + b * P v j
  gram_eq : ∀ (v : J → ℝ) (j : J),
    (1 / (Fintype.card X : ℝ)) * (∑ x : X, (∑ j' : J, v j' * Φ x j') * Φ x j) = α * P v j
  pred_proj : ∀ (v : J → ℝ) (x : X),
    (∑ j : J, P v j * Φ x j) = ∑ j : J, v j * Φ x j

omit [Fintype Y] in
/-- Exact decoupled spectral gradient formula under `SpectralProjGram`:
`∇_{W y} L_wd(W) = α • P(W y) - α • W_star y + wd • W y`. -/
theorem spectralGrad_eq_proj {Φ : X → J → ℝ} {P : (J → ℝ) → (J → ℝ)} {α : ℝ}
    (hG : SpectralProjGram Φ P α)
    {T : X → Y → ℝ} {W_star : Y → J → ℝ}
    (hWstar_P : ∀ y : Y, P (W_star y) = W_star y)
    (hreal : ∀ x y, T x y = spectralPred Φ W_star x y)
    (wd : ℝ) (W : Y → J → ℝ) (y : Y) (j : J) :
    spectralGrad Φ T wd W y j = α * P (W y) j - α * W_star y j + wd * W y j := by
  unfold spectralGrad
  have hdiff : ∀ x : X, spectralPred Φ W x y - T x y =
      ∑ j' : J, (W y j' - W_star y j') * Φ x j' := by
    intro x
    rw [hreal x y]
    unfold spectralPred
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j' _ => by ring
  simp_rw [hdiff]
  have hlin : P (fun j' => W y j' - W_star y j') = fun j' => P (W y) j' - W_star y j' := by
    have h1 := hG.proj_linear 1 (-1) (W y) (W_star y)
    have harg : (fun j' => (1 : ℝ) * W y j' + (-1 : ℝ) * W_star y j') =
        fun j' => W y j' - W_star y j' := by funext j'; ring
    rw [harg, hWstar_P y] at h1
    funext j'
    have hj := congrFun h1 j'
    linarith
  rw [hG.gram_eq (fun j' => W y j' - W_star y j') j, hlin]
  ring

omit [Fintype Y] in
/-- **Exact Multi-Step Closed-Form Spectral GD Trajectory:**
under `SpectralProjGram Φ P α` and `wd ≥ 0`, let `W_wd* = (α / (α + wd)) • W*`. For EVERY step
`t : ℕ` and ARBITRARY initialization `W₀ : Y → J → ℝ`:
1. The `P`-signal projection contracts geometrically at rate `(1 - η * (α + wd))^t` to `W_wd*`.
2. The `P`-null component decays geometrically at rate `(1 - η * wd)^t` to `0`.
3. For `P`-invariant initialization (`∀ y, P (W₀ y) = W₀ y`, e.g. `W₀ = 0`), the full parameter
   matrix satisfies `W(t) - W_wd* = (1 - η * (α + wd))^t • (W₀ - W_wd*)` identically.
4. For EVERY arbitrary initialization `W₀`, ALL output logits satisfy the exact one-term closed form
   `⟨W(t) y, Φ x⟩ - (α / (α + wd)) * T x y = (1 - η * (α + wd))^t * (⟨W₀ y, Φ x⟩ - (α / (α + wd)) * T x y)`. -/
theorem spectral_gd_exact_trajectory {Φ : X → J → ℝ} {P : (J → ℝ) → (J → ℝ)} {α : ℝ}
    (hG : SpectralProjGram Φ P α)
    {T : X → Y → ℝ} {W_star : Y → J → ℝ}
    (hWstar_P : ∀ y : Y, P (W_star y) = W_star y)
    (hreal : ∀ x y, T x y = spectralPred Φ W_star x y)
    {η wd : ℝ} (hwd : 0 ≤ wd) (W₀ : Y → J → ℝ) (t : ℕ) :
    (∀ y j, P (spectralGDTrajectory Φ T η wd W₀ t y) j - (α / (α + wd)) * W_star y j =
      (1 - η * (α + wd)) ^ t * (P (W₀ y) j - (α / (α + wd)) * W_star y j)) ∧
    (∀ y j, spectralGDTrajectory Φ T η wd W₀ t y j - P (spectralGDTrajectory Φ T η wd W₀ t y) j =
      (1 - η * wd) ^ t * (W₀ y j - P (W₀ y) j)) ∧
    ((∀ y, P (W₀ y) = W₀ y) →
      ∀ y j, spectralGDTrajectory Φ T η wd W₀ t y j - (α / (α + wd)) * W_star y j =
        (1 - η * (α + wd)) ^ t * (W₀ y j - (α / (α + wd)) * W_star y j)) ∧
    (∀ x y, spectralPred Φ (spectralGDTrajectory Φ T η wd W₀ t) x y - (α / (α + wd)) * T x y =
      (1 - η * (α + wd)) ^ t * (spectralPred Φ W₀ x y - (α / (α + wd)) * T x y)) := by
  have hαwd_pos : 0 < α + wd := by linarith [hG.alpha_pos]
  have hαwd_ne : α + wd ≠ 0 := ne_of_gt hαwd_pos
  have hstep_P : ∀ (W : Y → J → ℝ) (y : Y) (j : J),
      P (spectralGDStep Φ T η wd W y) j =
        (1 - η * (α + wd)) * P (W y) j + η * α * W_star y j := by
    intro W y j
    have hfun : spectralGDStep Φ T η wd W y =
        fun j' => (1 - η * wd) * W y j' + (-η * α) * P (W y) j' + (η * α) * W_star y j' := by
      funext j'
      unfold spectralGDStep
      rw [spectralGrad_eq_proj hG hWstar_P hreal wd W y j']
      ring
    have hP1 := hG.proj_linear 1 (η * α)
      (fun j' => (1 - η * wd) * W y j' + (-η * α) * P (W y) j') (W_star y)
    have hP2 := hG.proj_linear (1 - η * wd) (-η * α) (W y) (P (W y))
    have harg1 : (fun j' => (1 : ℝ) * ((1 - η * wd) * W y j' + (-η * α) * P (W y) j') +
        (η * α) * W_star y j') = spectralGDStep Φ T η wd W y := by
      rw [hfun]; funext j'; ring
    rw [harg1, hP2, hG.proj_idem, hWstar_P y] at hP1
    have hj := congrFun hP1 j
    linarith
  have hsig : ∀ k : ℕ, ∀ y j,
      P (spectralGDTrajectory Φ T η wd W₀ k y) j - (α / (α + wd)) * W_star y j =
        (1 - η * (α + wd)) ^ k * (P (W₀ y) j - (α / (α + wd)) * W_star y j) := by
    intro k
    induction k with
    | zero => intro y j; simp [spectralGDTrajectory]
    | succ k ih =>
      intro y j
      simp only [spectralGDTrajectory]
      rw [hstep_P, pow_succ', mul_assoc (1 - η * (α + wd)) ((1 - η * (α + wd)) ^ k), ← ih y j]
      field_simp [hαwd_ne]
      ring
  have hnull : ∀ k : ℕ, ∀ y j,
      spectralGDTrajectory Φ T η wd W₀ k y j - P (spectralGDTrajectory Φ T η wd W₀ k y) j =
        (1 - η * wd) ^ k * (W₀ y j - P (W₀ y) j) := by
    intro k
    induction k with
    | zero => intro y j; simp [spectralGDTrajectory]
    | succ k ih =>
      intro y j
      simp only [spectralGDTrajectory]
      rw [hstep_P]
      unfold spectralGDStep
      rw [spectralGrad_eq_proj hG hWstar_P hreal wd _ y j,
        pow_succ', mul_assoc (1 - η * wd) ((1 - η * wd) ^ k), ← ih y j]
      ring
  refine ⟨hsig t, hnull t, ?_, ?_⟩
  · intro halign y j
    have hnull0 : spectralGDTrajectory Φ T η wd W₀ t y j -
        P (spectralGDTrajectory Φ T η wd W₀ t y) j = 0 := by
      rw [hnull t y j, halign y, sub_self, mul_zero]
    have hW_eq : spectralGDTrajectory Φ T η wd W₀ t y j =
        P (spectralGDTrajectory Φ T η wd W₀ t y) j := sub_eq_zero.mp hnull0
    rw [hW_eq, hsig t y j, halign y]
  · intro x y
    unfold spectralPred
    rw [← hG.pred_proj (spectralGDTrajectory Φ T η wd W₀ t y) x,
      ← hG.pred_proj (W₀ y) x, hreal x y]
    unfold spectralPred
    conv_lhs => rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    conv_rhs => rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 := hsig t y j
    calc P (spectralGDTrajectory Φ T η wd W₀ t y) j * Φ x j -
            (α / (α + wd)) * (W_star y j * Φ x j)
        = (P (spectralGDTrajectory Φ T η wd W₀ t y) j - (α / (α + wd)) * W_star y j) * Φ x j := by
          ring
      _ = ((1 - η * (α + wd)) ^ t * (P (W₀ y) j - (α / (α + wd)) * W_star y j)) * Φ x j := by
          rw [h1]
      _ = (1 - η * (α + wd)) ^ t * (P (W₀ y) j * Φ x j - (α / (α + wd)) * (W_star y j * Φ x j)) := by
          ring

/-- **Exact Quadratic Excess Loss Identity** for any `P`-aligned weight matrix `W` relative to
the regularized optimum `W_wd* = (α / (α + wd)) • W*`. -/
theorem spectralLoss_excess_eq_sqDist {Φ : X → J → ℝ} {P : (J → ℝ) → (J → ℝ)} {α : ℝ}
    (hG : SpectralProjGram Φ P α)
    {T : X → Y → ℝ} {W_star : Y → J → ℝ}
    (hWstar_P : ∀ y : Y, P (W_star y) = W_star y)
    (hreal : ∀ x y, T x y = spectralPred Φ W_star x y)
    {wd : ℝ} (hwd : 0 ≤ wd) (W : Y → J → ℝ) (hW_P : ∀ y, P (W y) = W y) :
    spectralLoss Φ T wd W - spectralLoss Φ T wd (fun y j => (α / (α + wd)) * W_star y j) =
      ((α + wd) / 2) * ∑ y : Y, ∑ j : J, (W y j - (α / (α + wd)) * W_star y j) ^ 2 := by
  have hαwd_ne : α + wd ≠ 0 := ne_of_gt (by linarith [hG.alpha_pos])
  let Wopt : Y → J → ℝ := fun y j => (α / (α + wd)) * W_star y j
  let Δ : Y → J → ℝ := fun y j => W y j - Wopt y j
  have hΔ_P : ∀ y, P (Δ y) = Δ y := by
    intro y
    have h1 := hG.proj_linear 1 (-(α / (α + wd))) (W y) (W_star y)
    have harg : (fun j => (1 : ℝ) * W y j + (-(α / (α + wd))) * W_star y j) = Δ y := by
      funext j; dsimp only [Δ, Wopt]; ring
    rw [harg, hW_P y, hWstar_P y] at h1
    funext j
    have hj := congrFun h1 j
    dsimp only [Δ, Wopt]
    linarith
  have hinner : ∀ (u v : J → ℝ), P v = v →
      (1 / (Fintype.card X : ℝ)) *
        (∑ x : X, (∑ j : J, u j * Φ x j) * (∑ j' : J, v j' * Φ x j')) =
      α * ∑ j : J, P u j * v j := by
    intro u v _
    have hswap :
        (∑ x : X, (∑ j : J, u j * Φ x j) * (∑ j' : J, v j' * Φ x j')) =
        ∑ j' : J, v j' * (∑ x : X, (∑ j : J, u j * Φ x j) * Φ x j') := by
      calc (∑ x : X, (∑ j : J, u j * Φ x j) * (∑ j' : J, v j' * Φ x j'))
          = ∑ x : X, ∑ j' : J, v j' * ((∑ j : J, u j * Φ x j) * Φ x j') := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j' _ => by ring
        _ = ∑ j' : J, ∑ x : X, v j' * ((∑ j : J, u j * Φ x j) * Φ x j') := Finset.sum_comm
        _ = ∑ j' : J, v j' * (∑ x : X, (∑ j : J, u j * Φ x j) * Φ x j') :=
              Finset.sum_congr rfl fun j' _ => (Finset.mul_sum _ _ _).symm
    rw [hswap, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j' _ => ?_
    have hg := hG.gram_eq u j'
    calc (1 / (Fintype.card X : ℝ)) * (v j' * ∑ x : X, (∑ j : J, u j * Φ x j) * Φ x j')
        = v j' * ((1 / (Fintype.card X : ℝ)) * ∑ x : X, (∑ j : J, u j * Φ x j) * Φ x j') := by
          ring
      _ = v j' * (α * P u j') := by rw [hg]
      _ = α * (P u j' * v j') := by ring
  have hdata_diff :
      (1 / (2 * (Fintype.card X : ℝ))) *
        (∑ x : X, ∑ y : Y, (spectralPred Φ W x y - T x y) ^ 2) -
      (1 / (2 * (Fintype.card X : ℝ))) *
        (∑ x : X, ∑ y : Y, (spectralPred Φ Wopt x y - T x y) ^ 2) =
      (α / 2) * (∑ y : Y, ∑ j : J, (Δ y j) ^ 2) -
        (α * wd / (α + wd)) * (∑ y : Y, ∑ j : J, Δ y j * W_star y j) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hpt : ∀ x : X,
        (∑ y : Y, (spectralPred Φ W x y - T x y) ^ 2) -
        (∑ y : Y, (spectralPred Φ Wopt x y - T x y) ^ 2) =
        ∑ y : Y, ((spectralPred Φ Δ x y) ^ 2 +
          2 * (spectralPred Φ Δ x y) * (-(wd / (α + wd)) * spectralPred Φ W_star x y)) := by
      intro x
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hWsplit : spectralPred Φ W x y = spectralPred Φ Δ x y + spectralPred Φ Wopt x y := by
        unfold spectralPred
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by dsimp only [Δ]; ring
      have hWopt_res : spectralPred Φ Wopt x y - T x y =
          -(wd / (α + wd)) * spectralPred Φ W_star x y := by
        rw [hreal x y]
        unfold spectralPred
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by
          dsimp only [Wopt]
          field_simp [hαwd_ne]
          ring
      rw [hWsplit]
      have hsub : spectralPred Φ Δ x y + spectralPred Φ Wopt x y - T x y =
          spectralPred Φ Δ x y + (spectralPred Φ Wopt x y - T x y) := by ring
      rw [hsub, hWopt_res]
      ring
    simp_rw [hpt]
    rw [Finset.sum_comm]
    have hy_term : ∀ y : Y,
        (1 / (2 * (Fintype.card X : ℝ))) *
          (∑ x : X, ((spectralPred Φ Δ x y) ^ 2 +
            2 * (spectralPred Φ Δ x y) * (-(wd / (α + wd)) * spectralPred Φ W_star x y))) =
        (α / 2) * (∑ j : J, (Δ y j) ^ 2) -
          (α * wd / (α + wd)) * (∑ j : J, Δ y j * W_star y j) := by
      intro y
      rw [Finset.sum_add_distrib, mul_add]
      have h1 : (1 / (2 * (Fintype.card X : ℝ))) * (∑ x : X, (spectralPred Φ Δ x y) ^ 2) =
          (α / 2) * (∑ j : J, (Δ y j) ^ 2) := by
        have hsq : (∑ x : X, (spectralPred Φ Δ x y) ^ 2) =
            ∑ x : X, (∑ j : J, Δ y j * Φ x j) * (∑ j' : J, Δ y j' * Φ x j') := by
          refine Finset.sum_congr rfl fun x _ => by unfold spectralPred; ring
        have hi := hinner (Δ y) (Δ y) (hΔ_P y)
        rw [hΔ_P y] at hi
        calc (1 / (2 * (Fintype.card X : ℝ))) * (∑ x : X, (spectralPred Φ Δ x y) ^ 2)
            = (1 / 2 : ℝ) * ((1 / (Fintype.card X : ℝ)) *
                ∑ x : X, (∑ j : J, Δ y j * Φ x j) * (∑ j' : J, Δ y j' * Φ x j')) := by
              rw [hsq]; ring
          _ = (1 / 2 : ℝ) * (α * ∑ j : J, Δ y j * Δ y j) := by rw [hi]
          _ = (α / 2) * ∑ j : J, (Δ y j) ^ 2 := by
              have hsqj : (∑ j : J, Δ y j * Δ y j) = ∑ j : J, (Δ y j) ^ 2 :=
                Finset.sum_congr rfl fun j _ => by ring
              rw [hsqj]; ring
      have h2 : (1 / (2 * (Fintype.card X : ℝ))) *
            (∑ x : X, 2 * (spectralPred Φ Δ x y) * (-(wd / (α + wd)) * spectralPred Φ W_star x y)) =
          -(α * wd / (α + wd)) * (∑ j : J, Δ y j * W_star y j) := by
        have hfac : (∑ x : X, 2 * (spectralPred Φ Δ x y) *
              (-(wd / (α + wd)) * spectralPred Φ W_star x y)) =
            (-(2 * wd / (α + wd))) *
              ∑ x : X, (∑ j : J, Δ y j * Φ x j) * (∑ j' : J, W_star y j' * Φ x j') := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by unfold spectralPred; ring
        have hi := hinner (Δ y) (W_star y) (hWstar_P y)
        rw [hΔ_P y] at hi
        calc (1 / (2 * (Fintype.card X : ℝ))) *
              (∑ x : X, 2 * (spectralPred Φ Δ x y) * (-(wd / (α + wd)) * spectralPred Φ W_star x y))
            = (-(wd / (α + wd))) * ((1 / (Fintype.card X : ℝ)) *
                ∑ x : X, (∑ j : J, Δ y j * Φ x j) * (∑ j' : J, W_star y j' * Φ x j')) := by
              rw [hfac]; ring
          _ = (-(wd / (α + wd))) * (α * ∑ j : J, Δ y j * W_star y j) := by rw [hi]
          _ = -(α * wd / (α + wd)) * ∑ j : J, Δ y j * W_star y j := by ring
      rw [h1, h2]
      ring
    rw [Finset.mul_sum]
    simp_rw [hy_term, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hreg_diff :
      (wd / 2) * (∑ y : Y, ∑ j : J, (W y j) ^ 2) -
      (wd / 2) * (∑ y : Y, ∑ j : J, (Wopt y j) ^ 2) =
      (wd / 2) * (∑ y : Y, ∑ j : J, (Δ y j) ^ 2) +
        (α * wd / (α + wd)) * (∑ y : Y, ∑ j : J, Δ y j * W_star y j) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hy : ∀ y : Y,
        (∑ j : J, (W y j) ^ 2) - (∑ j : J, (Wopt y j) ^ 2) =
        (∑ j : J, (Δ y j) ^ 2) + (2 * α / (α + wd)) * (∑ j : J, Δ y j * W_star y j) := by
      intro y
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by
        dsimp only [Δ, Wopt]
        ring
    simp_rw [hy, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  unfold spectralLoss
  have hcombine :
      ((1 / (2 * (Fintype.card X : ℝ))) * ∑ x : X, ∑ y : Y, (spectralPred Φ W x y - T x y) ^ 2 +
        (wd / 2) * ∑ y : Y, ∑ j : J, (W y j) ^ 2) -
      ((1 / (2 * (Fintype.card X : ℝ))) * ∑ x : X, ∑ y : Y, (spectralPred Φ Wopt x y - T x y) ^ 2 +
        (wd / 2) * ∑ y : Y, ∑ j : J, (Wopt y j) ^ 2) =
      ((1 / (2 * (Fintype.card X : ℝ))) * ∑ x : X, ∑ y : Y, (spectralPred Φ W x y - T x y) ^ 2 -
        (1 / (2 * (Fintype.card X : ℝ))) * ∑ x : X, ∑ y : Y, (spectralPred Φ Wopt x y - T x y) ^ 2) +
      ((wd / 2) * ∑ y : Y, ∑ j : J, (W y j) ^ 2 - (wd / 2) * ∑ y : Y, ∑ j : J, (Wopt y j) ^ 2) := by
    ring
  change _ = ((α + wd) / 2) * ∑ y : Y, ∑ j : J, (Δ y j) ^ 2
  rw [hcombine, hdata_diff, hreg_diff]
  ring

/-- **Exact Spectral GD Convergence Time `T(ε, η, α, wd)`:**
whenever `0 < η * (α + wd) < 1`, `wd ≥ 0`, `W₀` is `P`-aligned (e.g. `W₀ = 0`), and `ε > 0`, for
every step `t ≥ Real.log (D₀ / ε) / (2 * η * (α + wd))` (where `D₀ = ‖W₀ - W_wd*‖_F²`), BOTH:
1. Squared parameter distance `‖W(t) - W_wd*‖_F² ≤ ε`, AND
2. Excess regularized loss `L_wd(W(t)) - L_wd(W_wd*) ≤ ((α + wd) / 2) * ε`. -/
theorem spectral_gd_convergence_time {Φ : X → J → ℝ} {P : (J → ℝ) → (J → ℝ)} {α : ℝ}
    (hG : SpectralProjGram Φ P α)
    {T : X → Y → ℝ} {W_star : Y → J → ℝ}
    (hWstar_P : ∀ y : Y, P (W_star y) = W_star y)
    (hreal : ∀ x y, T x y = spectralPred Φ W_star x y)
    {η wd ε : ℝ} (hwd : 0 ≤ wd) (hr0 : 0 < η * (α + wd)) (hr1 : η * (α + wd) < 1) (hε : 0 < ε)
    (W₀ : Y → J → ℝ) (hW₀_P : ∀ y, P (W₀ y) = W₀ y) (t : ℕ)
    (ht : Real.log ((∑ y : Y, ∑ j : J, (W₀ y j - (α / (α + wd)) * W_star y j) ^ 2) / ε) /
      (2 * η * (α + wd)) ≤ (t : ℝ)) :
    (∑ y : Y, ∑ j : J,
      (spectralGDTrajectory Φ T η wd W₀ t y j - (α / (α + wd)) * W_star y j) ^ 2) ≤ ε ∧
    spectralLoss Φ T wd (spectralGDTrajectory Φ T η wd W₀ t) -
      spectralLoss Φ T wd (fun y j => (α / (α + wd)) * W_star y j) ≤
      ((α + wd) / 2) * ε := by
  have htraj := spectral_gd_exact_trajectory hG hWstar_P hreal (η := η) hwd W₀ t
  have hW_P : ∀ y, P (spectralGDTrajectory Φ T η wd W₀ t y) =
      spectralGDTrajectory Φ T η wd W₀ t y := by
    intro y
    funext j
    have hnull := htraj.2.1 y j
    rw [hW₀_P y, sub_self, mul_zero] at hnull
    exact (sub_eq_zero.mp hnull).symm
  let D₀ : ℝ := ∑ y : Y, ∑ j : J, (W₀ y j - (α / (α + wd)) * W_star y j) ^ 2
  have hD₀_nn : 0 ≤ D₀ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hdist_eq :
      (∑ y : Y, ∑ j : J,
        (spectralGDTrajectory Φ T η wd W₀ t y j - (α / (α + wd)) * W_star y j) ^ 2) =
      (1 - η * (α + wd)) ^ (2 * t) * D₀ := by
    dsimp only [D₀]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [htraj.2.2.1 hW₀_P y j, mul_pow, ← pow_mul, mul_comm t 2]
  have hdist_le : (1 - η * (α + wd)) ^ (2 * t) * D₀ ≤ ε := by
    refine one_sub_pow_mul_le_of_log hr0 hr1 hD₀_nn hε ?_
    have h1 : Real.log (D₀ / ε) / (η * (α + wd)) =
        2 * (Real.log (D₀ / ε) / (2 * η * (α + wd))) := by
      have hne : η * (α + wd) ≠ 0 := ne_of_gt hr0
      field_simp [hne]
    rw [h1]
    push_cast
    linarith
  have hdist : (∑ y : Y, ∑ j : J,
      (spectralGDTrajectory Φ T η wd W₀ t y j - (α / (α + wd)) * W_star y j) ^ 2) ≤ ε := by
    rw [hdist_eq]; exact hdist_le
  refine ⟨hdist, ?_⟩
  rw [spectralLoss_excess_eq_sqDist hG hWstar_P hreal hwd _ hW_P]
  have hαwd_nn : 0 ≤ (α + wd) / 2 := by linarith [hG.alpha_pos]
  exact mul_le_mul_of_nonneg_left hdist hαwd_nn

omit [Fintype Y] in
/-- **Exact Zero 0-1 Classification Error after Finite Time `T_cls`:**
for ARBITRARY initialization `W₀ : Y → J → ℝ` with uniform initial logit error bound `B₀ ≥ 0`,
under exact one-hot target `T x y = if y = target x then 1 else 0`, for every `t : ℕ` with
`Real.log (2 * B₀ * (α + wd) / α) / (η * (α + wd)) < t`, the trained readout `W(t)` achieves
**EXACT ZERO 0-1 CLASSIFICATION ERROR across ALL inputs `x : X`**! -/
theorem spectral_gd_zero_class_error_after_T [DecidableEq Y]
    {Φ : X → J → ℝ} {P : (J → ℝ) → (J → ℝ)} {α : ℝ}
    (hG : SpectralProjGram Φ P α)
    (target : X → Y) {W_star : Y → J → ℝ}
    (hWstar_P : ∀ y : Y, P (W_star y) = W_star y)
    (hreal : ∀ x y, (if y = target x then (1 : ℝ) else 0) = spectralPred Φ W_star x y)
    {η wd B₀ : ℝ} (hwd : 0 ≤ wd) (hr0 : 0 < η * (α + wd)) (hr1 : η * (α + wd) < 1)
    (hB₀ : 0 ≤ B₀) (W₀ : Y → J → ℝ)
    (hinit : ∀ x y,
      |spectralPred Φ W₀ x y - (α / (α + wd)) * (if y = target x then (1 : ℝ) else 0)| ≤ B₀)
    (t : ℕ)
    (ht : Real.log (2 * B₀ * (α + wd) / α) / (η * (α + wd)) < (t : ℝ)) :
    ∀ x : X, ∀ y : Y, y ≠ target x →
      spectralPred Φ (spectralGDTrajectory Φ (fun x y => if y = target x then 1 else 0) η wd W₀ t) x y <
      spectralPred Φ (spectralGDTrajectory Φ (fun x y => if y = target x then 1 else 0) η wd W₀ t) x
        (target x) := by
  have hα_pos : 0 < α := hG.alpha_pos
  have hαwd_pos : 0 < α + wd := by linarith
  let M : ℝ := α / (α + wd)
  have hM_pos : 0 < M := div_pos hα_pos hαwd_pos
  have hM2_pos : 0 < M / 2 := by positivity
  have h1mr_nn : 0 ≤ 1 - η * (α + wd) := by linarith
  have herr_lt : (1 - η * (α + wd)) ^ t * B₀ < M / 2 := by
    refine one_sub_pow_mul_lt_of_log hr0 hr1 hB₀ hM2_pos ?_
    have heq : B₀ / (M / 2) = 2 * B₀ * (α + wd) / α := by
      dsimp only [M]
      field_simp [ne_of_gt hα_pos, ne_of_gt hαwd_pos]
    rwa [heq]
  have htraj := (spectral_gd_exact_trajectory hG hWstar_P hreal (η := η) hwd W₀ t).2.2.2
  intro x y hy
  have htrue := htraj x (target x)
  have hwrong := htraj x y
  simp only [↓reduceIte, mul_one, hy, mul_zero, sub_zero] at htrue hwrong
  have htrue_err : |spectralPred Φ (spectralGDTrajectory Φ
      (fun x y => if y = target x then 1 else 0) η wd W₀ t) x (target x) - M| < M / 2 := by
    rw [htrue, abs_mul, abs_of_nonneg (pow_nonneg h1mr_nn t)]
    have hi := hinit x (target x)
    simp only [↓reduceIte, mul_one] at hi
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hi (pow_nonneg h1mr_nn t)) herr_lt
  have hwrong_err : |spectralPred Φ (spectralGDTrajectory Φ
      (fun x y => if y = target x then 1 else 0) η wd W₀ t) x y| < M / 2 := by
    rw [hwrong, abs_mul, abs_of_nonneg (pow_nonneg h1mr_nn t)]
    have hi := hinit x y
    simp only [hy, ↓reduceIte, mul_zero, sub_zero] at hi
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hi (pow_nonneg h1mr_nn t)) herr_lt
  have h1 := (abs_lt.mp htrue_err).1
  have h2 := (abs_lt.mp hwrong_err).2
  linarith

end GeneralSpectralEngine

/-! ## Section 2: Momentum-SGD Contraction, AdamW vs. Adam Decay & Sign-AdamW Convergence -/

section MomentumAndAdamWDynamics

/-- One Momentum-SGD step (`v' = β * v + ∇ L_wd(w)`, `w' = w - η * v'`) on `spectralLoss`. -/
def spectralMomentumStep {X Y J : Type*} [Fintype X] [Fintype Y] [Fintype J]
    (Φ : X → J → ℝ) (T : X → Y → ℝ) (η β wd : ℝ)
    (st : (Y → J → ℝ) × (Y → J → ℝ)) : (Y → J → ℝ) × (Y → J → ℝ) :=
  let v' : Y → J → ℝ := fun y j => β * st.2 y j + spectralGrad Φ T wd st.1 y j
  let w' : Y → J → ℝ := fun y j => st.1 y j - η * v' y j
  (w', v')

/-- Multi-step Momentum-SGD trajectory on `spectralLoss`. -/
def spectralMomentumTrajectory {X Y J : Type*} [Fintype X] [Fintype Y] [Fintype J]
    (Φ : X → J → ℝ) (T : X → Y → ℝ) (η β wd : ℝ)
    (W₀ V₀ : Y → J → ℝ) : ℕ → (Y → J → ℝ) × (Y → J → ℝ)
  | 0 => (W₀, V₀)
  | t + 1 => spectralMomentumStep Φ T η β wd (spectralMomentumTrajectory Φ T η β wd W₀ V₀ t)

/-- Helper: exact eigen-decomposition geometric contraction of the 2×2 overdamped Momentum-SGD
companion system `u_{t+1} = β u_t + κ e_t`, `e_{t+1} = (1 - κ) e_t - β u_t`. -/
private theorem momentum_companion_bound {β κ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hκ0 : 0 < κ) (hκ : κ < (1 - β) ^ 2 / 4) (e u : ℕ → ℝ)
    (hrec : ∀ t, u (t + 1) = β * u t + κ * e t ∧ e (t + 1) = (1 - κ) * e t - β * u t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ, |e t| ≤ C * (1 - κ / 2) ^ t ∧ |u t| ≤ C * (1 - κ / 2) ^ t := by
  have hκ_lt1 : κ < 1 := by nlinarith
  set Δ : ℝ := (1 + β - κ) ^ 2 - 4 * β
  have hΔ_pos : 0 < Δ := by
    have h1 : Δ = (1 - β) ^ 2 - 2 * κ * (1 + β) + κ ^ 2 := by dsimp [Δ]; ring
    rw [h1]; nlinarith [sq_nonneg κ]
  have hΔ_lt : Δ < (1 - β) ^ 2 := by
    have h1 : Δ = (1 - β) ^ 2 - κ * (2 + 2 * β - κ) := by dsimp [Δ]; ring
    rw [h1]; nlinarith
  set sΔ : ℝ := Real.sqrt Δ
  have hsΔ_pos : 0 < sΔ := Real.sqrt_pos.mpr hΔ_pos
  have hsΔ_sq : sΔ ^ 2 = Δ := Real.sq_sqrt (le_of_lt hΔ_pos)
  have hsΔ_lt : sΔ < 1 - β := by
    have h1 : sΔ < Real.sqrt ((1 - β) ^ 2) := Real.sqrt_lt_sqrt (le_of_lt hΔ_pos) hΔ_lt
    rwa [Real.sqrt_sq (by linarith)] at h1
  set r₁ : ℝ := ((1 + β - κ) - sΔ) / 2
  set r₂ : ℝ := ((1 + β - κ) + sΔ) / 2
  have hdiff : r₂ - r₁ = sΔ := by dsimp [r₁, r₂]; ring
  have hr1_eq : r₁ ^ 2 - (1 + β - κ) * r₁ + β = 0 := by
    have h1 : r₁ ^ 2 - (1 + β - κ) * r₁ + β = (sΔ ^ 2 - Δ) / 4 := by dsimp [r₁, Δ]; ring
    rw [h1, hsΔ_sq, sub_self, zero_div]
  have hr2_eq : r₂ ^ 2 - (1 + β - κ) * r₂ + β = 0 := by
    have h1 : r₂ ^ 2 - (1 + β - κ) * r₂ + β = (sΔ ^ 2 - Δ) / 4 := by dsimp [r₂, Δ]; ring
    rw [h1, hsΔ_sq, sub_self, zero_div]
  have hr2_lt : r₂ < 1 - κ / 2 := by dsimp [r₂]; linarith
  have hr2_pos : 0 < r₂ := by dsimp [r₂]; linarith
  have hr1_nn : 0 ≤ r₁ := by
    have hprod : r₁ * r₂ = β := by
      have h1 : r₁ * r₂ - β = (Δ - sΔ ^ 2) / 4 := by dsimp [r₁, r₂, Δ]; ring
      rw [hsΔ_sq, sub_self, zero_div] at h1; linarith
    nlinarith
  let L : ℝ → ℕ → ℝ := fun r t => κ * e t + (r - 1 + κ) * u t
  have hL_pow : ∀ r : ℝ, r ^ 2 - (1 + β - κ) * r + β = 0 → ∀ t : ℕ, L r t = r ^ t * L r 0 := by
    intro r hr t
    induction t with
    | zero => simp [L]
    | succ k ih =>
      dsimp only [L] at ih ⊢
      rw [(hrec k).1, (hrec k).2, pow_succ', mul_assoc r (r ^ k), ← ih]
      have hpoly : κ * ((1 - κ) * e k - β * u k) + (r - 1 + κ) * (β * u k + κ * e k) -
          r * (κ * e k + (r - 1 + κ) * u k) = -(r ^ 2 - (1 + β - κ) * r + β) * u k := by ring
      rw [hr] at hpoly
      linarith
  set C1 : ℝ := (|L r₁ 0| + |L r₂ 0|) / (κ * sΔ)
  set C2 : ℝ := (|L r₁ 0| + |L r₂ 0|) / sΔ
  have hC1_nn : 0 ≤ C1 := by dsimp [C1]; positivity
  have hC2_nn : 0 ≤ C2 := by dsimp [C2]; positivity
  refine ⟨C1 + C2, by linarith, fun t => ?_⟩
  have hL1 := hL_pow r₁ hr1_eq t
  have hL2 := hL_pow r₂ hr2_eq t
  have hpow_nn : 0 ≤ (1 - κ / 2) ^ t := pow_nonneg (by linarith) t
  have hL1_bd : |L r₁ t| ≤ (1 - κ / 2) ^ t * |L r₁ 0| := by
    rw [hL1, abs_mul, abs_of_nonneg (pow_nonneg hr1_nn t)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr1_nn (by linarith) t) (abs_nonneg _)
  have hL2_bd : |L r₂ t| ≤ (1 - κ / 2) ^ t * |L r₂ 0| := by
    rw [hL2, abs_mul, abs_of_nonneg (pow_nonneg (le_of_lt hr2_pos) t)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_of_lt hr2_pos) (le_of_lt hr2_lt) t)
      (abs_nonneg _)
  have hu_eq : u t = (L r₂ t - L r₁ t) / sΔ := by
    have h1 : L r₂ t - L r₁ t = sΔ * u t := by dsimp only [L]; rw [← hdiff]; ring
    rw [h1, mul_div_cancel_left₀ _ (ne_of_gt hsΔ_pos)]
  have he_eq : e t = ((r₂ - 1 + κ) * L r₁ t - (r₁ - 1 + κ) * L r₂ t) / (κ * sΔ) := by
    have h1 : (r₂ - 1 + κ) * L r₁ t - (r₁ - 1 + κ) * L r₂ t = (κ * sΔ) * e t := by
      dsimp only [L]; rw [← hdiff]; ring
    rw [h1, mul_div_cancel_left₀ _ (ne_of_gt (mul_pos hκ0 hsΔ_pos))]
  have hc1 : |r₂ - 1 + κ| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hc2 : |r₁ - 1 + κ| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  constructor
  · rw [he_eq, abs_div, abs_of_pos (mul_pos hκ0 hsΔ_pos)]
    have hnum : |(r₂ - 1 + κ) * L r₁ t - (r₁ - 1 + κ) * L r₂ t| ≤
        (1 - κ / 2) ^ t * (|L r₁ 0| + |L r₂ 0|) := by
      calc |(r₂ - 1 + κ) * L r₁ t - (r₁ - 1 + κ) * L r₂ t|
          ≤ |r₂ - 1 + κ| * |L r₁ t| + |r₁ - 1 + κ| * |L r₂ t| := by
            rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
        _ ≤ 1 * |L r₁ t| + 1 * |L r₂ t| := by gcongr
        _ ≤ (1 - κ / 2) ^ t * |L r₁ 0| + (1 - κ / 2) ^ t * |L r₂ 0| := by linarith
        _ = (1 - κ / 2) ^ t * (|L r₁ 0| + |L r₂ 0|) := by ring
    have hdiv : |(r₂ - 1 + κ) * L r₁ t - (r₁ - 1 + κ) * L r₂ t| / (κ * sΔ) ≤
        C1 * (1 - κ / 2) ^ t := by
      calc |(r₂ - 1 + κ) * L r₁ t - (r₁ - 1 + κ) * L r₂ t| / (κ * sΔ)
          ≤ ((1 - κ / 2) ^ t * (|L r₁ 0| + |L r₂ 0|)) / (κ * sΔ) :=
            div_le_div_of_nonneg_right hnum (le_of_lt (mul_pos hκ0 hsΔ_pos))
        _ = C1 * (1 - κ / 2) ^ t := by dsimp [C1]; ring
    exact le_trans hdiv (mul_le_mul_of_nonneg_right (by linarith) hpow_nn)
  · rw [hu_eq, abs_div, abs_of_pos hsΔ_pos]
    have hnum : |L r₂ t - L r₁ t| ≤ (1 - κ / 2) ^ t * (|L r₁ 0| + |L r₂ 0|) := by
      calc |L r₂ t - L r₁ t|
          ≤ |L r₂ t| + |L r₁ t| := abs_sub _ _
        _ ≤ (1 - κ / 2) ^ t * |L r₂ 0| + (1 - κ / 2) ^ t * |L r₁ 0| := by linarith
        _ = (1 - κ / 2) ^ t * (|L r₁ 0| + |L r₂ 0|) := by ring
    have hdiv : |L r₂ t - L r₁ t| / sΔ ≤ C2 * (1 - κ / 2) ^ t := by
      calc |L r₂ t - L r₁ t| / sΔ
          ≤ ((1 - κ / 2) ^ t * (|L r₁ 0| + |L r₂ 0|)) / sΔ :=
            div_le_div_of_nonneg_right hnum (le_of_lt hsΔ_pos)
        _ = C2 * (1 - κ / 2) ^ t := by dsimp [C2]; ring
    exact le_trans hdiv (mul_le_mul_of_nonneg_right (by linarith) hpow_nn)

/-- **Momentum-SGD Exact Multi-Step Geometric Convergence (`spectral_momentum_multiStep_convergence`):**
under `SpectralProjGram Φ P α`, `0 ≤ β < 1`, `wd ≥ 0`, and overdamped step size
`0 < η * (α + wd) < (1 - β)² / 4`, starting from `P`-aligned `(W₀, V₀)` (e.g. `W₀ = 0, V₀ = 0`),
the exact 2×2 companion matrix has distinct real eigenvalues `0 ≤ λ₁ < λ₂ < 1 - η * (α + wd) / 2 < 1`,
yielding exact geometric convergence of BOTH parameter error `|w_t - W_wd*|` and velocity `|η v_t|`
at rate `(1 - η * (α + wd) / 2) ^ t`! -/
theorem spectral_momentum_multiStep_convergence {X Y J : Type*} [Fintype X] [Fintype Y] [Fintype J]
    {Φ : X → J → ℝ} {P : (J → ℝ) → (J → ℝ)} {α : ℝ}
    (hG : SpectralProjGram Φ P α)
    {T : X → Y → ℝ} {W_star : Y → J → ℝ}
    (hWstar_P : ∀ y : Y, P (W_star y) = W_star y)
    (hreal : ∀ x y, T x y = spectralPred Φ W_star x y)
    {η β wd : ℝ} (hwd : 0 ≤ wd) (hη : 0 < η)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hκ : η * (α + wd) < (1 - β) ^ 2 / 4)
    (W₀ V₀ : Y → J → ℝ) (hW₀_P : ∀ y, P (W₀ y) = W₀ y) (hV₀_P : ∀ y, P (V₀ y) = V₀ y) :
    ∃ C : Y → J → ℝ, (∀ y j, 0 ≤ C y j) ∧
      ∀ (t : ℕ) (y : Y) (j : J),
        |(spectralMomentumTrajectory Φ T η β wd W₀ V₀ t).1 y j -
          (α / (α + wd)) * W_star y j| ≤
          C y j * (1 - η * (α + wd) / 2) ^ t ∧
        η * |(spectralMomentumTrajectory Φ T η β wd W₀ V₀ t).2 y j| ≤
          C y j * (1 - η * (α + wd) / 2) ^ t := by
  have hμ_pos : 0 < α + wd := by linarith [hG.alpha_pos]
  have hμ_ne : α + wd ≠ 0 := ne_of_gt hμ_pos
  have hκ0 : 0 < η * (α + wd) := mul_pos hη hμ_pos
  have halign : ∀ t : ℕ,
      (∀ y, P ((spectralMomentumTrajectory Φ T η β wd W₀ V₀ t).1 y) =
        (spectralMomentumTrajectory Φ T η β wd W₀ V₀ t).1 y) ∧
      (∀ y, P ((spectralMomentumTrajectory Φ T η β wd W₀ V₀ t).2 y) =
        (spectralMomentumTrajectory Φ T η β wd W₀ V₀ t).2 y) := by
    intro t
    induction t with
    | zero => exact ⟨hW₀_P, hV₀_P⟩
    | succ k ih =>
      have hvP : ∀ y, P ((spectralMomentumTrajectory Φ T η β wd W₀ V₀ (k + 1)).2 y) =
          (spectralMomentumTrajectory Φ T η β wd W₀ V₀ (k + 1)).2 y := by
        intro y
        have hfun : (spectralMomentumTrajectory Φ T η β wd W₀ V₀ (k + 1)).2 y =
            fun j => β * (spectralMomentumTrajectory Φ T η β wd W₀ V₀ k).2 y j +
              ((α + wd) * (spectralMomentumTrajectory Φ T η β wd W₀ V₀ k).1 y j + (-α) * W_star y j) := by
          funext j
          simp only [spectralMomentumTrajectory, spectralMomentumStep]
          rw [spectralGrad_eq_proj hG hWstar_P hreal wd _ y j, ih.1 y]
          ring
        have h1 := hG.proj_linear (α + wd) (-α)
          ((spectralMomentumTrajectory Φ T η β wd W₀ V₀ k).1 y) (W_star y)
        rw [ih.1 y, hWstar_P y] at h1
        have h2 := hG.proj_linear β 1
          ((spectralMomentumTrajectory Φ T η β wd W₀ V₀ k).2 y)
          (fun j => (α + wd) * (spectralMomentumTrajectory Φ T η β wd W₀ V₀ k).1 y j + (-α) * W_star y j)
        rw [ih.2 y, h1] at h2
        rw [hfun]
        funext j
        have hj := congrFun h2 j
        simpa using hj
      refine ⟨?_, hvP⟩
      intro y
      have hfun : (spectralMomentumTrajectory Φ T η β wd W₀ V₀ (k + 1)).1 y =
          fun j => (1 : ℝ) * (spectralMomentumTrajectory Φ T η β wd W₀ V₀ k).1 y j +
            (-η) * (spectralMomentumTrajectory Φ T η β wd W₀ V₀ (k + 1)).2 y j := by
        funext j
        simp only [spectralMomentumTrajectory, spectralMomentumStep]
        ring
      have h1 := hG.proj_linear 1 (-η)
        ((spectralMomentumTrajectory Φ T η β wd W₀ V₀ k).1 y)
        ((spectralMomentumTrajectory Φ T η β wd W₀ V₀ (k + 1)).2 y)
      rw [ih.1 y, hvP y] at h1
      rw [hfun]
      exact h1
  have hcoord : ∀ (y : Y) (j : J),
      ∃ c : ℝ, 0 ≤ c ∧ ∀ t : ℕ,
        |(spectralMomentumTrajectory Φ T η β wd W₀ V₀ t).1 y j -
          (α / (α + wd)) * W_star y j| ≤ c * (1 - η * (α + wd) / 2) ^ t ∧
        η * |(spectralMomentumTrajectory Φ T η β wd W₀ V₀ t).2 y j| ≤
          c * (1 - η * (α + wd) / 2) ^ t := by
    intro y j
    let e : ℕ → ℝ := fun t =>
      (spectralMomentumTrajectory Φ T η β wd W₀ V₀ t).1 y j - (α / (α + wd)) * W_star y j
    let u : ℕ → ℝ := fun t => η * (spectralMomentumTrajectory Φ T η β wd W₀ V₀ t).2 y j
    have hrec : ∀ t : ℕ, u (t + 1) = β * u t + (η * (α + wd)) * e t ∧
        e (t + 1) = (1 - η * (α + wd)) * e t - β * u t := by
      intro t
      have hu : u (t + 1) = β * u t + (η * (α + wd)) * e t := by
        dsimp only [u, e]
        simp only [spectralMomentumTrajectory, spectralMomentumStep]
        rw [spectralGrad_eq_proj hG hWstar_P hreal wd _ y j, (halign t).1 y]
        field_simp [hμ_ne]
        ring
      have he : e (t + 1) = (1 - η * (α + wd)) * e t - β * u t := by
        have h1 : e (t + 1) = e t - u (t + 1) := by
          dsimp only [e, u]
          simp only [spectralMomentumTrajectory, spectralMomentumStep]
          ring
        rw [h1, hu]; ring
      exact ⟨hu, he⟩
    obtain ⟨c, hc_nn, hcb⟩ := momentum_companion_bound hβ0 hβ1 hκ0 hκ e u hrec
    refine ⟨c, hc_nn, fun t => ?_⟩
    have ht := hcb t
    refine ⟨ht.1, ?_⟩
    have habs : η * |(spectralMomentumTrajectory Φ T η β wd W₀ V₀ t).2 y j| = |u t| := by
      dsimp only [u]; rw [abs_mul, abs_of_pos hη]
    rw [habs]
    exact ht.2
  choose C hC using hcoord
  exact ⟨C, fun y j => (hC y j).1, fun t y j => (hC y j).2 t⟩

/-- Scalar AdamW coordinate update with bias correction at step `t + 1`. -/
def adamWScalarUpdate (η wd β₁ β₂ ε : ℝ) (step : ℕ) (w mVal vVal g : ℝ) : ℝ × ℝ × ℝ :=
  let mNew := β₁ * mVal + (1 - β₁) * g
  let vNew := β₂ * vVal + (1 - β₂) * g ^ 2
  let mHat := mNew / (1 - β₁ ^ (step + 1))
  let vHat := vNew / (1 - β₂ ^ (step + 1))
  let wNew := (1 - η * wd) * w - η * (mHat / (Real.sqrt vHat + ε))
  (wNew, mNew, vNew)

/-- Vector AdamW / Adam optimizer state over an arbitrary coordinate index type `J`
(coordinatewise specialization of `Assumptions.Generative.Optimizers.AdamWState` /
`Foundations.Optimization.Optimizers`). -/
structure VecAdamState (J : Type*) where
  params : J → ℝ
  m1 : J → ℝ
  v2 : J → ℝ
  step : ℕ

/-- Coordinatewise AdamW step on `VecAdamState J` using `adamWScalarUpdate`. -/
def vecAdamWStep {J : Type*} (η wd β₁ β₂ ε : ℝ) (g : J → ℝ) (st : VecAdamState J) :
    VecAdamState J where
  params j := (adamWScalarUpdate η wd β₁ β₂ ε st.step (st.params j) (st.m1 j) (st.v2 j) (g j)).1
  m1 j := (adamWScalarUpdate η wd β₁ β₂ ε st.step (st.params j) (st.m1 j) (st.v2 j) (g j)).2.1
  v2 j := (adamWScalarUpdate η wd β₁ β₂ ε st.step (st.params j) (st.m1 j) (st.v2 j) (g j)).2.2
  step := st.step + 1

/-- Multi-step AdamW trajectory driven by gradient oracle `grad`. -/
def vecAdamWTrajectory {J : Type*} (η wd β₁ β₂ ε : ℝ) (grad : ℕ → (J → ℝ) → (J → ℝ))
    (st₀ : VecAdamState J) : ℕ → VecAdamState J
  | 0 => st₀
  | t + 1 =>
    let st := vecAdamWTrajectory η wd β₁ β₂ ε grad st₀ t
    vecAdamWStep η wd β₁ β₂ ε (grad t st.params) st

/-- Multi-step Adam (`wd = 0`) trajectory driven by gradient oracle `grad`. -/
def vecAdamTrajectory {J : Type*} (η β₁ β₂ ε : ℝ) (grad : ℕ → (J → ℝ) → (J → ℝ))
    (st₀ : VecAdamState J) : ℕ → VecAdamState J :=
  vecAdamWTrajectory η 0 β₁ β₂ ε grad st₀

/-- **AdamW Spurious-Mode Exponential Decay (`adamW_spurious_mode_decay`):**
on ANY spurious / null-space coordinate `j : J` whose gradient is `0` (`∀ t w, grad t w j = 0`),
starting from zero moments (`st₀.m1 j = 0`, `st₀.v2 j = 0`), decoupled AdamW with `0 < η * wd < 1`
decays `|θ_j(t)| = (1 - η * wd)^t * |θ_j(0)| → 0` exponentially, reaching `|θ_j(t)| ≤ δ` for every
`t ≥ Real.log (|θ_j(0)| / δ) / (η * wd)`. -/
theorem adamW_spurious_mode_decay {J : Type*} (η wd β₁ β₂ ε : ℝ)
    (grad : ℕ → (J → ℝ) → (J → ℝ)) (st₀ : VecAdamState J) (j : J)
    (hzero_grad : ∀ t w, grad t w j = 0)
    (hm0 : st₀.m1 j = 0) (hv0 : st₀.v2 j = 0)
    (hr0 : 0 < η * wd) (hr1 : η * wd < 1) :
    (∀ t : ℕ,
      (vecAdamWTrajectory η wd β₁ β₂ ε grad st₀ t).params j = (1 - η * wd) ^ t * st₀.params j ∧
      |(vecAdamWTrajectory η wd β₁ β₂ ε grad st₀ t).params j| =
        (1 - η * wd) ^ t * |st₀.params j|) ∧
    (∀ (δ : ℝ) (t : ℕ), 0 < δ →
      Real.log (|st₀.params j| / δ) / (η * wd) ≤ (t : ℝ) →
      |(vecAdamWTrajectory η wd β₁ β₂ ε grad st₀ t).params j| ≤ δ) := by
  have hinv : ∀ t : ℕ,
      (vecAdamWTrajectory η wd β₁ β₂ ε grad st₀ t).params j = (1 - η * wd) ^ t * st₀.params j ∧
      (vecAdamWTrajectory η wd β₁ β₂ ε grad st₀ t).m1 j = 0 ∧
      (vecAdamWTrajectory η wd β₁ β₂ ε grad st₀ t).v2 j = 0 := by
    intro t
    induction t with
    | zero => simp [vecAdamWTrajectory, hm0, hv0]
    | succ k ih =>
      rcases ih with ⟨hp, hm, hv⟩
      simp only [vecAdamWTrajectory, vecAdamWStep, adamWScalarUpdate, hzero_grad, hm, hv,
        mul_zero, add_zero, zero_div, sub_zero, hp, pow_succ']
      exact ⟨by ring, trivial, by ring⟩
  have h1mr_nn : 0 ≤ 1 - η * wd := by linarith
  have hexact : ∀ t : ℕ,
      (vecAdamWTrajectory η wd β₁ β₂ ε grad st₀ t).params j = (1 - η * wd) ^ t * st₀.params j ∧
      |(vecAdamWTrajectory η wd β₁ β₂ ε grad st₀ t).params j| =
        (1 - η * wd) ^ t * |st₀.params j| := by
    intro t
    refine ⟨(hinv t).1, ?_⟩
    rw [(hinv t).1, abs_mul, abs_of_nonneg (pow_nonneg h1mr_nn t)]
  refine ⟨hexact, ?_⟩
  intro δ t hδ ht
  rw [(hexact t).2]
  exact one_sub_pow_mul_le_of_log hr0 hr1 (abs_nonneg _) hδ ht

/-- **Adam Spurious-Mode Persistence (`adam_spurious_mode_persistence`):**
under the exact same zero-gradient spurious coordinate hypothesis (`∀ t w, grad t w j = 0`,
`st₀.m1 j = 0`, `st₀.v2 j = 0`), standard Adam (`wd = 0`) NEVER decays spurious weights:
`θ_j(t) = θ_j(0)` for ALL `t : ℕ`! -/
theorem adam_spurious_mode_persistence {J : Type*} (η β₁ β₂ ε : ℝ)
    (grad : ℕ → (J → ℝ) → (J → ℝ)) (st₀ : VecAdamState J) (j : J)
    (hzero_grad : ∀ t w, grad t w j = 0)
    (hm0 : st₀.m1 j = 0) (hv0 : st₀.v2 j = 0) (t : ℕ) :
    (vecAdamTrajectory η β₁ β₂ ε grad st₀ t).params j = st₀.params j := by
  have hinv : ∀ k : ℕ,
      (vecAdamWTrajectory η 0 β₁ β₂ ε grad st₀ k).params j = st₀.params j ∧
      (vecAdamWTrajectory η 0 β₁ β₂ ε grad st₀ k).m1 j = 0 ∧
      (vecAdamWTrajectory η 0 β₁ β₂ ε grad st₀ k).v2 j = 0 := by
    intro k
    induction k with
    | zero => exact ⟨rfl, hm0, hv0⟩
    | succ k ih =>
      rcases ih with ⟨hp, hm, hv⟩
      simp only [vecAdamWTrajectory, vecAdamWStep, adamWScalarUpdate, hzero_grad, hm, hv,
        mul_zero, sub_zero, one_mul, add_zero, zero_div, hp]
      exact ⟨trivial, trivial, by ring⟩
  exact (hinv t).1

/-- One decoupled sign-AdamW coordinate step:
`θ'(j) = (1 - η * wd) * θ(j) - η * sign(θ(j) - w*(j))`. -/
def adamWSignStep {J : Type*} (η wd : ℝ) (w_star θ : J → ℝ) (j : J) : ℝ :=
  (1 - η * wd) * θ j - η * (if w_star j < θ j then (1 : ℝ) else if θ j < w_star j then -1 else 0)

/-- Multi-step decoupled sign-AdamW trajectory. -/
def adamWSignTrajectory {J : Type*} (η wd : ℝ) (w_star θ₀ : J → ℝ) : ℕ → (J → ℝ)
  | 0 => θ₀
  | t + 1 => adamWSignStep η wd w_star (adamWSignTrajectory η wd w_star θ₀ t)

/-- **Decoupled Sign-AdamW Finite-Time Entry & Permanent Trapping (`adamW_sign_finite_time_convergence`):**
whenever `0 < η`, `0 ≤ wd`, `η * wd < 1`, `0 ≤ δ < 1`, and `wd * |w_star j| ≤ δ` (in particular
`δ = 0` when `wd = 0` giving exact `η`-ball convergence in `⌈|θ₀ j - w_star j| / η⌉₊` steps, and
`δ = 1/2` giving `(3/2) * η`-ball convergence under decoupled weight decay), the trajectory enters
the `(1 + δ) * η`-ball around `w_star j` within `⌈|θ₀ j - w_star j| / ((1 - δ) * η)⌉₊` steps and
stays trapped inside it for ALL subsequent steps! -/
theorem adamW_sign_finite_time_convergence {J : Type*}
    {η wd δ : ℝ} (hη : 0 < η) (hwd : 0 ≤ wd) (hηwd : η * wd < 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (w_star θ₀ : J → ℝ) (j : J) (hdrift : wd * |w_star j| ≤ δ) :
    (∀ t : ℕ,
      |adamWSignTrajectory η wd w_star θ₀ t j - w_star j| ≤
        max ((1 + δ) * η) (|θ₀ j - w_star j| - (t : ℝ) * ((1 - δ) * η))) ∧
    (∀ t : ℕ, |θ₀ j - w_star j| / ((1 - δ) * η) ≤ (t : ℝ) →
      |adamWSignTrajectory η wd w_star θ₀ t j - w_star j| ≤ (1 + δ) * η) := by
  have hwdw_le : |wd * w_star j| ≤ δ := by
    rw [abs_mul, abs_of_nonneg hwd]; exact hdrift
  have hwdw_lo : -δ ≤ wd * w_star j := (abs_le.mp hwdw_le).1
  have hwdw_hi : wd * w_star j ≤ δ := (abs_le.mp hwdw_le).2
  have hηwd_nn : 0 ≤ η * wd := mul_nonneg (le_of_lt hη) hwd
  have h1m_pos : 0 < 1 - η * wd := by linarith
  have hstep_pos : ∀ x : ℝ, w_star j < x →
      -(1 + δ) * η < adamWSignStep η wd w_star (fun _ => x) j - w_star j ∧
      adamWSignStep η wd w_star (fun _ => x) j - w_star j ≤ (x - w_star j) - (1 - δ) * η := by
    intro x hx
    dsimp only [adamWSignStep]
    simp only [hx, ↓reduceIte, mul_one]
    have he_pos : 0 < x - w_star j := by linarith
    have he'_eq : (1 - η * wd) * x - η - w_star j =
        (1 - η * wd) * (x - w_star j) - η * (1 + wd * w_star j) := by ring
    rw [he'_eq]
    constructor
    · nlinarith [mul_pos h1m_pos he_pos]
    · have h1 : (1 - η * wd) * (x - w_star j) ≤ x - w_star j := by nlinarith
      nlinarith
  have hstep_neg : ∀ x : ℝ, x < w_star j →
      (x - w_star j) + (1 - δ) * η ≤ adamWSignStep η wd w_star (fun _ => x) j - w_star j ∧
      adamWSignStep η wd w_star (fun _ => x) j - w_star j < (1 + δ) * η := by
    intro x hx
    dsimp only [adamWSignStep]
    have hnot : ¬ (w_star j < x) := not_lt.mpr (le_of_lt hx)
    simp only [hnot, hx, ↓reduceIte]
    have he_neg : x - w_star j < 0 := by linarith
    have he'_eq : (1 - η * wd) * x - η * -1 - w_star j =
        (1 - η * wd) * (x - w_star j) + η * (1 - wd * w_star j) := by ring
    rw [he'_eq]
    constructor
    · have h1 : x - w_star j ≤ (1 - η * wd) * (x - w_star j) := by nlinarith
      nlinarith
    · nlinarith [mul_neg_of_pos_of_neg h1m_pos he_neg]
  have hstep_abs : ∀ θ : J → ℝ,
      |adamWSignStep η wd w_star θ j - w_star j| ≤
        max ((1 + δ) * η) (|θ j - w_star j| - (1 - δ) * η) := by
    intro θ
    have hpt_eq : adamWSignStep η wd w_star θ j =
        adamWSignStep η wd w_star (fun _ => θ j) j := rfl
    rw [hpt_eq]
    rcases lt_trichotomy (w_star j) (θ j) with hgt | heq | hlt
    · have h := hstep_pos (θ j) hgt
      have habs : |θ j - w_star j| = θ j - w_star j := abs_of_pos (by linarith)
      rw [habs, abs_le]
      constructor
      · exact le_trans (neg_le_neg (le_max_left _ _)) (by linarith [h.1])
      · exact le_trans h.2 (le_max_right _ _)
    · dsimp only [adamWSignStep]
      rw [← heq]
      simp only [lt_irrefl, ↓reduceIte, mul_zero, sub_zero]
      have h1 : (1 - η * wd) * w_star j - w_star j = -(η * (wd * w_star j)) := by ring
      rw [h1, abs_neg, abs_mul, abs_of_pos hη]
      exact le_trans (by nlinarith [hwdw_le]) (le_max_left _ _)
    · have h := hstep_neg (θ j) hlt
      have habs : |θ j - w_star j| = -(θ j - w_star j) := abs_of_neg (by linarith)
      rw [habs, abs_le]
      constructor
      · have hle : -max ((1 + δ) * η) (-(θ j - w_star j) - (1 - δ) * η) ≤
            (θ j - w_star j) + (1 - δ) * η := by
          have h2 := le_max_right ((1 + δ) * η) (-(θ j - w_star j) - (1 - δ) * η)
          linarith
        exact le_trans hle h.1
      · exact le_trans (le_of_lt h.2) (le_max_left _ _)
  have hinv : ∀ t : ℕ,
      |adamWSignTrajectory η wd w_star θ₀ t j - w_star j| ≤
        max ((1 + δ) * η) (|θ₀ j - w_star j| - (t : ℝ) * ((1 - δ) * η)) := by
    intro t
    induction t with
    | zero =>
      simp only [adamWSignTrajectory, Nat.cast_zero, zero_mul, sub_zero]
      exact le_max_right _ _
    | succ k ih =>
      simp only [adamWSignTrajectory]
      refine le_trans (hstep_abs _) ?_
      refine max_le (le_max_left _ _) ?_
      have h1 : |adamWSignTrajectory η wd w_star θ₀ k j - w_star j| - (1 - δ) * η ≤
          max ((1 + δ) * η) (|θ₀ j - w_star j| - (k : ℝ) * ((1 - δ) * η)) - (1 - δ) * η := by
        linarith
      refine le_trans h1 ?_
      by_cases hcmp : (1 + δ) * η ≤ |θ₀ j - w_star j| - (k : ℝ) * ((1 - δ) * η)
      · rw [max_eq_right hcmp]
        have hstep : |θ₀ j - w_star j| - (k : ℝ) * ((1 - δ) * η) - (1 - δ) * η =
            |θ₀ j - w_star j| - ((k + 1 : ℕ) : ℝ) * ((1 - δ) * η) := by push_cast; ring
        rw [hstep]
        exact le_max_right _ _
      · rw [max_eq_left (le_of_not_ge hcmp)]
        have hsub : (1 + δ) * η - (1 - δ) * η ≤ (1 + δ) * η := by nlinarith
        exact le_trans hsub (le_max_left _ _)
  refine ⟨hinv, ?_⟩
  intro t ht
  have hden_pos : 0 < (1 - δ) * η := mul_pos (by linarith) hη
  have hmul : |θ₀ j - w_star j| ≤ (t : ℝ) * ((1 - δ) * η) := by
    have h1 := mul_le_mul_of_nonneg_right ht (le_of_lt hden_pos)
    rwa [div_mul_cancel₀ _ (ne_of_gt hden_pos)] at h1
  have hle0 : |θ₀ j - w_star j| - (t : ℝ) * ((1 - δ) * η) ≤ (1 + δ) * η := by nlinarith
  exact le_trans (hinv t) (max_le (le_refl _) hle0)

end MomentumAndAdamWDynamics

/-! ## Section 3: Nonlinear Balanced 2-Layer Feature-Learning Dynamics -/

section NonlinearTwoLayerEmergence

/-- Two-layer factorized spectral amplitudes `(a, b)` across modes `j : J` (hidden scale `a j` and
readout scale `b j`), modeling genuine nonlinear feature-learning dynamics. -/
structure TwoLayerFactorState (J : Type*) where
  a : J → ℝ
  b : J → ℝ

/-- Nonconvex 2-layer factorized squared loss `(1 / 2) * ∑ j, (a j * b j - s* j)^2`. -/
def factorModeLoss {J : Type*} [Fintype J] (s_star : J → ℝ) (st : TwoLayerFactorState J) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : J, (st.a j * st.b j - s_star j) ^ 2

/-- Genuine calculus partial derivative of `factorModeLoss` with respect to first-layer weight `a j₀`. -/
theorem factorModeLoss_hasDerivAt_a {J : Type*} [Fintype J] (s_star : J → ℝ)
    (st : TwoLayerFactorState J) (j₀ : J) :
    HasDerivAt
      (fun t : ℝ => factorModeLoss s_star { st with a := fun j => if j = j₀ then t else st.a j })
      ((st.a j₀ * st.b j₀ - s_star j₀) * st.b j₀)
      (st.a j₀) := by
  unfold factorModeLoss
  have hterm : ∀ j ∈ (Finset.univ : Finset J),
      HasDerivAt
        (fun t : ℝ => ((if j = j₀ then t else st.a j) * st.b j - s_star j) ^ 2)
        (if j = j₀ then 2 * (st.a j₀ * st.b j₀ - s_star j₀) * st.b j₀ else 0)
        (st.a j₀) := by
    intro j _
    by_cases h : j = j₀
    · subst h
      simp only [↓reduceIte]
      have hlin : HasDerivAt (fun t : ℝ => t * st.b j - s_star j) (st.b j) (st.a j) := by
        simpa using ((hasDerivAt_id (st.a j)).mul_const (st.b j)).sub_const (s_star j)
      simpa [Nat.cast_ofNat, pow_one, mul_assoc] using hlin.fun_pow 2
    · simp only [h, ↓reduceIte]
      exact hasDerivAt_const (st.a j₀) ((st.a j * st.b j - s_star j) ^ 2)
  have hsum := (HasDerivAt.fun_sum hterm).const_mul (1 / 2 : ℝ)
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
  have hval : (1 / 2 : ℝ) * (2 * (st.a j₀ * st.b j₀ - s_star j₀) * st.b j₀) =
      (st.a j₀ * st.b j₀ - s_star j₀) * st.b j₀ := by ring
  rwa [hval] at hsum

/-- Genuine calculus partial derivative of `factorModeLoss` with respect to second-layer weight `b j₀`. -/
theorem factorModeLoss_hasDerivAt_b {J : Type*} [Fintype J] (s_star : J → ℝ)
    (st : TwoLayerFactorState J) (j₀ : J) :
    HasDerivAt
      (fun t : ℝ => factorModeLoss s_star { st with b := fun j => if j = j₀ then t else st.b j })
      ((st.a j₀ * st.b j₀ - s_star j₀) * st.a j₀)
      (st.b j₀) := by
  unfold factorModeLoss
  have hterm : ∀ j ∈ (Finset.univ : Finset J),
      HasDerivAt
        (fun t : ℝ => (st.a j * (if j = j₀ then t else st.b j) - s_star j) ^ 2)
        (if j = j₀ then 2 * (st.a j₀ * st.b j₀ - s_star j₀) * st.a j₀ else 0)
        (st.b j₀) := by
    intro j _
    by_cases h : j = j₀
    · subst h
      simp only [↓reduceIte]
      have hlin : HasDerivAt (fun t : ℝ => st.a j * t - s_star j) (st.a j) (st.b j) := by
        simpa using ((hasDerivAt_id (st.b j)).const_mul (st.a j)).sub_const (s_star j)
      simpa [Nat.cast_ofNat, pow_one, mul_assoc] using hlin.fun_pow 2
    · simp only [h, ↓reduceIte]
      exact hasDerivAt_const (st.b j₀) ((st.a j * st.b j - s_star j) ^ 2)
  have hsum := (HasDerivAt.fun_sum hterm).const_mul (1 / 2 : ℝ)
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
  have hval : (1 / 2 : ℝ) * (2 * (st.a j₀ * st.b j₀ - s_star j₀) * st.a j₀) =
      (st.a j₀ * st.b j₀ - s_star j₀) * st.a j₀ := by ring
  rwa [hval] at hsum

/-- One exact 2-layer gradient descent step on `factorModeLoss`:
`a' = a - η (a b - s*) b`, `b' = b - η (a b - s*) a`. -/
def twoLayerFactorGDStep {J : Type*} (η : ℝ) (s_star : J → ℝ)
    (st : TwoLayerFactorState J) : TwoLayerFactorState J where
  a j := st.a j - η * ((st.a j * st.b j - s_star j) * st.b j)
  b j := st.b j - η * ((st.a j * st.b j - s_star j) * st.a j)

/-- Multi-step 2-layer nonlinear GD trajectory from initialization `st₀`. -/
def twoLayerFactorGDTrajectory {J : Type*} (η : ℝ) (s_star : J → ℝ)
    (st₀ : TwoLayerFactorState J) : ℕ → TwoLayerFactorState J
  | 0 => st₀
  | t + 1 => twoLayerFactorGDStep η s_star (twoLayerFactorGDTrajectory η s_star st₀ t)

/-- **Exact Balance Preservation (`balanced_init_preserved`):**
symmetric initialization `a₀ j = b₀ j` is preserved identically at every step `t : ℕ`, reducing
the 2-layer dynamics to the exact cubic nonlinear saddle-escape recurrence
`a(t+1) = a(t) + η * a(t) * (s* - a(t)²)`. -/
theorem balanced_init_preserved {J : Type*} (η : ℝ) (s_star : J → ℝ)
    (st₀ : TwoLayerFactorState J) (j : J) (hbal : st₀.a j = st₀.b j) (t : ℕ) :
    (twoLayerFactorGDTrajectory η s_star st₀ t).a j =
      (twoLayerFactorGDTrajectory η s_star st₀ t).b j ∧
    (twoLayerFactorGDTrajectory η s_star st₀ (t + 1)).a j =
      (twoLayerFactorGDTrajectory η s_star st₀ t).a j +
        η * (twoLayerFactorGDTrajectory η s_star st₀ t).a j *
          (s_star j - ((twoLayerFactorGDTrajectory η s_star st₀ t).a j) ^ 2) := by
  have heq : ∀ k : ℕ, (twoLayerFactorGDTrajectory η s_star st₀ k).a j =
      (twoLayerFactorGDTrajectory η s_star st₀ k).b j := by
    intro k
    induction k with
    | zero => exact hbal
    | succ k ih =>
      simp only [twoLayerFactorGDTrajectory, twoLayerFactorGDStep, ih]
  refine ⟨heq t, ?_⟩
  simp only [twoLayerFactorGDTrajectory, twoLayerFactorGDStep, heq t]
  ring

/-- **Monotone Bounded Invariance (`balanced_twoLayer_monotone_bounded`):**
for `0 < s*`, `0 < η`, `η * s* ≤ 1 / 2`, and balanced initialization `0 < a₀ ≤ √s*`, the nonlinear
cubic trajectory stays strictly positive, monotonically nondecreasing, and bounded above by `√s*`
at every step `t : ℕ`. -/
theorem balanced_twoLayer_monotone_bounded {J : Type*} {η : ℝ} {s_star : J → ℝ}
    (st₀ : TwoLayerFactorState J) (j : J) (hbal : st₀.a j = st₀.b j)
    (hs : 0 < s_star j) (hη : 0 < η) (hηs : η * s_star j ≤ 1 / 2)
    (ha0_pos : 0 < st₀.a j) (ha0_le : st₀.a j ≤ Real.sqrt (s_star j)) :
    (∀ t : ℕ,
      0 < (twoLayerFactorGDTrajectory η s_star st₀ t).a j ∧
      (twoLayerFactorGDTrajectory η s_star st₀ t).a j ≤
        (twoLayerFactorGDTrajectory η s_star st₀ (t + 1)).a j ∧
      (twoLayerFactorGDTrajectory η s_star st₀ (t + 1)).a j ≤ Real.sqrt (s_star j)) ∧
    (∀ t₁ t₂ : ℕ, t₁ ≤ t₂ →
      (twoLayerFactorGDTrajectory η s_star st₀ t₁).a j ≤
        (twoLayerFactorGDTrajectory η s_star st₀ t₂).a j) := by
  have hsq_s : (Real.sqrt (s_star j)) ^ 2 = s_star j := Real.sq_sqrt (le_of_lt hs)
  have hstep : ∀ x : ℝ, 0 < x → x ≤ Real.sqrt (s_star j) →
      x ≤ x + η * x * (s_star j - x ^ 2) ∧ x + η * x * (s_star j - x ^ 2) ≤ Real.sqrt (s_star j) := by
    intro x hx_pos hx_le
    have hx2_le : x ^ 2 ≤ s_star j := by
      calc x ^ 2 ≤ (Real.sqrt (s_star j)) ^ 2 := by nlinarith
        _ = s_star j := hsq_s
    constructor
    · nlinarith [mul_pos hη hx_pos]
    · have hfac : s_star j - x ^ 2 = (Real.sqrt (s_star j) - x) * (Real.sqrt (s_star j) + x) := by
        nlinarith [hsq_s]
      have hbd : η * x * (Real.sqrt (s_star j) + x) ≤ 1 := by
        have h1 : x * (Real.sqrt (s_star j) + x) ≤ 2 * s_star j := by
          have hsq := hsq_s
          nlinarith [Real.sqrt_nonneg (s_star j)]
        nlinarith
      have hdiff_nn : 0 ≤ Real.sqrt (s_star j) - x := by linarith
      have hmul : η * x * (s_star j - x ^ 2) ≤ Real.sqrt (s_star j) - x := by
        calc η * x * (s_star j - x ^ 2)
            = (η * x * (Real.sqrt (s_star j) + x)) * (Real.sqrt (s_star j) - x) := by
              rw [hfac]; ring
          _ ≤ 1 * (Real.sqrt (s_star j) - x) := mul_le_mul_of_nonneg_right hbd hdiff_nn
          _ = Real.sqrt (s_star j) - x := one_mul _
      linarith
  have hbounds : ∀ t : ℕ,
      0 < (twoLayerFactorGDTrajectory η s_star st₀ t).a j ∧
      (twoLayerFactorGDTrajectory η s_star st₀ t).a j ≤ Real.sqrt (s_star j) := by
    intro t
    induction t with
    | zero => exact ⟨ha0_pos, ha0_le⟩
    | succ k ih =>
      rw [(balanced_init_preserved η s_star st₀ j hbal k).2]
      have hs' := hstep _ ih.1 ih.2
      exact ⟨lt_of_lt_of_le ih.1 hs'.1, hs'.2⟩
  have hmain : ∀ t : ℕ,
      0 < (twoLayerFactorGDTrajectory η s_star st₀ t).a j ∧
      (twoLayerFactorGDTrajectory η s_star st₀ t).a j ≤
        (twoLayerFactorGDTrajectory η s_star st₀ (t + 1)).a j ∧
      (twoLayerFactorGDTrajectory η s_star st₀ (t + 1)).a j ≤ Real.sqrt (s_star j) := by
    intro t
    have hb := hbounds t
    rw [(balanced_init_preserved η s_star st₀ j hbal t).2]
    have hs' := hstep _ hb.1 hb.2
    exact ⟨hb.1, hs'.1, hs'.2⟩
  refine ⟨hmain, ?_⟩
  intro t₁ t₂ hle
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc]
    exact le_trans ih (hmain (t₁ + k)).2.1

/-- **Two-Phase Saddle-Escape Grokking Delay & Convergence Time (`balanced_twoLayer_escape_and_convergence_time`):**
under balanced small initialization `0 < a₀` with `a₀² < s* / 2`, `0 < s*`, `0 < η`, `η * s* ≤ 1 / 2`,
and target precision `0 < ε`, let
`T₁ = ⌈log(√(s*/2) / a₀) / log(1 + η s*/2)⌉₊ + 1` and `T₂ = ⌈log(s* / (2 ε)) / (η s*)⌉₊`.
Proves ALL FOUR nonlinear feature-learning phase-transition laws:
1. **Small-init plateau / grokking delay lower bound (`Ω(log(1/a₀) / (η s*))`):**
   for every `t < log(√(s*/2) / a₀) / (η s*)`, `a(t)² < s* / 2`.
2. **Saddle-escape upper bound (`O(log(1/a₀) / (η s*))`):**
   for every `t ≥ T₁`, `a(t)² ≥ s* / 2`.
3. **Post-escape Phase-2 geometric contraction:**
   for every `k : ℕ`, `0 ≤ s* - a(T₁ + k)² ≤ (1 - η s*)^k * (s* / 2)`.
4. **Total two-phase convergence (`T₁ + T₂`):**
   for every `t ≥ T₁ + T₂`, `|a(t) * b(t) - s*| ≤ ε`. -/
theorem balanced_twoLayer_escape_and_convergence_time {J : Type*} {η ε : ℝ} {s_star : J → ℝ}
    (st₀ : TwoLayerFactorState J) (j : J) (hbal : st₀.a j = st₀.b j)
    (hs : 0 < s_star j) (hη : 0 < η) (hηs : η * s_star j ≤ 1 / 2)
    (ha0_pos : 0 < st₀.a j) (ha0_small : (st₀.a j) ^ 2 < s_star j / 2) (hε : 0 < ε) :
    (∀ t : ℕ, (t : ℝ) < Real.log (Real.sqrt (s_star j / 2) / st₀.a j) / (η * s_star j) →
      ((twoLayerFactorGDTrajectory η s_star st₀ t).a j) ^ 2 < s_star j / 2) ∧
    (∀ t : ℕ,
      Nat.ceil (Real.log (Real.sqrt (s_star j / 2) / st₀.a j) /
        Real.log (1 + η * s_star j / 2)) + 1 ≤ t →
      s_star j / 2 ≤ ((twoLayerFactorGDTrajectory η s_star st₀ t).a j) ^ 2) ∧
    (∀ k : ℕ,
      0 ≤ s_star j -
          ((twoLayerFactorGDTrajectory η s_star st₀
            (Nat.ceil (Real.log (Real.sqrt (s_star j / 2) / st₀.a j) /
              Real.log (1 + η * s_star j / 2)) + 1 + k)).a j) ^ 2 ∧
      s_star j -
          ((twoLayerFactorGDTrajectory η s_star st₀
            (Nat.ceil (Real.log (Real.sqrt (s_star j / 2) / st₀.a j) /
              Real.log (1 + η * s_star j / 2)) + 1 + k)).a j) ^ 2 ≤
        (1 - η * s_star j) ^ k * (s_star j / 2)) ∧
    (∀ t : ℕ,
      Nat.ceil (Real.log (Real.sqrt (s_star j / 2) / st₀.a j) /
        Real.log (1 + η * s_star j / 2)) + 1 +
      Nat.ceil (Real.log (s_star j / (2 * ε)) / (η * s_star j)) ≤ t →
      |(twoLayerFactorGDTrajectory η s_star st₀ t).a j *
        (twoLayerFactorGDTrajectory η s_star st₀ t).b j - s_star j| ≤ ε) := by
  set T₁ : ℕ := Nat.ceil (Real.log (Real.sqrt (s_star j / 2) / st₀.a j) /
    Real.log (1 + η * s_star j / 2)) + 1
  set T₂ : ℕ := Nat.ceil (Real.log (s_star j / (2 * ε)) / (η * s_star j))
  set a : ℕ → ℝ := fun t => (twoLayerFactorGDTrajectory η s_star st₀ t).a j
  have ha0_le : st₀.a j ≤ Real.sqrt (s_star j) := by
    have h1 : (st₀.a j) ^ 2 ≤ s_star j := by linarith
    calc st₀.a j = Real.sqrt ((st₀.a j) ^ 2) := (Real.sqrt_sq (le_of_lt ha0_pos)).symm
      _ ≤ Real.sqrt (s_star j) := Real.sqrt_le_sqrt h1
  have hmb := balanced_twoLayer_monotone_bounded st₀ j hbal hs hη hηs ha0_pos ha0_le
  have hrec : ∀ t : ℕ, a (t + 1) = a t + η * a t * (s_star j - (a t) ^ 2) :=
    fun t => (balanced_init_preserved η s_star st₀ j hbal t).2
  have ha_pos : ∀ t : ℕ, 0 < a t := fun t => (hmb.1 t).1
  have ha_le_sqrt : ∀ t : ℕ, a t ≤ Real.sqrt (s_star j) := by
    intro t
    cases t with
    | zero => exact ha0_le
    | succ k => exact (hmb.1 k).2.2
  have ha_sq_le : ∀ t : ℕ, (a t) ^ 2 ≤ s_star j := by
    intro t
    calc (a t) ^ 2 ≤ (Real.sqrt (s_star j)) ^ 2 :=
          pow_le_pow_left₀ (le_of_lt (ha_pos t)) (ha_le_sqrt t) 2
      _ = s_star j := Real.sq_sqrt (le_of_lt hs)
  have hr_pos : 0 < η * s_star j := mul_pos hη hs
  have hs2_pos : 0 < s_star j / 2 := by linarith
  have hsqrt_s2_pos : 0 < Real.sqrt (s_star j / 2) := Real.sqrt_pos.mpr hs2_pos
  -- Part 1: Lower-bound plateau / grokking delay
  have hdelay : ∀ t : ℕ,
      (t : ℝ) < Real.log (Real.sqrt (s_star j / 2) / st₀.a j) / (η * s_star j) →
      (a t) ^ 2 < s_star j / 2 := by
    have hupper : ∀ t : ℕ, a t ≤ Real.exp (η * s_star j * (t : ℝ)) * st₀.a j := by
      intro t
      induction t with
      | zero => simp [a, twoLayerFactorGDTrajectory]
      | succ k ih =>
        have hstep_le : a (k + 1) ≤ (1 + η * s_star j) * a k := by
          rw [hrec k]
          nlinarith [mul_pos hη (ha_pos k), sq_nonneg (a k)]
        have hexp1 : 1 + η * s_star j ≤ Real.exp (η * s_star j) := by
          linarith [Real.add_one_le_exp (η * s_star j)]
        calc a (k + 1)
            ≤ (1 + η * s_star j) * a k := hstep_le
          _ ≤ Real.exp (η * s_star j) * (Real.exp (η * s_star j * (k : ℝ)) * st₀.a j) :=
              mul_le_mul hexp1 ih (le_of_lt (ha_pos k)) (le_of_lt (Real.exp_pos _))
          _ = Real.exp (η * s_star j * ((k + 1 : ℕ) : ℝ)) * st₀.a j := by
              rw [← mul_assoc, ← Real.exp_add]
              congr 2
              push_cast
              ring
    intro t ht
    have hrt : η * s_star j * (t : ℝ) < Real.log (Real.sqrt (s_star j / 2) / st₀.a j) := by
      have h1 := mul_lt_mul_of_pos_left ht hr_pos
      rwa [mul_div_cancel₀ _ (ne_of_gt hr_pos)] at h1
    have hexp_lt : Real.exp (η * s_star j * (t : ℝ)) < Real.sqrt (s_star j / 2) / st₀.a j := by
      calc Real.exp (η * s_star j * (t : ℝ))
          < Real.exp (Real.log (Real.sqrt (s_star j / 2) / st₀.a j)) := Real.exp_lt_exp.mpr hrt
        _ = Real.sqrt (s_star j / 2) / st₀.a j := Real.exp_log (div_pos hsqrt_s2_pos ha0_pos)
    have ha_lt : a t < Real.sqrt (s_star j / 2) := by
      calc a t ≤ Real.exp (η * s_star j * (t : ℝ)) * st₀.a j := hupper t
        _ < (Real.sqrt (s_star j / 2) / st₀.a j) * st₀.a j :=
            mul_lt_mul_of_pos_right hexp_lt ha0_pos
        _ = Real.sqrt (s_star j / 2) := div_mul_cancel₀ _ (ne_of_gt ha0_pos)
    have hsq := Real.sq_sqrt (le_of_lt hs2_pos)
    have hpos := ha_pos t
    nlinarith
  -- Part 2: Saddle-escape upper bound at T₁ (and all t ≥ T₁)
  have hescape : ∀ t : ℕ, T₁ ≤ t → s_star j / 2 ≤ (a t) ^ 2 := by
    intro t ht
    by_contra hlt
    push Not at hlt
    have hbelow : ∀ k : ℕ, k ≤ t → (a k) ^ 2 < s_star j / 2 := by
      intro k hk
      have hle := hmb.2 k t hk
      have hk_pos := ha_pos k
      nlinarith
    have hgrow : ∀ k : ℕ, k ≤ t → (1 + η * s_star j / 2) ^ k * st₀.a j ≤ a k := by
      intro k
      induction k with
      | zero => intro _; simp [a, twoLayerFactorGDTrajectory]
      | succ m ih =>
        intro hm
        have hm' : m ≤ t := by omega
        have hbm : (a m) ^ 2 < s_star j / 2 := hbelow m hm'
        have hstep_ge : (1 + η * s_star j / 2) * a m ≤ a (m + 1) := by
          rw [hrec m]
          nlinarith [mul_pos hη (ha_pos m)]
        calc (1 + η * s_star j / 2) ^ (m + 1) * st₀.a j
            = (1 + η * s_star j / 2) * ((1 + η * s_star j / 2) ^ m * st₀.a j) := by
              rw [pow_succ', mul_assoc]
          _ ≤ (1 + η * s_star j / 2) * a m :=
              mul_le_mul_of_nonneg_left (ih hm') (by linarith)
          _ ≤ a (m + 1) := hstep_ge
    have hat_lt : a t < Real.sqrt (s_star j / 2) := by
      have h1 : Real.sqrt ((a t) ^ 2) < Real.sqrt (s_star j / 2) :=
        Real.sqrt_lt_sqrt (sq_nonneg _) hlt
      rwa [Real.sqrt_sq (le_of_lt (ha_pos t))] at h1
    have hpow_lt : (1 + η * s_star j / 2) ^ t < Real.sqrt (s_star j / 2) / st₀.a j := by
      have h1 : (1 + η * s_star j / 2) ^ t * st₀.a j < Real.sqrt (s_star j / 2) :=
        lt_of_le_of_lt (hgrow t (le_refl t)) hat_lt
      exact (lt_div_iff₀ ha0_pos).mpr h1
    have hbase_gt1 : 1 < 1 + η * s_star j / 2 := by linarith
    have hlog_base_pos : 0 < Real.log (1 + η * s_star j / 2) := Real.log_pos hbase_gt1
    have hlog_lt : (t : ℝ) * Real.log (1 + η * s_star j / 2) <
        Real.log (Real.sqrt (s_star j / 2) / st₀.a j) := by
      have h1 : Real.log ((1 + η * s_star j / 2) ^ t) <
          Real.log (Real.sqrt (s_star j / 2) / st₀.a j) :=
        Real.log_lt_log (pow_pos (by linarith) t) hpow_lt
      rwa [Real.log_pow] at h1
    have ht_lt : (t : ℝ) <
        Real.log (Real.sqrt (s_star j / 2) / st₀.a j) / Real.log (1 + η * s_star j / 2) :=
      (lt_div_iff₀ hlog_base_pos).mpr hlog_lt
    have hceil : Real.log (Real.sqrt (s_star j / 2) / st₀.a j) /
        Real.log (1 + η * s_star j / 2) < (T₁ : ℝ) := by
      dsimp only [T₁]
      push_cast
      linarith [Nat.le_ceil (Real.log (Real.sqrt (s_star j / 2) / st₀.a j) /
        Real.log (1 + η * s_star j / 2))]
    have ht_ge : (T₁ : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  -- Part 3: Phase-2 geometric contraction after T₁
  have hphase2 : ∀ k : ℕ,
      0 ≤ s_star j - (a (T₁ + k)) ^ 2 ∧
      s_star j - (a (T₁ + k)) ^ 2 ≤ (1 - η * s_star j) ^ k * (s_star j / 2) := by
    intro k
    refine ⟨by linarith [ha_sq_le (T₁ + k)], ?_⟩
    induction k with
    | zero =>
      simp only [add_zero, pow_zero, one_mul]
      linarith [hescape T₁ (le_refl T₁)]
    | succ m ih =>
      have hge : s_star j / 2 ≤ (a (T₁ + m)) ^ 2 := hescape (T₁ + m) (by omega)
      have hgap_nn : 0 ≤ s_star j - (a (T₁ + m)) ^ 2 := by linarith [ha_sq_le (T₁ + m)]
      have hstep_sq : (a (T₁ + (m + 1))) ^ 2 ≥
          (a (T₁ + m)) ^ 2 + 2 * η * (a (T₁ + m)) ^ 2 * (s_star j - (a (T₁ + m)) ^ 2) := by
        rw [← Nat.add_assoc, hrec (T₁ + m)]
        have hsq_nn : 0 ≤ (η * a (T₁ + m) * (s_star j - (a (T₁ + m)) ^ 2)) ^ 2 := sq_nonneg _
        nlinarith
      have hrate_ge : η * s_star j * (s_star j - (a (T₁ + m)) ^ 2) ≤
          2 * η * (a (T₁ + m)) ^ 2 * (s_star j - (a (T₁ + m)) ^ 2) := by
        have h1 : η * s_star j ≤ 2 * η * (a (T₁ + m)) ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_right h1 hgap_nn
      have hcontract : s_star j - (a (T₁ + (m + 1))) ^ 2 ≤
          (1 - η * s_star j) * (s_star j - (a (T₁ + m)) ^ 2) := by
        linarith
      calc s_star j - (a (T₁ + (m + 1))) ^ 2
          ≤ (1 - η * s_star j) * (s_star j - (a (T₁ + m)) ^ 2) := hcontract
        _ ≤ (1 - η * s_star j) * ((1 - η * s_star j) ^ m * (s_star j / 2)) :=
            mul_le_mul_of_nonneg_left ih (by linarith)
        _ = (1 - η * s_star j) ^ (m + 1) * (s_star j / 2) := by rw [pow_succ', mul_assoc]
  -- Part 4: Total two-phase convergence time T₁ + T₂
  refine ⟨hdelay, hescape, hphase2, ?_⟩
  intro t ht
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show T₁ ≤ t by omega)
  have hk_ge : T₂ ≤ k := by omega
  have hbal_t := (balanced_init_preserved η s_star st₀ j hbal (T₁ + k)).1
  change |(twoLayerFactorGDTrajectory η s_star st₀ (T₁ + k)).a j *
      (twoLayerFactorGDTrajectory η s_star st₀ (T₁ + k)).b j - s_star j| ≤ ε
  rw [← hbal_t, ← sq]
  change |(a (T₁ + k)) ^ 2 - s_star j| ≤ ε
  have hp2 := hphase2 k
  rw [abs_sub_comm, abs_of_nonneg hp2.1]
  refine le_trans hp2.2 ?_
  refine one_sub_pow_mul_le_of_log hr_pos (by linarith) (le_of_lt hs2_pos) hε ?_
  have hdiv : (s_star j / 2) / ε = s_star j / (2 * ε) := by ring
  rw [hdiv]
  have hceil : Real.log (s_star j / (2 * ε)) / (η * s_star j) ≤ (T₂ : ℝ) :=
    Nat.le_ceil _
  have hkR : (T₂ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
  linarith


end NonlinearTwoLayerEmergence

/-! ## Section 4: Shared Frobenius Geometry & Unit-Norm Helpers -/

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
theorem one_sub_pow_mul_le_of_log_le {r R₀ δ : ℝ} {t : ℕ}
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


/-- Exact squared norm of any one-hot vector over a finite label set `Y`: identically `1`. -/
theorem oneHot_indicator_normSq {Y : Type*} [Fintype Y] [DecidableEq Y] (y : Y) :
    ∑ c : Y, (if c = y then (1 : ℝ) else 0) ^ 2 = 1 := by
  have hpt : ∀ c : Y, (if c = y then (1 : ℝ) else 0) ^ 2 = if c = y then 1 else 0 := by
    intro c; split_ifs <;> norm_num
  simp_rw [hpt]
  simp


end SharedGeometry

/-! ## Section 5: Finite-Sample Empirical Ridge GD, Algorithmic Stability & Population Risk -/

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


end FiniteSampleRidgeGD

/-! ## Section 6: Learning-Rate & Weight-Decay Predictive Phase Diagrams -/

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

end PhaseDiagrams

/-! ## Section 7: Coupled 2-Layer Matrix Factorization Dynamics -/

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

end OpenTheory.Generative.EmpiricalRidgeAndSpectralGD
