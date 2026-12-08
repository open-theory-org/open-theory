import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Abstract Local-Sharpness Adaptive Descent, Coercivity, and Discrete PL Convergence

Pure Layer 1 (`Foundations.Optimization`) optimization theory on arbitrary real normed spaces `E`,
extracted from §§1 and 3 of `LocalSharpnessDescent`:

1. **Local-Sharpness Descent & Optimal Adaptive Step Size**:
   * `quadStepProgress η S_loc g = η * (1 - η * S_loc / 2) * ‖g‖²`
   * `localAdaptiveStep S_loc = 1 / S_loc`
   * `local_sharpness_descent`, `adaptive_step_progress_eq`, `quadStepProgress_sub_eq_sq`,
     `adaptive_step_maximizes_progress`, `adaptive_step_optimal_drop`,
     `adaptive_vs_global_sharpness_speedup`, `adaptive_step_strictly_beats_conservative`.
2. **Abstract Monotone-Descent Coercivity for Regularized Objectives**:
   * `monotone_descent_le_init`, `regularized_coercive_fit_le`, `regularized_coercive_norm_le`.
3. **Discrete Polyak–Łojasiewicz (PL) Geometric Convergence**:
   * `pl_one_step_contraction`, `pl_adaptive_one_step_contraction`,
     `pl_trajectory_geometric_convergence`.
-/

noncomputable section

namespace OpenTheory.Foundations.Optimization

/-! ## 1. Local-Sharpness Descent Lemma & Optimal Adaptive Step Size -/

/-- Guaranteed one-step objective progress `η * (1 - η * S_loc / 2) * ‖g‖²` under local
sharpness `S_loc` and gradient vector `g : E`. -/
def quadStepProgress {E : Type*} [NormedAddCommGroup E] (η S_loc : ℝ) (g : E) : ℝ :=
  η * (1 - η * S_loc / 2) * ‖g‖ ^ 2

/-- Optimal adaptive step size `1 / S_loc` for local sharpness `S_loc`. -/
def localAdaptiveStep : ℝ → ℝ :=
  fun S_loc => 1 / S_loc

/-- **Local-Sharpness Descent Lemma**: if `L` satisfies the local quadratic upper bound with
sharpness `S_loc` at `u` along `g`, taking step `η` reduces `L` by at least
`quadStepProgress η S_loc g`. -/
theorem local_sharpness_descent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E → ℝ) (u g : E) (η S_loc : ℝ)
    (hquad : L (u - η • g) ≤ L u - η * ‖g‖ ^ 2 + (S_loc / 2) * η ^ 2 * ‖g‖ ^ 2) :
    L (u - η • g) ≤ L u - quadStepProgress η S_loc g := by
  have hid : L u - η * ‖g‖ ^ 2 + (S_loc / 2) * η ^ 2 * ‖g‖ ^ 2 =
      L u - quadStepProgress η S_loc g := by
    unfold quadStepProgress
    ring
  linarith

/-- At the adaptive step `η = 1 / S_loc` (`S_loc ≠ 0`), the guaranteed one-step progress is
`‖g‖² / (2 * S_loc)`. -/
theorem adaptive_step_progress_eq {E : Type*} [NormedAddCommGroup E]
    (g : E) (S_loc : ℝ) (hS : S_loc ≠ 0) :
    quadStepProgress (localAdaptiveStep S_loc) S_loc g = ‖g‖ ^ 2 / (2 * S_loc) := by
  unfold quadStepProgress localAdaptiveStep
  field_simp [hS]
  ring

/-- **Completion-of-Squares Identity for Step Progress**: the gap between the adaptive step
`1 / S_loc` and any step size `η : ℝ` is `(S_loc / 2) * (η - 1 / S_loc)² * ‖g‖²`. -/
theorem quadStepProgress_sub_eq_sq {E : Type*} [NormedAddCommGroup E]
    (g : E) (η S_loc : ℝ) (hS : S_loc ≠ 0) :
    quadStepProgress (localAdaptiveStep S_loc) S_loc g - quadStepProgress η S_loc g =
      (S_loc / 2) * (η - localAdaptiveStep S_loc) ^ 2 * ‖g‖ ^ 2 := by
  unfold quadStepProgress localAdaptiveStep
  field_simp [hS]
  ring

/-- **Optimality of the Local-Sharpness Adaptive Step**: for `S_loc > 0` and any step size `η : ℝ`,
the adaptive step `1 / S_loc` maximizes the quadratic model reduction. -/
theorem adaptive_step_maximizes_progress {E : Type*} [NormedAddCommGroup E]
    (g : E) (η S_loc : ℝ) (hS : 0 < S_loc) :
    quadStepProgress η S_loc g ≤ quadStepProgress (localAdaptiveStep S_loc) S_loc g := by
  have hdiff := quadStepProgress_sub_eq_sq g η S_loc (ne_of_gt hS)
  have hnonneg : 0 ≤ (S_loc / 2) * (η - localAdaptiveStep S_loc) ^ 2 * ‖g‖ ^ 2 := by positivity
  linarith

/-- Optimal one-step adaptive loss drop `L (u - (1 / S_loc) • g) ≤ L u - ‖g‖² / (2 * S_loc)`. -/
theorem adaptive_step_optimal_drop {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E → ℝ) (u g : E) (S_loc : ℝ) (hS : S_loc ≠ 0)
    (hquad : L (u - localAdaptiveStep S_loc • g) ≤
      L u - localAdaptiveStep S_loc * ‖g‖ ^ 2 +
        (S_loc / 2) * localAdaptiveStep S_loc ^ 2 * ‖g‖ ^ 2) :
    L (u - localAdaptiveStep S_loc • g) ≤ L u - ‖g‖ ^ 2 / (2 * S_loc) := by
  have hdesc := local_sharpness_descent L u g (localAdaptiveStep S_loc) S_loc hquad
  rwa [adaptive_step_progress_eq g S_loc hS] at hdesc

/-- **Exact Speedup Ratio Over Global Conservative Step Size**: using local sharpness `S_loc`
instead of global sharpness `S_global` scales guaranteed one-step progress by `S_global / S_loc`. -/
theorem adaptive_vs_global_sharpness_speedup {E : Type*} [NormedAddCommGroup E]
    (g : E) (S_loc S_global : ℝ) (hS_loc : S_loc ≠ 0) (hS_glob : S_global ≠ 0) :
    quadStepProgress (localAdaptiveStep S_loc) S_loc g =
      (S_global / S_loc) * quadStepProgress (localAdaptiveStep S_global) S_global g := by
  rw [adaptive_step_progress_eq g S_loc hS_loc, adaptive_step_progress_eq g S_global hS_glob]
  field_simp [hS_loc, hS_glob]

/-- When `0 < S_loc < S_global` and `g ≠ 0`, the local-sharpness adaptive step strictly beats the
conservative global step `1 / S_global`. -/
theorem adaptive_step_strictly_beats_conservative {E : Type*} [NormedAddCommGroup E]
    (g : E) (S_loc S_global : ℝ) (hg : g ≠ 0) (hS_loc : 0 < S_loc) (h_lt : S_loc < S_global) :
    quadStepProgress (localAdaptiveStep S_global) S_global g <
      quadStepProgress (localAdaptiveStep S_loc) S_loc g := by
  have hS_glob : 0 < S_global := hS_loc.trans h_lt
  have hgn : 0 < ‖g‖ ^ 2 := by positivity
  rw [adaptive_step_progress_eq g S_loc (ne_of_gt hS_loc),
    adaptive_step_progress_eq g S_global (ne_of_gt hS_glob)]
  exact div_lt_div_of_pos_left hgn (by positivity) (by linarith)

/-! ## 2. Abstract Monotone-Descent Coercivity for `L₂`-Regularized Objectives -/

/-- Along any monotone non-increasing sequence `L (u (t + 1)) ≤ L (u t)`, every iterate satisfies
`L (u t) ≤ L (u 0)`. -/
theorem monotone_descent_le_init {E : Type*} (L : E → ℝ) (u : ℕ → E)
    (hmono : ∀ t, L (u (t + 1)) ≤ L (u t)) (t : ℕ) :
    L (u t) ≤ L (u 0) := by
  induction t with
  | zero => exact le_rfl
  | succ k ih => exact (hmono k).trans ih

/-- **Abstract Coercive Data-Fit Bound**: if `L(u) = fit(u) + (lam / 2) * ‖u‖²` with `0 ≤ lam`
and `L(u) ≤ L(0)`, then `fit(u) ≤ fit(0)`. -/
theorem regularized_coercive_fit_le {E : Type*} [NormedAddCommGroup E]
    (fit : E → ℝ) (lam : ℝ) (u : E) (hlam : 0 ≤ lam)
    (hdesc : fit u + (lam / 2) * ‖u‖ ^ 2 ≤ fit 0 + (lam / 2) * ‖(0 : E)‖ ^ 2) :
    fit u ≤ fit 0 := by
  simp only [norm_zero, sq, mul_zero, add_zero] at hdesc
  have hreg : 0 ≤ (lam / 2) * ‖u‖ ^ 2 := by positivity
  linarith

/-- **Abstract Coercive Parameter-Norm Bound**: if `0 ≤ fit u`, `fit 0 ≤ B`, `0 < lam`, and
`fit u + (lam / 2) * ‖u‖² ≤ fit 0`, then `‖u‖ ≤ √(2 * B / lam)`. -/
theorem regularized_coercive_norm_le {E : Type*} [NormedAddCommGroup E]
    (fit : E → ℝ) (lam B : ℝ) (u : E)
    (hlam : 0 < lam) (hfit_nn : 0 ≤ fit u) (hinit : fit 0 ≤ B)
    (hdesc : fit u + (lam / 2) * ‖u‖ ^ 2 ≤ fit 0 + (lam / 2) * ‖(0 : E)‖ ^ 2) :
    ‖u‖ ≤ Real.sqrt (2 * B / lam) := by
  simp only [norm_zero, sq, mul_zero, add_zero] at hdesc
  have hreg : (lam / 2) * ‖u‖ ^ 2 ≤ B := by linarith
  have hB : 0 ≤ B := le_trans (by positivity) hreg
  have hsq : ‖u‖ ^ 2 ≤ 2 * B / lam := by
    rw [le_div_iff₀ hlam]
    linarith
  have hsqrt_sq : (Real.sqrt (2 * B / lam)) ^ 2 = 2 * B / lam :=
    Real.sq_sqrt (div_nonneg (by positivity) hlam.le)
  exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp (hsq.trans_eq hsqrt_sq.symm)

/-! ## 3. Discrete Polyak–Łojasiewicz (PL) Geometric Convergence -/

/-- **General One-Step PL Contraction**: under local sharpness `S_loc`, step size `η` with
`0 ≤ η * (1 - η * S_loc / 2)`, and PL inequality `2 * μ * (L u - floor) ≤ ‖g‖²`, one gradient
step contracts `L u - floor` by `1 - 2 * μ * η * (1 - η * S_loc / 2)`. -/
theorem pl_one_step_contraction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E → ℝ) (u g : E) (floor μ η S_loc : ℝ)
    (hη_eff : 0 ≤ η * (1 - η * S_loc / 2))
    (hquad : L (u - η • g) ≤ L u - η * ‖g‖ ^ 2 + (S_loc / 2) * η ^ 2 * ‖g‖ ^ 2)
    (hPL : 2 * μ * (L u - floor) ≤ ‖g‖ ^ 2) :
    L (u - η • g) - floor ≤ (1 - 2 * μ * η * (1 - η * S_loc / 2)) * (L u - floor) := by
  have hdesc := local_sharpness_descent L u g η S_loc hquad
  unfold quadStepProgress at hdesc
  have hmul : η * (1 - η * S_loc / 2) * (2 * μ * (L u - floor)) ≤
      η * (1 - η * S_loc / 2) * ‖g‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hPL hη_eff
  nlinarith

/-- **One-Step PL Contraction with Local Adaptive Step Size**: at `η = 1 / S_loc` (`S_loc > 0`),
the optimality gap contracts by `1 - μ / S_loc`. -/
theorem pl_adaptive_one_step_contraction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E → ℝ) (u g : E) (floor μ S_loc : ℝ)
    (hS : 0 < S_loc)
    (hquad : L (u - localAdaptiveStep S_loc • g) ≤
      L u - localAdaptiveStep S_loc * ‖g‖ ^ 2 +
        (S_loc / 2) * localAdaptiveStep S_loc ^ 2 * ‖g‖ ^ 2)
    (hPL : 2 * μ * (L u - floor) ≤ ‖g‖ ^ 2) :
    L (u - localAdaptiveStep S_loc • g) - floor ≤ (1 - μ / S_loc) * (L u - floor) := by
  have hdrop := adaptive_step_optimal_drop L u g S_loc (ne_of_gt hS) hquad
  have hdiv : (2 * μ * (L u - floor)) / (2 * S_loc) ≤ ‖g‖ ^ 2 / (2 * S_loc) :=
    div_le_div_of_nonneg_right hPL (by positivity)
  have hsimp : (2 * μ * (L u - floor)) / (2 * S_loc) = (μ / S_loc) * (L u - floor) := by
    field_simp [ne_of_gt hS]
  rw [hsimp] at hdiv
  linarith

/-- **Discrete PL Geometric Convergence Along an Adaptive Trajectory**: if each step contracts
with local sharpness `0 < S_loc t ≤ S_max` and PL constant `0 < μ ≤ S_max`, then
`L (u T) - floor ≤ (1 - μ / S_max) ^ T * (L (u 0) - floor)`. -/
theorem pl_trajectory_geometric_convergence {E : Type*} (L : E → ℝ) (u : ℕ → E) (S_loc : ℕ → ℝ)
    (floor μ S_max : ℝ) (hμ : 0 < μ) (hμ_le : μ ≤ S_max)
    (hfloor : ∀ t, floor ≤ L (u t))
    (hS_pos : ∀ t, 0 < S_loc t)
    (hS_le : ∀ t, S_loc t ≤ S_max)
    (hstep : ∀ t, L (u (t + 1)) - floor ≤ (1 - μ / S_loc t) * (L (u t) - floor))
    (T : ℕ) :
    L (u T) - floor ≤ (1 - μ / S_max) ^ T * (L (u 0) - floor) := by
  have hS_max_pos : 0 < S_max := hμ.trans_le hμ_le
  have hrate_nonneg : 0 ≤ 1 - μ / S_max := by
    have hdiv_le : μ / S_max ≤ 1 := (div_le_one hS_max_pos).mpr hμ_le
    linarith
  induction T with
  | zero => simp
  | succ t ih =>
    have h_gap_nonneg : 0 ≤ L (u t) - floor := sub_nonneg.mpr (hfloor t)
    have h_ratio : μ / S_max ≤ μ / S_loc t :=
      div_le_div_of_nonneg_left hμ.le (hS_pos t) (hS_le t)
    have h_factor : 1 - μ / S_loc t ≤ 1 - μ / S_max := by linarith
    calc
      L (u (t + 1)) - floor
        ≤ (1 - μ / S_loc t) * (L (u t) - floor) := hstep t
      _ ≤ (1 - μ / S_max) * (L (u t) - floor) :=
        mul_le_mul_of_nonneg_right h_factor h_gap_nonneg
      _ ≤ (1 - μ / S_max) * ((1 - μ / S_max) ^ t * (L (u 0) - floor)) :=
        mul_le_mul_of_nonneg_left ih hrate_nonneg
      _ = (1 - μ / S_max) ^ (t + 1) * (L (u 0) - floor) := by
        rw [pow_succ', mul_assoc]

end OpenTheory.Foundations.Optimization
