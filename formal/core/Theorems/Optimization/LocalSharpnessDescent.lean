import Foundations.Optimization.SharpnessDescent
import Theorems.Optimization.MLPBatchTrajectory
import Objects.Objective.Combinators
import Problems.Taxonomy
import Problems.Guarantees
import Problems.Dominance

/-! # Local-Sharpness Adaptive Descent, Objective Coercivity & Discrete PL (`Theorems/Optimization/LocalSharpnessDescent.lean`)

Layer 5 (`Theorems.Optimization.LocalSharpnessDescent`) grounds local-sharpness adaptive step
sizes, objective-descent coercivity, and discrete Polyak–Łojasiewicz (PL) geometric convergence
onto our Layer 1–4 spine:
* **Zero duplication of abstract descent & PL**: directly reuses
  `Foundations.Optimization.{quadStepProgress, localAdaptiveStep, local_sharpness_descent,
  adaptive_step_progress_eq, adaptive_step_maximizes_progress, adaptive_step_optimal_drop,
  adaptive_vs_global_sharpness_speedup, adaptive_step_strictly_beats_conservative,
  monotone_descent_le_init, regularized_coercive_fit_le, regularized_coercive_norm_le,
  pl_one_step_contraction, pl_adaptive_one_step_contraction,
  pl_trajectory_geometric_convergence}`;
* **Canonical `ObjectiveExpr` grounding**: realizes the regularized nonlinear MLP batch objective
  `batchRegularizedObjective` via `Objects.Objective.ObjectiveExpr.addReg` with `LossAtom.mse`
  and `RegAtom.l2` (`batchRegularizedObjectiveExpr_eval_eq`);
* **Horizon-free coercivity without weight-decay contraction**: derives
  `regularized_loss_coercive_residual_le`, `regularized_loss_coercive_norm_le`,
  `regularized_loss_coercive_shift_le`, and `descent_trajectory_horizon_free_bounds` from
  `Foundations.Optimization.{monotone_descent_le_init, regularized_coercive_fit_le,
  regularized_coercive_norm_le}`;
* **First-class `Problems.TheoremFamily` records**: `localSharpnessDescentFamily`,
  `adaptiveStepOptimalFamily`, `coerciveTrajectoryFamily`, and `plTrajectoryGeometricFamily`
  (dominated via `Problems.DominatesVia` by `PreconditionedDescent`).
-/

noncomputable section

open OpenTheory.Foundations.Optimization
open OpenTheory.Objects.Objective OpenTheory.Problems
open OpenTheory.Theorems.Generalization.MLPFixedDesign
open OpenTheory.Theorems.Optimization.MLPBatchTrajectory
open scoped BigOperators RealInnerProductSpace NNReal ENNReal

namespace OpenTheory.Theorems.Optimization.LocalSharpnessDescent

variable {d m n p : ℕ}

/-! ## 1. Regularized Nonlinear Batch Objective & `ObjectiveExpr` Realization -/

/-- The regularized nonlinear batch training objective on flattened first-layer displacements
`u : Parameters (m * d)`:
`L(u) = (1 / (2n)) ‖batchOutput net X u - y‖² + (lam / 2) ‖u‖²`. -/
def batchRegularizedObjective (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (y : Parameters n) (lam : ℝ) (u : Parameters (m * d)) : ℝ :=
  (1 / (2 * (n : ℝ))) * ‖batchOutput net X u - y‖ ^ 2 + (lam / 2) * ‖u‖ ^ 2

/-- Realization of `2 * batchRegularizedObjective` in the Layer 2 compositional objective grammar
`Objects.Objective.ObjectiveExpr.addReg` using canonical `LossAtom.mse` and `RegAtom.l2`. -/
def batchRegularizedObjectiveExpr (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (y : Parameters n) (lam : ℝ≥0) : ObjectiveExpr (Parameters (m * d)) :=
  ObjectiveExpr.addReg
    (ObjectiveExpr.empirical
      (fun r : Fin n => (X r, y r))
      (fun u x => (atDisplacement net (unflatten u)).forward x)
      LossAtom.mse)
    (RegAtom.l2 (E := Parameters (m * d)))
    (2 * lam)

/-- Exact semantic agreement between `batchRegularizedObjectiveExpr.eval` and
`2 * batchRegularizedObjective` for every `n > 0` and `lam : ℝ≥0`. -/
theorem batchRegularizedObjectiveExpr_eval_eq (net : SmoothTwoLayerMLP d m)
    (X : Fin n → Fin d → ℝ) (y : Parameters n) (lam : ℝ≥0) (hn : 0 < n)
    (u : Parameters (m * d)) :
    (batchRegularizedObjectiveExpr net X y lam).eval u =
      ((2 * batchRegularizedObjective net X y (lam : ℝ) u : ℝ) : EReal) := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq : ∑ r : Fin n, ((atDisplacement net (unflatten u)).forward (X r) - y r) ^ 2 =
      ‖batchOutput net X u - y‖ ^ 2 := by
    rw [parameters_norm_sq]
    rfl
  have hsum_enn : (∑ r : Fin n,
      ENNReal.ofReal (((atDisplacement net (unflatten u)).forward (X r) - y r) ^ 2)) =
      ENNReal.ofReal (‖batchOutput net X u - y‖ ^ 2) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), hsq]
  have hbase : (ObjectiveExpr.empirical (fun r : Fin n => (X r, y r))
      (fun u x => (atDisplacement net (unflatten u)).forward x) LossAtom.mse).eval u =
      ((ENNReal.ofReal ((n : ℝ)⁻¹ * ‖batchOutput net X u - y‖ ^ 2) : ℝ≥0∞) : EReal) := by
    have hto : ∀ r : Fin n,
        LossAtom.mse.evalENN ((atDisplacement net (unflatten u)).forward (X r)) (y r) =
          ENNReal.ofReal (((atDisplacement net (unflatten u)).forward (X r) - y r) ^ 2) :=
      fun _ => rfl
    simp only [ObjectiveExpr.eval, hn0, ↓reduceIte, LossAtom.isNonneg, hto]
    rw [hsum_enn, ENNReal.ofReal_mul (inv_nonneg.mpr hn_pos.le), ENNReal.ofReal_inv_of_pos hn_pos,
      ENNReal.ofReal_natCast]
  have hreg : (((2 * lam : ℝ≥0) : ℝ≥0∞) * (RegAtom.l2 (E := Parameters (m * d))).eval u) =
      ENNReal.ofReal ((lam : ℝ) * ‖u‖ ^ 2) := by
    simp only [RegAtom.eval]
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    congr 1
    push_cast
    ring
  unfold batchRegularizedObjectiveExpr
  rw [ObjectiveExpr.eval, hbase, hreg]
  rw [← EReal.coe_ennreal_add, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hreal : (n : ℝ)⁻¹ * ‖batchOutput net X u - y‖ ^ 2 + (lam : ℝ) * ‖u‖ ^ 2 =
      2 * batchRegularizedObjective net X y (lam : ℝ) u := by
    unfold batchRegularizedObjective
    field_simp [ne_of_gt hn_pos]
  have hnn : 0 ≤ batchRegularizedObjective net X y (lam : ℝ) u := by
    unfold batchRegularizedObjective
    positivity
  rw [hreal]
  simp [max_eq_left hnn]
  rfl

/-! ## 2. Objective-Descent Coercivity Invariants (Grounded via `Foundations.Optimization`) -/

/-- At zero displacement `u = 0`, the regularized objective equals the initial empirical half-MSE
`(1 / (2n)) ‖initialOutput net X - y‖²`. -/
@[simp]
theorem batchRegularizedObjective_zero (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (y : Parameters n) (lam : ℝ) :
    batchRegularizedObjective net X y lam 0 =
      (1 / (2 * (n : ℝ))) * ‖initialOutput net X - y‖ ^ 2 := by
  simp [batchRegularizedObjective]

/-- Upper bound on the initial regularized objective when `‖initialOutput net X - y‖ ≤ S`. -/
theorem batchRegularizedObjective_zero_le (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (y : Parameters n) (lam : ℝ) {S : ℝ} (hS : 0 ≤ S)
    (hinit : ‖initialOutput net X - y‖ ≤ S) :
    batchRegularizedObjective net X y lam 0 ≤ S ^ 2 / (2 * (n : ℝ)) := by
  rw [batchRegularizedObjective_zero, one_div_mul_eq_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (sq_le_sq₀ (norm_nonneg _) hS).mpr hinit

/-- **Coercive Residual Bound (`regularized_loss_coercive_residual_le`)**:
For ANY displacement `u` with `L(u) ≤ L(0)` (`0 < n`, `0 ≤ lam`), the residual norm satisfies
`‖batchOutput net X u - y‖ ≤ S` directly—with NO `√n m A L` growth factor. -/
theorem regularized_loss_coercive_residual_le (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (y : Parameters n) (lam : ℝ) (u : Parameters (m * d)) {S : ℝ}
    (hn : 0 < n) (hlam : 0 ≤ lam) (hS : 0 ≤ S)
    (hinit : ‖initialOutput net X - y‖ ≤ S)
    (hdesc : batchRegularizedObjective net X y lam u ≤
      batchRegularizedObjective net X y lam 0) :
    ‖batchOutput net X u - y‖ ≤ S := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h2n : 0 < 2 * (n : ℝ) := by positivity
  have hfit : (1 / (2 * (n : ℝ))) * ‖batchOutput net X u - y‖ ^ 2 ≤
      (1 / (2 * (n : ℝ))) * ‖batchOutput net X 0 - y‖ ^ 2 :=
    regularized_coercive_fit_le (fun v => (1 / (2 * (n : ℝ))) * ‖batchOutput net X v - y‖ ^ 2)
      lam u hlam hdesc
  rw [batchOutput_zero] at hfit
  have hsq_init : ‖initialOutput net X - y‖ ^ 2 ≤ S ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hS).mpr hinit
  have hmse_le : (1 / (2 * (n : ℝ))) * ‖batchOutput net X u - y‖ ^ 2 ≤ S ^ 2 / (2 * (n : ℝ)) := by
    calc (1 / (2 * (n : ℝ))) * ‖batchOutput net X u - y‖ ^ 2
        ≤ (1 / (2 * (n : ℝ))) * ‖initialOutput net X - y‖ ^ 2 := hfit
      _ ≤ (1 / (2 * (n : ℝ))) * S ^ 2 := mul_le_mul_of_nonneg_left hsq_init (by positivity)
      _ = S ^ 2 / (2 * (n : ℝ)) := one_div_mul_eq_div _ _
  have hsq : ‖batchOutput net X u - y‖ ^ 2 ≤ S ^ 2 := by
    rw [one_div_mul_eq_div, div_le_div_iff_of_pos_right h2n] at hmse_le
    exact hmse_le
  exact (sq_le_sq₀ (norm_nonneg _) hS).mp hsq

/-- **Coercive Parameter-Norm Bound (`regularized_loss_coercive_norm_le`)**:
For ANY displacement `u` with `L(u) ≤ L(0)` (`0 < n`, `0 < lam`), the parameter norm satisfies
`‖u‖ ≤ S / √(n * lam)`—with NO contraction hypothesis `q_nl < 1` required. -/
theorem regularized_loss_coercive_norm_le (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (y : Parameters n) (lam : ℝ) (u : Parameters (m * d)) {S : ℝ}
    (hn : 0 < n) (hlam : 0 < lam) (hS : 0 ≤ S)
    (hinit : ‖initialOutput net X - y‖ ≤ S)
    (hdesc : batchRegularizedObjective net X y lam u ≤
      batchRegularizedObjective net X y lam 0) :
    ‖u‖ ≤ S / Real.sqrt (n * lam) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnlam : 0 < (n : ℝ) * lam := mul_pos hn0 hlam
  have hcoerc := regularized_coercive_norm_le
    (fun v => (1 / (2 * (n : ℝ))) * ‖batchOutput net X v - y‖ ^ 2)
    lam (S ^ 2 / (2 * (n : ℝ))) u hlam (by positivity)
    (by
      rw [batchOutput_zero, one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right ((sq_le_sq₀ (norm_nonneg _) hS).mpr hinit) (by positivity))
    hdesc
  have hsqrt_eq : Real.sqrt (2 * (S ^ 2 / (2 * (n : ℝ))) / lam) = S / Real.sqrt (n * lam) := by
    have hinside : 2 * (S ^ 2 / (2 * (n : ℝ))) / lam = S ^ 2 / ((n : ℝ) * lam) := by
      field_simp [ne_of_gt hn0, ne_of_gt hlam]
    rw [hinside, Real.sqrt_div (sq_nonneg S), Real.sqrt_sq hS]
  rwa [hsqrt_eq] at hcoerc

/-- **Coercive Preactivation-Shift Bound (`regularized_loss_coercive_shift_le`)**:
Under objective descent `L(u) ≤ L(0)`, every hidden preactivation shift is bounded by
`(S / √(n * lam)) * √E`. -/
theorem regularized_loss_coercive_shift_le (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (y : Parameters n) (lam : ℝ) (u : Parameters (m * d)) {E S : ℝ}
    (hn : 0 < n) (hlam : 0 < lam) (hS : 0 ≤ S)
    (hX : ∀ r, inputEnergy (X r) ≤ E)
    (hinit : ‖initialOutput net X - y‖ ≤ S)
    (hdesc : batchRegularizedObjective net X y lam u ≤
      batchRegularizedObjective net X y lam 0)
    (r : Fin n) (i : Fin m) :
    |preShift (unflatten u) (X r) i| ≤ (S / Real.sqrt (n * lam)) * Real.sqrt E := by
  have hnorm := regularized_loss_coercive_norm_le net X y lam u hn hlam hS hinit hdesc
  apply (preShift_unflatten_le_norm u (X r) i).trans
  exact mul_le_mul hnorm (Real.sqrt_le_sqrt (hX r)) (Real.sqrt_nonneg _)
    (div_nonneg hS (Real.sqrt_nonneg _))

/-- Horizon-free parameter-norm bound along any monotone loss-descent trajectory. -/
theorem descent_trajectory_horizon_free_norm_le (net : SmoothTwoLayerMLP d m)
    (X : Fin n → Fin d → ℝ) (y : Parameters n) (lam : ℝ) (u : ℕ → Parameters (m * d)) {S : ℝ}
    (hn : 0 < n) (hlam : 0 < lam) (hS : 0 ≤ S)
    (hinit : ‖initialOutput net X - y‖ ≤ S)
    (hu0 : u 0 = 0)
    (hmono : ∀ t, batchRegularizedObjective net X y lam (u (t + 1)) ≤
      batchRegularizedObjective net X y lam (u t))
    (t : ℕ) :
    ‖u t‖ ≤ S / Real.sqrt (n * lam) := by
  have hdesc := monotone_descent_le_init (batchRegularizedObjective net X y lam) u hmono t
  rw [hu0] at hdesc
  exact regularized_loss_coercive_norm_le net X y lam (u t) hn hlam hS hinit hdesc

/-- Horizon-free shift and residual bounds along any monotone loss-descent trajectory. -/
theorem descent_trajectory_shift_and_residual_le (net : SmoothTwoLayerMLP d m)
    (X : Fin n → Fin d → ℝ) (y : Parameters n) (lam : ℝ) (u : ℕ → Parameters (m * d)) {E S : ℝ}
    (hn : 0 < n) (hlam : 0 < lam) (hS : 0 ≤ S)
    (hX : ∀ r, inputEnergy (X r) ≤ E)
    (hinit : ‖initialOutput net X - y‖ ≤ S)
    (hu0 : u 0 = 0)
    (hmono : ∀ t, batchRegularizedObjective net X y lam (u (t + 1)) ≤
      batchRegularizedObjective net X y lam (u t))
    (t : ℕ) :
    ‖batchOutput net X (u t) - y‖ ≤ S ∧
      ∀ r i, |preShift (unflatten (u t)) (X r) i| ≤ (S / Real.sqrt (n * lam)) * Real.sqrt E := by
  have hdesc := monotone_descent_le_init (batchRegularizedObjective net X y lam) u hmono t
  rw [hu0] at hdesc
  exact ⟨regularized_loss_coercive_residual_le net X y lam (u t) hn hlam.le hS hinit hdesc,
    regularized_loss_coercive_shift_le net X y lam (u t) hn hlam hS hX hinit hdesc⟩

/-- Simultaneous horizon-free norm, residual, and shift bounds for any monotone loss-descent
trajectory starting at `u 0 = 0`. -/
theorem descent_trajectory_horizon_free_bounds (net : SmoothTwoLayerMLP d m)
    (X : Fin n → Fin d → ℝ) (y : Parameters n) (lam : ℝ) (u : ℕ → Parameters (m * d)) {E S : ℝ}
    (hn : 0 < n) (hlam : 0 < lam) (hS : 0 ≤ S)
    (hX : ∀ r, inputEnergy (X r) ≤ E)
    (hinit : ‖initialOutput net X - y‖ ≤ S)
    (hu0 : u 0 = 0)
    (hmono : ∀ t, batchRegularizedObjective net X y lam (u (t + 1)) ≤
      batchRegularizedObjective net X y lam (u t))
    (t : ℕ) :
    ‖u t‖ ≤ S / Real.sqrt (n * lam) ∧
      ‖batchOutput net X (u t) - y‖ ≤ S ∧
      ∀ r i, |preShift (unflatten (u t)) (X r) i| ≤ (S / Real.sqrt (n * lam)) * Real.sqrt E :=
  ⟨descent_trajectory_horizon_free_norm_le net X y lam u hn hlam hS hinit hu0 hmono t,
    descent_trajectory_shift_and_residual_le net X y lam u hn hlam hS hX hinit hu0 hmono t⟩

/-! ## 3. First-Class `Problems.TheoremFamily` Records -/

/-- Setup record for one-step local-sharpness descent on `Parameters p`. -/
structure LocalSharpnessStepInstance (p : ℕ) where
  L : Parameters p → ℝ
  u : Parameters p
  g : Parameters p
  η : ℝ
  S_loc : ℝ

/-- Admissible region for `LocalSharpnessStepInstance`. -/
def localSharpnessStepRegion (p : ℕ) : Set (LocalSharpnessStepInstance p) :=
  {s | s.L (s.u - s.η • s.g) ≤
    s.L s.u - s.η * ‖s.g‖ ^ 2 + (s.S_loc / 2) * s.η ^ 2 * ‖s.g‖ ^ 2}

/-- First-class `TheoremFamily` packaging `Foundations.Optimization.local_sharpness_descent`. -/
def localSharpnessDescentFamily (p : ℕ) : TheoremFamily (LocalSharpnessStepInstance p) where
  region := localSharpnessStepRegion p
  conclusion := fun s =>
    s.L (s.u - s.η • s.g) ≤ s.L s.u - quadStepProgress s.η s.S_loc s.g
  family := .optimization
  signature := {
    observable := .optimization
    operator := .valueBound
    quantifier := .deterministic
    modality := .upper
  }
  proved := fun s hs => local_sharpness_descent s.L s.u s.g s.η s.S_loc hs

/-- Setup record for optimal scalar adaptive local-sharpness step descent on `Parameters p`
(target of `PreconditionedDescent ⪰ LocalSharpnessDescent`). -/
structure AdaptiveStepInstance (p : ℕ) where
  L : Parameters p → ℝ
  u : Parameters p
  g : Parameters p
  S_loc : ℝ

/-- Admissible region for `AdaptiveStepInstance`. -/
def adaptiveStepRegion (p : ℕ) : Set (AdaptiveStepInstance p) :=
  {s | 0 < s.S_loc ∧
    s.L (s.u - localAdaptiveStep s.S_loc • s.g) ≤
      s.L s.u - localAdaptiveStep s.S_loc * ‖s.g‖ ^ 2 +
        (s.S_loc / 2) * localAdaptiveStep s.S_loc ^ 2 * ‖s.g‖ ^ 2}

/-- First-class `TheoremFamily` packaging `Foundations.Optimization.adaptive_step_optimal_drop`. -/
def adaptiveStepOptimalFamily (p : ℕ) : TheoremFamily (AdaptiveStepInstance p) where
  region := adaptiveStepRegion p
  conclusion := fun s =>
    s.L (s.u - localAdaptiveStep s.S_loc • s.g) ≤ s.L s.u - ‖s.g‖ ^ 2 / (2 * s.S_loc)
  family := .optimization
  signature := {
    observable := .optimization
    operator := .valueBound
    quantifier := .deterministic
    modality := .upper
  }
  proved := fun s hs => adaptive_step_optimal_drop s.L s.u s.g s.S_loc (ne_of_gt hs.1) hs.2

/-- Setup record for monotone-descent horizon-free coercivity bounds. -/
structure CoerciveTrajectoryInstance (d m n : ℕ) where
  net : SmoothTwoLayerMLP d m
  X : Fin n → Fin d → ℝ
  y : Parameters n
  lam : ℝ
  u : ℕ → Parameters (m * d)
  E : ℝ
  S : ℝ
  t : ℕ

/-- Admissible region for `CoerciveTrajectoryInstance`. -/
def coerciveTrajectoryRegion (d m n : ℕ) : Set (CoerciveTrajectoryInstance d m n) :=
  {s | 0 < n ∧ 0 < s.lam ∧ 0 ≤ s.S ∧
    (∀ r, inputEnergy (s.X r) ≤ s.E) ∧
    ‖initialOutput s.net s.X - s.y‖ ≤ s.S ∧
    s.u 0 = 0 ∧
    ∀ k, batchRegularizedObjective s.net s.X s.y s.lam (s.u (k + 1)) ≤
      batchRegularizedObjective s.net s.X s.y s.lam (s.u k)}

/-- First-class `TheoremFamily` packaging `descent_trajectory_horizon_free_bounds`. -/
def coerciveTrajectoryFamily (d m n : ℕ) : TheoremFamily (CoerciveTrajectoryInstance d m n) where
  region := coerciveTrajectoryRegion d m n
  conclusion := fun s =>
    ‖s.u s.t‖ ≤ s.S / Real.sqrt (n * s.lam) ∧
      ‖batchOutput s.net s.X (s.u s.t) - s.y‖ ≤ s.S ∧
      ∀ r i, |preShift (unflatten (s.u s.t)) (s.X r) i| ≤
        (s.S / Real.sqrt (n * s.lam)) * Real.sqrt s.E
  family := .optimization
  signature := {
    observable := .trajectorySharpness
    operator := .valueBound
    quantifier := .deterministic
    modality := .upper
  }
  proved := fun s hs => by
    rcases hs with ⟨hn, hlam, hS, hX, hinit, hu0, hmono⟩
    exact descent_trajectory_horizon_free_bounds s.net s.X s.y s.lam s.u hn hlam hS hX hinit hu0
      hmono s.t

/-- Setup record for discrete scalar PL geometric convergence on `Parameters p`
(target of `PreconditionedDescent ⪰ LocalSharpnessDescent`). -/
structure PLTrajectoryInstance (p : ℕ) where
  L : Parameters p → ℝ
  u : ℕ → Parameters p
  g : ℕ → Parameters p
  floor : ℝ
  μ : ℝ
  S_max : ℝ
  T : ℕ

/-- Admissible region for `PLTrajectoryInstance` under constant sharpness `S_max` and PL `μ`. -/
def plTrajectoryRegion (p : ℕ) : Set (PLTrajectoryInstance p) :=
  {s | 0 < s.μ ∧ s.μ ≤ s.S_max ∧
    (∀ t, s.floor ≤ s.L (s.u t)) ∧
    (∀ t, s.u (t + 1) = s.u t - localAdaptiveStep s.S_max • s.g t) ∧
    (∀ t, s.L (s.u t - localAdaptiveStep s.S_max • s.g t) ≤
      s.L (s.u t) - localAdaptiveStep s.S_max * ‖s.g t‖ ^ 2 +
        (s.S_max / 2) * localAdaptiveStep s.S_max ^ 2 * ‖s.g t‖ ^ 2) ∧
    (∀ t, 2 * s.μ * (s.L (s.u t) - s.floor) ≤ ‖s.g t‖ ^ 2)}

/-- First-class `TheoremFamily` packaging scalar-sharpness PL geometric convergence. -/
def plTrajectoryGeometricFamily (p : ℕ) : TheoremFamily (PLTrajectoryInstance p) where
  region := plTrajectoryRegion p
  conclusion := fun s =>
    s.L (s.u s.T) - s.floor ≤ (1 - s.μ / s.S_max) ^ s.T * (s.L (s.u 0) - s.floor)
  family := .optimization
  signature := {
    observable := .optimization
    operator := .valueBound
    quantifier := .deterministic
    modality := .upper
  }
  proved := fun s hs => by
    rcases hs with ⟨hμ, hμ_le, hfloor, hstep_eq, hquad, hPL⟩
    have hS_pos : 0 < s.S_max := hμ.trans_le hμ_le
    refine pl_trajectory_geometric_convergence s.L s.u (fun _ => s.S_max) s.floor s.μ s.S_max
      hμ hμ_le hfloor (fun _ => hS_pos) (fun _ => le_rfl) (fun t => ?_) s.T
    rw [hstep_eq t]
    exact pl_adaptive_one_step_contraction s.L (s.u t) (s.g t) s.floor s.μ s.S_max
      hS_pos (hquad t) (hPL t)

end OpenTheory.Theorems.Optimization.LocalSharpnessDescent
