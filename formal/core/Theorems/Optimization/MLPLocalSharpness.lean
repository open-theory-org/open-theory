import Theorems.Optimization.LocalSharpnessDescent
import Objects.Optimizer.Algorithm
import Assumptions.Learner.Optimizer
import Problems.Taxonomy
import Problems.Guarantees
import Problems.Dominance

/-! # Derived Local Sharpness & Horizon-Free Safe-Step Training for Two-Layer MLPs (`Theorems/Optimization/MLPLocalSharpness.lean`)

Layer 5 (`Theorems.Optimization.MLPLocalSharpness`) derives the exact local sharpness
`mlpLocalSharpness` of the nonlinear two-layer MLP regularized batch objective from first
principles, grounds `nonlinearBatchAlgo` directly onto `Assumptions.Learner.Optimizer.GradientDescent`,
and proves unconditional horizon-free coercive trajectories and `O(1/T)` stationarity rates without
requiring weight-decay contraction (`q_nl < 1`), exporting first-class `Problems.TheoremFamily`
records.
-/

noncomputable section

open MeasureTheory
open OpenTheory.Foundations.Optimization
open OpenTheory.Objects.Optimizer OpenTheory.Assumptions.Learner.Optimizer OpenTheory.Problems
open OpenTheory.Theorems.Generalization.MLPFixedDesign
open OpenTheory.Theorems.Landscape.MLPBatchBounds
open OpenTheory.Theorems.Optimization.MLPBatchTrajectory
open OpenTheory.Theorems.Optimization.LocalSharpnessDescent
open scoped BigOperators RealInnerProductSpace
open ContinuousLinearMap

namespace OpenTheory.Theorems.Optimization.MLPLocalSharpness

variable {d m n : ℕ}

/-! ## 1. Shifted-Network Composition, Exact Batch Gradient & `GradientDescent` Grounding -/

/-- `unflatten` is additive on flattened parameter vectors. -/
theorem unflatten_add (u v : Parameters (m * d)) :
    unflatten (u + v) = unflatten u + unflatten v := by
  ext i j
  rfl

/-- Composing two first-layer displacements adds the displacement matrices. -/
theorem atDisplacement_add (net : SmoothTwoLayerMLP d m) (U V : Matrix (Fin m) (Fin d) ℝ) :
    atDisplacement (atDisplacement net U) V = atDisplacement net (U + V) := by
  cases net
  simp [atDisplacement, add_assoc]

/-- Evaluating `batchOutput` at `u + Δ` is identical to evaluating `batchOutput` at `Δ`
around the shifted network `atDisplacement net (unflatten u)`. -/
theorem batchOutput_add (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (u Δ : Parameters (m * d)) :
    batchOutput net X (u + Δ) =
      batchOutput (atDisplacement net (unflatten u)) X Δ := by
  simp only [batchOutput, output, unflatten_add, atDisplacement_add]

/-- The initial output of the shifted network `atDisplacement net (unflatten u)` is `batchOutput net X u`. -/
@[simp]
theorem initialOutput_atDisplacement (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (u : Parameters (m * d)) :
    initialOutput (atDisplacement net (unflatten u)) X = batchOutput net X u :=
  rfl

/-- Exact gradient of `batchRegularizedObjective net X y lam` at parameter displacement `u`:
`batchGrad(u) = n⁻¹ • J(u)ᵀ (F(u) - y) + lam • u`. -/
def batchGrad (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (y : Parameters n) (lam : ℝ) (u : Parameters (m * d)) : Parameters (m * d) :=
  (n : ℝ)⁻¹ • (batchDesign net X u).adjoint (batchOutput net X u - y) + lam • u

/-- `nonlinearBatchStep` is exactly the standard gradient descent step `u - η • batchGrad(u)`. -/
theorem nonlinearBatchStep_eq_sub_batchGrad (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (y : Parameters n) (η lam : ℝ) (u : Parameters (m * d)) :
    nonlinearBatchStep net X y η lam u = u - η • batchGrad net X y lam u := by
  unfold nonlinearBatchStep batchGrad
  rw [smul_add, smul_smul, smul_smul, sub_smul, one_smul]
  abel

/-- Canonical Layer 3 grounding: `nonlinearBatchAlgo` satisfies
`Assumptions.Learner.Optimizer.GradientDescent` with gradient field `batchGrad`. -/
theorem nonlinearBatchAlgo_gradientDescent (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (η lam : ℝ) :
    GradientDescent (nonlinearBatchAlgo net X η lam) η (fun y => batchGrad net X y lam) := by
  refine ⟨rfl, fun _ y u => ?_⟩
  change Measure.dirac (nonlinearBatchStep net X y η lam u) =
    Measure.dirac (Optim.GD.step η (batchGrad net X y lam) u)
  rw [nonlinearBatchStep_eq_sub_batchGrad]
  rfl

/-- Inner product of `batchGrad` with any perturbation `Δ`. -/
theorem inner_batchGrad_eq (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (y : Parameters n) (lam : ℝ) (u Δ : Parameters (m * d)) :
    ⟪batchGrad net X y lam u, Δ⟫ =
      (n : ℝ)⁻¹ * ⟪batchOutput net X u - y, batchDesign net X u Δ⟫ + lam * ⟪u, Δ⟫ := by
  unfold batchGrad
  rw [inner_add_left, inner_smul_left, inner_smul_left, adjoint_inner_left]
  simp

/-! ## 2. Derived Curvature, Lipschitz & Local Sharpness Constants -/

/-- Dataset-wide output Lipschitz constant `√n * m * A * L * √E` with respect to `‖Δ‖`. -/
def mlpOutputLip (m n : ℕ) (A L E : ℝ) : ℝ :=
  Real.sqrt n * ((m : ℝ) * A * L * Real.sqrt E)

/-- Dataset-wide second-order Taylor remainder curvature constant `√n * m * A * M * E`
with respect to `‖Δ‖²`. -/
def mlpOutputCurv (m n : ℕ) (A M E : ℝ) : ℝ :=
  Real.sqrt n * (M * (m : ℝ) * A * E)

/-- **Derived Local Sharpness (`mlpLocalSharpness`)** of the regularized nonlinear MLP batch
objective at residual level `R`:
`S_loc(R) = lam + n⁻¹ * (mlpOutputLip² + 2 * R * mlpOutputCurv)`. -/
def mlpLocalSharpness (m n : ℕ) (lam A L M E R : ℝ) : ℝ :=
  lam + (n : ℝ)⁻¹ * (mlpOutputLip m n A L E ^ 2 + 2 * R * mlpOutputCurv m n A M E)

/-! ## 3. Local Remainder & Output-Step Estimates Around Any Displacement `u` -/

/-- Nonlinear Taylor remainder vector `F(u + Δ) - F(u) - J(u) Δ`. -/
def stepRemainder (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (u Δ : Parameters (m * d)) : Parameters n :=
  batchOutput net X (u + Δ) - batchOutput net X u - batchDesign net X u Δ

/-- Decomposition of the displaced output: `F(u + Δ) = F(u) + J(u) Δ + stepRemainder`. -/
theorem batchOutput_add_eq (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (u Δ : Parameters (m * d)) :
    batchOutput net X (u + Δ) =
      batchOutput net X u + (batchDesign net X u Δ + stepRemainder net X u Δ) := by
  unfold stepRemainder
  abel

/-- Decomposition of the displaced residual:
`F(u + Δ) - y = (F(u) - y) + (J(u) Δ + stepRemainder)`. -/
theorem batchResidual_add_eq (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (y : Parameters n) (u Δ : Parameters (m * d)) :
    batchOutput net X (u + Δ) - y =
      (batchOutput net X u - y) + (batchDesign net X u Δ + stepRemainder net X u Δ) := by
  unfold stepRemainder
  abel

/-- The total output change `J(u) Δ + stepRemainder` is bounded by `mlpOutputLip * ‖Δ‖`. -/
theorem stepOutputChange_norm_le (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (u Δ : Parameters (m * d)) {A L E : ℝ}
    (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hW : ∀ i, |net.W₂ 0 i| ≤ A) (hσ : ∀ v, |deriv net.σ v| ≤ L)
    (hX : ∀ r, inputEnergy (X r) ≤ E) :
    ‖batchDesign net X u Δ + stepRemainder net X u Δ‖ ≤
      mlpOutputLip m n A L E * ‖Δ‖ := by
  have heq : batchDesign net X u Δ + stepRemainder net X u Δ =
      batchOutput (atDisplacement net (unflatten u)) X Δ -
        initialOutput (atDisplacement net (unflatten u)) X := by
    unfold stepRemainder
    rw [batchOutput_add, initialOutput_atDisplacement]
    abel
  rw [heq]
  have hchange := batchOutput_change_le (atDisplacement net (unflatten u)) X Δ hA hL hW hσ hX
  exact hchange.trans_eq (by unfold mlpOutputLip; ring)

/-- The nonlinear Taylor remainder `stepRemainder` is bounded by `mlpOutputCurv * ‖Δ‖²`. -/
theorem stepRemainder_norm_le (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (u Δ : Parameters (m * d)) {A M E : ℝ}
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hW : ∀ i, |net.W₂ 0 i| ≤ A)
    (hLip : ∀ a b, |deriv net.σ a - deriv net.σ b| ≤ M * |a - b|)
    (hX : ∀ r, inputEnergy (X r) ≤ E) :
    ‖stepRemainder net X u Δ‖ ≤ mlpOutputCurv m n A M E * ‖Δ‖ ^ 2 := by
  let net_u := atDisplacement net (unflatten u)
  have heq : stepRemainder net X u Δ =
      output net_u X (unflatten Δ) - predict net_u X (flatten (unflatten Δ)) := by
    unfold stepRemainder predict batchDesign
    rw [batchOutput_add, flatten_unflatten]
    dsimp [net_u, batchOutput]
    abel
  rw [heq]
  have hshift : ∀ r i, |preShift (unflatten Δ) (X r) i| ≤ ‖Δ‖ * Real.sqrt E := by
    intro r i
    apply (preShift_unflatten_le_norm Δ (X r) i).trans
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hX r)) (norm_nonneg Δ)
  have hrem := output_remainder_le net_u X (unflatten Δ) hA hM hW hLip hshift
  apply hrem.trans_eq
  unfold mlpOutputCurv
  have hEsq : (‖Δ‖ * Real.sqrt E) ^ 2 = ‖Δ‖ ^ 2 * E := by
    rw [mul_pow, Real.sq_sqrt hE]
  rw [hEsq]
  ring

/-! ## 4. Exact Second-Order Taylor Upper Bound & Local-Sharpness Step Descent -/

/-- **Exact Second-Order Upper Bound for the Nonlinear MLP Objective**:
For any parameter vector `u` with residual `‖batchOutput net X u - y‖ ≤ R` and any perturbation
`Δ : Parameters (m * d)`, the nonlinear regularized batch objective satisfies the local quadratic
upper bound with sharpness `mlpLocalSharpness m n lam A L M E R`. -/
theorem mlp_objective_quadratic_upper_bound (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (y : Parameters n) (lam : ℝ) (u Δ : Parameters (m * d)) {A L M E R : ℝ}
    (hn : 0 < n) (hA : 0 ≤ A) (hL : 0 ≤ L) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hW : ∀ i, |net.W₂ 0 i| ≤ A) (hσ : ∀ v, |deriv net.σ v| ≤ L)
    (hLip : ∀ a b, |deriv net.σ a - deriv net.σ b| ≤ M * |a - b|)
    (hX : ∀ r, inputEnergy (X r) ≤ E)
    (hres : ‖batchOutput net X u - y‖ ≤ R) :
    batchRegularizedObjective net X y lam (u + Δ) ≤
      batchRegularizedObjective net X y lam u +
        ⟪batchGrad net X y lam u, Δ⟫ +
        (mlpLocalSharpness m n lam A L M E R / 2) * ‖Δ‖ ^ 2 := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hne_n : (n : ℝ) ≠ 0 := ne_of_gt hn0
  have hR : 0 ≤ R := (norm_nonneg _).trans hres
  let r_u := batchOutput net X u - y
  let δF := batchDesign net X u Δ + stepRemainder net X u Δ
  have hres_sq : ‖batchOutput net X (u + Δ) - y‖ ^ 2 =
      ‖r_u‖ ^ 2 + 2 * ⟪r_u, batchDesign net X u Δ⟫ +
        2 * ⟪r_u, stepRemainder net X u Δ⟫ + ‖δF‖ ^ 2 := by
    rw [batchResidual_add_eq net X y u Δ, norm_add_sq_real]
    dsimp [r_u, δF]
    rw [inner_add_right]
    ring
  have hrem_inner : ⟪r_u, stepRemainder net X u Δ⟫ ≤
      R * (mlpOutputCurv m n A M E * ‖Δ‖ ^ 2) := by
    calc
      ⟪r_u, stepRemainder net X u Δ⟫
        ≤ ‖r_u‖ * ‖stepRemainder net X u Δ‖ := real_inner_le_norm _ _
      _ ≤ R * (mlpOutputCurv m n A M E * ‖Δ‖ ^ 2) :=
        mul_le_mul hres (stepRemainder_norm_le net X u Δ hA hM hE hW hLip hX)
          (norm_nonneg _) hR
  have hchange_sq : ‖δF‖ ^ 2 ≤ mlpOutputLip m n A L E ^ 2 * ‖Δ‖ ^ 2 := by
    have hch := stepOutputChange_norm_le net X u Δ hA hL hW hσ hX
    have hnonneg : 0 ≤ mlpOutputLip m n A L E * ‖Δ‖ := by
      unfold mlpOutputLip; positivity
    exact ((sq_le_sq₀ (norm_nonneg δF) hnonneg).mpr hch).trans_eq (by ring)
  have hu_sq : ‖u + Δ‖ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪u, Δ⟫ + ‖Δ‖ ^ 2 :=
    norm_add_sq_real u Δ
  unfold batchRegularizedObjective
  rw [hres_sq, hu_sq, inner_batchGrad_eq]
  have h1 : (1 / (2 * (n : ℝ))) *
      (‖r_u‖ ^ 2 + 2 * ⟪r_u, batchDesign net X u Δ⟫ +
        2 * ⟪r_u, stepRemainder net X u Δ⟫ + ‖δF‖ ^ 2) ≤
      (1 / (2 * (n : ℝ))) *
      (‖r_u‖ ^ 2 + 2 * ⟪r_u, batchDesign net X u Δ⟫ +
        2 * (R * (mlpOutputCurv m n A M E * ‖Δ‖ ^ 2)) +
        mlpOutputLip m n A L E ^ 2 * ‖Δ‖ ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  have hid : (1 / (2 * (n : ℝ))) *
      (‖r_u‖ ^ 2 + 2 * ⟪r_u, batchDesign net X u Δ⟫ +
        2 * (R * (mlpOutputCurv m n A M E * ‖Δ‖ ^ 2)) +
        mlpOutputLip m n A L E ^ 2 * ‖Δ‖ ^ 2) +
      lam / 2 * (‖u‖ ^ 2 + 2 * ⟪u, Δ⟫ + ‖Δ‖ ^ 2) =
      (1 / (2 * (n : ℝ)) * ‖r_u‖ ^ 2 + lam / 2 * ‖u‖ ^ 2) +
        ((n : ℝ)⁻¹ * ⟪r_u, batchDesign net X u Δ⟫ + lam * ⟪u, Δ⟫) +
        (mlpLocalSharpness m n lam A L M E R / 2) * ‖Δ‖ ^ 2 := by
    unfold mlpLocalSharpness
    field_simp [hne_n]
    ring
  dsimp [r_u] at h1 hid
  linarith

/-- Specialization of `mlp_objective_quadratic_upper_bound` to a gradient step `u - η • batchGrad(u)`. -/
theorem mlp_objective_grad_step_quadratic_le (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (y : Parameters n) (η lam : ℝ) (u : Parameters (m * d)) {A L M E R : ℝ}
    (hn : 0 < n) (hA : 0 ≤ A) (hL : 0 ≤ L) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hW : ∀ i, |net.W₂ 0 i| ≤ A) (hσ : ∀ v, |deriv net.σ v| ≤ L)
    (hLip : ∀ a b, |deriv net.σ a - deriv net.σ b| ≤ M * |a - b|)
    (hX : ∀ r, inputEnergy (X r) ≤ E)
    (hres : ‖batchOutput net X u - y‖ ≤ R) :
    batchRegularizedObjective net X y lam (u - η • batchGrad net X y lam u) ≤
      batchRegularizedObjective net X y lam u -
        η * ‖batchGrad net X y lam u‖ ^ 2 +
        (mlpLocalSharpness m n lam A L M E R / 2) * η ^ 2 * ‖batchGrad net X y lam u‖ ^ 2 := by
  let g := batchGrad net X y lam u
  have hup := mlp_objective_quadratic_upper_bound net X y lam u ((-η) • g)
    hn hA hL hM hE hW hσ hLip hX hres
  have hsub : u + (-η) • g = u - η • g := by
    rw [neg_smul, ← sub_eq_add_neg]
  have hinner : ⟪g, (-η) • g⟫ = -η * ‖g‖ ^ 2 := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
  have hnorm : ‖(-η) • g‖ ^ 2 = η ^ 2 * ‖g‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq]
  rw [hsub, hinner, hnorm] at hup
  linarith

/-- **Derived Local-Sharpness Descent for `nonlinearBatchStep`**:
Whenever `‖batchOutput net X u - y‖ ≤ R`, one step of `nonlinearBatchStep` decreases
`batchRegularizedObjective` by at least
`quadStepProgress η (mlpLocalSharpness m n lam A L M E R) (batchGrad net X y lam u)`. -/
theorem mlp_local_sharpness_step_descent (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (y : Parameters n) (η lam : ℝ) (u : Parameters (m * d)) {A L M E R : ℝ}
    (hn : 0 < n) (hA : 0 ≤ A) (hL : 0 ≤ L) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hW : ∀ i, |net.W₂ 0 i| ≤ A) (hσ : ∀ v, |deriv net.σ v| ≤ L)
    (hLip : ∀ a b, |deriv net.σ a - deriv net.σ b| ≤ M * |a - b|)
    (hX : ∀ r, inputEnergy (X r) ≤ E)
    (hres : ‖batchOutput net X u - y‖ ≤ R) :
    batchRegularizedObjective net X y lam (nonlinearBatchStep net X y η lam u) ≤
      batchRegularizedObjective net X y lam u -
        quadStepProgress η (mlpLocalSharpness m n lam A L M E R) (batchGrad net X y lam u) := by
  rw [nonlinearBatchStep_eq_sub_batchGrad]
  exact local_sharpness_descent (batchRegularizedObjective net X y lam)
    u (batchGrad net X y lam u) η (mlpLocalSharpness m n lam A L M E R)
    (mlp_objective_grad_step_quadratic_le net X y η lam u hn hA hL hM hE hW hσ hLip hX hres)

/-- **Optimal One-Step Adaptive Loss Drop**: taking `η = localAdaptiveStep S_loc = 1 / S_loc`
decreases `batchRegularizedObjective` by at least `‖batchGrad(u)‖² / (2 * S_loc)`. -/
theorem mlp_adaptive_step_optimal_drop (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (y : Parameters n) (lam : ℝ) (u : Parameters (m * d)) {A L M E R : ℝ}
    (hn : 0 < n) (hlam : 0 < lam) (hA : 0 ≤ A) (hL : 0 ≤ L) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hW : ∀ i, |net.W₂ 0 i| ≤ A) (hσ : ∀ v, |deriv net.σ v| ≤ L)
    (hLip : ∀ a b, |deriv net.σ a - deriv net.σ b| ≤ M * |a - b|)
    (hX : ∀ r, inputEnergy (X r) ≤ E)
    (hres : ‖batchOutput net X u - y‖ ≤ R) :
    batchRegularizedObjective net X y lam
        (nonlinearBatchStep net X y (localAdaptiveStep (mlpLocalSharpness m n lam A L M E R)) lam u) ≤
      batchRegularizedObjective net X y lam u -
        ‖batchGrad net X y lam u‖ ^ 2 / (2 * mlpLocalSharpness m n lam A L M E R) := by
  have hR : 0 ≤ R := (norm_nonneg _).trans hres
  have hS_pos : 0 < mlpLocalSharpness m n lam A L M E R := by
    unfold mlpLocalSharpness mlpOutputCurv
    have hnn : 0 ≤ (n : ℝ)⁻¹ * (mlpOutputLip m n A L E ^ 2 +
        2 * R * (Real.sqrt n * (M * (m : ℝ) * A * E))) := by positivity
    linarith
  have hdesc := mlp_local_sharpness_step_descent net X y
    (localAdaptiveStep (mlpLocalSharpness m n lam A L M E R)) lam u
    hn hA hL hM hE hW hσ hLip hX hres
  rwa [adaptive_step_progress_eq (batchGrad net X y lam u)
    (mlpLocalSharpness m n lam A L M E R) (ne_of_gt hS_pos)] at hdesc

/-! ## 5. Horizon-Free Coercive Trajectory Without Weight-Decay Contraction (`q_nl < 1`) -/

/-- **Monotone Objective Descent Along the Nonlinear Batch Trajectory**:
For any safe step size `0 ≤ η ≤ 2 / S_safe` and `lam ≥ 0` with `S_safe > 0`, the nonlinear
trajectory monotonically decreases `batchRegularizedObjective` at every step `t : ℕ`. -/
theorem mlp_safe_step_objective_descent (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (y : Parameters n) (η lam : ℝ) {A L M E S : ℝ}
    (hn : 0 < n) (hlam : 0 ≤ lam)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hM : 0 ≤ M) (hE : 0 ≤ E) (hS : 0 ≤ S)
    (hS_safe : 0 < mlpLocalSharpness m n lam A L M E S)
    (hη0 : 0 ≤ η) (hη_le : η ≤ 2 / mlpLocalSharpness m n lam A L M E S)
    (hW : ∀ i, |net.W₂ 0 i| ≤ A) (hσ : ∀ v, |deriv net.σ v| ≤ L)
    (hLip : ∀ a b, |deriv net.σ a - deriv net.σ b| ≤ M * |a - b|)
    (hX : ∀ r, inputEnergy (X r) ≤ E)
    (hinit : ‖initialOutput net X - y‖ ≤ S) (t : ℕ) :
    batchRegularizedObjective net X y lam (nonlinearBatchTrajectory net X y η lam t) ≤
        batchRegularizedObjective net X y lam 0 ∧
      batchRegularizedObjective net X y lam (nonlinearBatchTrajectory net X y η lam (t + 1)) ≤
        batchRegularizedObjective net X y lam (nonlinearBatchTrajectory net X y η lam t) -
          quadStepProgress η (mlpLocalSharpness m n lam A L M E S)
            (batchGrad net X y lam (nonlinearBatchTrajectory net X y η lam t)) := by
  let u := nonlinearBatchTrajectory net X y η lam
  let S_safe := mlpLocalSharpness m n lam A L M E S
  have hprog_nn : ∀ v : Parameters (m * d), 0 ≤ quadStepProgress η S_safe v := by
    intro v
    unfold quadStepProgress
    have h1 : η * S_safe ≤ 2 := (le_div_iff₀ hS_safe).mp hη_le
    have h2 : 0 ≤ 1 - η * S_safe / 2 := by linarith
    positivity
  induction t with
  | zero =>
    have hu0 : u 0 = 0 := rfl
    have hres0 : ‖batchOutput net X (u 0) - y‖ ≤ S := by simpa [hu0] using hinit
    have hstep0 : u 1 = nonlinearBatchStep net X y η lam (u 0) := rfl
    refine ⟨le_rfl, ?_⟩
    change batchRegularizedObjective net X y lam (u 1) ≤
      batchRegularizedObjective net X y lam (u 0) -
        quadStepProgress η S_safe (batchGrad net X y lam (u 0))
    rw [hstep0]
    exact mlp_local_sharpness_step_descent net X y η lam (u 0)
      hn hA hL hM hE hW hσ hLip hX hres0
  | succ k ih =>
    obtain ⟨h_le_zero, h_step_k⟩ := ih
    have hprog_nonneg := hprog_nn (batchGrad net X y lam (u k))
    have h_next_le_zero : batchRegularizedObjective net X y lam (u (k + 1)) ≤
        batchRegularizedObjective net X y lam 0 := by linarith
    have hres_next : ‖batchOutput net X (u (k + 1)) - y‖ ≤ S :=
      regularized_loss_coercive_residual_le net X y lam (u (k + 1))
        hn hlam hS hinit h_next_le_zero
    have hstep_next : u (k + 2) = nonlinearBatchStep net X y η lam (u (k + 1)) := by
      simp only [u, nonlinearBatchTrajectory, Function.iterate_succ_apply']
    refine ⟨h_next_le_zero, ?_⟩
    change batchRegularizedObjective net X y lam (u (k + 2)) ≤
      batchRegularizedObjective net X y lam (u (k + 1)) -
        quadStepProgress η S_safe (batchGrad net X y lam (u (k + 1)))
    rw [hstep_next]
    exact mlp_local_sharpness_step_descent net X y η lam (u (k + 1))
      hn hA hL hM hE hW hσ hLip hX hres_next

/-- **Unconditional Horizon-Free Coercive Trajectory Under Safe/Adaptive Step Size**:
For any `lam > 0` (with NO weight-decay dominance condition `q_nl < 1`) and any safe step size
`0 ≤ η ≤ 2 / mlpLocalSharpness m n lam A L M E S`, the nonlinear batch trajectory satisfies
monotone descent, non-expanding residuals `≤ S`, coercive ball confinement `‖u_t‖ ≤ S / √(n * lam)`,
and uniform preactivation shift bounds for ALL `t : ℕ`. -/
theorem mlp_safe_step_coercive_trajectory (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (y : Parameters n) (η lam : ℝ) {A L M E S : ℝ}
    (hn : 0 < n) (hlam : 0 < lam)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hM : 0 ≤ M) (hE : 0 ≤ E) (hS : 0 ≤ S)
    (hη0 : 0 ≤ η) (hη_le : η ≤ 2 / mlpLocalSharpness m n lam A L M E S)
    (hW : ∀ i, |net.W₂ 0 i| ≤ A) (hσ : ∀ v, |deriv net.σ v| ≤ L)
    (hLip : ∀ a b, |deriv net.σ a - deriv net.σ b| ≤ M * |a - b|)
    (hX : ∀ r, inputEnergy (X r) ≤ E)
    (hinit : ‖initialOutput net X - y‖ ≤ S) (t : ℕ) :
    batchRegularizedObjective net X y lam (nonlinearBatchTrajectory net X y η lam (t + 1)) ≤
        batchRegularizedObjective net X y lam (nonlinearBatchTrajectory net X y η lam t) ∧
      batchRegularizedObjective net X y lam (nonlinearBatchTrajectory net X y η lam t) ≤
        batchRegularizedObjective net X y lam 0 ∧
      ‖batchOutput net X (nonlinearBatchTrajectory net X y η lam t) - y‖ ≤ S ∧
      ‖nonlinearBatchTrajectory net X y η lam t‖ ≤ S / Real.sqrt (n * lam) ∧
      ∀ r i, |preShift (unflatten (nonlinearBatchTrajectory net X y η lam t)) (X r) i| ≤
        (S / Real.sqrt (n * lam)) * Real.sqrt E := by
  let u := nonlinearBatchTrajectory net X y η lam
  have hS_safe : 0 < mlpLocalSharpness m n lam A L M E S := by
    unfold mlpLocalSharpness mlpOutputCurv
    have hnn : 0 ≤ (n : ℝ)⁻¹ * (mlpOutputLip m n A L E ^ 2 +
        2 * S * (Real.sqrt n * (M * (m : ℝ) * A * E))) := by positivity
    linarith
  have hmono : ∀ k, batchRegularizedObjective net X y lam (u (k + 1)) ≤
      batchRegularizedObjective net X y lam (u k) := by
    intro k
    obtain ⟨_, hstep⟩ := mlp_safe_step_objective_descent net X y η lam
      hn hlam.le hA hL hM hE hS hS_safe hη0 hη_le hW hσ hLip hX hinit k
    have h1 : η * mlpLocalSharpness m n lam A L M E S ≤ 2 := (le_div_iff₀ hS_safe).mp hη_le
    have h2 : 0 ≤ 1 - η * mlpLocalSharpness m n lam A L M E S / 2 := by linarith
    have hprog : 0 ≤ quadStepProgress η (mlpLocalSharpness m n lam A L M E S)
        (batchGrad net X y lam (u k)) := by
      unfold quadStepProgress; positivity
    linarith
  obtain ⟨h_le_zero, _⟩ := mlp_safe_step_objective_descent net X y η lam
    hn hlam.le hA hL hM hE hS hS_safe hη0 hη_le hW hσ hLip hX hinit t
  obtain ⟨hnorm, hres, hshift⟩ := descent_trajectory_horizon_free_bounds net X y lam u
    hn hlam hS hX hinit rfl hmono t
  exact ⟨hmono t, h_le_zero, hres, hnorm, hshift⟩

/-! ## 6. Stationarity & `O(1/T)` Cumulative Gradient-Norm Convergence -/

/-- Nonnegativity of `batchRegularizedObjective` when `lam ≥ 0`. -/
theorem batchRegularizedObjective_nonneg (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (y : Parameters n) (lam : ℝ) (u : Parameters (m * d)) (hlam : 0 ≤ lam) :
    0 ≤ batchRegularizedObjective net X y lam u := by
  unfold batchRegularizedObjective
  positivity

/-- At the adaptive step size `η = 1 / S_safe`, every step `t : ℕ` reduces
`batchRegularizedObjective` by at least `‖batchGrad(u_t)‖² / (2 * S_safe)`. -/
theorem mlp_adaptive_trajectory_step_drop (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (y : Parameters n) (lam : ℝ) {A L M E S : ℝ}
    (hn : 0 < n) (hlam : 0 < lam)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hM : 0 ≤ M) (hE : 0 ≤ E) (hS : 0 ≤ S)
    (hW : ∀ i, |net.W₂ 0 i| ≤ A) (hσ : ∀ v, |deriv net.σ v| ≤ L)
    (hLip : ∀ a b, |deriv net.σ a - deriv net.σ b| ≤ M * |a - b|)
    (hX : ∀ r, inputEnergy (X r) ≤ E)
    (hinit : ‖initialOutput net X - y‖ ≤ S) (t : ℕ) :
    batchRegularizedObjective net X y lam
        (nonlinearBatchTrajectory net X y
          (localAdaptiveStep (mlpLocalSharpness m n lam A L M E S)) lam (t + 1)) ≤
      batchRegularizedObjective net X y lam
          (nonlinearBatchTrajectory net X y
            (localAdaptiveStep (mlpLocalSharpness m n lam A L M E S)) lam t) -
        ‖batchGrad net X y lam
          (nonlinearBatchTrajectory net X y
            (localAdaptiveStep (mlpLocalSharpness m n lam A L M E S)) lam t)‖ ^ 2 /
          (2 * mlpLocalSharpness m n lam A L M E S) := by
  let S_safe := mlpLocalSharpness m n lam A L M E S
  let η := localAdaptiveStep S_safe
  let u := nonlinearBatchTrajectory net X y η lam
  have hS_safe : 0 < S_safe := by
    unfold S_safe mlpLocalSharpness mlpOutputCurv
    have hnn : 0 ≤ (n : ℝ)⁻¹ * (mlpOutputLip m n A L E ^ 2 +
        2 * S * (Real.sqrt n * (M * (m : ℝ) * A * E))) := by positivity
    linarith
  have hη0 : 0 ≤ η := by unfold η localAdaptiveStep; positivity
  have hη_le : η ≤ 2 / S_safe := by
    unfold η localAdaptiveStep
    exact div_le_div_of_nonneg_right (by norm_num) hS_safe.le
  obtain ⟨_, hstep⟩ := mlp_safe_step_objective_descent net X y η lam
    hn hlam.le hA hL hM hE hS hS_safe hη0 hη_le hW hσ hLip hX hinit t
  rwa [adaptive_step_progress_eq (batchGrad net X y lam (u t)) S_safe (ne_of_gt hS_safe)] at hstep

/-- **Telescoping Cumulative Gradient-Norm Bound**: along the adaptive-step trajectory,
`∑_{t < T} ‖batchGrad(u_t)‖² ≤ 2 * S_safe * (L(0) - L(u_T)) ≤ S_safe * S² / n`. -/
theorem mlp_adaptive_step_cumulative_grad_sq_le (net : SmoothTwoLayerMLP d m)
    (X : Fin n → Fin d → ℝ) (y : Parameters n) (lam : ℝ) {A L M E S : ℝ}
    (hn : 0 < n) (hlam : 0 < lam)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hM : 0 ≤ M) (hE : 0 ≤ E) (hS : 0 ≤ S)
    (hW : ∀ i, |net.W₂ 0 i| ≤ A) (hσ : ∀ v, |deriv net.σ v| ≤ L)
    (hLip : ∀ a b, |deriv net.σ a - deriv net.σ b| ≤ M * |a - b|)
    (hX : ∀ r, inputEnergy (X r) ≤ E)
    (hinit : ‖initialOutput net X - y‖ ≤ S) (T : ℕ) :
    (∑ t ∈ Finset.range T,
        ‖batchGrad net X y lam (nonlinearBatchTrajectory net X y
          (localAdaptiveStep (mlpLocalSharpness m n lam A L M E S)) lam t)‖ ^ 2) ≤
      2 * mlpLocalSharpness m n lam A L M E S *
        (batchRegularizedObjective net X y lam 0 -
          batchRegularizedObjective net X y lam (nonlinearBatchTrajectory net X y
            (localAdaptiveStep (mlpLocalSharpness m n lam A L M E S)) lam T)) ∧
    (∑ t ∈ Finset.range T,
        ‖batchGrad net X y lam (nonlinearBatchTrajectory net X y
          (localAdaptiveStep (mlpLocalSharpness m n lam A L M E S)) lam t)‖ ^ 2) ≤
      mlpLocalSharpness m n lam A L M E S * S ^ 2 / (n : ℝ) := by
  let S_safe := mlpLocalSharpness m n lam A L M E S
  let η := localAdaptiveStep S_safe
  let u := nonlinearBatchTrajectory net X y η lam
  have hS_safe : 0 < S_safe := by
    unfold S_safe mlpLocalSharpness mlpOutputCurv
    have hnn : 0 ≤ (n : ℝ)⁻¹ * (mlpOutputLip m n A L E ^ 2 +
        2 * S * (Real.sqrt n * (M * (m : ℝ) * A * E))) := by positivity
    linarith
  have h2S : 0 < 2 * S_safe := by positivity
  have htele : (∑ t ∈ Finset.range T, ‖batchGrad net X y lam (u t)‖ ^ 2) ≤
      2 * S_safe * (batchRegularizedObjective net X y lam 0 -
        batchRegularizedObjective net X y lam (u T)) := by
    induction T with
    | zero =>
      have hu0 : u 0 = 0 := rfl
      rw [Finset.sum_range_zero, hu0, sub_self, mul_zero]
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hdrop := mlp_adaptive_trajectory_step_drop net X y lam
        hn hlam hA hL hM hE hS hW hσ hLip hX hinit k
      have hstep_sq : ‖batchGrad net X y lam (u k)‖ ^ 2 ≤
          2 * S_safe * (batchRegularizedObjective net X y lam (u k) -
            batchRegularizedObjective net X y lam (u (k + 1))) := by
        have h1 : ‖batchGrad net X y lam (u k)‖ ^ 2 / (2 * S_safe) ≤
            batchRegularizedObjective net X y lam (u k) -
              batchRegularizedObjective net X y lam (u (k + 1)) := by linarith
        have h2 := (div_le_iff₀ h2S).mp h1
        linarith
      linarith
  refine ⟨htele, ?_⟩
  have hnonneg : 0 ≤ batchRegularizedObjective net X y lam (u T) :=
    batchRegularizedObjective_nonneg net X y lam (u T) hlam.le
  have h0_le := batchRegularizedObjective_zero_le net X y lam hS hinit
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  calc
    (∑ t ∈ Finset.range T, ‖batchGrad net X y lam (u t)‖ ^ 2)
      ≤ 2 * S_safe * (batchRegularizedObjective net X y lam 0 -
          batchRegularizedObjective net X y lam (u T)) := htele
    _ ≤ 2 * S_safe * (S ^ 2 / (2 * (n : ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ h2S.le
      linarith
    _ = S_safe * S ^ 2 / (n : ℝ) := by
      field_simp [ne_of_gt hn0]

/-- **Sublinear Stationarity / Minimum Gradient-Norm Rate**:
Over any positive horizon `T > 0`, the adaptive-step nonlinear trajectory visits at least one
iterate `t < T` with squared gradient norm at most `(S_safe * S²) / (T * n)`. -/
theorem mlp_adaptive_step_min_grad_norm (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (y : Parameters n) (lam : ℝ) {A L M E S : ℝ}
    (hn : 0 < n) (hlam : 0 < lam)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hM : 0 ≤ M) (hE : 0 ≤ E) (hS : 0 ≤ S)
    (hW : ∀ i, |net.W₂ 0 i| ≤ A) (hσ : ∀ v, |deriv net.σ v| ≤ L)
    (hLip : ∀ a b, |deriv net.σ a - deriv net.σ b| ≤ M * |a - b|)
    (hX : ∀ r, inputEnergy (X r) ≤ E)
    (hinit : ‖initialOutput net X - y‖ ≤ S) (T : ℕ) (hT : 0 < T) :
    ∃ t < T,
      ‖batchGrad net X y lam (nonlinearBatchTrajectory net X y
        (localAdaptiveStep (mlpLocalSharpness m n lam A L M E S)) lam t)‖ ^ 2 ≤
        (mlpLocalSharpness m n lam A L M E S * S ^ 2) / ((T : ℝ) * (n : ℝ)) := by
  let S_safe := mlpLocalSharpness m n lam A L M E S
  let η := localAdaptiveStep S_safe
  let u := nonlinearBatchTrajectory net X y η lam
  have hT0 : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨_, hsum⟩ := mlp_adaptive_step_cumulative_grad_sq_le net X y lam
    hn hlam hA hL hM hE hS hW hσ hLip hX hinit T
  by_contra! hgt
  have hlow : (T : ℝ) * ((S_safe * S ^ 2) / ((T : ℝ) * (n : ℝ))) <
      ∑ t ∈ Finset.range T, ‖batchGrad net X y lam (u t)‖ ^ 2 := by
    calc
      (T : ℝ) * ((S_safe * S ^ 2) / ((T : ℝ) * (n : ℝ)))
        = ∑ _t ∈ Finset.range T, ((S_safe * S ^ 2) / ((T : ℝ) * (n : ℝ))) := by simp
      _ < ∑ t ∈ Finset.range T, ‖batchGrad net X y lam (u t)‖ ^ 2 := by
        apply Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (ne_of_gt hT))
        intro t ht
        exact hgt t (Finset.mem_range.mp ht)
  have heq : (T : ℝ) * ((S_safe * S ^ 2) / ((T : ℝ) * (n : ℝ))) =
      S_safe * S ^ 2 / (n : ℝ) := by
    field_simp [ne_of_gt hT0, ne_of_gt hn0]
  linarith

/-! ## 7. First-Class `Problems.TheoremFamily` Records -/

/-- Setup record for safe-step coercive and adaptive-stationarity MLP training bounds. -/
structure MLPSafeStepInstance (d m n : ℕ) where
  net : SmoothTwoLayerMLP d m
  X : Fin n → Fin d → ℝ
  y : Parameters n
  η : ℝ
  lam : ℝ
  A : ℝ
  L : ℝ
  M : ℝ
  E : ℝ
  S : ℝ
  T : ℕ

/-- Admissible region for safe-step coercive MLP training. -/
def mlpSafeStepRegion (d m n : ℕ) : Set (MLPSafeStepInstance d m n) :=
  {s | 0 < n ∧ 0 < s.lam ∧
    0 ≤ s.A ∧ 0 ≤ s.L ∧ 0 ≤ s.M ∧ 0 ≤ s.E ∧ 0 ≤ s.S ∧
    0 ≤ s.η ∧ s.η ≤ 2 / mlpLocalSharpness m n s.lam s.A s.L s.M s.E s.S ∧
    (∀ i, |s.net.W₂ 0 i| ≤ s.A) ∧
    (∀ v, |deriv s.net.σ v| ≤ s.L) ∧
    (∀ a b, |deriv s.net.σ a - deriv s.net.σ b| ≤ s.M * |a - b|) ∧
    (∀ r, inputEnergy (s.X r) ≤ s.E) ∧
    ‖initialOutput s.net s.X - s.y‖ ≤ s.S}

/-- First-class `TheoremFamily` packaging `mlp_safe_step_coercive_trajectory`. -/
def mlpSafeStepCoerciveFamily (d m n : ℕ) : TheoremFamily (MLPSafeStepInstance d m n) where
  region := mlpSafeStepRegion d m n
  conclusion := fun s =>
    batchRegularizedObjective s.net s.X s.y s.lam
        (nonlinearBatchTrajectory s.net s.X s.y s.η s.lam (s.T + 1)) ≤
      batchRegularizedObjective s.net s.X s.y s.lam
        (nonlinearBatchTrajectory s.net s.X s.y s.η s.lam s.T) ∧
    ‖batchOutput s.net s.X (nonlinearBatchTrajectory s.net s.X s.y s.η s.lam s.T) - s.y‖ ≤ s.S ∧
    ‖nonlinearBatchTrajectory s.net s.X s.y s.η s.lam s.T‖ ≤ s.S / Real.sqrt (n * s.lam)
  family := .optimization
  signature := {
    observable := .trajectorySharpness
    operator := .valueBound
    quantifier := .deterministic
    modality := .upper
  }
  proved := fun s hs => by
    rcases hs with ⟨hn, hlam, hA, hL, hM, hE, hS, hη0, hη_le, hW, hσ, hLip, hX, hinit⟩
    obtain ⟨h1, _, h3, h4, _⟩ := mlp_safe_step_coercive_trajectory s.net s.X s.y s.η s.lam
      hn hlam hA hL hM hE hS hη0 hη_le hW hσ hLip hX hinit s.T
    exact ⟨h1, h3, h4⟩

/-- First-class `TheoremFamily` packaging `mlp_adaptive_step_min_grad_norm` (`O(1/T)` stationarity). -/
def mlpAdaptiveMinGradFamily (d m n : ℕ) : TheoremFamily (MLPSafeStepInstance d m n) where
  region := {s | s ∈ mlpSafeStepRegion d m n ∧ 0 < s.T}
  conclusion := fun s =>
    ∃ t < s.T,
      ‖batchGrad s.net s.X s.y s.lam (nonlinearBatchTrajectory s.net s.X s.y
        (localAdaptiveStep (mlpLocalSharpness m n s.lam s.A s.L s.M s.E s.S)) s.lam t)‖ ^ 2 ≤
        (mlpLocalSharpness m n s.lam s.A s.L s.M s.E s.S * s.S ^ 2) / ((s.T : ℝ) * (n : ℝ))
  family := .optimization
  signature := {
    observable := .optimization
    operator := .valueBound
    quantifier := .existential
    modality := .upper
  }
  proved := fun s hs => by
    rcases hs with ⟨⟨hn, hlam, hA, hL, hM, hE, hS, _, _, hW, hσ, hLip, hX, hinit⟩, hT⟩
    exact mlp_adaptive_step_min_grad_norm s.net s.X s.y s.lam
      hn hlam hA hL hM hE hS hW hσ hLip hX hinit s.T hT

end OpenTheory.Theorems.Optimization.MLPLocalSharpness
