import Theorems.Optimization.MLPLocalSharpness
import Theorems.Optimization.MLPBatchTrajectory
import Theorems.Representation.MultiStepSpectralBias
import Theorems.Representation.FeatureStep
import Objects.Setup
import Objects.Derived
import Assumptions.Joint
import Assumptions.Learner.Optimizer
import Problems.Taxonomy
import Problems.Guarantees
import Problems.Dominance

/-! # Polyak–Łojasiewicz (PL) Global Convergence to Zero Training Loss & Feature-Learning Acceleration

Layer 5 (`Theorems.Optimization.JointPLConvergence`) grounds nonlinear two-layer MLP global
geometric convergence under the Polyak–Łojasiewicz (PL) condition directly onto the Stage 2/3 spine:
1. **Unregularized Empirical MSE, Exact Gradient & `Assumptions.Joint.EmpLossPL` Grounding**
   (`hasGradientAt_unregMSE`, `jacobian_coercive_implies_pl`, `jacobian_coercive_implies_empLossPL`):
   proves the exact Fréchet gradient of `unregMSE` via `hasGradientAt_displaced_forward_zero`,
   derives the PL inequality `2 * (σ_min² / n) * unregMSE ≤ ‖unregGrad‖²` from local Jacobian
   coercivity, and lifts global Jacobian coercivity directly into `Assumptions.Joint.EmpLossPL` on
   any `Objects.BatchSetup` with half-squared loss;
2. **Frozen-Readout (`HasFrozenMask`) vs. Joint Two-Layer PL Constant**
   (`joint_two_layer_pl_inequality`, `joint_jacobian_coercive_implies_pl`):
   contrasts frozen-readout first-layer training (`HasFrozenMask (firstLayerOnlyMask d m)`) having
   PL constant `σ₁² / n` against joint `(W₁, W₂)` training achieving the strictly larger PL
   constant `(σ₁² + σ₂²) / n`;
3. **Nonlinear MLP Global Geometric Convergence to Zero Training Loss**
   (`mlp_unreg_adaptive_pl_step`, `mlp_global_geometric_convergence_to_zero_loss`,
   `mlp_global_residual_sq_geometric_decay`):
   proves bootstrap-inductive geometric decay `unregMSE(u_T) ≤ (1 - (σ_min² / n) / S_safe)^T * L₀`
   for all `T : ℕ` along `nonlinearBatchTrajectory`;
4. **`μP` Feature-Learning & Joint-Training Acceleration on `Objects.PairedSetup`**
   (`paired_feature_learning_pl_acceleration`, `paired_joint_vs_single_layer_pl_acceleration`,
   `spectral_amplification_strict_pl_acceleration`):
   connects `Theorems.Representation.MultiStepSpectralBias` directly to strictly faster PL
   contraction factors on `Objects.PairedSetup`;
5. **First-Class `Problems.TheoremFamily` Exports & Kernel-Checked `Problems.Dominates` Edges**.
-/

noncomputable section

open ContinuousLinearMap
open OpenTheory
open OpenTheory.Foundations.Optimization
open OpenTheory.Objects OpenTheory.Objects.Derived OpenTheory.Objects.Optimizer
open OpenTheory.Assumptions.Joint OpenTheory.Assumptions.Learner.Objective
open OpenTheory.Assumptions.Learner.Optimizer
open OpenTheory.Problems
open OpenTheory.Theorems.Generalization.MLPFixedDesign
open OpenTheory.Theorems.Landscape.MLPBatchBounds
open OpenTheory.Theorems.Optimization.MLPBatchTrajectory
open OpenTheory.Theorems.Optimization.LocalSharpnessDescent
open OpenTheory.Theorems.Optimization.MLPLocalSharpness
open OpenTheory.Theorems.Representation.MultiStepSpectralBias
open scoped BigOperators RealInnerProductSpace

namespace OpenTheory.Theorems.Optimization.JointPLConvergence

variable {d m n : ℕ}

/-! ## 1. Unregularized Nonlinear Empirical MSE, Exact Gradient & Local Sharpness -/

/-- Unregularized empirical half-MSE objective `batchRegularizedObjective net X y 0`. -/
def unregMSE (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (y : Parameters n) (u : Parameters (m * d)) : ℝ :=
  batchRegularizedObjective net X y 0 u

/-- Exact gradient `batchGrad net X y 0` of `unregMSE`. -/
def unregGrad (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (y : Parameters n) (u : Parameters (m * d)) : Parameters (m * d) :=
  batchGrad net X y 0 u

/-- Derived unregularized local sharpness `mlpLocalSharpness m n 0 A L M E R`. -/
def mlpUnregSharpness (m n : ℕ) (A L M E R : ℝ) : ℝ :=
  mlpLocalSharpness m n 0 A L M E R

theorem unregMSE_eq (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (y : Parameters n) (u : Parameters (m * d)) :
    unregMSE net X y u = (1 / (2 * (n : ℝ))) * ‖batchOutput net X u - y‖ ^ 2 := by
  unfold unregMSE batchRegularizedObjective
  ring

theorem unregMSE_nonneg (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (y : Parameters n) (u : Parameters (m * d)) :
    0 ≤ unregMSE net X y u := by
  rw [unregMSE_eq]
  positivity

@[simp]
theorem unregMSE_zero (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (y : Parameters n) :
    unregMSE net X y 0 = (1 / (2 * (n : ℝ))) * ‖initialOutput net X - y‖ ^ 2 := by
  unfold unregMSE
  exact batchRegularizedObjective_zero net X y 0

theorem norm_residual_sq_eq_two_mul_n_mul_unregMSE (net : SmoothTwoLayerMLP d m)
    (X : Fin n → Fin d → ℝ) (y : Parameters n) (u : Parameters (m * d)) (hn : 0 < n) :
    ‖batchOutput net X u - y‖ ^ 2 = 2 * (n : ℝ) * unregMSE net X y u := by
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hn)
  rw [unregMSE_eq]
  field_simp [hn0]

theorem unregGrad_eq (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (y : Parameters n) (u : Parameters (m * d)) :
    unregGrad net X y u =
      (n : ℝ)⁻¹ • (batchDesign net X u).adjoint (batchOutput net X u - y) := by
  unfold unregGrad batchGrad
  simp

theorem norm_unregGrad_eq (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (y : Parameters n) (u : Parameters (m * d)) :
    ‖unregGrad net X y u‖ =
      (n : ℝ)⁻¹ * ‖(batchDesign net X u).adjoint (batchOutput net X u - y)‖ := by
  rw [unregGrad_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]

/-- Exact Hilbert-space Fréchet gradient of `u ↦ (atDisplacement net (unflatten u)).forward x`
at any parameter displacement `u : Parameters (m * d)`. -/
theorem hasGradientAt_displaced_forward (net : SmoothTwoLayerMLP d m) (x : Fin d → ℝ)
    (u : Parameters (m * d)) :
    HasGradientAt (fun v : Parameters (m * d) => (atDisplacement net (unflatten v)).forward x)
      (features (atDisplacement net (unflatten u)) x) u := by
  have h0 : HasFDerivAt
      (fun Δ : Parameters (m * d) =>
        (atDisplacement (atDisplacement net (unflatten u))
          (Matrix.of fun i j => Δ (finProdFinEquiv (i, j)))).forward x)
      (InnerProductSpace.toDual ℝ (Parameters (m * d))
        (features (atDisplacement net (unflatten u)) x)) 0 :=
    hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_displaced_forward_zero
      (atDisplacement net (unflatten u)) x)
  have hsub : HasFDerivAt (fun v : Parameters (m * d) => v - u)
      (ContinuousLinearMap.id ℝ (Parameters (m * d))) u :=
    (hasFDerivAt_id u).sub_const u
  have hcomp := HasFDerivAt.comp (f := fun v : Parameters (m * d) => v - u) u
    (by simpa only [sub_self] using h0) hsub
  rw [hasGradientAt_iff_hasFDerivAt]
  have hfun : (fun v : Parameters (m * d) => (atDisplacement net (unflatten v)).forward x) =
      (fun Δ : Parameters (m * d) =>
        (atDisplacement (atDisplacement net (unflatten u))
          (Matrix.of fun i j => Δ (finProdFinEquiv (i, j)))).forward x) ∘
        (fun v => v - u) := by
    funext v
    dsimp only [Function.comp_def]
    have hmat : Matrix.of (fun i j => (v - u) (finProdFinEquiv (i, j))) =
        unflatten (v - u) := rfl
    rw [hmat, show unflatten (v - u) = unflatten v - unflatten u from rfl,
      atDisplacement_add, add_sub_cancel]
  rw [hfun]
  simpa using hcomp

/-- **Exact Fréchet Gradient of `unregMSE` (`hasGradientAt_unregMSE`)**:
`HasGradientAt (unregMSE net X y) (unregGrad net X y u) u` at every `u : Parameters (m * d)`. -/
theorem hasGradientAt_unregMSE (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (y : Parameters n) (u : Parameters (m * d)) :
    HasGradientAt (unregMSE net X y) (unregGrad net X y u) u := by
  have hfun : unregMSE net X y =
      fun v => (n : ℝ)⁻¹ * ∑ r : Fin n,
        (1 / 2 : ℝ) * ((atDisplacement net (unflatten v)).forward (X r) - y r) ^ 2 := by
    funext v
    rw [unregMSE_eq, parameters_norm_sq, ← Finset.mul_sum]
    have hpt : ∀ r : Fin n, ((batchOutput net X v - y) r) ^ 2 =
        ((atDisplacement net (unflatten v)).forward (X r) - y r) ^ 2 := fun _ => rfl
    simp_rw [hpt]
    ring
  rw [hfun, hasGradientAt_iff_hasFDerivAt]
  have hterm : ∀ r : Fin n,
      HasFDerivAt
        (fun v : Parameters (m * d) =>
          (1 / 2 : ℝ) * ((atDisplacement net (unflatten v)).forward (X r) - y r) ^ 2)
        ((batchOutput net X u r - y r) •
          InnerProductSpace.toDual ℝ (Parameters (m * d))
            (features (atDisplacement net (unflatten u)) (X r))) u := by
    intro r
    have hf : HasFDerivAt
        (fun v : Parameters (m * d) => (atDisplacement net (unflatten v)).forward (X r) - y r)
        (InnerProductSpace.toDual ℝ (Parameters (m * d))
          (features (atDisplacement net (unflatten u)) (X r))) u :=
      (hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_displaced_forward net (X r) u)).sub_const (y r)
    have hsq : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * t ^ 2)
        ((atDisplacement net (unflatten u)).forward (X r) - y r)
        ((atDisplacement net (unflatten u)).forward (X r) - y r) := by
      have hp := (hasDerivAt_pow 2 ((atDisplacement net (unflatten u)).forward (X r) - y r)).const_mul (1 / 2 : ℝ)
      convert hp using 1
      ring
    have hcomp := hsq.comp_hasFDerivAt u hf
    exact hcomp
  have hsum := (HasFDerivAt.fun_sum (u := Finset.univ) fun r _ => hterm r).const_mul (n : ℝ)⁻¹
  have hmap :
      ((n : ℝ)⁻¹ • ∑ r : Fin n,
        (batchOutput net X u r - y r) •
          InnerProductSpace.toDual ℝ (Parameters (m * d))
            (features (atDisplacement net (unflatten u)) (X r))) =
      InnerProductSpace.toDual ℝ (Parameters (m * d)) (unregGrad net X y u) := by
    ext v
    simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply]
    rw [unregGrad_eq, inner_smul_left, adjoint_inner_left]
    simp only [RCLike.conj_to_real]
    congr 1
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    change (batchOutput net X u r - y r) *
        ⟪features (atDisplacement net (unflatten u)) (X r), v⟫ =
      ⟪(batchOutput net X u - y) r, batchDesign net X u v r⟫
    rw [Real.inner_apply]
    have hdes : batchDesign net X u v r =
        ⟪features (atDisplacement net (unflatten u)) (X r), v⟫ := rfl
    rw [hdes]
    rfl
  rw [hmap] at hsum
  exact hsum

/-- Strict positivity of `mlpLocalSharpness m n 0 A L M E R` on any nondegenerate smooth MLP. -/
theorem mlpUnregSharpness_pos_of_net (net : SmoothTwoLayerMLP d m) {A L M E R : ℝ}
    (hm : 0 < m) (hn : 0 < n) (hA : 0 < A) (hL : 0 < L)
    (hM : 0 ≤ M) (hE : 0 < E) (hR : 0 ≤ R) :
    0 < mlpLocalSharpness m n 0 A L M E R := by
  have _ := net
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hLip_pos : 0 < mlpOutputLip m n A L E := by
    unfold mlpOutputLip
    have hsqn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn0
    have hsqE : 0 < Real.sqrt E := Real.sqrt_pos.mpr hE
    positivity
  have hcurv_nonneg : 0 ≤ mlpOutputCurv m n A M E := by
    unfold mlpOutputCurv
    positivity
  unfold mlpLocalSharpness
  have hinner_pos : 0 < mlpOutputLip m n A L E ^ 2 + 2 * R * mlpOutputCurv m n A M E := by
    have hsq : 0 < mlpOutputLip m n A L E ^ 2 := sq_pos_of_pos hLip_pos
    have hrem : 0 ≤ 2 * R * mlpOutputCurv m n A M E := by positivity
    linarith
  have hprod : 0 < (n : ℝ)⁻¹ * (mlpOutputLip m n A L E ^ 2 + 2 * R * mlpOutputCurv m n A M E) :=
    mul_pos (inv_pos.mpr hn0) hinner_pos
  linarith

/-- Unregularized second-order Taylor upper bound (`lam = 0`). -/
theorem mlp_unreg_quadratic_upper_bound (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (y : Parameters n) (u Δ : Parameters (m * d)) {A L M E R : ℝ}
    (hn : 0 < n) (hA : 0 ≤ A) (hL : 0 ≤ L) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hW : ∀ i, |net.W₂ 0 i| ≤ A) (hσ : ∀ v, |deriv net.σ v| ≤ L)
    (hLip : ∀ a b, |deriv net.σ a - deriv net.σ b| ≤ M * |a - b|)
    (hX : ∀ r, inputEnergy (X r) ≤ E)
    (hres : ‖batchOutput net X u - y‖ ≤ R) :
    unregMSE net X y (u + Δ) ≤
      unregMSE net X y u +
        ⟪unregGrad net X y u, Δ⟫ +
        (mlpLocalSharpness m n 0 A L M E R / 2) * ‖Δ‖ ^ 2 :=
  mlp_objective_quadratic_upper_bound net X y 0 u Δ hn hA hL hM hE hW hσ hLip hX hres

/-- Unregularized nonlinear step descent (`lam = 0`). -/
theorem mlp_unreg_step_descent (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (y : Parameters n) (η : ℝ) (u : Parameters (m * d)) {A L M E R : ℝ}
    (hn : 0 < n) (hA : 0 ≤ A) (hL : 0 ≤ L) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hW : ∀ i, |net.W₂ 0 i| ≤ A) (hσ : ∀ v, |deriv net.σ v| ≤ L)
    (hLip : ∀ a b, |deriv net.σ a - deriv net.σ b| ≤ M * |a - b|)
    (hX : ∀ r, inputEnergy (X r) ≤ E)
    (hres : ‖batchOutput net X u - y‖ ≤ R) :
    unregMSE net X y (nonlinearBatchStep net X y η 0 u) ≤
      unregMSE net X y u -
        quadStepProgress η (mlpLocalSharpness m n 0 A L M E R) (unregGrad net X y u) :=
  mlp_local_sharpness_step_descent net X y η 0 u hn hA hL hM hE hW hσ hLip hX hres

/-! ## 2. From Jacobian Coercivity to `Assumptions.Joint.EmpLossPL` & Joint Two-Layer PL -/

/-- **From Minimum Jacobian Singular Value to the PL Inequality (`jacobian_coercive_implies_pl`)**. -/
theorem jacobian_coercive_implies_pl (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (y : Parameters n) (u : Parameters (m * d)) {σ_min : ℝ}
    (hn : 0 < n) (hσ_min : 0 ≤ σ_min)
    (hcoercive : σ_min * ‖batchOutput net X u - y‖ ≤
      ‖(batchDesign net X u).adjoint (batchOutput net X u - y)‖) :
    2 * (σ_min ^ 2 / (n : ℝ)) * unregMSE net X y u ≤ ‖unregGrad net X y u‖ ^ 2 := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hne_n : (n : ℝ) ≠ 0 := ne_of_gt hn0
  let r_u := batchOutput net X u - y
  have hgrad_norm : (n : ℝ)⁻¹ * (σ_min * ‖r_u‖) ≤ ‖unregGrad net X y u‖ := by
    rw [norm_unregGrad_eq]
    exact mul_le_mul_of_nonneg_left hcoercive (inv_nonneg.mpr hn0.le)
  have hnonneg : 0 ≤ (n : ℝ)⁻¹ * (σ_min * ‖r_u‖) := by positivity
  have hsq : ((n : ℝ)⁻¹ * (σ_min * ‖r_u‖)) ^ 2 ≤ ‖unregGrad net X y u‖ ^ 2 :=
    (sq_le_sq₀ hnonneg (norm_nonneg _)).mpr hgrad_norm
  have hid : ((n : ℝ)⁻¹ * (σ_min * ‖r_u‖)) ^ 2 =
      2 * (σ_min ^ 2 / (n : ℝ)) * unregMSE net X y u := by
    dsimp [r_u]
    rw [unregMSE_eq]
    field_simp [hne_n]
  linarith

/-- **Canonical Layer 3 Grounding (`jacobian_coercive_implies_empLossPL`)**:
on ANY `Objects.BatchSetup (Fin d → ℝ) ℝ ℝ (Parameters (m * d)) U n` whose model is the displaced
`SmoothTwoLayerMLP` and whose loss is half-squared error `((1 / 2) * (o - y)² : EReal)`,
global Jacobian coercivity `σ_min * ‖r_u‖ ≤ ‖J(u)ᵀ r_u‖` certifies
**`Assumptions.Joint.EmpLossPL (σ_min ^ 2 / n) s dat`** from first principles! -/
theorem jacobian_coercive_implies_empLossPL {U : Type*} [MeasurableSpace U]
    (s : BatchSetup (Fin d → ℝ) ℝ ℝ (Parameters (m * d)) U n)
    (net : SmoothTwoLayerMLP d m) (dat : Fin n → (Fin d → ℝ) × ℝ)
    (hmodel : ∀ u x, s.model u x = (atDisplacement net (unflatten u)).forward x)
    (hloss : ∀ o y, s.loss o y = (((1 / 2 : ℝ) * (o - y) ^ 2 : ℝ) : EReal))
    {σ_min : ℝ} (hn : 0 < n) (hσ_min : 0 ≤ σ_min)
    (hcoercive : ∀ u : Parameters (m * d),
      σ_min * ‖batchOutput net (fun i => (dat i).1) u -
          (WithLp.toLp 2 fun i => (dat i).2)‖ ≤
        ‖(batchDesign net (fun i => (dat i).1) u).adjoint
          (batchOutput net (fun i => (dat i).1) u - (WithLp.toLp 2 fun i => (dat i).2))‖) :
    EmpLossPL (σ_min ^ 2 / (n : ℝ)) s dat := by
  let X : Fin n → Fin d → ℝ := fun i => (dat i).1
  let y : Parameters n := WithLp.toLp 2 fun i => (dat i).2
  have hobj_eq : objReal (empObj s dat) = unregMSE net X y := by
    funext u
    rw [objReal_empObj]
    unfold realEmpRisk StatLean.StatisticalLearning.empRisk pointLossReal pointLoss
    rw [unregMSE_eq, parameters_norm_sq]
    have hpt : ∀ i : Fin n,
        (s.loss (s.model u (dat i).1) (dat i).2).toReal =
          (1 / 2 : ℝ) * ((batchOutput net X u - y) i) ^ 2 := fun i => by
      rw [hloss, hmodel, EReal.toReal_coe]
      rfl
    rw [Finset.sum_congr rfl fun i _ => hpt i, ← Finset.mul_sum]
    ring
  refine ⟨fun u => ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩, ?_, ?_, ?_⟩
  · rw [hobj_eq]
    intro u
    exact (hasGradientAt_unregMSE net X y u).differentiableAt
  · rw [hobj_eq]
    exact ⟨0, by rintro _ ⟨u, rfl⟩; exact unregMSE_nonneg net X y u⟩
  · intro u
    rw [hobj_eq, (hasGradientAt_unregMSE net X y u).gradient]
    have hinf_nn : 0 ≤ sInf (Set.range (unregMSE net X y)) :=
      le_csInf ⟨unregMSE net X y 0, 0, rfl⟩ (by rintro _ ⟨v, rfl⟩; exact unregMSE_nonneg net X y v)
    have hmu_nn : 0 ≤ 2 * (σ_min ^ 2 / (n : ℝ)) := by positivity
    have hle : 2 * (σ_min ^ 2 / (n : ℝ)) *
        (unregMSE net X y u - sInf (Set.range (unregMSE net X y))) ≤
        2 * (σ_min ^ 2 / (n : ℝ)) * unregMSE net X y u :=
      mul_le_mul_of_nonneg_left (by linarith) hmu_nn
    exact hle.trans (jacobian_coercive_implies_pl net X y u hn hσ_min (hcoercive u))

/-- **Joint Two-Layer `(W₁, W₂)` Polyak–Łojasiewicz Inequality (`joint_two_layer_pl_inequality`)**:
combining hidden Jacobian coercivity `σ₁` and readout feature coercivity `σ₂` yields the strictly
stronger combined PL constant `(σ₁² + σ₂²) / n`. -/
theorem joint_two_layer_pl_inequality
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (y : Parameters n) (u : Parameters (m * d))
    (adj₁ : Parameters n → E₁) (adj₂ : Parameters n → E₂)
    {σ₁ σ₂ : ℝ} (hn : 0 < n) (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂)
    (hcoercive₁ : σ₁ * ‖batchOutput net X u - y‖ ≤ ‖adj₁ (batchOutput net X u - y)‖)
    (hcoercive₂ : σ₂ * ‖batchOutput net X u - y‖ ≤ ‖adj₂ (batchOutput net X u - y)‖) :
    2 * ((σ₁ ^ 2 + σ₂ ^ 2) / (n : ℝ)) * unregMSE net X y u ≤
      ‖(n : ℝ)⁻¹ • adj₁ (batchOutput net X u - y)‖ ^ 2 +
        ‖(n : ℝ)⁻¹ • adj₂ (batchOutput net X u - y)‖ ^ 2 := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hne_n : (n : ℝ) ≠ 0 := ne_of_gt hn0
  have hn_inv : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr hn0.le
  set r_u := batchOutput net X u - y
  have hg₁ : (n : ℝ)⁻¹ * (σ₁ * ‖r_u‖) ≤ ‖(n : ℝ)⁻¹ • adj₁ r_u‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hn_inv]
    exact mul_le_mul_of_nonneg_left hcoercive₁ hn_inv
  have hg₂ : (n : ℝ)⁻¹ * (σ₂ * ‖r_u‖) ≤ ‖(n : ℝ)⁻¹ • adj₂ r_u‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hn_inv]
    exact mul_le_mul_of_nonneg_left hcoercive₂ hn_inv
  have hsq₁ : ((n : ℝ)⁻¹ * (σ₁ * ‖r_u‖)) ^ 2 ≤ ‖(n : ℝ)⁻¹ • adj₁ r_u‖ ^ 2 :=
    (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr hg₁
  have hsq₂ : ((n : ℝ)⁻¹ * (σ₂ * ‖r_u‖)) ^ 2 ≤ ‖(n : ℝ)⁻¹ • adj₂ r_u‖ ^ 2 :=
    (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr hg₂
  have hid : ((n : ℝ)⁻¹ * (σ₁ * ‖r_u‖)) ^ 2 + ((n : ℝ)⁻¹ * (σ₂ * ‖r_u‖)) ^ 2 =
      2 * ((σ₁ ^ 2 + σ₂ ^ 2) / (n : ℝ)) * unregMSE net X y u := by
    dsimp [r_u]
    rw [unregMSE_eq]
    field_simp [hne_n]
  linarith

/-- Specialization of `joint_two_layer_pl_inequality` where the hidden layer uses `batchDesign`
(matching `unregGrad`) and the readout layer uses `Φ_adj`. -/
theorem joint_jacobian_coercive_implies_pl
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (y : Parameters n) (u : Parameters (m * d))
    (Φ_adj : Parameters n → E₂)
    {σ₁ σ₂ : ℝ} (hn : 0 < n) (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂)
    (hcoercive₁ : σ₁ * ‖batchOutput net X u - y‖ ≤
      ‖(batchDesign net X u).adjoint (batchOutput net X u - y)‖)
    (hcoercive₂ : σ₂ * ‖batchOutput net X u - y‖ ≤
      ‖Φ_adj (batchOutput net X u - y)‖) :
    2 * ((σ₁ ^ 2 + σ₂ ^ 2) / (n : ℝ)) * unregMSE net X y u ≤
      ‖unregGrad net X y u‖ ^ 2 + ‖(n : ℝ)⁻¹ • Φ_adj (batchOutput net X u - y)‖ ^ 2 := by
  have h := joint_two_layer_pl_inequality net X y u
    (batchDesign net X u).adjoint Φ_adj hn hσ₁ hσ₂ hcoercive₁ hcoercive₂
  rwa [← unregGrad_eq] at h

/-! ## 3. Nonlinear MLP Global Geometric Convergence to Zero Training Loss -/

/-- One-step unregularized adaptive PL contraction (`mlp_unreg_adaptive_pl_step`). -/
theorem mlp_unreg_adaptive_pl_step (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (y : Parameters n) (u : Parameters (m * d)) {A L M E S σ_min : ℝ}
    (hn : 0 < n) (hA : 0 ≤ A) (hL : 0 ≤ L) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hS_safe : 0 < mlpLocalSharpness m n 0 A L M E S)
    (hW : ∀ i, |net.W₂ 0 i| ≤ A) (hσ : ∀ v, |deriv net.σ v| ≤ L)
    (hLip : ∀ a b, |deriv net.σ a - deriv net.σ b| ≤ M * |a - b|)
    (hX : ∀ r, inputEnergy (X r) ≤ E)
    (hres : ‖batchOutput net X u - y‖ ≤ S)
    (hσ_min : 0 ≤ σ_min)
    (hcoercive : σ_min * ‖batchOutput net X u - y‖ ≤
      ‖(batchDesign net X u).adjoint (batchOutput net X u - y)‖) :
    unregMSE net X y (nonlinearBatchStep net X y (1 / mlpLocalSharpness m n 0 A L M E S) 0 u) ≤
      (1 - (σ_min ^ 2 / (n : ℝ)) / mlpLocalSharpness m n 0 A L M E S) * unregMSE net X y u := by
  set S_safe := mlpLocalSharpness m n 0 A L M E S
  have hdesc := mlp_unreg_step_descent net X y (localAdaptiveStep S_safe) u
    hn hA hL hM hE hW hσ hLip hX hres
  rw [adaptive_step_progress_eq (unregGrad net X y u) S_safe (ne_of_gt hS_safe)] at hdesc
  have hPL := jacobian_coercive_implies_pl net X y u hn hσ_min hcoercive
  have hdiv : (2 * (σ_min ^ 2 / (n : ℝ)) * unregMSE net X y u) / (2 * S_safe) ≤
      ‖unregGrad net X y u‖ ^ 2 / (2 * S_safe) :=
    div_le_div_of_nonneg_right hPL (by positivity)
  have hsimp : (2 * (σ_min ^ 2 / (n : ℝ)) * unregMSE net X y u) / (2 * S_safe) =
      ((σ_min ^ 2 / (n : ℝ)) / S_safe) * unregMSE net X y u := by
    field_simp [ne_of_gt hS_safe]
  rw [hsimp] at hdiv
  change unregMSE net X y (nonlinearBatchStep net X y (localAdaptiveStep S_safe) 0 u) ≤
    (1 - (σ_min ^ 2 / (n : ℝ)) / S_safe) * unregMSE net X y u
  linarith

/-- **Nonlinear MLP Global Geometric Convergence to Zero Training Loss
(`mlp_global_geometric_convergence_to_zero_loss`)**. -/
theorem mlp_global_geometric_convergence_to_zero_loss
    (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (y : Parameters n) {A L M E S σ_min : ℝ}
    (hm : 0 < m) (hn : 0 < n)
    (hA : 0 < A) (hL : 0 < L) (hM : 0 ≤ M) (hE : 0 < E) (hS : 0 ≤ S)
    (hW : ∀ i, |net.W₂ 0 i| ≤ A) (hσ : ∀ v, |deriv net.σ v| ≤ L)
    (hLip : ∀ a b, |deriv net.σ a - deriv net.σ b| ≤ M * |a - b|)
    (hX : ∀ r, inputEnergy (X r) ≤ E)
    (hinit : ‖initialOutput net X - y‖ ≤ S)
    (hσ_min : 0 < σ_min)
    (hμ_le : σ_min ^ 2 / (n : ℝ) ≤ mlpLocalSharpness m n 0 A L M E S)
    (hcoercive : ∀ t,
      σ_min * ‖batchOutput net X
          (nonlinearBatchTrajectory net X y (1 / mlpLocalSharpness m n 0 A L M E S) 0 t) - y‖ ≤
        ‖(batchDesign net X
            (nonlinearBatchTrajectory net X y (1 / mlpLocalSharpness m n 0 A L M E S) 0 t)).adjoint
          (batchOutput net X
            (nonlinearBatchTrajectory net X y (1 / mlpLocalSharpness m n 0 A L M E S) 0 t) - y)‖)
    (T : ℕ) :
    unregMSE net X y
        (nonlinearBatchTrajectory net X y (1 / mlpLocalSharpness m n 0 A L M E S) 0 T) ≤
        (1 - (σ_min ^ 2 / (n : ℝ)) / mlpLocalSharpness m n 0 A L M E S) ^ T *
          unregMSE net X y 0 ∧
      ‖batchOutput net X
        (nonlinearBatchTrajectory net X y (1 / mlpLocalSharpness m n 0 A L M E S) 0 T) - y‖ ≤ S := by
  set S_safe := mlpLocalSharpness m n 0 A L M E S
  set u := nonlinearBatchTrajectory net X y (1 / S_safe) 0
  have hS_safe : 0 < S_safe := mlpUnregSharpness_pos_of_net net hm hn hA hL hM hE hS
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hμ_pos : 0 < σ_min ^ 2 / (n : ℝ) := div_pos (sq_pos_of_pos hσ_min) hn0
  have hq_nonneg : 0 ≤ 1 - (σ_min ^ 2 / (n : ℝ)) / S_safe := by
    have hdiv_le : (σ_min ^ 2 / (n : ℝ)) / S_safe ≤ 1 := (div_le_one hS_safe).mpr hμ_le
    linarith
  have hq_le_one : 1 - (σ_min ^ 2 / (n : ℝ)) / S_safe ≤ 1 := by
    have hdiv_pos : 0 < (σ_min ^ 2 / (n : ℝ)) / S_safe := div_pos hμ_pos hS_safe
    linarith
  induction T with
  | zero =>
    have hu0 : u 0 = 0 := rfl
    refine ⟨?_, ?_⟩
    · simp [hu0]
    · simpa [hu0] using hinit
  | succ t ih =>
    obtain ⟨hmse_t, hres_t⟩ := ih
    have hstep_eq : u (t + 1) = nonlinearBatchStep net X y (1 / S_safe) 0 (u t) := by
      simp only [u, nonlinearBatchTrajectory, Function.iterate_succ_apply']
    have hstep_pl := mlp_unreg_adaptive_pl_step net X y (u t)
      hn hA.le hL.le hM hE.le hS_safe hW hσ hLip hX hres_t hσ_min.le (hcoercive t)
    have hmse_succ : unregMSE net X y (u (t + 1)) ≤
        (1 - (σ_min ^ 2 / (n : ℝ)) / S_safe) ^ (t + 1) * unregMSE net X y 0 := by
      rw [hstep_eq]
      calc
        unregMSE net X y (nonlinearBatchStep net X y (1 / S_safe) 0 (u t))
          ≤ (1 - (σ_min ^ 2 / (n : ℝ)) / S_safe) * unregMSE net X y (u t) := hstep_pl
        _ ≤ (1 - (σ_min ^ 2 / (n : ℝ)) / S_safe) *
              ((1 - (σ_min ^ 2 / (n : ℝ)) / S_safe) ^ t * unregMSE net X y 0) :=
            mul_le_mul_of_nonneg_left hmse_t hq_nonneg
        _ = (1 - (σ_min ^ 2 / (n : ℝ)) / S_safe) ^ (t + 1) * unregMSE net X y 0 := by
            rw [pow_succ']; ring
    have hpow_le_one : (1 - (σ_min ^ 2 / (n : ℝ)) / S_safe) ^ (t + 1) ≤ 1 :=
      pow_le_one₀ hq_nonneg hq_le_one
    have h0_nonneg : 0 ≤ unregMSE net X y 0 := unregMSE_nonneg net X y 0
    have hdesc_zero : unregMSE net X y (u (t + 1)) ≤ unregMSE net X y 0 := by
      calc unregMSE net X y (u (t + 1))
          ≤ (1 - (σ_min ^ 2 / (n : ℝ)) / S_safe) ^ (t + 1) * unregMSE net X y 0 := hmse_succ
        _ ≤ 1 * unregMSE net X y 0 := mul_le_mul_of_nonneg_right hpow_le_one h0_nonneg
        _ = unregMSE net X y 0 := one_mul _
    have hres_succ : ‖batchOutput net X (u (t + 1)) - y‖ ≤ S :=
      regularized_loss_coercive_residual_le net X y 0 (u (t + 1))
        hn le_rfl hS hinit hdesc_zero
    exact ⟨hmse_succ, hres_succ⟩

/-- **Explicit Prediction Residual Geometric Decay (`mlp_global_residual_sq_geometric_decay`)**. -/
theorem mlp_global_residual_sq_geometric_decay
    (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (y : Parameters n) {A L M E S σ_min : ℝ}
    (hm : 0 < m) (hn : 0 < n)
    (hA : 0 < A) (hL : 0 < L) (hM : 0 ≤ M) (hE : 0 < E) (hS : 0 ≤ S)
    (hW : ∀ i, |net.W₂ 0 i| ≤ A) (hσ : ∀ v, |deriv net.σ v| ≤ L)
    (hLip : ∀ a b, |deriv net.σ a - deriv net.σ b| ≤ M * |a - b|)
    (hX : ∀ r, inputEnergy (X r) ≤ E)
    (hinit : ‖initialOutput net X - y‖ ≤ S)
    (hσ_min : 0 < σ_min)
    (hμ_le : σ_min ^ 2 / (n : ℝ) ≤ mlpLocalSharpness m n 0 A L M E S)
    (hcoercive : ∀ t,
      σ_min * ‖batchOutput net X
          (nonlinearBatchTrajectory net X y (1 / mlpLocalSharpness m n 0 A L M E S) 0 t) - y‖ ≤
        ‖(batchDesign net X
            (nonlinearBatchTrajectory net X y (1 / mlpLocalSharpness m n 0 A L M E S) 0 t)).adjoint
          (batchOutput net X
            (nonlinearBatchTrajectory net X y (1 / mlpLocalSharpness m n 0 A L M E S) 0 t) - y)‖)
    (T : ℕ) :
    ‖batchOutput net X
        (nonlinearBatchTrajectory net X y (1 / mlpLocalSharpness m n 0 A L M E S) 0 T) - y‖ ^ 2 ≤
      (1 - (σ_min ^ 2 / (n : ℝ)) / mlpLocalSharpness m n 0 A L M E S) ^ T *
        ‖initialOutput net X - y‖ ^ 2 := by
  set S_safe := mlpLocalSharpness m n 0 A L M E S
  set u := nonlinearBatchTrajectory net X y (1 / S_safe) 0
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨hmse_T, _⟩ := mlp_global_geometric_convergence_to_zero_loss
    net X y hm hn hA hL hM hE hS hW hσ hLip hX hinit hσ_min hμ_le hcoercive T
  rw [norm_residual_sq_eq_two_mul_n_mul_unregMSE net X y (u T) hn]
  have h0_eq : ‖initialOutput net X - y‖ ^ 2 = 2 * (n : ℝ) * unregMSE net X y 0 := by
    simpa using norm_residual_sq_eq_two_mul_n_mul_unregMSE net X y 0 hn
  rw [h0_eq]
  calc
    2 * (n : ℝ) * unregMSE net X y (u T)
      ≤ 2 * (n : ℝ) * ((1 - (σ_min ^ 2 / (n : ℝ)) / S_safe) ^ T * unregMSE net X y 0) :=
        mul_le_mul_of_nonneg_left hmse_T (by positivity)
    _ = (1 - (σ_min ^ 2 / (n : ℝ)) / S_safe) ^ T * (2 * (n : ℝ) * unregMSE net X y 0) := by ring

/-! ## 4. `μP` Feature-Learning & Joint Two-Layer Acceleration on `Objects.PairedSetup` -/

/-- **`Objects.PairedSetup` Acceleration (`paired_feature_learning_pl_acceleration`)**:
comparing a feature-learning setup (`paired.left`, effective singular value `σ_feat`) against a
frozen-kernel setup (`paired.right`, `σ₀ < σ_feat`) on the same `World` (`paired.same_world`),
the per-step PL contraction factor and every horizon `T ≥ 1` loss bound strictly improve. -/
theorem paired_feature_learning_pl_acceleration {X Y O Θ₁ U₁ T₁ D₁ Θ₂ U₂ T₂ D₂ : Type*}
    [Zero T₁] [Zero T₂] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U₁] [MeasurableSpace U₂] [MeasurableSpace D₁] [MeasurableSpace D₂]
    (paired : PairedSetup X Y O Θ₁ U₁ T₁ D₁ Θ₂ U₂ T₂ D₂)
    {σ₀ σ_feat S_safe L₀ : ℝ} {T : ℕ}
    (hσ₀ : 0 < σ₀) (hσ_lt : σ₀ < σ_feat)
    (hn : 0 < n) (hS_safe : 0 < S_safe)
    (hμ_le : σ_feat ^ 2 / (n : ℝ) ≤ S_safe)
    (hT : 1 ≤ T) (hL₀ : 0 < L₀) :
    paired.left.world.dataLaw = paired.right.world.dataLaw ∧
    1 - (σ_feat ^ 2 / (n : ℝ)) / S_safe < 1 - (σ₀ ^ 2 / (n : ℝ)) / S_safe ∧
    (1 - (σ_feat ^ 2 / (n : ℝ)) / S_safe) ^ T * L₀ <
      (1 - (σ₀ ^ 2 / (n : ℝ)) / S_safe) ^ T * L₀ := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq_lt : σ₀ ^ 2 < σ_feat ^ 2 := sq_lt_sq.mpr (by
    rw [abs_of_pos hσ₀, abs_of_pos (hσ₀.trans hσ_lt)]
    exact hσ_lt)
  have hdiv_S_lt : (σ₀ ^ 2 / (n : ℝ)) / S_safe < (σ_feat ^ 2 / (n : ℝ)) / S_safe :=
    div_lt_div_of_pos_right (div_lt_div_of_pos_right hsq_lt hn0) hS_safe
  have hrate_lt : 1 - (σ_feat ^ 2 / (n : ℝ)) / S_safe < 1 - (σ₀ ^ 2 / (n : ℝ)) / S_safe := by
    linarith
  have hrate_nonneg : 0 ≤ 1 - (σ_feat ^ 2 / (n : ℝ)) / S_safe := by
    have hle_one : (σ_feat ^ 2 / (n : ℝ)) / S_safe ≤ 1 := (div_le_one hS_safe).mpr hμ_le
    linarith
  have hpow_lt : (1 - (σ_feat ^ 2 / (n : ℝ)) / S_safe) ^ T <
      (1 - (σ₀ ^ 2 / (n : ℝ)) / S_safe) ^ T :=
    pow_lt_pow_left₀ hrate_lt hrate_nonneg (Nat.ne_of_gt hT)
  exact ⟨paired.same_dataLaw, hrate_lt, mul_lt_mul_of_pos_right hpow_lt hL₀⟩

/-- **Joint Two-Layer vs. Frozen-Readout (`HasFrozenMask`) PL Contraction Acceleration**:
comparing joint `(W₁, W₂)` training (PL constant `(σ₁² + σ₂²) / n`, `σ₂ > 0`) against a
frozen-readout optimizer (`HasFrozenMask (firstLayerOnlyMask d m)` with PL constant `σ₁² / n`)
yields a strictly smaller contraction factor and strictly faster multi-step geometric decay. -/
theorem joint_vs_frozenReadout_pl_acceleration {Z : Type*}
    {spec : OptimizerSpec} {hdisc : spec.update ≠ .gradientFlow}
    {cfg : UpdateConfig spec.update (Representation.twoLayerShapes d m)}
    [MeasurableSpace (spec.StateType (Representation.twoLayerShapes d m))]
    {A_frozen : DiscreteAlgorithm (Fin n → Z) (spec.StateType (Representation.twoLayerShapes d m))
      (TorchLean.TensorPack ℝ (Representation.twoLayerShapes d m))}
    (hmask : HasFrozenMask (Representation.firstLayerOnlyMask d m) spec hdisc cfg A_frozen)
    {σ₁ σ₂ S_safe L₀ : ℝ} {T : ℕ}
    (hσ₂ : 0 < σ₂) (hn : 0 < n) (hS_safe : 0 < S_safe)
    (hμ_le : (σ₁ ^ 2 + σ₂ ^ 2) / (n : ℝ) ≤ S_safe)
    (hT : 1 ≤ T) (hL₀ : 0 < L₀) :
    ((∀ ps' proj, spec.modifier ≠ .projection ps' proj) →
       ∀ (t : ℕ) (u : spec.StateType (Representation.twoLayerShapes d m))
         (g : TorchLean.TensorPack ℝ (Representation.twoLayerShapes d m)) (i : Fin m),
       Representation.unpackW2 (spec.activeStep (applyOneStep spec cfg t u g)).2 i =
         Representation.unpackW2 (spec.activeStep u).2 i) ∧
    1 - ((σ₁ ^ 2 + σ₂ ^ 2) / (n : ℝ)) / S_safe < 1 - (σ₁ ^ 2 / (n : ℝ)) / S_safe ∧
    (1 - ((σ₁ ^ 2 + σ₂ ^ 2) / (n : ℝ)) / S_safe) ^ T * L₀ <
      (1 - (σ₁ ^ 2 / (n : ℝ)) / S_safe) ^ T * L₀ := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq₂_pos : 0 < σ₂ ^ 2 := sq_pos_of_pos hσ₂
  have hdiv_S_lt : (σ₁ ^ 2 / (n : ℝ)) / S_safe < ((σ₁ ^ 2 + σ₂ ^ 2) / (n : ℝ)) / S_safe :=
    div_lt_div_of_pos_right (div_lt_div_of_pos_right (by linarith) hn0) hS_safe
  have hrate_lt :
      1 - ((σ₁ ^ 2 + σ₂ ^ 2) / (n : ℝ)) / S_safe < 1 - (σ₁ ^ 2 / (n : ℝ)) / S_safe := by linarith
  have hrate_nonneg : 0 ≤ 1 - ((σ₁ ^ 2 + σ₂ ^ 2) / (n : ℝ)) / S_safe := by
    have hle_one : ((σ₁ ^ 2 + σ₂ ^ 2) / (n : ℝ)) / S_safe ≤ 1 := (div_le_one hS_safe).mpr hμ_le
    linarith
  have hpow_lt : (1 - ((σ₁ ^ 2 + σ₂ ^ 2) / (n : ℝ)) / S_safe) ^ T <
      (1 - (σ₁ ^ 2 / (n : ℝ)) / S_safe) ^ T :=
    pow_lt_pow_left₀ hrate_lt hrate_nonneg (Nat.ne_of_gt hT)
  refine ⟨fun hnonproj t u g i => Representation.hasFrozenMask_preserves_readout hmask hnonproj t u g i,
    hrate_lt, mul_lt_mul_of_pos_right hpow_lt hL₀⟩

/-- **Connection to `MultiStepSpectralBias`: Spectral Mode Amplification Strictly Accelerates PL
Convergence (`spectral_amplification_strict_pl_acceleration`)**:
when `K ≥ 1` steps of discrete `μP` spectral bias (`modeAmpDisc η_feat sg.leading K σ₀`) under
`sg : SpectralGap` amplify the effective singular value from `σ₀ > 0` to `σ_feat`, the resulting
PL contraction factor strictly beats the frozen-kernel rate at every horizon `T ≥ 1`. -/
theorem spectral_amplification_strict_pl_acceleration (sg : SpectralGap)
    {η_feat σ₀ σ_feat S_safe L₀ : ℝ} {K T : ℕ}
    (hη_feat : 0 < η_feat) (hK : 1 ≤ K)
    (hσ₀ : 0 < σ₀) (hσ_amp : modeAmpDisc η_feat sg.leading K σ₀ ≤ σ_feat)
    (hn : 0 < n) (hS_safe : 0 < S_safe)
    (hμ_le : σ_feat ^ 2 / (n : ℝ) ≤ S_safe)
    (hT : 1 ≤ T) (hL₀ : 0 < L₀) :
    σ₀ < σ_feat ∧
    1 - (σ_feat ^ 2 / (n : ℝ)) / S_safe < 1 - (σ₀ ^ 2 / (n : ℝ)) / S_safe ∧
    (1 - (σ_feat ^ 2 / (n : ℝ)) / S_safe) ^ T * L₀ <
      (1 - (σ₀ ^ 2 / (n : ℝ)) / S_safe) ^ T * L₀ := by
  have hσ_lt : σ₀ < σ_feat :=
    (leadingModeDisc_step_and_strict_growth sg hη_feat hK hσ₀).2.trans_le hσ_amp
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq_lt : σ₀ ^ 2 < σ_feat ^ 2 := sq_lt_sq.mpr (by
    rw [abs_of_pos hσ₀, abs_of_pos (hσ₀.trans hσ_lt)]
    exact hσ_lt)
  have hdiv_S_lt : (σ₀ ^ 2 / (n : ℝ)) / S_safe < (σ_feat ^ 2 / (n : ℝ)) / S_safe :=
    div_lt_div_of_pos_right (div_lt_div_of_pos_right hsq_lt hn0) hS_safe
  have hrate_lt : 1 - (σ_feat ^ 2 / (n : ℝ)) / S_safe < 1 - (σ₀ ^ 2 / (n : ℝ)) / S_safe := by
    linarith
  have hrate_nonneg : 0 ≤ 1 - (σ_feat ^ 2 / (n : ℝ)) / S_safe := by
    have hle_one : (σ_feat ^ 2 / (n : ℝ)) / S_safe ≤ 1 := (div_le_one hS_safe).mpr hμ_le
    linarith
  have hpow_lt : (1 - (σ_feat ^ 2 / (n : ℝ)) / S_safe) ^ T <
      (1 - (σ₀ ^ 2 / (n : ℝ)) / S_safe) ^ T :=
    pow_lt_pow_left₀ hrate_lt hrate_nonneg (Nat.ne_of_gt hT)
  exact ⟨hσ_lt, hrate_lt, mul_lt_mul_of_pos_right hpow_lt hL₀⟩

/-! ## 5. First-Class `Problems.TheoremFamily` Exports & Kernel-Checked `Problems.Dominates` -/

section TheoremFamilies

/-- Configuration bundle for nonlinear MLP global PL convergence to zero training loss. -/
structure MLPGlobalPLConfig (d m n : ℕ) where
  net : SmoothTwoLayerMLP d m
  X : Fin n → Fin d → ℝ
  y : Parameters n
  A : ℝ
  L : ℝ
  M : ℝ
  E : ℝ
  S : ℝ
  σ_min : ℝ
  T : ℕ

/-- Admissible region for nonlinear MLP global PL convergence. -/
def mlpGlobalPLRegion (d m n : ℕ) : Set (MLPGlobalPLConfig d m n) :=
  {c |
    0 < m ∧ 0 < n ∧ 0 < c.A ∧ 0 < c.L ∧ 0 ≤ c.M ∧ 0 < c.E ∧ 0 ≤ c.S ∧
    (∀ i, |c.net.W₂ 0 i| ≤ c.A) ∧
    (∀ v, |deriv c.net.σ v| ≤ c.L) ∧
    (∀ a b, |deriv c.net.σ a - deriv c.net.σ b| ≤ c.M * |a - b|) ∧
    (∀ r, inputEnergy (c.X r) ≤ c.E) ∧
    ‖initialOutput c.net c.X - c.y‖ ≤ c.S ∧
    0 < c.σ_min ∧
    c.σ_min ^ 2 / (n : ℝ) ≤ mlpLocalSharpness m n 0 c.A c.L c.M c.E c.S ∧
    (∀ t,
      c.σ_min * ‖batchOutput c.net c.X
          (nonlinearBatchTrajectory c.net c.X c.y
            (1 / mlpLocalSharpness m n 0 c.A c.L c.M c.E c.S) 0 t) - c.y‖ ≤
        ‖(batchDesign c.net c.X
            (nonlinearBatchTrajectory c.net c.X c.y
              (1 / mlpLocalSharpness m n 0 c.A c.L c.M c.E c.S) 0 t)).adjoint
          (batchOutput c.net c.X
            (nonlinearBatchTrajectory c.net c.X c.y
              (1 / mlpLocalSharpness m n 0 c.A c.L c.M c.E c.S) 0 t) - c.y)‖)}

/-- Canonical `TheoremFamily`: nonlinear MLP global geometric convergence + residual invariance. -/
def mlpGlobalPLConvergenceFamily (d m n : ℕ) : TheoremFamily (MLPGlobalPLConfig d m n) where
  region := mlpGlobalPLRegion d m n
  conclusion := fun c =>
    unregMSE c.net c.X c.y
        (nonlinearBatchTrajectory c.net c.X c.y
          (1 / mlpLocalSharpness m n 0 c.A c.L c.M c.E c.S) 0 c.T) ≤
        (1 - (c.σ_min ^ 2 / (n : ℝ)) / mlpLocalSharpness m n 0 c.A c.L c.M c.E c.S) ^ c.T *
          unregMSE c.net c.X c.y 0 ∧
      ‖batchOutput c.net c.X
        (nonlinearBatchTrajectory c.net c.X c.y
          (1 / mlpLocalSharpness m n 0 c.A c.L c.M c.E c.S) 0 c.T) - c.y‖ ≤ c.S
  family := .optimization
  signature := {
    observable := .optimization
    operator := .valueBound
    quantifier := .deterministic
    modality := .upper
  }
  proved := by
    intro c hc
    rcases hc with ⟨hm, hn, hA, hL, hM, hE, hS, hW, hσ, hLip, hX, hinit, hσm, hμ, hcoerc⟩
    exact mlp_global_geometric_convergence_to_zero_loss c.net c.X c.y
      hm hn hA hL hM hE hS hW hσ hLip hX hinit hσm hμ hcoerc c.T

/-- Canonical `TheoremFamily`: squared prediction residual geometric decay. -/
def mlpGlobalResidualDecayFamily (d m n : ℕ) : TheoremFamily (MLPGlobalPLConfig d m n) where
  region := mlpGlobalPLRegion d m n
  conclusion := fun c =>
    ‖batchOutput c.net c.X
        (nonlinearBatchTrajectory c.net c.X c.y
          (1 / mlpLocalSharpness m n 0 c.A c.L c.M c.E c.S) 0 c.T) - c.y‖ ^ 2 ≤
      (1 - (c.σ_min ^ 2 / (n : ℝ)) / mlpLocalSharpness m n 0 c.A c.L c.M c.E c.S) ^ c.T *
        ‖initialOutput c.net c.X - c.y‖ ^ 2
  family := .optimization
  signature := {
    observable := .optimization
    operator := .valueBound
    quantifier := .deterministic
    modality := .upper
  }
  proved := by
    intro c hc
    rcases hc with ⟨hm, hn, hA, hL, hM, hE, hS, hW, hσ, hLip, hX, hinit, hσm, hμ, hcoerc⟩
    exact mlp_global_residual_sq_geometric_decay c.net c.X c.y
      hm hn hA hL hM hE hS hW hσ hLip hX hinit hσm hμ hcoerc c.T

/-- **Kernel-checked dominance**: `mlpGlobalPLConvergenceFamily` dominates
`mlpGlobalResidualDecayFamily` on `MLPGlobalPLConfig d m n`. -/
theorem mlpGlobalPLConvergence_dominates_residualDecay (d m n : ℕ) :
    Dominates
      (mlpGlobalPLConvergenceFamily d m n).toClaimSpec
      (mlpGlobalResidualDecayFamily d m n).toClaimSpec := by
  refine ⟨Set.Subset.rfl, fun c hc hconv => ?_⟩
  dsimp only [mlpGlobalPLConvergenceFamily, mlpGlobalResidualDecayFamily] at hconv ⊢
  have hn : 0 < n := hc.2.1
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [norm_residual_sq_eq_two_mul_n_mul_unregMSE c.net c.X c.y _ hn]
  have h0_eq : ‖initialOutput c.net c.X - c.y‖ ^ 2 = 2 * (n : ℝ) * unregMSE c.net c.X c.y 0 := by
    simpa using norm_residual_sq_eq_two_mul_n_mul_unregMSE c.net c.X c.y 0 hn
  rw [h0_eq]
  calc
    2 * (n : ℝ) * unregMSE c.net c.X c.y _
      ≤ 2 * (n : ℝ) *
          ((1 - (c.σ_min ^ 2 / (n : ℝ)) / mlpLocalSharpness m n 0 c.A c.L c.M c.E c.S) ^ c.T *
            unregMSE c.net c.X c.y 0) :=
        mul_le_mul_of_nonneg_left hconv.1 (by positivity)
    _ = _ := by ring

/-- Configuration bundle for joint two-layer vs. single-layer PL inequalities. -/
structure JointTwoLayerPLConfig (d m n : ℕ) (E₂ : Type*)
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] where
  net : SmoothTwoLayerMLP d m
  X : Fin n → Fin d → ℝ
  y : Parameters n
  u : Parameters (m * d)
  Φ_adj : Parameters n → E₂
  σ₁ : ℝ
  σ₂ : ℝ

/-- Canonical `TheoremFamily`: joint two-layer PL inequality with combined constant `(σ₁² + σ₂²) / n`. -/
def jointTwoLayerPLFamily (d m n : ℕ) (E₂ : Type*)
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] :
    TheoremFamily (JointTwoLayerPLConfig d m n E₂) where
  region := {c |
    0 < n ∧ 0 ≤ c.σ₁ ∧ 0 ≤ c.σ₂ ∧
    c.σ₁ * ‖batchOutput c.net c.X c.u - c.y‖ ≤
      ‖(batchDesign c.net c.X c.u).adjoint (batchOutput c.net c.X c.u - c.y)‖ ∧
    c.σ₂ * ‖batchOutput c.net c.X c.u - c.y‖ ≤
      ‖c.Φ_adj (batchOutput c.net c.X c.u - c.y)‖}
  conclusion := fun c =>
    2 * ((c.σ₁ ^ 2 + c.σ₂ ^ 2) / (n : ℝ)) * unregMSE c.net c.X c.y c.u ≤
      ‖unregGrad c.net c.X c.y c.u‖ ^ 2 +
        ‖(n : ℝ)⁻¹ • c.Φ_adj (batchOutput c.net c.X c.u - c.y)‖ ^ 2
  family := .optimization
  signature := {
    observable := .landscapeGeometry
    operator := .valueBound
    quantifier := .deterministic
    modality := .lower
  }
  proved := fun c hc =>
    joint_jacobian_coercive_implies_pl c.net c.X c.y c.u c.Φ_adj hc.1 hc.2.1 hc.2.2.1
      hc.2.2.2.1 hc.2.2.2.2

/-- Specialization `TheoremFamily`: single-layer hidden-only PL inequality (`σ₂ = 0`, `Φ_adj = 0`). -/
def singleLayerPLFamily (d m n : ℕ) (E₂ : Type*)
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] :
    TheoremFamily (JointTwoLayerPLConfig d m n E₂) where
  region := {c |
    0 < n ∧ 0 ≤ c.σ₁ ∧ c.σ₂ = 0 ∧ (∀ v, c.Φ_adj v = 0) ∧
    c.σ₁ * ‖batchOutput c.net c.X c.u - c.y‖ ≤
      ‖(batchDesign c.net c.X c.u).adjoint (batchOutput c.net c.X c.u - c.y)‖}
  conclusion := fun c =>
    2 * (c.σ₁ ^ 2 / (n : ℝ)) * unregMSE c.net c.X c.y c.u ≤
      ‖unregGrad c.net c.X c.y c.u‖ ^ 2
  family := .optimization
  signature := {
    observable := .landscapeGeometry
    operator := .valueBound
    quantifier := .deterministic
    modality := .lower
  }
  proved := fun c hc =>
    jacobian_coercive_implies_pl c.net c.X c.y c.u hc.1 hc.2.1 hc.2.2.2.2

/-- **Kernel-checked dominance**: the joint two-layer PL family strictly subsumes the
single-layer frozen-readout PL family. -/
theorem jointTwoLayerPL_dominates_singleLayerPL (d m n : ℕ) (E₂ : Type*)
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] :
    Dominates
      (jointTwoLayerPLFamily d m n E₂).toClaimSpec
      (singleLayerPLFamily d m n E₂).toClaimSpec := by
  refine ⟨?_, ?_⟩
  · intro c hc
    rcases hc with ⟨hn, hσ₁, hσ₂0, hΦ0, hcoerc₁⟩
    refine ⟨hn, hσ₁, by linarith, hcoerc₁, ?_⟩
    simp [hσ₂0, hΦ0]
  · intro c hc hjoint
    dsimp only [jointTwoLayerPLFamily, singleLayerPLFamily] at hjoint ⊢
    rcases hc with ⟨_, _, hσ₂0, hΦ0, _⟩
    simpa [hσ₂0, hΦ0] using hjoint

/-- Configuration bundle for `MultiStepSpectralBias`-driven PL acceleration. -/
structure SpectralPLAccelerationConfig (n : ℕ) where
  sg : SpectralGap
  η_feat : ℝ
  σ₀ : ℝ
  σ_feat : ℝ
  S_safe : ℝ
  L₀ : ℝ
  K : ℕ
  T : ℕ

/-- Canonical `TheoremFamily`: `K ≥ 1` steps of discrete `μP` spectral bias strictly accelerate
PL convergence at every horizon `T ≥ 1`. -/
def spectralAmplificationPLAccelerationFamily (n : ℕ) :
    TheoremFamily (SpectralPLAccelerationConfig n) where
  region := {c |
    0 < c.η_feat ∧ 1 ≤ c.K ∧ 0 < c.σ₀ ∧
    modeAmpDisc c.η_feat c.sg.leading c.K c.σ₀ ≤ c.σ_feat ∧
    0 < n ∧ 0 < c.S_safe ∧ c.σ_feat ^ 2 / (n : ℝ) ≤ c.S_safe ∧
    1 ≤ c.T ∧ 0 < c.L₀}
  conclusion := fun c =>
    c.σ₀ < c.σ_feat ∧
    1 - (c.σ_feat ^ 2 / (n : ℝ)) / c.S_safe < 1 - (c.σ₀ ^ 2 / (n : ℝ)) / c.S_safe ∧
    (1 - (c.σ_feat ^ 2 / (n : ℝ)) / c.S_safe) ^ c.T * c.L₀ <
      (1 - (c.σ₀ ^ 2 / (n : ℝ)) / c.S_safe) ^ c.T * c.L₀
  family := .optimization
  signature := {
    observable := .optimization
    operator := .pairedSeparation
    quantifier := .deterministic
    modality := .separation
  }
  proved := by
    intro c hc
    rcases hc with ⟨hη, hK, hσ₀, hamp, hn, hS, hμ, hT, hL₀⟩
    exact spectral_amplification_strict_pl_acceleration c.sg hη hK hσ₀ hamp hn hS hμ hT hL₀

end TheoremFamilies

end OpenTheory.Theorems.Optimization.JointPLConvergence
