import Theorems.Optimization.MLPBatchTrajectory
import Theorems.Generalization.MLPBatchRisk
import Assumptions.World.Sampling
import Problems.Taxonomy
import Problems.Guarantees
import Problems.Dominance

/-! # Horizon-Free Contractive Trajectory & Statistical Risk Bounds (`Theorems/Optimization/MLPContractive.lean`)

Layer 5 (`Theorems.Optimization.MLPContractive`) upgrades the finite-horizon bounds of
`MLPBatchTrajectory` and `MLPBatchRisk` to **horizon-free** (`T`-independent) contractive
envelopes whenever weight decay `lam` dominates nonlinear Jacobian feedback (`nonlinearRate < 1`),
grounded directly onto `Assumptions.World.Sampling.IsotropicNoise` and
`Problems.{TheoremFamily, Dominates}`.

## What is proved
1. **Horizon-free invariants** (`contractive_norm_le`, `contractive_shift_le`,
   `contractive_residual_le`) plus a direct strong-decay specialization
   (`contractive_norm_le_of_strong_decay` discharging `nonlinearRate < 1` from
   `m * √m * A² * L² * E < lam`);
2. **Contracted defect accumulation & horizon-free ridge gap**
   (`accumulated_contracting_vector_defect`, `linearBatchStep_contractive`,
   `contractive_nonlinear_linear_param_gap`, `contractive_nonlinear_linear_output_gap`,
   `contractive_batch_trained_ridge_gap`) with an exponentially decaying optimization term
   `(√q_gd)^T → 0`;
3. **Horizon-free expected in-sample MSE** (`contractive_batch_expected_mse`,
   `contractive_batch_expected_mse_of_rank`) under `Assumptions.World.Sampling.IsotropicNoise`;
4. **First-class `TheoremFamily` records & kernel-checked dominance**:
   `contractiveBatchMSEFamily ⪰ contractiveBatchMSERankFamily` via `Problems.Dominates`.
-/

noncomputable section

open MeasureTheory
open OpenTheory.Assumptions.World.Sampling OpenTheory.Problems
open OpenTheory.Theorems.Generalization.RidgeRisk
open OpenTheory.Theorems.Generalization.PredictionGap
open OpenTheory.Theorems.Generalization.MLPFixedDesign
open OpenTheory.Theorems.Landscape.MLPBatchBounds
open OpenTheory.Theorems.Optimization.MLPBatchTrajectory
open OpenTheory.Theorems.Generalization.MLPBatchRisk
open scoped BigOperators RealInnerProductSpace

namespace OpenTheory.Theorems.Optimization.MLPContractive

variable {d m n : ℕ}

/-! ## 1. Horizon-Free Contractive Envelopes -/

/-- One-step affine norm contraction rate for the nonlinear batch GD update. -/
def nonlinearRate (m n : ℕ) (η lam A L E : ℝ) : ℝ :=
  |1 - η * lam| +
    (η * (n : ℝ)⁻¹) * (Real.sqrt n * (Real.sqrt m * A * L * Real.sqrt E)) *
      (Real.sqrt n * (m * A * L * Real.sqrt E))

/-- One-step affine inhomogeneous norm coefficient for the initial residual bound `S`. -/
def nonlinearStepConst (m n : ℕ) (η A L E : ℝ) : ℝ :=
  (η * (n : ℝ)⁻¹) * (Real.sqrt n * (Real.sqrt m * A * L * Real.sqrt E))

/-- Horizon-free parameter norm envelope `(c_nl * S) / (1 - q_nl)`. -/
def uniformNormEnvelope (m n : ℕ) (η lam A L E S : ℝ) : ℝ :=
  (nonlinearStepConst m n η A L E * S) / (1 - nonlinearRate m n η lam A L E)

/-- Horizon-free preactivation shift envelope `uniformNormEnvelope * √E`. -/
def uniformShiftEnvelope (m n : ℕ) (η lam A L E S : ℝ) : ℝ :=
  uniformNormEnvelope m n η lam A L E S * Real.sqrt E

/-- Horizon-free batch output residual envelope `S + √n * (m * A * L * uniformShiftEnvelope)`. -/
def uniformResidualEnvelope (m n : ℕ) (η lam A L E S : ℝ) : ℝ :=
  S + Real.sqrt n * (m * A * L * uniformShiftEnvelope m n η lam A L E S)

/-- Horizon-free vector Taylor remainder bound `√n * M * m * A * D²`. -/
def uniformTaylorRemainder (m n : ℕ) (η lam A L M E S : ℝ) : ℝ :=
  Real.sqrt n * (M * m * A * (uniformShiftEnvelope m n η lam A L E S) ^ 2)

/-- Horizon-free one-step nonlinear-to-linear parameter defect bound `δ_step`. -/
def uniformStepDefectBound (m n : ℕ) (η lam A L M E J S : ℝ) : ℝ :=
  let D := uniformShiftEnvelope m n η lam A L E S
  let R := uniformResidualEnvelope m n η lam A L E S
  let B := Real.sqrt n * (M * m * A * D ^ 2)
  let G := Real.sqrt n * (Real.sqrt m * A * M * D * Real.sqrt E)
  (η * (n : ℝ)⁻¹) * (J * B + G * R)

/-- Horizon-free prediction gap budget between `T`-step nonlinear batch GD and the
initial-Jacobian ridge prediction. Notice that `D`, `R`, `B`, `G`, and `δ_step` are
completely independent of `T`, while `(√q)^T` decays geometrically to `0` as `T → ∞`. -/
def uniformBatchGap (T m n : ℕ) (η lam A L M E J q S : ℝ) : ℝ :=
  let B := uniformTaylorRemainder m n η lam A L M E S
  let δ_step := uniformStepDefectBound m n η lam A L M E J S
  let q_gd := Real.sqrt q
  B + J * (δ_step / (1 - q_gd)) +
    q_gd ^ T * (S / Real.sqrt (n * lam) * J)

/-- Closed horizon-free gap budget for noise realization bound `Bz`. -/
def uniformNoiseGap (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (uStar : Parameters (m * d)) (η lam A L M E Bz : ℝ) (T : ℕ) : ℝ :=
  uniformBatchGap T m n η lam A L M E ‖design net X‖
    (Optim.GD.q η lam (Ridge.smoothness (design net X) (n : ℝ)⁻¹ lam))
    (‖design net X uStar‖ + Bz)

/-! ## 2. One-Step Affine Norm Recurrence & Horizon-Free Invariants -/

/-- Residual norm at any displacement `u` bounded in terms of `‖u‖` and initial residual `S`. -/
theorem batchOutput_residual_le_of_norm (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (y : Parameters n) (u : Parameters (m * d)) {A L E S : ℝ}
    (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hW : ∀ i, |net.W₂ 0 i| ≤ A) (hσ : ∀ v, |deriv net.σ v| ≤ L)
    (hX : ∀ r, inputEnergy (X r) ≤ E)
    (hinit : ‖initialOutput net X - y‖ ≤ S) :
    ‖batchOutput net X u - y‖ ≤
      S + Real.sqrt n * (m * A * L * (‖u‖ * Real.sqrt E)) := by
  have hf := batchOutput_change_le net X u hA hL hW hσ hX
  have htri : ‖batchOutput net X u - y‖ ≤
      ‖batchOutput net X u - initialOutput net X‖ + ‖initialOutput net X - y‖ := by
    simpa using norm_add_le (batchOutput net X u - initialOutput net X) (initialOutput net X - y)
  linarith

/-- **One-step affine norm recurrence (`nonlinearBatchStep_norm_le`)**:
A single nonlinear batch GD step satisfies
`‖nonlinearBatchStep ... u‖ ≤ q_nl * ‖u‖ + c_nl * S`. -/
theorem nonlinearBatchStep_norm_le (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (y : Parameters n) (η lam : ℝ) (u : Parameters (m * d)) {A L E S : ℝ}
    (hη : 0 ≤ η) (hA : 0 ≤ A) (hL : 0 ≤ L) (hE : 0 ≤ E)
    (hW : ∀ i, |net.W₂ 0 i| ≤ A) (hσ : ∀ v, |deriv net.σ v| ≤ L)
    (hX : ∀ r, inputEnergy (X r) ≤ E)
    (hinit : ‖initialOutput net X - y‖ ≤ S) :
    ‖nonlinearBatchStep net X y η lam u‖ ≤
      nonlinearRate m n η lam A L E * ‖u‖ + nonlinearStepConst m n η A L E * S := by
  rw [nonlinearBatchStep]
  apply (norm_sub_le _ _).trans
  have hd : ‖(1 - η * lam) • u‖ = |1 - η * lam| * ‖u‖ := by
    rw [norm_smul, Real.norm_eq_abs]
  have hJ : ‖batchDesign net X u‖ ≤ Real.sqrt n * (Real.sqrt m * A * L * Real.sqrt E) :=
    design_opNorm_le (atDisplacement net (unflatten u)) X hA hL hE hW hσ hX
  have hres := batchOutput_residual_le_of_norm net X y u hA hL hW hσ hX hinit
  have hadj : ‖(batchDesign net X u).adjoint (batchOutput net X u - y)‖ ≤
      (Real.sqrt n * (Real.sqrt m * A * L * Real.sqrt E)) *
        (S + Real.sqrt n * (m * A * L * (‖u‖ * Real.sqrt E))) := by
    have hop := (batchDesign net X u).adjoint.le_opNorm (batchOutput net X u - y)
    simp only [LinearIsometryEquiv.norm_map] at hop
    exact hop.trans (mul_le_mul hJ hres (norm_nonneg _) (by positivity))
  have hb : ‖(η * (n : ℝ)⁻¹) • (batchDesign net X u).adjoint (batchOutput net X u - y)‖ ≤
      (η * (n : ℝ)⁻¹) * ((Real.sqrt n * (Real.sqrt m * A * L * Real.sqrt E)) *
        (S + Real.sqrt n * (m * A * L * (‖u‖ * Real.sqrt E)))) := by
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hη (inv_nonneg.mpr (Nat.cast_nonneg n)))]
    exact mul_le_mul_of_nonneg_left hadj (mul_nonneg hη (inv_nonneg.mpr (Nat.cast_nonneg n)))
  rw [hd]
  apply (add_le_add le_rfl hb).trans
  unfold nonlinearRate nonlinearStepConst
  linarith

/-- **Horizon-free parameter norm invariant (`contractive_norm_le`)**:
When `nonlinearRate < 1`, the nonlinear batch trajectory stays inside the fixed ball
of radius `uniformNormEnvelope` for **all** `t : ℕ`, with no exponential growth factor in `t`. -/
theorem contractive_norm_le (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (y : Parameters n) (η lam : ℝ) {A L E S : ℝ}
    (hη : 0 ≤ η) (hA : 0 ≤ A) (hL : 0 ≤ L) (hE : 0 ≤ E) (hS : 0 ≤ S)
    (hq : nonlinearRate m n η lam A L E < 1)
    (hW : ∀ i, |net.W₂ 0 i| ≤ A) (hσ : ∀ v, |deriv net.σ v| ≤ L)
    (hX : ∀ r, inputEnergy (X r) ≤ E)
    (hinit : ‖initialOutput net X - y‖ ≤ S) (t : ℕ) :
    ‖nonlinearBatchTrajectory net X y η lam t‖ ≤
      uniformNormEnvelope m n η lam A L E S := by
  have hq0 : 0 ≤ nonlinearRate m n η lam A L E := by unfold nonlinearRate; positivity
  have hc0 : 0 ≤ nonlinearStepConst m n η A L E := by unfold nonlinearStepConst; positivity
  have h1q : 0 < 1 - nonlinearRate m n η lam A L E := by linarith
  induction t with
  | zero =>
    simp only [nonlinearBatchTrajectory, Function.iterate_zero, id_eq, norm_zero]
    unfold uniformNormEnvelope
    exact div_nonneg (mul_nonneg hc0 hS) h1q.le
  | succ t ih =>
    have hstep_eq : nonlinearBatchTrajectory net X y η lam (t + 1) =
        nonlinearBatchStep net X y η lam (nonlinearBatchTrajectory net X y η lam t) := by
      simp only [nonlinearBatchTrajectory, Function.iterate_succ_apply']
    rw [hstep_eq]
    have hrec := nonlinearBatchStep_norm_le net X y η lam
      (nonlinearBatchTrajectory net X y η lam t) hη hA hL hE hW hσ hX hinit
    calc
      ‖nonlinearBatchStep net X y η lam (nonlinearBatchTrajectory net X y η lam t)‖
        ≤ nonlinearRate m n η lam A L E * ‖nonlinearBatchTrajectory net X y η lam t‖ +
            nonlinearStepConst m n η A L E * S := hrec
      _ ≤ nonlinearRate m n η lam A L E * uniformNormEnvelope m n η lam A L E S +
            nonlinearStepConst m n η A L E * S := by
        exact add_le_add (mul_le_mul_of_nonneg_left ih hq0) le_rfl
      _ = uniformNormEnvelope m n η lam A L E S := by
        unfold uniformNormEnvelope
        have hne : 1 - nonlinearRate m n η lam A L E ≠ 0 := ne_of_gt h1q
        field_simp [hne]
        ring

/-- Direct strong-decay specialization: when `0 < n`, `0 < η`, `η * lam ≤ 1`, and
`m * √m * A² * L² * E < lam`, the contraction condition `nonlinearRate < 1` holds automatically
(sample count `n` cancels) and the trajectory remains inside `uniformNormEnvelope` for all `t`. -/
theorem contractive_norm_le_of_strong_decay (net : SmoothTwoLayerMLP d m)
    (X : Fin n → Fin d → ℝ) (y : Parameters n) (η lam : ℝ) {A L E S : ℝ}
    (hn : 0 < n) (hη : 0 < η) (hηlam : η * lam ≤ 1)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hE : 0 ≤ E) (hS : 0 ≤ S)
    (hdom : (m : ℝ) * Real.sqrt m * A ^ 2 * L ^ 2 * E < lam)
    (hW : ∀ i, |net.W₂ 0 i| ≤ A) (hσ : ∀ v, |deriv net.σ v| ≤ L)
    (hX : ∀ r, inputEnergy (X r) ≤ E)
    (hinit : ‖initialOutput net X - y‖ ≤ S) (t : ℕ) :
    ‖nonlinearBatchTrajectory net X y η lam t‖ ≤
      uniformNormEnvelope m n η lam A L E S := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn0.le
  have hEsq : Real.sqrt E * Real.sqrt E = E := Real.mul_self_sqrt hE
  have hrate : nonlinearRate m n η lam A L E =
      |1 - η * lam| + η * (m : ℝ) * Real.sqrt m * A ^ 2 * L ^ 2 * E := by
    unfold nonlinearRate
    congr 1
    calc
      (η * (n : ℝ)⁻¹) * (Real.sqrt n * (Real.sqrt m * A * L * Real.sqrt E)) *
          (Real.sqrt n * (m * A * L * Real.sqrt E))
        = η * ((n : ℝ)⁻¹ * (Real.sqrt n * Real.sqrt n)) *
            (m : ℝ) * Real.sqrt m * A ^ 2 * L ^ 2 * (Real.sqrt E * Real.sqrt E) := by ring
      _ = η * ((n : ℝ)⁻¹ * (n : ℝ)) * (m : ℝ) * Real.sqrt m * A ^ 2 * L ^ 2 * E := by
            rw [hnsq, hEsq]
      _ = η * (m : ℝ) * Real.sqrt m * A ^ 2 * L ^ 2 * E := by
            rw [inv_mul_cancel₀ (ne_of_gt hn0)]
            ring
  have hq : nonlinearRate m n η lam A L E < 1 := by
    rw [hrate, abs_of_nonneg (by linarith)]
    nlinarith
  exact contractive_norm_le net X y η lam hη.le hA hL hE hS hq hW hσ hX hinit t

/-- **Horizon-free preactivation shift bound (`contractive_shift_le`)**:
For all `t : ℕ`, observation `r`, and hidden unit `i`, the hidden preactivation shift
is bounded by `uniformShiftEnvelope`. -/
theorem contractive_shift_le (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (y : Parameters n) (η lam : ℝ) {A L E S : ℝ}
    (hη : 0 ≤ η) (hA : 0 ≤ A) (hL : 0 ≤ L) (hE : 0 ≤ E) (hS : 0 ≤ S)
    (hq : nonlinearRate m n η lam A L E < 1)
    (hW : ∀ i, |net.W₂ 0 i| ≤ A) (hσ : ∀ v, |deriv net.σ v| ≤ L)
    (hX : ∀ r, inputEnergy (X r) ≤ E)
    (hinit : ‖initialOutput net X - y‖ ≤ S)
    (t : ℕ) (r : Fin n) (i : Fin m) :
    |preShift (unflatten (nonlinearBatchTrajectory net X y η lam t)) (X r) i| ≤
      uniformShiftEnvelope m n η lam A L E S := by
  have hnorm := contractive_norm_le net X y η lam hη hA hL hE hS hq hW hσ hX hinit t
  have huniv : 0 ≤ uniformNormEnvelope m n η lam A L E S := by
    unfold uniformNormEnvelope nonlinearStepConst
    exact div_nonneg (by positivity) (by linarith)
  apply (preShift_unflatten_le_norm _ (X r) i).trans
  unfold uniformShiftEnvelope
  exact mul_le_mul hnorm (Real.sqrt_le_sqrt (hX r)) (Real.sqrt_nonneg _) huniv

/-- **Horizon-free batch output residual bound (`contractive_residual_le`)**:
For all `t : ℕ`, the batch residual norm is bounded by `uniformResidualEnvelope`. -/
theorem contractive_residual_le (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (y : Parameters n) (η lam : ℝ) {A L E S : ℝ}
    (hη : 0 ≤ η) (hA : 0 ≤ A) (hL : 0 ≤ L) (hE : 0 ≤ E) (hS : 0 ≤ S)
    (hq : nonlinearRate m n η lam A L E < 1)
    (hW : ∀ i, |net.W₂ 0 i| ≤ A) (hσ : ∀ v, |deriv net.σ v| ≤ L)
    (hX : ∀ r, inputEnergy (X r) ≤ E)
    (hinit : ‖initialOutput net X - y‖ ≤ S) (t : ℕ) :
    ‖batchOutput net X (nonlinearBatchTrajectory net X y η lam t) - y‖ ≤
      uniformResidualEnvelope m n η lam A L E S := by
  let ut := nonlinearBatchTrajectory net X y η lam t
  have hres := batchOutput_residual_le_of_norm net X y ut hA hL hW hσ hX hinit
  have hnorm := contractive_norm_le net X y η lam hη hA hL hE hS hq hW hσ hX hinit t
  have hshift : ‖ut‖ * Real.sqrt E ≤ uniformShiftEnvelope m n η lam A L E S :=
    mul_le_mul_of_nonneg_right hnorm (Real.sqrt_nonneg E)
  have hmul : Real.sqrt n * (m * A * L * (‖ut‖ * Real.sqrt E)) ≤
      Real.sqrt n * (m * A * L * uniformShiftEnvelope m n η lam A L E S) := by
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg n)
    exact mul_le_mul_of_nonneg_left hshift (by positivity)
  unfold uniformResidualEnvelope
  linarith

/-! ## 3. Contracted Defect Accumulation & Horizon-Free Nonlinear-to-Ridge Gap -/

/-- **Contracted defect accumulation (`accumulated_contracting_vector_defect`)**:
In a strictly contractive recurrence on any normed additive group `E`
(`‖F a - F b‖ ≤ q * ‖a - b‖` with `0 ≤ q < 1`), bounded local step defects `≤ C` accumulate
to at most `C / (1 - q)` for **all** horizons `T : ℕ`. -/
theorem accumulated_contracting_vector_defect {E : Type*} [NormedAddCommGroup E] (F : E → E)
    (u : ℕ → E) (q C : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hC : 0 ≤ C)
    (hF : ∀ a b, ‖F a - F b‖ ≤ q * ‖a - b‖) (T : ℕ)
    (hdef : ∀ t < T, ‖u (t + 1) - F (u t)‖ ≤ C) :
    ‖u T - F^[T] (u 0)‖ ≤ C / (1 - q) := by
  have h1q : 0 < 1 - q := by linarith
  induction T with
  | zero =>
    simp only [Function.iterate_zero, id_eq, sub_self, norm_zero]
    exact div_nonneg hC h1q.le
  | succ T ih =>
    have hi := ih (fun t ht => hdef t (Nat.lt_succ_of_lt ht))
    have hd := hdef T (Nat.lt_succ_self T)
    rw [Function.iterate_succ_apply']
    have ht : ‖u (T + 1) - F (F^[T] (u 0))‖ ≤
        ‖u (T + 1) - F (u T)‖ + ‖F (u T) - F (F^[T] (u 0))‖ := by
      simpa using norm_add_le (u (T + 1) - F (u T)) (F (u T) - F (F^[T] (u 0)))
    have hl := hF (u T) (F^[T] (u 0))
    have hq_ih : q * ‖u T - F^[T] (u 0)‖ ≤ q * (C / (1 - q)) :=
      mul_le_mul_of_nonneg_left hi hq0
    have hcomb : C + q * (C / (1 - q)) = C / (1 - q) := by
      have hne : 1 - q ≠ 0 := ne_of_gt h1q
      field_simp [hne]
      ring
    linarith

/-- Under the ridge step-size condition, `linearBatchStep` is strictly contractive on
`Parameters (m * d)` with factor `√(Optim.GD.q η lam L_ridge) < 1`. -/
theorem linearBatchStep_contractive (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (y : Parameters n) (η lam : ℝ) (hlam : 0 < lam) (hη : 0 < η)
    (hstep : η * (Ridge.smoothness (design net X) (n : ℝ)⁻¹ lam : ℝ) ^ 2 < 2 * lam) :
    0 ≤ Real.sqrt (Optim.GD.q η lam (Ridge.smoothness (design net X) (n : ℝ)⁻¹ lam)) ∧
    Real.sqrt (Optim.GD.q η lam (Ridge.smoothness (design net X) (n : ℝ)⁻¹ lam)) < 1 ∧
      ∀ a b : Parameters (m * d),
        ‖linearBatchStep net X y η lam a - linearBatchStep net X y η lam b‖ ≤
          Real.sqrt (Optim.GD.q η lam (Ridge.smoothness (design net X) (n : ℝ)⁻¹ lam)) *
            ‖a - b‖ := by
  let q := Optim.GD.q η lam (Ridge.smoothness (design net X) (n : ℝ)⁻¹ lam)
  have hμL : lam ≤ (Ridge.smoothness (design net X) (n : ℝ)⁻¹ lam : ℝ) := by
    simp only [Ridge.smoothness, NNReal.coe_add, coe_nnnorm, Real.norm_eq_abs]
    linarith [norm_nonneg (Ridge.hessian (design net X) (n : ℝ)⁻¹ lam), le_abs_self lam]
  have hq0 : 0 ≤ q := Optim.GD.q_nonneg_of_le η lam
    (Ridge.smoothness (design net X) (n : ℝ)⁻¹ lam) hlam.le hμL
  have hq1 : q < 1 := Optim.GD.q_lt_one_of_mul_sq_lt η lam _ hη hstep
  have hsqrt1 : Real.sqrt q < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hq0 hq1
  refine ⟨Real.sqrt_nonneg q, hsqrt1, fun a b => ?_⟩
  unfold linearBatchStep
  have hg : gradient (Ridge.objective (design net X) (y - initialOutput net X) (n : ℝ)⁻¹ lam) =
      Ridge.grad (design net X) (y - initialOutput net X) (n : ℝ)⁻¹ lam :=
    funext (Ridge.gradient_eq (design net X) (y - initialOutput net X) (n : ℝ)⁻¹ lam)
  rw [hg]
  have hmono := Ridge.stronglyMonotone (design net X) (y - initialOutput net X)
    (n : ℝ)⁻¹ lam (inv_nonneg.mpr (Nat.cast_nonneg n))
  have hlip : LipschitzWith (Ridge.smoothness (design net X) (n : ℝ)⁻¹ lam)
      (Ridge.grad (design net X) (y - initialOutput net X) (n : ℝ)⁻¹ lam) :=
    (Ridge.grad_lipschitz (design net X) (y - initialOutput net X) (n : ℝ)⁻¹ lam).weaken
      (by simp [Ridge.smoothness])
  have hsq := Optim.GD.step_norm_sq_le η lam hη.le
    (Ridge.grad (design net X) (y - initialOutput net X) (n : ℝ)⁻¹ lam) hmono hlip a b
  have hsq' : ‖Optim.GD.step η (Ridge.grad (design net X) (y - initialOutput net X) (n : ℝ)⁻¹ lam) a -
      Optim.GD.step η (Ridge.grad (design net X) (y - initialOutput net X) (n : ℝ)⁻¹ lam) b‖ ^ 2 ≤
      (Real.sqrt q * ‖a - b‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hq0]
    exact hsq
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg q) (norm_nonneg _))).mp hsq'

/-- Horizon-free accumulated parameter distance between the `T`-step nonlinear batch trajectory
and independently trained initial-feature ridge GD. -/
theorem contractive_nonlinear_linear_param_gap (net : SmoothTwoLayerMLP d m)
    (X : Fin n → Fin d → ℝ) (y : Parameters n) (η lam : ℝ) {A L M E S : ℝ}
    (hlam : 0 < lam) (hη : 0 < η)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hM : 0 ≤ M) (hE : 0 ≤ E) (hS : 0 ≤ S)
    (hq_nl : nonlinearRate m n η lam A L E < 1)
    (hstep : η * (Ridge.smoothness (design net X) (n : ℝ)⁻¹ lam : ℝ) ^ 2 < 2 * lam)
    (hW : ∀ i, |net.W₂ 0 i| ≤ A) (hσ : ∀ u, |deriv net.σ u| ≤ L)
    (hLip : ∀ a b, |deriv net.σ a - deriv net.σ b| ≤ M * |a - b|)
    (hX : ∀ r, inputEnergy (X r) ≤ E)
    (hinit : ‖initialOutput net X - y‖ ≤ S) (T : ℕ) :
    ‖nonlinearBatchTrajectory net X y η lam T - linearBatchTrajectory net X y η lam T‖ ≤
      uniformStepDefectBound m n η lam A L M E ‖design net X‖ S /
        (1 - Real.sqrt (Optim.GD.q η lam (Ridge.smoothness (design net X) (n : ℝ)⁻¹ lam))) := by
  have huniv : 0 ≤ uniformNormEnvelope m n η lam A L E S := by
    unfold uniformNormEnvelope nonlinearStepConst
    exact div_nonneg (by positivity) (by linarith)
  have hD : 0 ≤ uniformShiftEnvelope m n η lam A L E S :=
    mul_nonneg huniv (Real.sqrt_nonneg E)
  have hR : 0 ≤ uniformResidualEnvelope m n η lam A L E S := by
    unfold uniformResidualEnvelope; positivity
  have hδ : 0 ≤ uniformStepDefectBound m n η lam A L M E ‖design net X‖ S := by
    unfold uniformStepDefectBound; positivity
  obtain ⟨hq0, hq1, hF⟩ := linearBatchStep_contractive net X y η lam hlam hη hstep
  apply accumulated_contracting_vector_defect (linearBatchStep net X y η lam)
    (nonlinearBatchTrajectory net X y η lam)
    (Real.sqrt (Optim.GD.q η lam (Ridge.smoothness (design net X) (n : ℝ)⁻¹ lam)))
    (uniformStepDefectBound m n η lam A L M E ‖design net X‖ S) hq0 hq1 hδ hF T
  intro t _ht
  have hstep_eq : nonlinearBatchTrajectory net X y η lam (t + 1) =
      nonlinearBatchStep net X y η lam (nonlinearBatchTrajectory net X y η lam t) := by
    simp only [nonlinearBatchTrajectory, Function.iterate_succ_apply']
  rw [hstep_eq]
  exact batch_step_defect_norm_le net X y η lam
    (nonlinearBatchTrajectory net X y η lam t)
    hη.le hA hM hD hE hW hLip
    (contractive_shift_le net X y η lam hη.le hA hL hE hS hq_nl hW hσ hX hinit t)
    hX
    (contractive_residual_le net X y η lam hη.le hA hL hE hS hq_nl hW hσ hX hinit t)

/-- Horizon-free output-vector distance between the `T`-step nonlinear batch trajectory and
independently trained initial-feature ridge GD predictions. -/
theorem contractive_nonlinear_linear_output_gap (net : SmoothTwoLayerMLP d m)
    (X : Fin n → Fin d → ℝ) (y : Parameters n) (η lam : ℝ) {A L M E S : ℝ}
    (hlam : 0 < lam) (hη : 0 < η)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hM : 0 ≤ M) (hE : 0 ≤ E) (hS : 0 ≤ S)
    (hq_nl : nonlinearRate m n η lam A L E < 1)
    (hstep : η * (Ridge.smoothness (design net X) (n : ℝ)⁻¹ lam : ℝ) ^ 2 < 2 * lam)
    (hW : ∀ i, |net.W₂ 0 i| ≤ A) (hσ : ∀ u, |deriv net.σ u| ≤ L)
    (hLip : ∀ a b, |deriv net.σ a - deriv net.σ b| ≤ M * |a - b|)
    (hX : ∀ r, inputEnergy (X r) ≤ E)
    (hinit : ‖initialOutput net X - y‖ ≤ S) (T : ℕ) :
    ‖batchOutput net X (nonlinearBatchTrajectory net X y η lam T) -
      predict net X (linearBatchTrajectory net X y η lam T)‖ ≤
      uniformTaylorRemainder m n η lam A L M E S +
        ‖design net X‖ * (uniformStepDefectBound m n η lam A L M E ‖design net X‖ S /
          (1 - Real.sqrt (Optim.GD.q η lam (Ridge.smoothness (design net X) (n : ℝ)⁻¹ lam)))) := by
  let uT := nonlinearBatchTrajectory net X y η lam T
  let vT := linearBatchTrajectory net X y η lam T
  have hrem : ‖batchOutput net X uT - predict net X uT‖ ≤
      uniformTaylorRemainder m n η lam A L M E S := by
    have h := output_remainder_le net X (unflatten uT) hA hM hW hLip
      (contractive_shift_le net X y η lam hη.le hA hL hE hS hq_nl hW hσ hX hinit T)
    simpa [batchOutput, flatten_unflatten, uniformTaylorRemainder] using h
  have hpred : ‖predict net X uT - predict net X vT‖ ≤
      ‖design net X‖ * (uniformStepDefectBound m n η lam A L M E ‖design net X‖ S /
        (1 - Real.sqrt (Optim.GD.q η lam (Ridge.smoothness (design net X) (n : ℝ)⁻¹ lam)))) := by
    have hsub : predict net X uT - predict net X vT = design net X (uT - vT) := by
      simp [predict, map_sub]
    rw [hsub]
    exact ((design net X).le_opNorm (uT - vT)).trans
      (mul_le_mul_of_nonneg_left
        (contractive_nonlinear_linear_param_gap net X y η lam hlam hη hA hL hM hE hS
          hq_nl hstep hW hσ hLip hX hinit T)
        (norm_nonneg _))
  have htri : ‖batchOutput net X uT - predict net X vT‖ ≤
      ‖batchOutput net X uT - predict net X uT‖ + ‖predict net X uT - predict net X vT‖ := by
    simpa using norm_add_le (batchOutput net X uT - predict net X uT) (predict net X uT - predict net X vT)
  exact htri.trans (add_le_add hrem hpred)

/-- **Horizon-Free Nonlinear-to-Ridge Prediction Gap (`contractive_batch_trained_ridge_gap`)**:
When `nonlinearRate < 1` and `η * L_ridge^2 < 2 * lam`, the `T`-step nonlinear batch network
is within `uniformBatchGap` of `ridgePrediction` for **all** `T : ℕ`. -/
theorem contractive_batch_trained_ridge_gap (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (y : Parameters n) (η lam : ℝ) {A L M E S : ℝ}
    (hn : 0 < n) (hlam : 0 < lam) (hη : 0 < η)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hM : 0 ≤ M) (hE : 0 ≤ E) (hS : 0 ≤ S)
    (hq_nl : nonlinearRate m n η lam A L E < 1)
    (hstep : η * (Ridge.smoothness (design net X) (n : ℝ)⁻¹ lam : ℝ) ^ 2 < 2 * lam)
    (hW : ∀ i, |net.W₂ 0 i| ≤ A) (hσ : ∀ u, |deriv net.σ u| ≤ L)
    (hLip : ∀ a b, |deriv net.σ a - deriv net.σ b| ≤ M * |a - b|)
    (hX : ∀ r, inputEnergy (X r) ≤ E)
    (hinit : ‖initialOutput net X - y‖ ≤ S) (T : ℕ) :
    ‖batchOutput net X (nonlinearBatchTrajectory net X y η lam T) -
      ridgePrediction net X y lam hn hlam‖ ≤
      uniformBatchGap T m n η lam A L M E ‖design net X‖
        (Optim.GD.q η lam (Ridge.smoothness (design net X) (n : ℝ)⁻¹ lam)) S := by
  let uT := nonlinearBatchTrajectory net X y η lam T
  let vT := linearBatchTrajectory net X y η lam T
  let q := Optim.GD.q η lam (Ridge.smoothness (design net X) (n : ℝ)⁻¹ lam)
  let uStar := ridgeSolution (design net X) (y - initialOutput net X)
    (n : ℝ)⁻¹ lam (inv_pos.mpr (Nat.cast_pos.mpr hn)) hlam
  have hnl := contractive_nonlinear_linear_output_gap net X y η lam hlam hη hA hL hM hE hS
    hq_nl hstep hW hσ hLip hX hinit T
  have hgd0 : ‖vT - uStar‖ ^ 2 ≤ q ^ T * ‖uStar‖ ^ 2 := by
    have h0 := gd_to_ridge net X y lam hn hlam η hη hstep 0 T
    simpa [vT, linearBatchTrajectory, linearBatchStep, zero_sub, norm_neg, uStar, q] using h0
  have hμL : lam ≤ (Ridge.smoothness (design net X) (n : ℝ)⁻¹ lam : ℝ) := by
    simp only [Ridge.smoothness, NNReal.coe_add, coe_nnnorm, Real.norm_eq_abs]
    linarith [norm_nonneg (Ridge.hessian (design net X) (n : ℝ)⁻¹ lam), le_abs_self lam]
  have hqnn : 0 ≤ q := Optim.GD.q_nonneg_of_le η lam
    (Ridge.smoothness (design net X) (n : ℝ)⁻¹ lam) hlam.le hμL
  have hstar_norm := ridgeSolution_norm_le_of_init net X y lam hn hlam hS hinit
  have hRnn : 0 ≤ S / Real.sqrt (n * lam) := div_nonneg hS (Real.sqrt_nonneg _)
  have hdist : ‖vT - uStar‖ ≤ Real.sqrt q ^ T * (S / Real.sqrt (n * lam)) := by
    have h1 : ‖vT - uStar‖ ^ 2 ≤ (Real.sqrt q ^ T * (S / Real.sqrt (n * lam))) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm T 2, pow_mul, Real.sq_sqrt hqnn]
      exact hgd0.trans (mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ (norm_nonneg _) hRnn).mpr hstar_norm) (pow_nonneg hqnn T))
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (pow_nonneg (Real.sqrt_nonneg q) T) hRnn)).mp h1
  have hopt_pred : ‖predict net X vT - ridgePrediction net X y lam hn hlam‖ ≤
      Real.sqrt q ^ T * (S / Real.sqrt (n * lam) * ‖design net X‖) := by
    have hsub : predict net X vT - ridgePrediction net X y lam hn hlam =
        design net X (vT - uStar) := by
      simp [ridgePrediction, predict, uStar, map_sub]
    rw [hsub]
    calc
      ‖design net X (vT - uStar)‖ ≤ ‖design net X‖ * ‖vT - uStar‖ :=
        (design net X).le_opNorm (vT - uStar)
      _ ≤ ‖design net X‖ * (Real.sqrt q ^ T * (S / Real.sqrt (n * lam))) :=
        mul_le_mul_of_nonneg_left hdist (norm_nonneg _)
      _ = Real.sqrt q ^ T * (S / Real.sqrt (n * lam) * ‖design net X‖) := by ring
  have htri : ‖batchOutput net X uT - ridgePrediction net X y lam hn hlam‖ ≤
      ‖batchOutput net X uT - predict net X vT‖ +
        ‖predict net X vT - ridgePrediction net X y lam hn hlam‖ := by
    simpa using norm_add_le
      (batchOutput net X uT - predict net X vT)
      (predict net X vT - ridgePrediction net X y lam hn hlam)
  exact htri.trans (by
    unfold uniformBatchGap
    exact add_le_add hnl hopt_pred)

/-! ## 4. Horizon-Free Pointwise & Expected In-Sample MSE -/

/-- Pointwise excess squared error of the `T`-step contractive nonlinear batch GD network
relative to `predict net X uStar`, for any noise vector `z` with `‖z‖ ≤ Bz`. -/
theorem contractive_batch_pointwise_error_le (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (uStar : Parameters (m * d)) (z : Parameters n) (η lam : ℝ) {A L M E Bz : ℝ}
    (hn : 0 < n) (hlam : 0 < lam) (hη : 0 < η)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hM : 0 ≤ M) (hE : 0 ≤ E) (hBz : 0 ≤ Bz)
    (hq_nl : nonlinearRate m n η lam A L E < 1)
    (hstep : η * (Ridge.smoothness (design net X) (n : ℝ)⁻¹ lam : ℝ) ^ 2 < 2 * lam)
    (hW : ∀ i, |net.W₂ 0 i| ≤ A) (hσ : ∀ u, |deriv net.σ u| ≤ L)
    (hLip : ∀ a b, |deriv net.σ a - deriv net.σ b| ≤ M * |a - b|)
    (hX : ∀ r, inputEnergy (X r) ≤ E)
    (hz : ‖z‖ ≤ Bz) (T : ℕ) :
    ‖trainedBatchOutput net X (predict net X uStar + z) η lam T - predict net X uStar‖ ^ 2 ≤
      2 * ‖ridgePrediction net X (predict net X uStar + z) lam hn hlam -
        predict net X uStar‖ ^ 2 +
        2 * (uniformNoiseGap net X uStar η lam A L M E Bz T) ^ 2 := by
  have hS : 0 ≤ ‖design net X uStar‖ + Bz := add_nonneg (norm_nonneg _) hBz
  have hinit : ‖initialOutput net X - (predict net X uStar + z)‖ ≤ ‖design net X uStar‖ + Bz :=
    initial_residual_le_of_noise net X uStar hz
  have hgap : ‖trainedBatchOutput net X (predict net X uStar + z) η lam T -
      ridgePrediction net X (predict net X uStar + z) lam hn hlam‖ ≤
      uniformNoiseGap net X uStar η lam A L M E Bz T := by
    unfold trainedBatchOutput uniformNoiseGap
    exact contractive_batch_trained_ridge_gap net X (predict net X uStar + z) η lam hn hlam hη
      hA hL hM hE hS hq_nl hstep hW hσ hLip hX hinit T
  have hδ : 0 ≤ uniformNoiseGap net X uStar η lam A L M E Bz T := le_trans (norm_nonneg _) hgap
  exact sq_norm_le_double
    (trainedBatchOutput net X (predict net X uStar + z) η lam T)
    (ridgePrediction net X (predict net X uStar + z) lam hn hlam)
    (predict net X uStar) hδ hgap

/-- **Horizon-Free Expected In-Sample MSE for Nonlinear MLP Training (`contractive_batch_expected_mse`)**:
Under `Assumptions.World.Sampling.IsotropicNoise μ σ` with `‖z‖ ≤ Bz` almost surely, when
`nonlinearRate < 1` and `η * L_ridge^2 < 2 * lam`, the expected in-sample MSE of the `T`-step
nonlinear batch GD network is bounded by twice the initial-Jacobian ridge risk plus `2 δ^2 / n`,
where `δ = uniformNoiseGap ...` has a horizon-free nonlinear floor and an exponentially decaying
optimization term `(√q_gd)^T`. -/
theorem contractive_batch_expected_mse (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (uStar : Parameters (m * d)) (η lam : ℝ) {A L M E Bz : ℝ}
    (hn : 0 < n) (hlam : 0 < lam) (hη : 0 < η)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hM : 0 ≤ M) (hE : 0 ≤ E) (hBz : 0 ≤ Bz)
    (hq_nl : nonlinearRate m n η lam A L E < 1)
    (hstep : η * (Ridge.smoothness (design net X) (n : ℝ)⁻¹ lam : ℝ) ^ 2 < 2 * lam)
    (hW : ∀ i, |net.W₂ 0 i| ≤ A) (hσ : ∀ u, |deriv net.σ u| ≤ L)
    (hLip : ∀ a b, |deriv net.σ a - deriv net.σ b| ≤ M * |a - b|)
    (hX : ∀ r, inputEnergy (X r) ≤ E)
    {μ : Measure (Parameters n)} {σ : ℝ} [IsProbabilityMeasure μ]
    (hnoise : IsotropicNoise μ σ)
    (hz_ae : ∀ᵐ z ∂μ, ‖z‖ ≤ Bz)
    (T : ℕ)
    (hint_trained : Integrable (fun z =>
      ‖trainedBatchOutput net X (predict net X uStar + z) η lam T -
        predict net X uStar‖ ^ 2) μ) :
    (∫ z, ‖trainedBatchOutput net X (predict net X uStar + z) η lam T -
      predict net X uStar‖ ^ 2 ∂μ) / n ≤
      2 * ((lam / 4) * ‖uStar‖ ^ 2 +
        σ ^ 2 * degreesOfFreedom (design net X) (n : ℝ)⁻¹ lam
          (inv_pos.mpr (Nat.cast_pos.mpr hn)) hlam / n) +
        2 * (uniformNoiseGap net X uStar η lam A L M E Bz T) ^ 2 / n := by
  let δ := uniformNoiseGap net X uStar η lam A L M E Bz T
  have hpoint : ∀ᵐ z ∂μ,
      ‖trainedBatchOutput net X (predict net X uStar + z) η lam T - predict net X uStar‖ ^ 2 ≤
        2 * ‖ridgePrediction net X (predict net X uStar + z) lam hn hlam -
          predict net X uStar‖ ^ 2 + 2 * δ ^ 2 := by
    filter_upwards [hz_ae] with z hz
    exact contractive_batch_pointwise_error_le net X uStar z η lam hn hlam hη
      hA hL hM hE hBz hq_nl hstep hW hσ hLip hX hz T
  have hq_int := integrable_ridge_error_sq net X uStar lam hn hlam hnoise
  have hconst : Integrable (fun _ : Parameters n => 2 * δ ^ 2) μ := integrable_const _
  have hupper : Integrable (fun z =>
      2 * ‖ridgePrediction net X (predict net X uStar + z) lam hn hlam -
        predict net X uStar‖ ^ 2 + 2 * δ ^ 2) μ :=
    (hq_int.const_mul 2).add hconst
  have hint : ∫ z, ‖trainedBatchOutput net X (predict net X uStar + z) η lam T -
      predict net X uStar‖ ^ 2 ∂μ ≤
      ∫ z, 2 * ‖ridgePrediction net X (predict net X uStar + z) lam hn hlam -
        predict net X uStar‖ ^ 2 + 2 * δ ^ 2 ∂μ :=
    integral_mono_ae hint_trained hupper hpoint
  rw [integral_add (hq_int.const_mul 2) hconst, integral_const_mul, integral_const] at hint
  have hprob : μ.real Set.univ = 1 := by simp
  have hsmash : μ.real Set.univ • (2 * δ ^ 2) = 2 * δ ^ 2 := by rw [hprob, one_smul]
  have hmse := ridge_expected_mse net X uStar lam hn hlam hnoise
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [div_le_iff₀ hn0]
  have hintq : ∫ z, ‖ridgePrediction net X (predict net X uStar + z) lam hn hlam -
      predict net X uStar‖ ^ 2 ∂μ ≤
      n * ((lam / 4) * ‖uStar‖ ^ 2 +
        σ ^ 2 * degreesOfFreedom (design net X) (n : ℝ)⁻¹ lam
          (inv_pos.mpr (Nat.cast_pos.mpr hn)) hlam / n) := by
    rw [div_le_iff₀ hn0, mul_comm] at hmse
    exact hmse
  calc
    ∫ z, ‖trainedBatchOutput net X (predict net X uStar + z) η lam T -
        predict net X uStar‖ ^ 2 ∂μ
        ≤ 2 * (∫ z, ‖ridgePrediction net X (predict net X uStar + z) lam hn hlam -
            predict net X uStar‖ ^ 2 ∂μ) + μ.real Set.univ • (2 * δ ^ 2) := hint
    _ = 2 * (∫ z, ‖ridgePrediction net X (predict net X uStar + z) lam hn hlam -
          predict net X uStar‖ ^ 2 ∂μ) + 2 * δ ^ 2 := by rw [hsmash]
    _ ≤ 2 * (n * ((lam / 4) * ‖uStar‖ ^ 2 +
          σ ^ 2 * degreesOfFreedom (design net X) (n : ℝ)⁻¹ lam
            (inv_pos.mpr (Nat.cast_pos.mpr hn)) hlam / n)) + 2 * δ ^ 2 := by linarith
    _ = (2 * ((lam / 4) * ‖uStar‖ ^ 2 +
          σ ^ 2 * degreesOfFreedom (design net X) (n : ℝ)⁻¹ lam
            (inv_pos.mpr (Nat.cast_pos.mpr hn)) hlam / n) +
        2 * δ ^ 2 / n) * n := by field_simp [ne_of_gt hn0]

/-- Rank-bounded corollary of `contractive_batch_expected_mse`. -/
theorem contractive_batch_expected_mse_of_rank (net : SmoothTwoLayerMLP d m)
    (X : Fin n → Fin d → ℝ) (uStar : Parameters (m * d)) (η lam : ℝ) {A L M E Bz : ℝ}
    (hn : 0 < n) (hlam : 0 < lam) (hη : 0 < η)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hM : 0 ≤ M) (hE : 0 ≤ E) (hBz : 0 ≤ Bz)
    (hq_nl : nonlinearRate m n η lam A L E < 1)
    (hstep : η * (Ridge.smoothness (design net X) (n : ℝ)⁻¹ lam : ℝ) ^ 2 < 2 * lam)
    (hW : ∀ i, |net.W₂ 0 i| ≤ A) (hσ : ∀ u, |deriv net.σ u| ≤ L)
    (hLip : ∀ a b, |deriv net.σ a - deriv net.σ b| ≤ M * |a - b|)
    (hX : ∀ r, inputEnergy (X r) ≤ E)
    {μ : Measure (Parameters n)} {σ : ℝ} [IsProbabilityMeasure μ]
    (hnoise : IsotropicNoise μ σ)
    (hz_ae : ∀ᵐ z ∂μ, ‖z‖ ≤ Bz)
    (T : ℕ)
    (hint_trained : Integrable (fun z =>
      ‖trainedBatchOutput net X (predict net X uStar + z) η lam T -
        predict net X uStar‖ ^ 2) μ)
    {r : ℕ} (hr : Module.finrank ℝ (LinearMap.range (design net X).toLinearMap) ≤ r) :
    (∫ z, ‖trainedBatchOutput net X (predict net X uStar + z) η lam T -
      predict net X uStar‖ ^ 2 ∂μ) / n ≤
      2 * ((lam / 4) * ‖uStar‖ ^ 2 + σ ^ 2 * (r : ℝ) / n) +
        2 * (uniformNoiseGap net X uStar η lam A L M E Bz T) ^ 2 / n := by
  have hmse := contractive_batch_expected_mse net X uStar η lam hn hlam hη
    hA hL hM hE hBz hq_nl hstep hW hσ hLip hX hnoise hz_ae T hint_trained
  have hc : 0 < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hn)
  have hdf := degreesOfFreedom_le_rank (design net X) (n : ℝ)⁻¹ lam hc hlam
  have hvar : σ ^ 2 * degreesOfFreedom (design net X) (n : ℝ)⁻¹ lam hc hlam / n ≤
      σ ^ 2 * (r : ℝ) / n := by
    have hσ2 : 0 ≤ σ ^ 2 := sq_nonneg σ
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hr' : degreesOfFreedom (design net X) (n : ℝ)⁻¹ lam hc hlam ≤ (r : ℝ) :=
      hdf.trans (Nat.cast_le.mpr hr)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr' hσ2) hn0
  linarith

/-! ## 5. First-Class `TheoremFamily` Records & Kernel-Checked `Dominates` Edge -/

/-- Admissible region for horizon-free contractive MLP batch risk bounds. -/
def contractiveRiskRegion (d m n : ℕ) : Set (BatchRiskInstance d m n) :=
  {s | 0 < n ∧ 0 < s.lam ∧ 0 < s.η ∧
    0 ≤ s.A ∧ 0 ≤ s.L ∧ 0 ≤ s.M ∧ 0 ≤ s.E ∧ 0 ≤ s.Bz ∧
    nonlinearRate m n s.η s.lam s.A s.L s.E < 1 ∧
    s.η * (Ridge.smoothness (design s.net s.X) (n : ℝ)⁻¹ s.lam : ℝ) ^ 2 < 2 * s.lam ∧
    (∀ i, |s.net.W₂ 0 i| ≤ s.A) ∧
    (∀ u, |deriv s.net.σ u| ≤ s.L) ∧
    (∀ a b, |deriv s.net.σ a - deriv s.net.σ b| ≤ s.M * |a - b|) ∧
    (∀ i, inputEnergy (s.X i) ≤ s.E) ∧
    IsProbabilityMeasure s.μ ∧
    IsotropicNoise s.μ s.σ ∧
    (∀ᵐ z ∂s.μ, ‖z‖ ≤ s.Bz) ∧
    Integrable (fun z =>
      ‖trainedBatchOutput s.net s.X (predict s.net s.X s.uStar + z) s.η s.lam s.T -
        predict s.net s.X s.uStar‖ ^ 2) s.μ}

/-- Stricter contractive region adding an explicit Jacobian rank cap `rank(J₀) ≤ s.r`. -/
def contractiveRiskRankRegion (d m n : ℕ) : Set (BatchRiskInstance d m n) :=
  {s | s ∈ contractiveRiskRegion d m n ∧
    Module.finrank ℝ (LinearMap.range (design s.net s.X).toLinearMap) ≤ s.r}

/-- First-class `TheoremFamily` packaging `contractive_batch_expected_mse`. -/
def contractiveBatchMSEFamily (d m n : ℕ) : TheoremFamily (BatchRiskInstance d m n) where
  region := contractiveRiskRegion d m n
  conclusion := fun s =>
    ∀ (hn : 0 < n) (hlam : 0 < s.lam),
      (∫ z, ‖trainedBatchOutput s.net s.X (predict s.net s.X s.uStar + z) s.η s.lam s.T -
        predict s.net s.X s.uStar‖ ^ 2 ∂s.μ) / n ≤
        2 * ((s.lam / 4) * ‖s.uStar‖ ^ 2 +
          s.σ ^ 2 * degreesOfFreedom (design s.net s.X) (n : ℝ)⁻¹ s.lam
            (inv_pos.mpr (Nat.cast_pos.mpr hn)) hlam / n) +
          2 * (uniformNoiseGap s.net s.X s.uStar s.η s.lam s.A s.L s.M s.E s.Bz s.T) ^ 2 / n
  family := .generalization
  signature := {
    observable := .populationRisk
    operator := .valueBound
    quantifier := .expectation
    modality := .upper
  }
  proved := fun s hs hn hlam => by
    rcases hs with ⟨_, _, hη, hA, hL, hM, hE, hBz, hq_nl, hstep, hW, hσ, hLip, hX,
      hprob, hnoise, hz_ae, hint⟩
    have : IsProbabilityMeasure s.μ := hprob
    exact contractive_batch_expected_mse s.net s.X s.uStar s.η s.lam hn hlam hη
      hA hL hM hE hBz hq_nl hstep hW hσ hLip hX hnoise hz_ae s.T hint

/-- First-class `TheoremFamily` packaging `contractive_batch_expected_mse_of_rank`. -/
def contractiveBatchMSERankFamily (d m n : ℕ) : TheoremFamily (BatchRiskInstance d m n) where
  region := contractiveRiskRankRegion d m n
  conclusion := fun s =>
    ∀ (_ : 0 < n) (_ : 0 < s.lam),
      (∫ z, ‖trainedBatchOutput s.net s.X (predict s.net s.X s.uStar + z) s.η s.lam s.T -
        predict s.net s.X s.uStar‖ ^ 2 ∂s.μ) / n ≤
        2 * ((s.lam / 4) * ‖s.uStar‖ ^ 2 + s.σ ^ 2 * (s.r : ℝ) / n) +
          2 * (uniformNoiseGap s.net s.X s.uStar s.η s.lam s.A s.L s.M s.E s.Bz s.T) ^ 2 / n
  family := .generalization
  signature := {
    observable := .populationRisk
    operator := .valueBound
    quantifier := .expectation
    modality := .upper
  }
  proved := fun s hs hn hlam => by
    rcases hs with ⟨⟨_, _, hη, hA, hL, hM, hE, hBz, hq_nl, hstep, hW, hσ, hLip, hX,
      hprob, hnoise, hz_ae, hint⟩, hr⟩
    have : IsProbabilityMeasure s.μ := hprob
    exact contractive_batch_expected_mse_of_rank s.net s.X s.uStar s.η s.lam hn hlam hη
      hA hL hM hE hBz hq_nl hstep hW hσ hLip hX hnoise hz_ae s.T hint hr

/-- **Kernel-checked dominance edge**: horizon-free degrees-of-freedom contractive MSE strictly
dominates the rank-capped contractive MSE bound (`contractiveBatchMSEFamily ⪰ rank`). -/
theorem contractiveBatchMSEFamily_dominates_rank (d m n : ℕ) :
    Dominates (contractiveBatchMSEFamily d m n).toClaimSpec
      (contractiveBatchMSERankFamily d m n).toClaimSpec := by
  refine ⟨fun _ hs => hs.1, fun s hs hdf hn hlam => ?_⟩
  have h1 := hdf hn hlam
  have hc : 0 < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hn)
  have hle := degreesOfFreedom_le_rank (design s.net s.X) (n : ℝ)⁻¹ s.lam hc hlam
  have hvar : s.σ ^ 2 * degreesOfFreedom (design s.net s.X) (n : ℝ)⁻¹ s.lam hc hlam / n ≤
      s.σ ^ 2 * (s.r : ℝ) / n :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hle.trans (Nat.cast_le.mpr hs.2)) (sq_nonneg s.σ))
      (Nat.cast_nonneg n)
  linarith

end OpenTheory.Theorems.Optimization.MLPContractive
