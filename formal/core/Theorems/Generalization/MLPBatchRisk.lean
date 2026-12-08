import Theorems.Optimization.MLPBatchTrajectory
import Theorems.Generalization.PredictionGap
import Objects.Derived
import Assumptions.World.Sampling
import Problems.Taxonomy
import Problems.Guarantees
import Problems.Dominance

/-! # Multi-Observation Statistical Risk of Nonlinearly Trained Two-Layer MLPs (`Theorems/Generalization/MLPBatchRisk.lean`)

Layer 5 (`Theorems.Generalization.MLPBatchRisk`) combines the multi-input nonlinear trajectory
distance theorem `MLPBatchTrajectory.batch_trained_ridge_gap` with the fixed-design ridge risk
bound `MLPFixedDesign.ridge_expected_mse` and `PredictionGap.sq_norm_le_double`, grounded directly
onto `Assumptions.World.Sampling.IsotropicNoise`, `Objects.Derived.inSampleDenoisingMSE`, and
`Problems.{TheoremFamily, Dominates}`.

## What is proved
1. **Denoising MSE identification (`inSampleDenoisingMSE_trainedBatchOutput_eq`)**: links the
   normalized squared error `‖trainedBatchOutput ... - predict net X uStar‖² / n` directly to
   `Objects.Derived.inSampleDenoisingMSE`;
2. **Pointwise excess squared error (`batch_trained_pointwise_error_le`)**: bounded in terms of
   the initial-Jacobian ridge prediction error plus `2 δ²`;
3. **Expected in-sample MSE (`batch_trained_expected_mse` & `batch_trained_expected_mse_of_rank`)**:
   under `Assumptions.World.Sampling.IsotropicNoise μ σ` with a.e. bounded noise `‖z‖ ≤ Bz`,
   requiring zero trajectory-dependent assumptions;
4. **First-class `TheoremFamily` records & kernel-checked dominance**:
   `batchTrainedExpectedMSEFamily ⪰ batchTrainedExpectedMSERankFamily` via `Problems.Dominates`.
-/

noncomputable section

open MeasureTheory
open OpenTheory.Objects.Derived OpenTheory.Assumptions.World.Sampling OpenTheory.Problems
open OpenTheory.Theorems.Generalization.RidgeRisk
open OpenTheory.Theorems.Generalization.PredictionGap
open OpenTheory.Theorems.Generalization.MLPFixedDesign
open OpenTheory.Theorems.Optimization.MLPBatchTrajectory
open scoped BigOperators RealInnerProductSpace

namespace OpenTheory.Theorems.Generalization.MLPBatchRisk

variable {d m n : ℕ}

/-! ## 1. Trained Output, Denoising MSE Bridge & Ridge Error Integrability -/

/-- Output vector on `X` of the `T`-step nonlinear batch-trained two-layer network. -/
def trainedBatchOutput (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (y : Parameters n) (η lam : ℝ) (T : ℕ) : Parameters n :=
  batchOutput net X (nonlinearBatchTrajectory net X y η lam T)

/-- Closed deterministic trajectory-plus-optimization gap budget for noise norm bound `Bz`. -/
def batchNoiseGap (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (uStar : Parameters (m * d)) (η lam A L M E Bz : ℝ) (T : ℕ) : ℝ :=
  batchGap T m n η lam A L M E ‖design net X‖
    (Optim.GD.q η lam (Ridge.smoothness (design net X) (n : ℝ)⁻¹ lam))
    (‖design net X uStar‖ + Bz)

/-- Exact identification of the normalized squared prediction error with
`Objects.Derived.inSampleDenoisingMSE` on the observation index set `Fin n`. -/
theorem inSampleDenoisingMSE_trainedBatchOutput_eq (net : SmoothTwoLayerMLP d m)
    (X : Fin n → Fin d → ℝ) (uStar : Parameters (m * d)) (y : Parameters n)
    (η lam : ℝ) (T : ℕ) (hn : 0 < n) :
    inSampleDenoisingMSE (id : Fin n → Fin n)
      (fun r => predict net X uStar r)
      (fun r => trainedBatchOutput net X y η lam T r) =
      ‖trainedBatchOutput net X y η lam T - predict net X uStar‖ ^ 2 / n := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  unfold inSampleDenoisingMSE
  simp only [hn0, ↓reduceIte, id_eq]
  rw [parameters_norm_sq, div_eq_inv_mul]
  rfl

/-- Ridge error integrability under `Assumptions.World.Sampling.IsotropicNoise`: the squared error
of the ridge predictor around `predict net X uStar` is Bochner integrable. -/
theorem integrable_ridge_error_sq (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (uStar : Parameters (m * d)) (lam : ℝ) (hn : 0 < n) (hlam : 0 < lam)
    {μ : Measure (Parameters n)} {σ : ℝ} [IsProbabilityMeasure μ]
    (hnoise : IsotropicNoise μ σ) :
    Integrable (fun z =>
      ‖ridgePrediction net X (predict net X uStar + z) lam hn hlam -
        predict net X uStar‖ ^ 2) μ := by
  let A := design net X
  let hc : 0 < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hn)
  let H := hat A (n : ℝ)⁻¹ lam hc hlam
  let bias : Parameters n := - (lam • A (hessianInv A (n : ℝ)⁻¹ lam hc.le hlam uStar))
  have herr : ∀ z, ridgePrediction net X (predict net X uStar + z) lam hn hlam -
      predict net X uStar = bias + H z := by
    intro z
    have hsub : predict net X uStar + z - initialOutput net X = A uStar + z := by
      simp only [predict, A]
      abel
    change (initialOutput net X + A (ridgeSolution A
        (predict net X uStar + z - initialOutput net X) (n : ℝ)⁻¹ lam hc hlam)) -
      (initialOutput net X + A uStar) = bias + H z
    rw [hsub, add_sub_add_left_eq_sub]
    simpa [bias, H, sub_eq_add_neg] using
      prediction_decomp A uStar z (n : ℝ)⁻¹ lam hc hlam
  have hconst : Integrable (fun _ : Parameters n => ‖bias‖ ^ 2) μ :=
    integrable_const _
  have hvar_int : Integrable (fun z => ‖H z‖ ^ 2) μ := by
    have hsq : (fun z => ‖H z‖ ^ 2) = fun z =>
        ∑ i, ⟪((hat_isSymmetric A (n : ℝ)⁻¹ lam hc hlam).eigenvectorBasis
          output_finrank) i, H z⟫ ^ 2 := by
      funext z
      exact ((hat_isSymmetric A (n : ℝ)⁻¹ lam hc hlam).eigenvectorBasis
        output_finrank).sum_sq_inner_right (H z) |>.symm
    rw [hsq]
    refine integrable_finsetSum _ ?_
    intro i _
    let b := (hat_isSymmetric A (n : ℝ)⁻¹ lam hc hlam).eigenvectorBasis output_finrank
    let eig := (hat_isSymmetric A (n : ℝ)⁻¹ lam hc hlam).eigenvalues output_finrank
    have hcoord : ∀ z, ⟪b i, H z⟫ = eig i * ⟪b i, z⟫ := by
      intro z
      have happ := (hat_isSymmetric A (n : ℝ)⁻¹ lam hc hlam).apply_eigenvectorBasis
        output_finrank i
      have hsym := ((hat_isSymmetric A (n : ℝ)⁻¹ lam hc hlam) (b i) z).symm
      change ⟪b i, (hat A (n : ℝ)⁻¹ lam hc hlam).toLinearMap z⟫ = eig i * ⟪b i, z⟫
      simp only [b] at hsym ⊢
      rw [hsym, happ, inner_smul_real_left, smul_eq_mul]
    have hrew : (fun z => ⟪b i, H z⟫ ^ 2) = fun z => (eig i) ^ 2 * (⟪b i, z⟫ * ⟪b i, z⟫) := by
      funext z
      rw [hcoord z]
      ring
    rw [hrew]
    exact (hnoise.second (b i) (b i)).const_mul _
  have hcross_int : Integrable (fun z => ⟪bias, H z⟫) μ :=
    ((innerSL ℝ bias).comp H).integrable_comp hnoise.integrable_id
  have hrew : (fun z => ‖ridgePrediction net X (predict net X uStar + z) lam hn hlam -
      predict net X uStar‖ ^ 2) =
      fun z => (‖bias‖ ^ 2 + ‖H z‖ ^ 2) + 2 * ⟪bias, H z⟫ := by
    funext z
    rw [herr z, norm_add_sq_real]
    ring
  rw [hrew]
  exact (hconst.add hvar_int).add (hcross_int.const_mul 2)

/-- Initial residual bound when labels are `predict net X uStar + z` and `‖z‖ ≤ Bz`. -/
theorem initial_residual_le_of_noise (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (uStar : Parameters (m * d)) {z : Parameters n} {Bz : ℝ} (hz : ‖z‖ ≤ Bz) :
    ‖initialOutput net X - (predict net X uStar + z)‖ ≤ ‖design net X uStar‖ + Bz := by
  have hsub : initialOutput net X - (predict net X uStar + z) = -(design net X uStar + z) := by
    simp only [predict]
    abel
  rw [hsub, norm_neg]
  exact (norm_add_le (design net X uStar) z).trans (by linarith)

/-! ## 2. Pointwise & Expected In-Sample MSE Bounds -/

/-- Pointwise squared prediction error of the `T`-step nonlinear batch GD network
relative to the target `predict net X uStar`, for any noise vector `z` with `‖z‖ ≤ Bz`. -/
theorem batch_trained_pointwise_error_le (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (uStar : Parameters (m * d)) (z : Parameters n) (η lam : ℝ) {A L M E Bz : ℝ}
    (hn : 0 < n) (hlam : 0 < lam) (hη : 0 < η)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hM : 0 ≤ M) (hE : 0 ≤ E) (hBz : 0 ≤ Bz)
    (hdecay : |1 - η * lam| ≤ 1)
    (hstep : η * (Ridge.smoothness (design net X) (n : ℝ)⁻¹ lam : ℝ) ^ 2 < 2 * lam)
    (hW : ∀ i, |net.W₂ 0 i| ≤ A) (hσ : ∀ u, |deriv net.σ u| ≤ L)
    (hLip : ∀ a b, |deriv net.σ a - deriv net.σ b| ≤ M * |a - b|)
    (hX : ∀ r, inputEnergy (X r) ≤ E)
    (hz : ‖z‖ ≤ Bz) (T : ℕ) :
    ‖trainedBatchOutput net X (predict net X uStar + z) η lam T - predict net X uStar‖ ^ 2 ≤
      2 * ‖ridgePrediction net X (predict net X uStar + z) lam hn hlam -
        predict net X uStar‖ ^ 2 +
        2 * (batchNoiseGap net X uStar η lam A L M E Bz T) ^ 2 := by
  have hS : 0 ≤ ‖design net X uStar‖ + Bz := add_nonneg (norm_nonneg _) hBz
  have hinit : ‖initialOutput net X - (predict net X uStar + z)‖ ≤ ‖design net X uStar‖ + Bz :=
    initial_residual_le_of_noise net X uStar hz
  have hgap : ‖trainedBatchOutput net X (predict net X uStar + z) η lam T -
      ridgePrediction net X (predict net X uStar + z) lam hn hlam‖ ≤
      batchNoiseGap net X uStar η lam A L M E Bz T := by
    unfold trainedBatchOutput batchNoiseGap
    exact batch_trained_ridge_gap net X (predict net X uStar + z) η lam hn hlam hη
      hA hL hM hE hS hdecay hstep hW hσ hLip hX hinit T
  have hδ : 0 ≤ batchNoiseGap net X uStar η lam A L M E Bz T := le_trans (norm_nonneg _) hgap
  exact sq_norm_le_double
    (trainedBatchOutput net X (predict net X uStar + z) η lam T)
    (ridgePrediction net X (predict net X uStar + z) lam hn hlam)
    (predict net X uStar) hδ hgap

/-- **Main Multi-Observation Statistical Generalization Bound for Nonlinear MLP Training.**
For fixed inputs `X : Fin n → Fin d → ℝ` and labels `y = F₀ + J₀ uStar + z` with
`Assumptions.World.Sampling.IsotropicNoise μ σ` satisfying `‖z‖ ≤ Bz` almost surely, the expected
in-sample MSE of the `T`-step nonlinear batch GD network is bounded by twice the fixed-design
initial-Jacobian ridge risk plus `2 δ² / n`. -/
theorem batch_trained_expected_mse (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (uStar : Parameters (m * d)) (η lam : ℝ) {A L M E Bz : ℝ}
    (hn : 0 < n) (hlam : 0 < lam) (hη : 0 < η)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hM : 0 ≤ M) (hE : 0 ≤ E) (hBz : 0 ≤ Bz)
    (hdecay : |1 - η * lam| ≤ 1)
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
        2 * (batchNoiseGap net X uStar η lam A L M E Bz T) ^ 2 / n := by
  let δ := batchNoiseGap net X uStar η lam A L M E Bz T
  have hpoint : ∀ᵐ z ∂μ,
      ‖trainedBatchOutput net X (predict net X uStar + z) η lam T - predict net X uStar‖ ^ 2 ≤
        2 * ‖ridgePrediction net X (predict net X uStar + z) lam hn hlam -
          predict net X uStar‖ ^ 2 + 2 * δ ^ 2 := by
    filter_upwards [hz_ae] with z hz
    exact batch_trained_pointwise_error_le net X uStar z η lam hn hlam hη
      hA hL hM hE hBz hdecay hstep hW hσ hLip hX hz T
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

/-- Corollary replacing the ridge degrees of freedom with any upper bound `r`
on the rank of the initial-Jacobian design operator `design net X`. -/
theorem batch_trained_expected_mse_of_rank (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (uStar : Parameters (m * d)) (η lam : ℝ) {A L M E Bz : ℝ}
    (hn : 0 < n) (hlam : 0 < lam) (hη : 0 < η)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hM : 0 ≤ M) (hE : 0 ≤ E) (hBz : 0 ≤ Bz)
    (hdecay : |1 - η * lam| ≤ 1)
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
        2 * (batchNoiseGap net X uStar η lam A L M E Bz T) ^ 2 / n := by
  have hmse := batch_trained_expected_mse net X uStar η lam hn hlam hη
    hA hL hM hE hBz hdecay hstep hW hσ hLip hX hnoise hz_ae T hint_trained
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

/-! ## 3. First-Class `TheoremFamily` Records & Kernel-Checked `Dominates` Edge -/

/-- Setup record for finite-horizon nonlinear batch-trained MLP statistical MSE bounds. -/
structure BatchRiskInstance (d m n : ℕ) where
  net : SmoothTwoLayerMLP d m
  X : Fin n → Fin d → ℝ
  uStar : Parameters (m * d)
  η : ℝ
  lam : ℝ
  A : ℝ
  L : ℝ
  M : ℝ
  E : ℝ
  Bz : ℝ
  μ : Measure (Parameters n)
  σ : ℝ
  T : ℕ
  r : ℕ

/-- Admissible region for `BatchRiskInstance` (degrees-of-freedom bound). -/
def batchRiskRegion (d m n : ℕ) : Set (BatchRiskInstance d m n) :=
  {s | 0 < n ∧ 0 < s.lam ∧ 0 < s.η ∧
    0 ≤ s.A ∧ 0 ≤ s.L ∧ 0 ≤ s.M ∧ 0 ≤ s.E ∧ 0 ≤ s.Bz ∧
    |1 - s.η * s.lam| ≤ 1 ∧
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

/-- Stricter region adding an explicit Jacobian rank cap `rank(J₀) ≤ s.r`. -/
def batchRiskRankRegion (d m n : ℕ) : Set (BatchRiskInstance d m n) :=
  {s | s ∈ batchRiskRegion d m n ∧
    Module.finrank ℝ (LinearMap.range (design s.net s.X).toLinearMap) ≤ s.r}

/-- First-class `TheoremFamily` packaging `batch_trained_expected_mse`. -/
def batchTrainedExpectedMSEFamily (d m n : ℕ) : TheoremFamily (BatchRiskInstance d m n) where
  region := batchRiskRegion d m n
  conclusion := fun s =>
    ∀ (hn : 0 < n) (hlam : 0 < s.lam),
      (∫ z, ‖trainedBatchOutput s.net s.X (predict s.net s.X s.uStar + z) s.η s.lam s.T -
        predict s.net s.X s.uStar‖ ^ 2 ∂s.μ) / n ≤
        2 * ((s.lam / 4) * ‖s.uStar‖ ^ 2 +
          s.σ ^ 2 * degreesOfFreedom (design s.net s.X) (n : ℝ)⁻¹ s.lam
            (inv_pos.mpr (Nat.cast_pos.mpr hn)) hlam / n) +
          2 * (batchNoiseGap s.net s.X s.uStar s.η s.lam s.A s.L s.M s.E s.Bz s.T) ^ 2 / n
  family := .generalization
  signature := {
    observable := .populationRisk
    operator := .valueBound
    quantifier := .expectation
    modality := .upper
  }
  proved := fun s hs hn hlam => by
    rcases hs with ⟨_, _, hη, hA, hL, hM, hE, hBz, hdecay, hstep, hW, hσ, hLip, hX,
      hprob, hnoise, hz_ae, hint⟩
    have : IsProbabilityMeasure s.μ := hprob
    exact batch_trained_expected_mse s.net s.X s.uStar s.η s.lam hn hlam hη
      hA hL hM hE hBz hdecay hstep hW hσ hLip hX hnoise hz_ae s.T hint

/-- First-class `TheoremFamily` packaging `batch_trained_expected_mse_of_rank`. -/
def batchTrainedExpectedMSERankFamily (d m n : ℕ) : TheoremFamily (BatchRiskInstance d m n) where
  region := batchRiskRankRegion d m n
  conclusion := fun s =>
    ∀ (_ : 0 < n) (_ : 0 < s.lam),
      (∫ z, ‖trainedBatchOutput s.net s.X (predict s.net s.X s.uStar + z) s.η s.lam s.T -
        predict s.net s.X s.uStar‖ ^ 2 ∂s.μ) / n ≤
        2 * ((s.lam / 4) * ‖s.uStar‖ ^ 2 + s.σ ^ 2 * (s.r : ℝ) / n) +
          2 * (batchNoiseGap s.net s.X s.uStar s.η s.lam s.A s.L s.M s.E s.Bz s.T) ^ 2 / n
  family := .generalization
  signature := {
    observable := .populationRisk
    operator := .valueBound
    quantifier := .expectation
    modality := .upper
  }
  proved := fun s hs hn hlam => by
    rcases hs with ⟨⟨_, _, hη, hA, hL, hM, hE, hBz, hdecay, hstep, hW, hσ, hLip, hX,
      hprob, hnoise, hz_ae, hint⟩, hr⟩
    have : IsProbabilityMeasure s.μ := hprob
    exact batch_trained_expected_mse_of_rank s.net s.X s.uStar s.η s.lam hn hlam hη
      hA hL hM hE hBz hdecay hstep hW hσ hLip hX hnoise hz_ae s.T hint hr

/-- **Kernel-checked dominance edge**: the degrees-of-freedom nonlinear batch MLP risk bound
strictly dominates the Jacobian-rank-capped bound (`batchTrainedExpectedMSEFamily ⪰ rank`). -/
theorem batchTrainedExpectedMSEFamily_dominates_rank (d m n : ℕ) :
    Dominates (batchTrainedExpectedMSEFamily d m n).toClaimSpec
      (batchTrainedExpectedMSERankFamily d m n).toClaimSpec := by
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

end OpenTheory.Theorems.Generalization.MLPBatchRisk
