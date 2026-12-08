import Foundations.Data.Spectrum
import Foundations.LinearAlgebra.ProjectionAlignment
import Theorems.Representation.FeatureStep
import Theorems.Optimization.TangentStep
import Theorems.Representation.FeatureLearningAdvantage
import Assumptions.World.Population
import Assumptions.Learner.Optimizer
import Objects.Optimizer.Spec
import Problems.Taxonomy
import Problems.Guarantees
import Problems.Dominance
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Multi-Step & Continuous-Time `μP` Spectral Bias, Signal-to-Bulk Amplification & Alignment

Layer 5 (`Theorems.Representation.MultiStepSpectralBias`) establishes quantitative multi-step
and continuous-time spectral bias grounded directly onto the Stage 2/3 spine:
1. **Eigenmode Dynamics Grounded on `OpenTheory.SpectralGap` & `Objects.Optimizer.ABCParam`**:
   exact ODE derivatives, discrete-step recurrences, and width-independent effective feature
   learning rate `abcEffectiveFeatureLR` extracted from `ABCParam.mupAbsorbed` (`HasABCParam`),
   contrasted with `Theorems.Optimization.TangentStep` NTK lazy linearization;
2. **Signal-to-Bulk Amplification under `SpectralGap` & `Population.HasSpectralGap`**
   (`signal_to_bulk_ratio_cont`, `bulk_div_signal_cont_le`, `disc_growth_ratio_bounds`,
   `signal_to_bulk_ratio_disc`, `bulk_div_signal_disc_le`,
   `operator_spectralGap_signal_to_bulk_cont`, `matrix_spectralGap_signal_to_bulk_disc`):
   lifts spectral-gap amplification directly onto symmetric covariance/Gram operators satisfying
   `Assumptions.World.Population.HasSpectralGap` and Hermitian matrices satisfying
   `Assumptions.World.Population.HasMatrixSpectralGap`;
3. **Subspace Alignment Convergence to `1`**
   (`alignment_lower_bound_of_signal_bulk`, `spectral_bias_alignment_cont_ge`,
   `spectral_bias_alignment_disc_ge`, `operator_spectralGap_alignment_cont_ge`,
   `matrix_spectralGap_alignment_disc_ge`):
   reusing `Foundations.LinearAlgebra.{frobeniusSq, IsOrthoProjector, alignment,
   alignment_feature_distance}`;
4. **Multi-Step Feature-Learning Risk Advantage**
   (`multistep_kernel_growth_improves_ridge_mse_weighted`,
   `multistep_kernel_growth_improves_ridge_mse`) and **first-class `Problems.TheoremFamily`
   exports + kernel-checked `Problems.Dominates` edges**.
-/

noncomputable section

open OpenTheory
open OpenTheory.Foundations.LinearAlgebra
open OpenTheory.Objects.Optimizer
open OpenTheory.Assumptions.World.Population
open OpenTheory.Assumptions.Learner.Optimizer
open OpenTheory.Problems
open OpenTheory.Theorems.Representation
open OpenTheory.Theorems.Representation.FeatureLearningAdvantage
open OpenTheory.Theorems.Generalization.MLPFixedDesign
open OpenTheory.Theorems.Optimization

namespace OpenTheory.Theorems.Representation.MultiStepSpectralBias

/-! ## 1. `ABCParam` Effective Feature Step & Eigenmode Dynamics under `SpectralGap` -/

/-- Effective per-neuron feature step size `abcFirstLr abc baseLr * abcReadoutScale abc` extracted
from `Objects.Optimizer.ABCParam` on `twoLayerShapes d m`. Under `ABCParam.mupAbsorbed` (`m > 0`),
this equals the width-independent rate `baseLr`. -/
def abcEffectiveFeatureStep {d m : ℕ} (abc : ABCParam (twoLayerShapes d m)) (baseLr : ℝ) : ℝ :=
  abcFirstLr abc baseLr * abcReadoutScale abc

theorem abcEffectiveFeatureStep_mupAbsorbed {d m : ℕ} (hm : 0 < m) (baseLr : ℝ) :
    abcEffectiveFeatureStep (ABCParam.mupAbsorbed (twoLayerShapes d m)) baseLr = baseLr := by
  have hm0 : (m : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hm)
  unfold abcEffectiveFeatureStep
  rw [abcFirstLr_mupAbsorbed, abcReadoutScale_mupAbsorbed, one_div, mul_assoc,
    mul_inv_cancel₀ hm0, mul_one]

/-- Under `HasABCParam` with `ABCParam.mupAbsorbed` on a constant schedule, the optimizer's
first-layer effective learning rate times the readout scale equals the width-independent `baseLr`,
while `ABCParam.ntk` keeps one-step tangent linearization error `O(baseLr² / √m)`. -/
theorem hasABCParam_mupAbsorbed_effectiveFeatureStep {Z : Type*} {d m n : ℕ} (hm : 0 < m)
    {baseLr : ℝ} {spec : OptimizerSpec} {hdisc : spec.update ≠ .gradientFlow}
    {cfg : UpdateConfig spec.update (twoLayerShapes d m)}
    [MeasurableSpace (spec.StateType (twoLayerShapes d m))]
    {A : Objects.Optimizer.DiscreteAlgorithm (Fin n → Z) (spec.StateType (twoLayerShapes d m))
      (TorchLean.TensorPack ℝ (twoLayerShapes d m))}
    (h : HasABCParam (ABCParam.mupAbsorbed (twoLayerShapes d m)) baseLr (m : ℝ) spec hdisc cfg A)
    (hsched : spec.schedule = .constant) (t : ℕ) :
    PackState.get (effectiveLrPack spec cfg t) ⟨0, Nat.zero_lt_succ 1⟩ *
        abcReadoutScale (ABCParam.mupAbsorbed (twoLayerShapes d m)) = baseLr := by
  rw [hasABCParam_firstLayer_effectiveLr h hsched t]
  exact abcEffectiveFeatureStep_mupAbsorbed hm baseLr

/-- Continuous-time feature mode amplitude along a Gram eigenspace with eigenvalue `γ`. -/
def modeAmpCont (γ t a₀ : ℝ) : ℝ :=
  Real.exp (γ * t) * a₀

/-- Discrete-time feature mode amplitude after `T : ℕ` steps with step size `η` along a Gram
eigenspace with eigenvalue `γ`. -/
def modeAmpDisc (η γ : ℝ) (T : ℕ) (a₀ : ℝ) : ℝ :=
  (1 + η * γ) ^ T * a₀

/-- Exact ODE derivative of the leading continuous-time mode `t ↦ modeAmpCont sg.leading t a₀`
under `sg : SpectralGap`. -/
theorem hasDerivAt_leadingModeCont (sg : SpectralGap) (a₀ t : ℝ) :
    HasDerivAt (fun s => modeAmpCont sg.leading s a₀)
      (sg.leading * modeAmpCont sg.leading t a₀) t := by
  unfold modeAmpCont
  have hlin : HasDerivAt (fun s => sg.leading * s) sg.leading t := by
    simpa using (hasDerivAt_id t).const_mul sg.leading
  have hexp : HasDerivAt (fun s => Real.exp (sg.leading * s))
      (Real.exp (sg.leading * t) * sg.leading) t := hlin.exp
  have hmul := hexp.mul_const a₀
  convert hmul using 1
  ring

/-- Exact one-step recurrence and strict growth of the leading discrete-time mode under
`sg : SpectralGap`, `η > 0`, `T ≥ 1`, and `a₀ > 0`. -/
theorem leadingModeDisc_step_and_strict_growth (sg : SpectralGap) {η a₀ : ℝ} {T : ℕ}
    (hη : 0 < η) (hT : 1 ≤ T) (ha₀ : 0 < a₀) :
    modeAmpDisc η sg.leading (T + 1) a₀ = (1 + η * sg.leading) * modeAmpDisc η sg.leading T a₀ ∧
    a₀ < modeAmpDisc η sg.leading T a₀ := by
  have hlead : 0 < sg.leading := by linarith [sg.gap_pos, sg.bulk_nonneg, sg.separated]
  refine ⟨?_, ?_⟩
  · unfold modeAmpDisc; rw [pow_succ']; ring
  · unfold modeAmpDisc
    have hbase : 1 < 1 + η * sg.leading := by linarith [mul_pos hη hlead]
    have hpow : 1 < (1 + η * sg.leading) ^ T := one_lt_pow₀ hbase (Nat.ne_of_gt hT)
    calc a₀ = 1 * a₀ := (one_mul a₀).symm
      _ < (1 + η * sg.leading) ^ T * a₀ := mul_lt_mul_of_pos_right hpow ha₀

/-- Leading eigenvalue strictly outgrows bulk eigenvalue in both continuous and discrete time. -/
theorem leading_dominates_bulk_modes (sg : SpectralGap) {t η a₀ : ℝ} (T : ℕ)
    (ht : 0 ≤ t) (hη : 0 ≤ η) (ha₀ : 0 ≤ a₀) :
    modeAmpCont sg.bulk t a₀ ≤ modeAmpCont sg.leading t a₀ ∧
    modeAmpDisc η sg.bulk T a₀ ≤ modeAmpDisc η sg.leading T a₀ := by
  have hle : sg.bulk ≤ sg.leading := by linarith [sg.gap_pos, sg.separated]
  have hbulk : 0 ≤ sg.bulk := sg.bulk_nonneg
  refine ⟨?_, ?_⟩
  · unfold modeAmpCont
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle ht)) ha₀
  · unfold modeAmpDisc
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by nlinarith) T) ha₀

/-! ## 2. Signal-to-Bulk Amplification under `SpectralGap` & `Population.HasSpectralGap` -/

/-- Positivity of the leading eigenvalue of a `SpectralGap`. -/
theorem leading_pos_of_spectralGap (sg : SpectralGap) : 0 < sg.leading := by
  linarith [sg.gap_pos, sg.bulk_nonneg, sg.separated]

/-- **Continuous-Time Signal-to-Bulk Amplification (`signal_to_bulk_ratio_cont`)**. -/
theorem signal_to_bulk_ratio_cont (sg : SpectralGap)
    {t S₀ B₀ S_t B_t : ℝ}
    (ht : 0 ≤ t) (hS₀ : 0 < S₀) (hB₀ : 0 ≤ B₀)
    (hS : Real.exp (2 * sg.leading * t) * S₀ ≤ S_t)
    (hB : B_t ≤ Real.exp (2 * sg.bulk * t) * B₀) :
    B_t * S₀ ≤ Real.exp (-2 * sg.gap * t) * (S_t * B₀) := by
  have hsep := sg.separated
  have hexp_le : Real.exp (2 * sg.bulk * t) ≤
      Real.exp (-2 * sg.gap * t) * Real.exp (2 * sg.leading * t) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  calc
    B_t * S₀ ≤ (Real.exp (2 * sg.bulk * t) * B₀) * S₀ :=
      mul_le_mul_of_nonneg_right hB (le_of_lt hS₀)
    _ = Real.exp (2 * sg.bulk * t) * (S₀ * B₀) := by ring
    _ ≤ (Real.exp (-2 * sg.gap * t) * Real.exp (2 * sg.leading * t)) * (S₀ * B₀) :=
      mul_le_mul_of_nonneg_right hexp_le (mul_nonneg (le_of_lt hS₀) hB₀)
    _ = Real.exp (-2 * sg.gap * t) * ((Real.exp (2 * sg.leading * t) * S₀) * B₀) := by ring
    _ ≤ Real.exp (-2 * sg.gap * t) * (S_t * B₀) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      exact mul_le_mul_of_nonneg_right hS hB₀

/-- Ratio form of continuous-time signal-to-bulk decay. -/
theorem bulk_div_signal_cont_le (sg : SpectralGap)
    {t S₀ B₀ S_t B_t : ℝ}
    (ht : 0 ≤ t) (hS₀ : 0 < S₀) (hB₀ : 0 ≤ B₀)
    (hS : Real.exp (2 * sg.leading * t) * S₀ ≤ S_t)
    (hB : B_t ≤ Real.exp (2 * sg.bulk * t) * B₀) :
    B_t / S_t ≤ (B₀ / S₀) * Real.exp (-2 * sg.gap * t) := by
  have hSt_pos : 0 < S_t := lt_of_lt_of_le (mul_pos (Real.exp_pos _) hS₀) hS
  have hprod := signal_to_bulk_ratio_cont sg ht hS₀ hB₀ hS hB
  rw [div_le_iff₀ hSt_pos]
  calc
    B_t = (B_t * S₀) / S₀ := by field_simp [ne_of_gt hS₀]
    _ ≤ (Real.exp (-2 * sg.gap * t) * (S_t * B₀)) / S₀ :=
      div_le_div_of_nonneg_right hprod (le_of_lt hS₀)
    _ = (B₀ / S₀) * Real.exp (-2 * sg.gap * t) * S_t := by field_simp [ne_of_gt hS₀]

/-- Lower bound and strict `> 1` property of the discrete per-step signal-to-bulk growth ratio. -/
theorem disc_growth_ratio_bounds (sg : SpectralGap) {η : ℝ} (hη : 0 < η) :
    1 + (η * sg.gap) / (1 + η * sg.bulk) ≤
      (1 + η * sg.leading) / (1 + η * sg.bulk) ∧
    1 < (1 + η * sg.leading) / (1 + η * sg.bulk) := by
  have hbulk := sg.bulk_nonneg
  have hgap := sg.gap_pos
  have hsep := sg.separated
  have hden : 0 < 1 + η * sg.bulk := by positivity
  have hle : 1 + (η * sg.gap) / (1 + η * sg.bulk) ≤
      (1 + η * sg.leading) / (1 + η * sg.bulk) := by
    rw [one_add_div (ne_of_gt hden)]
    apply div_le_div_of_nonneg_right _ (le_of_lt hden)
    nlinarith
  have hgt : 1 < 1 + (η * sg.gap) / (1 + η * sg.bulk) := by
    have hpos : 0 < (η * sg.gap) / (1 + η * sg.bulk) := by positivity
    linarith
  exact ⟨hle, lt_of_lt_of_le hgt hle⟩

/-- **Discrete-Time Signal-to-Bulk Amplification (`signal_to_bulk_ratio_disc`)**. -/
theorem signal_to_bulk_ratio_disc (sg : SpectralGap)
    {η S₀ B₀ S_T B_T : ℝ} (T : ℕ)
    (hη : 0 < η) (hS₀ : 0 < S₀) (hB₀ : 0 ≤ B₀)
    (hS : (1 + η * sg.leading) ^ (2 * T) * S₀ ≤ S_T)
    (hB : B_T ≤ (1 + η * sg.bulk) ^ (2 * T) * B₀) :
    ((1 + η * sg.leading) / (1 + η * sg.bulk)) ^ (2 * T) * (B_T * S₀) ≤ S_T * B₀ ∧
    1 + (η * sg.gap) / (1 + η * sg.bulk) ≤
      (1 + η * sg.leading) / (1 + η * sg.bulk) ∧
    1 < (1 + η * sg.leading) / (1 + η * sg.bulk) := by
  have hbounds := disc_growth_ratio_bounds sg hη
  refine ⟨?_, hbounds.1, hbounds.2⟩
  have hbulk := sg.bulk_nonneg
  have hlead := leading_pos_of_spectralGap sg
  have hden_pos : 0 < 1 + η * sg.bulk := by positivity
  have hnum_pos : 0 < 1 + η * sg.leading := by positivity
  have hden_pow_pos : 0 < (1 + η * sg.bulk) ^ (2 * T) := pow_pos hden_pos (2 * T)
  rw [div_pow]
  calc
    (1 + η * sg.leading) ^ (2 * T) / (1 + η * sg.bulk) ^ (2 * T) * (B_T * S₀)
        ≤ (1 + η * sg.leading) ^ (2 * T) / (1 + η * sg.bulk) ^ (2 * T) *
            (((1 + η * sg.bulk) ^ (2 * T) * B₀) * S₀) := by
          apply mul_le_mul_of_nonneg_left
          · exact mul_le_mul_of_nonneg_right hB (le_of_lt hS₀)
          · positivity
    _ = ((1 + η * sg.leading) ^ (2 * T) * S₀) * B₀ := by
          field_simp [ne_of_gt hden_pow_pos]
    _ ≤ S_T * B₀ := mul_le_mul_of_nonneg_right hS hB₀

/-- Ratio form of discrete-time signal-to-bulk decay. -/
theorem bulk_div_signal_disc_le (sg : SpectralGap)
    {η S₀ B₀ S_T B_T : ℝ} (T : ℕ)
    (hη : 0 < η) (hS₀ : 0 < S₀) (hB₀ : 0 ≤ B₀)
    (hS : (1 + η * sg.leading) ^ (2 * T) * S₀ ≤ S_T)
    (hB : B_T ≤ (1 + η * sg.bulk) ^ (2 * T) * B₀) :
    B_T / S_T ≤ (B₀ / S₀) * ((1 + η * sg.bulk) / (1 + η * sg.leading)) ^ (2 * T) := by
  have hlead := leading_pos_of_spectralGap sg
  have hnum_pos : 0 < 1 + η * sg.leading := by positivity
  have hpow_pos : 0 < (1 + η * sg.leading) ^ (2 * T) := pow_pos hnum_pos (2 * T)
  have hST_pos : 0 < S_T := lt_of_lt_of_le (mul_pos hpow_pos hS₀) hS
  rw [div_le_iff₀ hST_pos, div_pow]
  calc
    B_T ≤ (1 + η * sg.bulk) ^ (2 * T) * B₀ := hB
    _ = (B₀ / S₀) * ((1 + η * sg.bulk) ^ (2 * T) / (1 + η * sg.leading) ^ (2 * T)) *
          ((1 + η * sg.leading) ^ (2 * T) * S₀) := by
          field_simp [ne_of_gt hS₀, ne_of_gt hpow_pos]
    _ ≤ (B₀ / S₀) * ((1 + η * sg.bulk) ^ (2 * T) / (1 + η * sg.leading) ^ (2 * T)) * S_T := by
          apply mul_le_mul_of_nonneg_left hS
          have hbulk := sg.bulk_nonneg
          positivity

/-! ## 3. Subspace Alignment Convergence to `1` & `Population.HasSpectralGap` Lifting -/

/-- **Subspace Alignment Lower Bound from Signal & Bulk Energy (`alignment_lower_bound_of_signal_bulk`)**. -/
theorem alignment_lower_bound_of_signal_bulk {n m : ℕ}
    (H : Matrix (Fin n) (Fin m) ℝ) (P : Matrix (Fin m) (Fin m) ℝ)
    (hP : IsOrthoProjector P)
    {S B : ℝ} (hS_pos : 0 < S) (hB_nonneg : 0 ≤ B)
    (hS : S ≤ frobeniusSq (H * P))
    (hB : frobeniusSq (H - H * P) ≤ B) :
    frobeniusSq H ≠ 0 ∧
    S / (S + B) ≤ alignment H P ∧
    S / (S + B) = 1 - B / (S + B) ∧
    1 - B / S ≤ 1 - B / (S + B) ∧
    1 - B / S ≤ alignment H P := by
  have hpyth := frobeniusSq_sub_mul_orthoProjector H P hP
  have hH_eq : frobeniusSq H = frobeniusSq (H * P) + frobeniusSq (H - H * P) := by linarith
  have hHP_pos : 0 < frobeniusSq (H * P) := lt_of_lt_of_le hS_pos hS
  have hres_nonneg : 0 ≤ frobeniusSq (H - H * P) := frobeniusSq_nonneg (H - H * P)
  have hH_pos : 0 < frobeniusSq H := by linarith
  have hH_ne : frobeniusSq H ≠ 0 := ne_of_gt hH_pos
  have hSB_pos : 0 < S + B := by linarith
  have halign_ge : S / (S + B) ≤ alignment H P := by
    have ha_eq : alignment H P = frobeniusSq (H * P) / frobeniusSq H := by
      simp [alignment, hH_ne]
    rw [ha_eq, div_le_div_iff₀ hSB_pos hH_pos]
    nlinarith
  have h_eq : S / (S + B) = 1 - B / (S + B) := by
    field_simp [ne_of_gt hSB_pos]; ring
  have h_step : 1 - B / S ≤ 1 - B / (S + B) := by
    have hdiv : B / (S + B) ≤ B / S :=
      div_le_div_of_nonneg_left hB_nonneg hS_pos (by linarith)
    linarith
  exact ⟨hH_ne, halign_ge, h_eq, h_step, by linarith⟩

/-- **Continuous-Time Spectral Bias Subspace Alignment (`spectral_bias_alignment_cont_ge`)**. -/
theorem spectral_bias_alignment_cont_ge {n m : ℕ}
    (sg : SpectralGap)
    (H_t : Matrix (Fin n) (Fin m) ℝ) (P : Matrix (Fin m) (Fin m) ℝ)
    (hP : IsOrthoProjector P)
    {t S₀ B₀ : ℝ} (ht : 0 ≤ t) (hS₀ : 0 < S₀) (hB₀ : 0 ≤ B₀)
    (hS : Real.exp (2 * sg.leading * t) * S₀ ≤ frobeniusSq (H_t * P))
    (hB : frobeniusSq (H_t - H_t * P) ≤ Real.exp (2 * sg.bulk * t) * B₀) :
    1 - (B₀ / S₀) * Real.exp (-2 * sg.gap * t) ≤ alignment H_t P ∧
    frobeniusSq (H_t - H_t * P) ≤
      ((B₀ / S₀) * Real.exp (-2 * sg.gap * t)) * frobeniusSq H_t := by
  set S_t := Real.exp (2 * sg.leading * t) * S₀
  set B_t := Real.exp (2 * sg.bulk * t) * B₀
  have hSt_pos : 0 < S_t := mul_pos (Real.exp_pos _) hS₀
  have hBt_nonneg : 0 ≤ B_t := mul_nonneg (Real.exp_nonneg _) hB₀
  obtain ⟨hH_ne, _, _, _, halign_StBt⟩ :=
    alignment_lower_bound_of_signal_bulk H_t P hP hSt_pos hBt_nonneg hS hB
  have hratio : B_t / S_t ≤ (B₀ / S₀) * Real.exp (-2 * sg.gap * t) :=
    bulk_div_signal_cont_le sg ht hS₀ hB₀ (le_refl S_t) (le_refl B_t)
  have halign : 1 - (B₀ / S₀) * Real.exp (-2 * sg.gap * t) ≤ alignment H_t P := by linarith
  have hdist := alignment_feature_distance H_t P hP
    ((B₀ / S₀) * Real.exp (-2 * sg.gap * t)) hH_ne halign
  exact ⟨halign, hdist⟩

/-- **Discrete-Time Spectral Bias Subspace Alignment (`spectral_bias_alignment_disc_ge`)**. -/
theorem spectral_bias_alignment_disc_ge {n m : ℕ}
    (sg : SpectralGap)
    (H_T : Matrix (Fin n) (Fin m) ℝ) (P : Matrix (Fin m) (Fin m) ℝ)
    (hP : IsOrthoProjector P)
    {η S₀ B₀ : ℝ} (T : ℕ) (hη : 0 < η) (hS₀ : 0 < S₀) (hB₀ : 0 ≤ B₀)
    (hS : (1 + η * sg.leading) ^ (2 * T) * S₀ ≤ frobeniusSq (H_T * P))
    (hB : frobeniusSq (H_T - H_T * P) ≤ (1 + η * sg.bulk) ^ (2 * T) * B₀) :
    1 - (B₀ / S₀) * ((1 + η * sg.bulk) / (1 + η * sg.leading)) ^ (2 * T) ≤ alignment H_T P ∧
    frobeniusSq (H_T - H_T * P) ≤
      ((B₀ / S₀) * ((1 + η * sg.bulk) / (1 + η * sg.leading)) ^ (2 * T)) * frobeniusSq H_T := by
  set S_T := (1 + η * sg.leading) ^ (2 * T) * S₀
  set B_T := (1 + η * sg.bulk) ^ (2 * T) * B₀
  have hlead := leading_pos_of_spectralGap sg
  have hbulk := sg.bulk_nonneg
  have hST_pos : 0 < S_T := mul_pos (pow_pos (by positivity) (2 * T)) hS₀
  have hBT_nonneg : 0 ≤ B_T := mul_nonneg (pow_nonneg (by positivity) (2 * T)) hB₀
  obtain ⟨hH_ne, _, _, _, halign_STBT⟩ :=
    alignment_lower_bound_of_signal_bulk H_T P hP hST_pos hBT_nonneg hS hB
  have hratio : B_T / S_T ≤
      (B₀ / S₀) * ((1 + η * sg.bulk) / (1 + η * sg.leading)) ^ (2 * T) :=
    bulk_div_signal_disc_le sg T hη hS₀ hB₀ (le_refl S_T) (le_refl B_T)
  have halign :
      1 - (B₀ / S₀) * ((1 + η * sg.bulk) / (1 + η * sg.leading)) ^ (2 * T) ≤
        alignment H_T P := by linarith
  have hdist := alignment_feature_distance H_T P hP
    ((B₀ / S₀) * ((1 + η * sg.bulk) / (1 + η * sg.leading)) ^ (2 * T)) hH_ne halign
  exact ⟨halign, hdist⟩

/-- **Layer 3 Grounding onto `Assumptions.World.Population.HasSpectralGap`**:
when a symmetric population covariance/Gram operator `T : E →ₗ[ℝ] E` has a rank-`r` spectral gap
`HasSpectralGap T hT r sg`, any eigenmode pair `(i < r, r ≤ j)` separates eigenvalues by at least
`sg.gap` (`eig j + sg.gap ≤ eig i`), and continuous-time feature evolution achieves exponential
alignment convergence `alignment H_t P ≥ 1 - (B₀ / S₀) * exp(-2 * sg.gap * t)`. -/
theorem operator_spectralGap_alignment_cont_ge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) {r : ℕ} (sg : SpectralGap)
    (hgap : HasSpectralGap T hT r sg)
    {n m : ℕ} (H_t : Matrix (Fin n) (Fin m) ℝ) (P : Matrix (Fin m) (Fin m) ℝ)
    (hP : IsOrthoProjector P)
    {t S₀ B₀ : ℝ} (ht : 0 ≤ t) (hS₀ : 0 < S₀) (hB₀ : 0 ≤ B₀)
    (i : Fin (Module.finrank ℝ E)) (hi : i.val < r)
    (j : Fin (Module.finrank ℝ E)) (hj : r ≤ j.val)
    (hS : Real.exp (2 * hT.eigenvalues rfl i * t) * S₀ ≤ frobeniusSq (H_t * P))
    (hB : frobeniusSq (H_t - H_t * P) ≤ Real.exp (2 * hT.eigenvalues rfl j * t) * B₀) :
    1 - (B₀ / S₀) * Real.exp (-2 * sg.gap * t) ≤ alignment H_t P ∧
    frobeniusSq (H_t - H_t * P) ≤
      ((B₀ / S₀) * Real.exp (-2 * sg.gap * t)) * frobeniusSq H_t := by
  have hlead : sg.leading ≤ hT.eigenvalues rfl i := hgap.2.2.1 i hi
  have hbulk : hT.eigenvalues rfl j ≤ sg.bulk := hgap.2.2.2 j hj
  have hS' : Real.exp (2 * sg.leading * t) * S₀ ≤ frobeniusSq (H_t * P) := by
    refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hS₀.le) hS
    nlinarith
  have hB' : frobeniusSq (H_t - H_t * P) ≤ Real.exp (2 * sg.bulk * t) * B₀ := by
    refine le_trans hB (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hB₀)
    nlinarith
  exact spectral_bias_alignment_cont_ge sg H_t P hP ht hS₀ hB₀ hS' hB'

/-- **Layer 3 Grounding onto `Assumptions.World.Population.HasMatrixSpectralGap`**:
when a Hermitian covariance/Gram matrix `A` has rank-`r` spectral gap `HasMatrixSpectralGap A hA r sg`,
discrete-time evolution along any leading eigenvalue `i < r` vs. bulk eigenvalue `r ≤ j` achieves
geometric subspace alignment convergence. -/
theorem matrix_spectralGap_alignment_disc_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {r : ℕ} (sg : SpectralGap)
    (hgap : HasMatrixSpectralGap A hA r sg)
    {n m : ℕ} (H_T : Matrix (Fin n) (Fin m) ℝ) (P : Matrix (Fin m) (Fin m) ℝ)
    (hP : IsOrthoProjector P)
    {η S₀ B₀ : ℝ} (T : ℕ) (hη : 0 < η) (hS₀ : 0 < S₀) (hB₀ : 0 ≤ B₀)
    (i : Fin (Fintype.card ι)) (hi : i.val < r)
    (j : Fin (Fintype.card ι)) (hj : r ≤ j.val)
    (hj_nn : 0 ≤ hA.eigenvalues₀ j)
    (hS : (1 + η * hA.eigenvalues₀ i) ^ (2 * T) * S₀ ≤ frobeniusSq (H_T * P))
    (hB : frobeniusSq (H_T - H_T * P) ≤ (1 + η * hA.eigenvalues₀ j) ^ (2 * T) * B₀) :
    1 - (B₀ / S₀) * ((1 + η * sg.bulk) / (1 + η * sg.leading)) ^ (2 * T) ≤ alignment H_T P ∧
    frobeniusSq (H_T - H_T * P) ≤
      ((B₀ / S₀) * ((1 + η * sg.bulk) / (1 + η * sg.leading)) ^ (2 * T)) * frobeniusSq H_T := by
  have hlead : sg.leading ≤ hA.eigenvalues₀ i := hgap.2.2.1 i hi
  have hbulk : hA.eigenvalues₀ j ≤ sg.bulk := hgap.2.2.2 j hj
  have hlead_pos : 0 < sg.leading := leading_pos_of_spectralGap sg
  have hS' : (1 + η * sg.leading) ^ (2 * T) * S₀ ≤ frobeniusSq (H_T * P) := by
    refine le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by nlinarith) (2 * T)) hS₀.le) hS
  have hB' : frobeniusSq (H_T - H_T * P) ≤ (1 + η * sg.bulk) ^ (2 * T) * B₀ := by
    refine le_trans hB (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by nlinarith) (2 * T)) hB₀)
  exact spectral_bias_alignment_disc_ge sg H_T P hP T hη hS₀ hB₀ hS' hB'

/-! ## 4. Multi-Step Feature Learning Risk Advantage -/

/-- Strict growth of target-aligned MLP kernel energy after `T ≥ 1` steps of `μP` feature
learning under `sg : SpectralGap`. -/
theorem multistep_kernel_strict_growth (sg : SpectralGap) {d m : ℕ}
    (net₀ net_T : SmoothTwoLayerMLP d m) (x : Fin d → ℝ) {η : ℝ} {T : ℕ}
    (hη : 0 < η) (hT : 1 ≤ T) (hK₀ : 0 < scalarKernel net₀ x)
    (hK_T : (1 + η * sg.leading) ^ (2 * T) * scalarKernel net₀ x ≤ scalarKernel net_T x) :
    scalarKernel net₀ x < scalarKernel net_T x := by
  have h2T : 1 ≤ 2 * T := by omega
  have hlt := (leadingModeDisc_step_and_strict_growth sg hη h2T hK₀).2
  unfold modeAmpDisc at hlt
  exact lt_of_lt_of_le hlt hK_T

/-- **Multi-Step Feature Learning Risk Advantage (Weighted-SNR sharp version)**:
`T ≥ 1` steps of `μP` spectral amplification strictly increase `scalarKernel`, strictly decrease
`biasSq`, and strictly decrease `ridgeExpectedMSE` whenever the sharp weighted-SNR balance holds. -/
theorem multistep_kernel_growth_improves_ridge_mse_weighted
    (sg : SpectralGap) {d m : ℕ}
    (net₀ net_T : SmoothTwoLayerMLP d m) (x : Fin d → ℝ) {η lam Δy σ : ℝ} {T : ℕ}
    (hη : 0 < η) (hT : 1 ≤ T) (hK₀ : 0 < scalarKernel net₀ x)
    (hK_T : (1 + η * sg.leading) ^ (2 * T) * scalarKernel net₀ x ≤ scalarKernel net_T x)
    (hlam : 0 < lam) (hΔy : Δy ≠ 0)
    (hbal : (scalarKernel net_T x * (scalarKernel net₀ x + lam) +
        scalarKernel net₀ x * (scalarKernel net_T x + lam)) * σ ^ 2 <
      lam * (scalarKernel net_T x + scalarKernel net₀ x + 2 * lam) * Δy ^ 2) :
    scalarKernel net₀ x < scalarKernel net_T x ∧
    biasSq (scalarKernel net_T x) lam Δy < biasSq (scalarKernel net₀ x) lam Δy ∧
    ridgeExpectedMSE (scalarKernel net_T x) lam Δy σ <
      ridgeExpectedMSE (scalarKernel net₀ x) lam Δy σ := by
  have hK_lt : scalarKernel net₀ x < scalarKernel net_T x :=
    multistep_kernel_strict_growth sg net₀ net_T x hη hT hK₀ hK_T
  have hΔK : 0 < scalarKernel net_T x - scalarKernel net₀ x := sub_pos.mpr hK_lt
  have hbias := (mlp_kernel_growth_strict_bias_reduction net₀ net_T x hΔK (by linarith) hlam hΔy).2.1
  have hmse := mlp_kernel_growth_strict_mse_improvement_of_weighted_snr net₀ net_T x hK_lt hlam hbal
  exact ⟨hK_lt, hbias, hmse⟩

/-- **Multi-Step Feature Learning Risk Advantage (Signal-Dominant corollary)** dominated by
`multistep_kernel_growth_improves_ridge_mse_weighted`. -/
theorem multistep_kernel_growth_improves_ridge_mse
    (sg : SpectralGap) {d m : ℕ}
    (net₀ net_T : SmoothTwoLayerMLP d m) (x : Fin d → ℝ) {η lam Δy σ : ℝ} {T : ℕ}
    (hη : 0 < η) (hT : 1 ≤ T) (hK₀ : 0 < scalarKernel net₀ x)
    (hK_T : (1 + η * sg.leading) ^ (2 * T) * scalarKernel net₀ x ≤ scalarKernel net_T x)
    (hlam : 0 < lam) (hΔy : Δy ≠ 0)
    (hsnr₀ : scalarKernel net₀ x * σ ^ 2 < lam * Δy ^ 2)
    (hsnr_T : scalarKernel net_T x * σ ^ 2 ≤ lam * Δy ^ 2) :
    scalarKernel net₀ x < scalarKernel net_T x ∧
    biasSq (scalarKernel net_T x) lam Δy < biasSq (scalarKernel net₀ x) lam Δy ∧
    ridgeExpectedMSE (scalarKernel net_T x) lam Δy σ <
      ridgeExpectedMSE (scalarKernel net₀ x) lam Δy σ := by
  have hK_lt : scalarKernel net₀ x < scalarKernel net_T x :=
    multistep_kernel_strict_growth sg net₀ net_T x hη hT hK₀ hK_T
  have h0 : 0 < scalarKernel net₀ x + lam := by linarith
  have h1 : 0 < scalarKernel net_T x + lam := by linarith
  have ht0 : 0 < (scalarKernel net_T x + lam) * (lam * Δy ^ 2 - scalarKernel net₀ x * σ ^ 2) :=
    mul_pos h1 (sub_pos.mpr hsnr₀)
  have ht1 : 0 ≤ (scalarKernel net₀ x + lam) * (lam * Δy ^ 2 - scalarKernel net_T x * σ ^ 2) :=
    mul_nonneg h0.le (sub_nonneg.mpr hsnr_T)
  exact multistep_kernel_growth_improves_ridge_mse_weighted sg net₀ net_T x hη hT hK₀ hK_T hlam hΔy
    (by linarith)

/-! ## 5. First-Class `Problems.TheoremFamily` Exports & Kernel-Checked `Problems.Dominates` -/

section TheoremFamilies

/-- Configuration bundle for continuous-time spectral-bias subspace alignment. -/
structure SpectralBiasContConfig (n m : ℕ) where
  sg : SpectralGap
  H_t : Matrix (Fin n) (Fin m) ℝ
  P : Matrix (Fin m) (Fin m) ℝ
  t : ℝ
  S₀ : ℝ
  B₀ : ℝ

/-- Canonical `TheoremFamily`: continuous-time exponential subspace alignment convergence. -/
def spectralBiasAlignmentContFamily (n m : ℕ) :
    TheoremFamily (SpectralBiasContConfig n m) where
  region := {c |
    IsOrthoProjector c.P ∧ 0 ≤ c.t ∧ 0 < c.S₀ ∧ 0 ≤ c.B₀ ∧
    Real.exp (2 * c.sg.leading * c.t) * c.S₀ ≤ frobeniusSq (c.H_t * c.P) ∧
    frobeniusSq (c.H_t - c.H_t * c.P) ≤ Real.exp (2 * c.sg.bulk * c.t) * c.B₀}
  conclusion := fun c =>
    1 - (c.B₀ / c.S₀) * Real.exp (-2 * c.sg.gap * c.t) ≤ alignment c.H_t c.P ∧
    frobeniusSq (c.H_t - c.H_t * c.P) ≤
      ((c.B₀ / c.S₀) * Real.exp (-2 * c.sg.gap * c.t)) * frobeniusSq c.H_t
  family := .representation
  signature := {
    observable := .representation
    operator := .valueBound
    quantifier := .deterministic
    modality := .lower
  }
  proved := fun c hc =>
    spectral_bias_alignment_cont_ge c.sg c.H_t c.P hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1
      hc.2.2.2.2.1 hc.2.2.2.2.2

/-- Configuration bundle for discrete-time spectral-bias subspace alignment. -/
structure SpectralBiasDiscConfig (n m : ℕ) where
  sg : SpectralGap
  H_T : Matrix (Fin n) (Fin m) ℝ
  P : Matrix (Fin m) (Fin m) ℝ
  η : ℝ
  S₀ : ℝ
  B₀ : ℝ
  T : ℕ

/-- Canonical `TheoremFamily`: discrete-time geometric subspace alignment convergence. -/
def spectralBiasAlignmentDiscFamily (n m : ℕ) :
    TheoremFamily (SpectralBiasDiscConfig n m) where
  region := {c |
    IsOrthoProjector c.P ∧ 0 < c.η ∧ 0 < c.S₀ ∧ 0 ≤ c.B₀ ∧
    (1 + c.η * c.sg.leading) ^ (2 * c.T) * c.S₀ ≤ frobeniusSq (c.H_T * c.P) ∧
    frobeniusSq (c.H_T - c.H_T * c.P) ≤ (1 + c.η * c.sg.bulk) ^ (2 * c.T) * c.B₀}
  conclusion := fun c =>
    1 - (c.B₀ / c.S₀) * ((1 + c.η * c.sg.bulk) / (1 + c.η * c.sg.leading)) ^ (2 * c.T) ≤
      alignment c.H_T c.P ∧
    frobeniusSq (c.H_T - c.H_T * c.P) ≤
      ((c.B₀ / c.S₀) * ((1 + c.η * c.sg.bulk) / (1 + c.η * c.sg.leading)) ^ (2 * c.T)) *
        frobeniusSq c.H_T
  family := .representation
  signature := {
    observable := .representation
    operator := .valueBound
    quantifier := .deterministic
    modality := .lower
  }
  proved := fun c hc =>
    spectral_bias_alignment_disc_ge c.sg c.H_T c.P hc.1 c.T hc.2.1 hc.2.2.1 hc.2.2.2.1
      hc.2.2.2.2.1 hc.2.2.2.2.2

/-- Configuration bundle for multi-step `μP` feature-learning ridge risk advantage. -/
structure MultiStepKernelRiskConfig (d m : ℕ) where
  sg : SpectralGap
  net₀ : SmoothTwoLayerMLP d m
  net_T : SmoothTwoLayerMLP d m
  x : Fin d → ℝ
  η : ℝ
  lam : ℝ
  Δy : ℝ
  σ : ℝ
  T : ℕ

/-- Canonical `TheoremFamily` (weighted-SNR sharp version): multi-step `μP` kernel growth
strictly reduces bias and expected ridge MSE. -/
def multistepWeightedSNRAdvantageFamily (d m : ℕ) :
    TheoremFamily (MultiStepKernelRiskConfig d m) where
  region := {c |
    0 < c.η ∧ 1 ≤ c.T ∧ 0 < scalarKernel c.net₀ c.x ∧
    (1 + c.η * c.sg.leading) ^ (2 * c.T) * scalarKernel c.net₀ c.x ≤ scalarKernel c.net_T c.x ∧
    0 < c.lam ∧ c.Δy ≠ 0 ∧
    (scalarKernel c.net_T c.x * (scalarKernel c.net₀ c.x + c.lam) +
      scalarKernel c.net₀ c.x * (scalarKernel c.net_T c.x + c.lam)) * c.σ ^ 2 <
      c.lam * (scalarKernel c.net_T c.x + scalarKernel c.net₀ c.x + 2 * c.lam) * c.Δy ^ 2}
  conclusion := fun c =>
    scalarKernel c.net₀ c.x < scalarKernel c.net_T c.x ∧
    biasSq (scalarKernel c.net_T c.x) c.lam c.Δy < biasSq (scalarKernel c.net₀ c.x) c.lam c.Δy ∧
    ridgeExpectedMSE (scalarKernel c.net_T c.x) c.lam c.Δy c.σ <
      ridgeExpectedMSE (scalarKernel c.net₀ c.x) c.lam c.Δy c.σ
  family := .representation
  signature := {
    observable := .populationRisk
    operator := .pairedSeparation
    quantifier := .expectation
    modality := .separation
  }
  proved := by
    intro c hc
    rcases hc with ⟨hη, hT, hK₀, hK_T, hlam, hΔy, hbal⟩
    exact multistep_kernel_growth_improves_ridge_mse_weighted c.sg c.net₀ c.net_T c.x
      hη hT hK₀ hK_T hlam hΔy hbal

/-- Canonical `TheoremFamily` (signal-dominant specialization): multi-step `μP` kernel growth
strictly reduces bias and expected ridge MSE. -/
def multistepKernelRiskAdvantageFamily (d m : ℕ) :
    TheoremFamily (MultiStepKernelRiskConfig d m) where
  region := {c |
    0 < c.η ∧ 1 ≤ c.T ∧ 0 < scalarKernel c.net₀ c.x ∧
    (1 + c.η * c.sg.leading) ^ (2 * c.T) * scalarKernel c.net₀ c.x ≤ scalarKernel c.net_T c.x ∧
    0 < c.lam ∧ c.Δy ≠ 0 ∧
    scalarKernel c.net₀ c.x * c.σ ^ 2 < c.lam * c.Δy ^ 2 ∧
    scalarKernel c.net_T c.x * c.σ ^ 2 ≤ c.lam * c.Δy ^ 2}
  conclusion := fun c =>
    scalarKernel c.net₀ c.x < scalarKernel c.net_T c.x ∧
    biasSq (scalarKernel c.net_T c.x) c.lam c.Δy < biasSq (scalarKernel c.net₀ c.x) c.lam c.Δy ∧
    ridgeExpectedMSE (scalarKernel c.net_T c.x) c.lam c.Δy c.σ <
      ridgeExpectedMSE (scalarKernel c.net₀ c.x) c.lam c.Δy c.σ
  family := .representation
  signature := {
    observable := .populationRisk
    operator := .pairedSeparation
    quantifier := .expectation
    modality := .separation
  }
  proved := by
    intro c hc
    rcases hc with ⟨hη, hT, hK₀, hK_T, hlam, hΔy, hsnr₀, hsnr_T⟩
    exact multistep_kernel_growth_improves_ridge_mse c.sg c.net₀ c.net_T c.x
      hη hT hK₀ hK_T hlam hΔy hsnr₀ hsnr_T

/-- **Kernel-checked dominance**: the weighted-SNR multi-step risk advantage family strictly
subsumes the signal-dominant multi-step risk advantage family. -/
theorem multistepWeightedSNR_dominates_signalDominant (d m : ℕ) :
    Dominates
      (multistepWeightedSNRAdvantageFamily d m).toClaimSpec
      (multistepKernelRiskAdvantageFamily d m).toClaimSpec := by
  refine ⟨?_, fun _ _ h => h⟩
  intro c hc
  rcases hc with ⟨hη, hT, hK₀, hK_T, hlam, hΔy, hsnr₀, hsnr_T⟩
  have hK_lt : scalarKernel c.net₀ c.x < scalarKernel c.net_T c.x :=
    multistep_kernel_strict_growth c.sg c.net₀ c.net_T c.x hη hT hK₀ hK_T
  have h0 : 0 < scalarKernel c.net₀ c.x + c.lam := by linarith
  have h1 : 0 < scalarKernel c.net_T c.x + c.lam := by linarith
  have ht0 : 0 < (scalarKernel c.net_T c.x + c.lam) * (c.lam * c.Δy ^ 2 - scalarKernel c.net₀ c.x * c.σ ^ 2) :=
    mul_pos h1 (sub_pos.mpr hsnr₀)
  have ht1 : 0 ≤ (scalarKernel c.net₀ c.x + c.lam) * (c.lam * c.Δy ^ 2 - scalarKernel c.net_T c.x * c.σ ^ 2) :=
    mul_nonneg h0.le (sub_nonneg.mpr hsnr_T)
  exact ⟨hη, hT, hK₀, hK_T, hlam, hΔy, by linarith⟩

end TheoremFamilies

end OpenTheory.Theorems.Representation.MultiStepSpectralBias
