import Foundations.LinearAlgebra.Frobenius
import Foundations.Probability.TotalVariation
import Foundations.Probability.Pinsker
import Objects.Setup
import Objects.Derived
import Objects.Metrics
import Assumptions.Lattice
import Assumptions.Joint
import Assumptions.World.Sampling
import Assumptions.World.Task
import Problems.Taxonomy
import Problems.Guarantees
import Problems.Dominance
import Problems.BridgeContract
import Theorems.Generalization.StabilityTransfer
import Theorems.Generalization.SurrogateCalibration
import Theorems.Optimization.SpectralGDAndEmpiricalRidge
import Theorems.Bridge.Transfer
import Mathlib.Data.ZMod.Basic

/-! # Trained-Learner Stability, Ridge, Pure-DP & Surrogate Calibration Bridge

Layer 5 (`Theorems.Bridge.TrainedTransfer`) lifts trained-learner `NearTransfer`, `n`-independent
empirical ridge transfer, pure-DP transfer, surrogate calibration, and coupled product-space union
and conjunction bounds onto the unified Stage 2–4 spine (`Objects.{Setup,BatchSetup,Derived,Metrics}`,
`Assumptions.{Lattice,Joint,World}`, `Problems.{NearTransferContract,ResidualAssumptions,
TransferChannel,TheoremFamily,Dominates}`) with **zero `[Fintype]` restriction** on general
measurable-space stability and Pure-DP channels:

1. **General-Space Trained-Learner Stability `NearTransfer`** (`TV`, noisy `kernelTaskDist`,
   deterministic `taskDist`, noisy `NearTask ε K`, deterministic `NearDetTask ε T`, and Pinsker
   `KL`), delegating directly to `Theorems.Generalization.StabilityTransfer`.
2. **`n`-Independent Empirical Ridge Trained-Learner Transfer** (`oneHotLabelEnc`, `ridgeSqLoss`,
   `empRidgeMinimizerXY`, `ridge_trained_learner_n_independent_transfer`, and unclipped squared-loss
   `empRidge_sqLoss_n_independent_transfer`), delegating directly to
   `Theorems.Optimization.SpectralGDAndEmpiricalRidge` and `Foundations.LinearAlgebra.Frobenius`.
3. **General-Space Pure-DP Trained-Learner Transfer** (`pureDPKernel_trained_learner_transfer`,
   `pureDPKernel_nearTask_transfer`, `pureDPKernel_nearDetTask_transfer`) over arbitrary measurable
   spaces `(X, Y, Θ)`.
4. **Objective / Evaluation Surrogate Calibration (`Δ_eval`: Softmax CE → 0–1)**
   (`softmaxCE_margin_whitebox_cert`, `softmaxCE_to_zeroOne_calibration_transfer`,
   `surrogateCalibration_nearTask_transfer`), delegating directly to
   `Theorems.Generalization.SurrogateCalibration`.
5. **First-Class `Problems.NearTransferContract` Inhabitants** across
   `TransferChannel.{trainedStability, trainedPureDP, surrogateCalibration}` with explicit
   `Problems.ResidualAssumptions`.
6. **Coupled Product-Space Union & Conjunction Bounds** (`bridge_coupled_union_bound`,
   `bridge_coupled_conjunction_bound`, `bridge_coupled_nearTask_conjunction_bound`) folded cleanly
   from legacy `CoreBridgeManifest`.
7. **Convex-Mixture Helpers & Exact Premise-Matched `WellPosed` Witness**
   (`witness_bridge_trained_near_region` strictly inside `NearDetTask (1/4) T \ TaskIn T`).
8. **First-Class `Problems.TheoremFamily` Exports & Kernel-Checked `Dominates` Edges**, including:
   * `generalMeasurable_trainedStability_dominates_fintype` (general measurable ⪰ `[Fintype]`),
   * `noisyTrainedStability_dominates_detTrainedStability` (`NearTask` ⪰ `NearDetTask`),
   * `ridge_n_independent_transfer_dominates_naive_linear` (`n`-independent ridge ⪰ linear-in-`n`),
   * `generalMeasurable_pureDPTransfer_dominates_fintype` (general measurable Pure-DP ⪰ `[Fintype]`).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open OpenTheory.Foundations.LinearAlgebra OpenTheory.Probability
open OpenTheory.Objects OpenTheory.Objects.Derived OpenTheory.Objects.Metrics
open OpenTheory.Objects.Optimizer
open OpenTheory.Assumptions.Lattice OpenTheory.Assumptions.Joint OpenTheory.Assumptions.World
open OpenTheory.Problems
open OpenTheory.Theorems.Generalization.StabilityTransfer
open OpenTheory.Theorems.Generalization.SurrogateCalibration
open OpenTheory.Theorems.Optimization.SpectralGDAndEmpiricalRidge
open OpenTheory.Theorems.Bridge
open scoped Classical ENNReal NNReal

namespace OpenTheory.Theorems.Bridge.TrainedTransfer

/-! ## Section 1: General-Space Trained-Learner Stability `NearTransfer` (`TV`, `NearTask`, `NearDetTask`, `KL`) -/

section TrainedLearnerStabilityBridge

/-- **General-Space Trained-Learner Stability `NearTransfer` (Zero `[Fintype]`):**
on any measurable space `Z`, transferring a `β`-replace-one uniformly loss-stable trained learner
`A` with jointly measurable `[0, B]`-bounded loss between probability distributions `ρ` and `ρ'`
with `(Metrics.tvDist ρ ρ').toReal ≤ ε` incurs expected risk shift at most `(B + n * β) * ε`. -/
theorem trained_learner_stability_near_transfer
    {n : ℕ} {Z Θ : Type*} [MeasurableSpace Z]
    (ρ ρ' : Measure Z) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ']
    (A : (Fin n → Z) → Θ) (loss : Θ → Z → ℝ) {B β ε : ℝ}
    (hmeas : Measurable (fun p : (Fin n → Z) × Z => loss (A p.1) p.2))
    (hbound : ∀ θ z, 0 ≤ loss θ z ∧ loss θ z ≤ B)
    (hstab : UniformReplaceOneStable A loss β)
    (hβ : 0 ≤ β)
    (htv : (Metrics.tvDist ρ ρ').toReal ≤ ε) :
    |∫ S', StatLean.StatisticalLearning.risk ρ' loss (A S')
        ∂(StatLean.StatisticalLearning.sampleLaw ρ' n) -
      ∫ S, StatLean.StatisticalLearning.risk ρ loss (A S)
        ∂(StatLean.StatisticalLearning.sampleLaw ρ n)| ≤
      (B + (n : ℝ) * β) * ε :=
  trained_learner_stability_tv_near_transfer_general ρ ρ' A loss hmeas hbound hstab hβ htv

/-- **General-Space Noisy Markov-Kernel `kernelTaskDist` Trained-Learner Transfer:**
transfers expected trained risk across arbitrary Markov task kernels `κ, κ'` on any measurable
spaces `X, Y`. -/
theorem trained_learner_kernelTaskDist_transfer
    {n : ℕ} {X Y Θ : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) [IsProbabilityMeasure P]
    (κ κ' : Kernel X Y) [IsMarkovKernel κ] [IsMarkovKernel κ']
    (A : (Fin n → X × Y) → Θ) (loss : Θ → X × Y → ℝ) {B β ε : ℝ}
    (hε : 0 ≤ ε)
    (hmeas : Measurable (fun p : (Fin n → X × Y) × (X × Y) => loss (A p.1) p.2))
    (hbound : ∀ θ z, 0 ≤ loss θ z ∧ loss θ z ≤ B)
    (hstab : UniformReplaceOneStable A loss β)
    (hβ : 0 ≤ β)
    (hdist : kernelTaskDist P κ κ' ≤ ENNReal.ofReal ε) :
    |∫ S', StatLean.StatisticalLearning.risk (P ⊗ₘ κ') loss (A S')
        ∂(StatLean.StatisticalLearning.sampleLaw (P ⊗ₘ κ') n) -
      ∫ S, StatLean.StatisticalLearning.risk (P ⊗ₘ κ) loss (A S)
        ∂(StatLean.StatisticalLearning.sampleLaw (P ⊗ₘ κ) n)| ≤
      (B + (n : ℝ) * β) * ε :=
  trained_learner_stability_kernelTaskDist_near_transfer_general P κ κ' A loss hε hmeas hbound
    hstab hβ hdist

/-- **General-Space Deterministic-Task `taskDist` Trained-Learner Transfer (Zero `[Fintype]`):**
lifts `Objects.Metrics.taskDist P f g ≤ ENNReal.ofReal ε` directly into stability-backed
trained-learner expected risk transfer (`≤ (B + n * β) * ε`). -/
theorem trained_learner_taskDist_transfer
    {n : ℕ} {X Y Θ : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) [IsProbabilityMeasure P]
    {f g : X → Y} (hf : Measurable f) (hg : Measurable g)
    (A : (Fin n → X × Y) → Θ) (loss : Θ → X × Y → ℝ) {B β ε : ℝ}
    (hε : 0 ≤ ε)
    (hmeas : Measurable (fun p : (Fin n → X × Y) × (X × Y) => loss (A p.1) p.2))
    (hbound : ∀ θ z, 0 ≤ loss θ z ∧ loss θ z ≤ B)
    (hstab : UniformReplaceOneStable A loss β)
    (hβ : 0 ≤ β)
    (hdist : taskDist P f g ≤ ENNReal.ofReal ε) :
    |∫ S', StatLean.StatisticalLearning.risk (P ⊗ₘ Kernel.deterministic g hg) loss (A S')
        ∂(StatLean.StatisticalLearning.sampleLaw (P ⊗ₘ Kernel.deterministic g hg) n) -
      ∫ S, StatLean.StatisticalLearning.risk (P ⊗ₘ Kernel.deterministic f hf) loss (A S)
        ∂(StatLean.StatisticalLearning.sampleLaw (P ⊗ₘ Kernel.deterministic f hf) n)| ≤
      (B + (n : ℝ) * β) * ε :=
  trained_learner_stability_taskDist_near_transfer_general P hf hg A loss hε hmeas hbound hstab
    hβ hdist

/-- **Noisy Markov-Kernel `NearTask ε K` Trained-Learner Transfer on `Objects.BatchSetup` (Zero `[Fintype]`):**
for any measurable spaces `X, Y`, any `BatchSetup` `s ∈ NearTask ε K` (`ε ≠ ⊤`) with probability
population, Markov task kernel, IID sampling, jointly measurable `[0, B]`-bounded `pointLossReal`,
and `β`-replace-one uniformly loss-stable trained learner `A`, if every Markov kernel `κ ∈ K`
enjoys expected trained risk at most `b`, then
`∫ S, realRisk s (A S) ∂s.sampling ≤ b + (B + n * β) * ε.toReal`. -/
theorem trained_learner_nearTask_transfer
    {n : ℕ} {X Y O Θ U : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    (s : BatchSetup X Y O Θ U n)
    [IsProbabilityMeasure s.world.population] [IsMarkovKernel s.world.task]
    (hiid : Sampling.IID (dataLaw s) s.sampling)
    {K : Set (Kernel X Y)} (hK : ∀ κ ∈ K, IsMarkovKernel κ)
    {ε : ℝ≥0∞} (hε : ε ≠ ⊤)
    (hnear : s ∈ (NearTask ε K : BatchRegion X Y O Θ U n))
    (A : (Fin n → X × Y) → Θ) {B β b : ℝ}
    (hmeas : Measurable (fun p : (Fin n → X × Y) × (X × Y) => pointLossReal s (A p.1) p.2))
    (hbound : ∀ θ z, 0 ≤ pointLossReal s θ z ∧ pointLossReal s θ z ≤ B)
    (hstab : UniformReplaceOneStable A (pointLossReal s) β)
    (hβ : 0 ≤ β)
    (hK_bound : ∀ κ ∈ K,
      ∫ S, StatLean.StatisticalLearning.risk (s.world.population ⊗ₘ κ) (pointLossReal s) (A S)
        ∂(StatLean.StatisticalLearning.sampleLaw (s.world.population ⊗ₘ κ) n) ≤ b) :
    ∫ S, realRisk s (A S) ∂s.sampling ≤ b + (B + (n : ℝ) * β) * ε.toReal := by
  have hprobData : IsProbabilityMeasure (dataLaw s) := by
    unfold dataLaw World.dataLaw
    infer_instance
  obtain ⟨z₀, _⟩ := MeasureTheory.nonempty_of_measure_ne_zero (μ := dataLaw s) (s := Set.univ)
    (by rw [measure_univ]; exact one_ne_zero)
  have hB0 : 0 ≤ B := (hbound (A (fun _ => z₀)) z₀).1.trans (hbound (A (fun _ => z₀)) z₀).2
  have hcoef_nn : 0 ≤ B + (n : ℝ) * β := add_nonneg hB0 (mul_nonneg (Nat.cast_nonneg n) hβ)
  rw [hiid]
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set η : ℝ := δ / (B + (n : ℝ) * β + 1)
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hlt : kernelDistToSet s.world.population s.world.task K < ENNReal.ofReal (ε.toReal + η) := by
    have hε_eq : ENNReal.ofReal ε.toReal = ε := ENNReal.ofReal_toReal hε
    have hε_lt : ε < ENNReal.ofReal (ε.toReal + η) := by
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hη_pos.le, hε_eq]
      exact ENNReal.lt_add_right hε (ENNReal.ofReal_pos.mpr hη_pos).ne'
    exact lt_of_le_of_lt hnear hε_lt
  obtain ⟨κ, hκK, hκ_lt⟩ := exists_kernelTaskDist_lt_of_kernelDistToSet_lt hlt
  have hmk : IsMarkovKernel κ := hK κ hκK
  have hdist_sym : kernelTaskDist s.world.population κ s.world.task ≤ ENNReal.ofReal (ε.toReal + η) := by
    rw [kernelTaskDist_comm]
    exact hκ_lt.le
  have htr := trained_learner_kernelTaskDist_transfer s.world.population κ s.world.task A
    (pointLossReal s) (add_nonneg ENNReal.toReal_nonneg hη_pos.le) hmeas hbound hstab hβ hdist_sym
  have hdiff :
      (∫ S', StatLean.StatisticalLearning.risk (s.world.population ⊗ₘ s.world.task)
          (pointLossReal s) (A S')
          ∂(StatLean.StatisticalLearning.sampleLaw (s.world.population ⊗ₘ s.world.task) n)) -
      (∫ S, StatLean.StatisticalLearning.risk (s.world.population ⊗ₘ κ)
          (pointLossReal s) (A S)
          ∂(StatLean.StatisticalLearning.sampleLaw (s.world.population ⊗ₘ κ) n)) ≤
      (B + (n : ℝ) * β) * (ε.toReal + η) :=
    (le_abs_self _).trans htr
  have hη_mul : (B + (n : ℝ) * β) * η ≤ δ := by
    dsimp only [η]
    have hden_pos : 0 < B + (n : ℝ) * β + 1 := by linarith
    rw [mul_div_assoc', div_le_iff₀ hden_pos]
    nlinarith
  have hκ_le := hK_bound κ hκK
  change (∫ S', StatLean.StatisticalLearning.risk (s.world.population ⊗ₘ s.world.task)
      (pointLossReal s) (A S')
      ∂(StatLean.StatisticalLearning.sampleLaw (s.world.population ⊗ₘ s.world.task) n)) ≤ _
  linarith

/-- **Deterministic-Task `NearDetTask ε T` Trained-Learner Transfer on `Objects.BatchSetup` (Zero `[Fintype]`):**
for any measurable spaces `X, Y`, any `BatchSetup` `s ∈ NearDetTask ε T` (`ε ≠ ⊤`) with probability
population, IID sampling, measurable targets in `T`, jointly measurable `[0, B]`-bounded
`pointLossReal`, and `β`-replace-one uniformly loss-stable learner `A`,
`∫ S, realRisk s (A S) ∂s.sampling ≤ b + (B + n * β) * ε.toReal`. -/
theorem trained_learner_nearDetTask_transfer
    {n : ℕ} {X Y O Θ U : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    (s : BatchSetup X Y O Θ U n)
    [IsProbabilityMeasure s.world.population]
    (hiid : Sampling.IID (dataLaw s) s.sampling)
    {T : Set (X → Y)} (hT_meas : ∀ g ∈ T, Measurable g)
    {ε : ℝ≥0∞} (hε : ε ≠ ⊤)
    (hnear : s ∈ (NearDetTask ε T : BatchRegion X Y O Θ U n))
    (A : (Fin n → X × Y) → Θ) {B β b : ℝ}
    (hmeas : Measurable (fun p : (Fin n → X × Y) × (X × Y) => pointLossReal s (A p.1) p.2))
    (hbound : ∀ θ z, 0 ≤ pointLossReal s θ z ∧ pointLossReal s θ z ≤ B)
    (hstab : UniformReplaceOneStable A (pointLossReal s) β)
    (hβ : 0 ≤ β)
    (hT : ∀ g ∈ T, ∀ hg : Measurable g,
      ∫ S, StatLean.StatisticalLearning.risk
          (s.world.population ⊗ₘ Kernel.deterministic g hg) (pointLossReal s) (A S)
        ∂(StatLean.StatisticalLearning.sampleLaw
          (s.world.population ⊗ₘ Kernel.deterministic g hg) n) ≤ b) :
    ∫ S, realRisk s (A S) ∂s.sampling ≤ b + (B + (n : ℝ) * β) * ε.toReal := by
  rcases hnear with ⟨f, hf_det, hdist⟩
  have hf_meas : Measurable f := Task.Deterministic.measurable hf_det
  have htask_eq : s.world.task = Kernel.deterministic f hf_meas :=
    Task.Deterministic.eq_deterministic hf_det
  have hlaw_eq : dataLaw s = s.world.population ⊗ₘ Kernel.deterministic f hf_meas := by
    unfold dataLaw World.dataLaw
    rw [htask_eq]
  have hsamp_eq : s.sampling =
      StatLean.StatisticalLearning.sampleLaw
        (s.world.population ⊗ₘ Kernel.deterministic f hf_meas) n := by
    rw [hiid, hlaw_eq]
  have hrisk_eq : ∀ θ : Θ, realRisk s θ =
      StatLean.StatisticalLearning.risk
        (s.world.population ⊗ₘ Kernel.deterministic f hf_meas) (pointLossReal s) θ := by
    intro θ
    unfold realRisk
    rw [hlaw_eq]
  simp_rw [hsamp_eq, hrisk_eq]
  obtain ⟨x₀, _⟩ := MeasureTheory.nonempty_of_measure_ne_zero (μ := s.world.population) (s := Set.univ)
    (by rw [measure_univ]; exact one_ne_zero)
  have hB0 : 0 ≤ B :=
    (hbound (A (fun _ => (x₀, f x₀))) (x₀, f x₀)).1.trans
      (hbound (A (fun _ => (x₀, f x₀))) (x₀, f x₀)).2
  have hcoef_nn : 0 ≤ B + (n : ℝ) * β := add_nonneg hB0 (mul_nonneg (Nat.cast_nonneg n) hβ)
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set η : ℝ := δ / (B + (n : ℝ) * β + 1)
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hlt : distToSet s.world.population f T < ENNReal.ofReal (ε.toReal + η) := by
    have hε_eq : ENNReal.ofReal ε.toReal = ε := ENNReal.ofReal_toReal hε
    have hε_lt : ε < ENNReal.ofReal (ε.toReal + η) := by
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hη_pos.le, hε_eq]
      exact ENNReal.lt_add_right hε (ENNReal.ofReal_pos.mpr hη_pos).ne'
    exact lt_of_le_of_lt hdist hε_lt
  obtain ⟨g, hgT, hgf_lt⟩ := exists_taskDist_lt_of_distToSet_lt hlt
  have hg_meas : Measurable g := hT_meas g hgT
  have hdist_gf : taskDist s.world.population g f ≤ ENNReal.ofReal (ε.toReal + η) := by
    rw [taskDist_comm]
    exact hgf_lt.le
  have htr := trained_learner_taskDist_transfer s.world.population hg_meas hf_meas A
    (pointLossReal s) (add_nonneg ENNReal.toReal_nonneg hη_pos.le) hmeas hbound hstab hβ hdist_gf
  have hdiff :
      (∫ S', StatLean.StatisticalLearning.risk
          (s.world.population ⊗ₘ Kernel.deterministic f hf_meas) (pointLossReal s) (A S')
          ∂(StatLean.StatisticalLearning.sampleLaw
            (s.world.population ⊗ₘ Kernel.deterministic f hf_meas) n)) -
      (∫ S, StatLean.StatisticalLearning.risk
          (s.world.population ⊗ₘ Kernel.deterministic g hg_meas) (pointLossReal s) (A S)
          ∂(StatLean.StatisticalLearning.sampleLaw
            (s.world.population ⊗ₘ Kernel.deterministic g hg_meas) n)) ≤
      (B + (n : ℝ) * β) * (ε.toReal + η) :=
    (le_abs_self _).trans htr
  have hη_mul : (B + (n : ℝ) * β) * η ≤ δ := by
    dsimp only [η]
    have hden_pos : 0 < B + (n : ℝ) * β + 1 := by linarith
    rw [mul_div_assoc', div_le_iff₀ hden_pos]
    nlinarith
  have hg_le := hT g hgT hg_meas
  linarith

/-- **General-Space Pinsker-Lifted KL-Neighborhood Trained-Learner Transfer (Zero `[Fintype]`):**
lifts stability-backed trained-learner transfer to `InformationTheory.klDiv` neighborhoods. -/
theorem trained_learner_kl_transfer
    {n : ℕ} {Z Θ : Type*} [MeasurableSpace Z]
    (ρ ρ' : Measure Z) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ']
    (A : (Fin n → Z) → Θ) (loss : Θ → Z → ℝ) {B β : ℝ}
    (hmeas : Measurable (fun p : (Fin n → Z) × Z => loss (A p.1) p.2))
    (hbound : ∀ θ z, 0 ≤ loss θ z ∧ loss θ z ≤ B)
    (hstab : UniformReplaceOneStable A loss β)
    (hβ : 0 ≤ β)
    (hkl : InformationTheory.klDiv ρ ρ' ≠ ⊤) :
    |∫ S', StatLean.StatisticalLearning.risk ρ' loss (A S')
        ∂(StatLean.StatisticalLearning.sampleLaw ρ' n) -
      ∫ S, StatLean.StatisticalLearning.risk ρ loss (A S)
        ∂(StatLean.StatisticalLearning.sampleLaw ρ n)| ≤
      (B + (n : ℝ) * β) * Real.sqrt ((InformationTheory.klDiv ρ ρ').toReal / 2) :=
  trained_learner_stability_kl_near_transfer_general ρ ρ' A loss hmeas hbound hstab hβ hkl

end TrainedLearnerStabilityBridge

/-! ## Section 2: `n`-Independent Empirical Ridge Trained-Learner Transfer -/

section RidgeNIndependentBridge

private lemma abs_sum_mul_le_sqrt_mul_sqrt {Y : Type*} [Fintype Y] (u v : Y → ℝ) :
    |∑ c : Y, u c * v c| ≤ Real.sqrt (∑ c : Y, (u c) ^ 2) * Real.sqrt (∑ c : Y, (v c) ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Y) u v
  have hu : 0 ≤ ∑ c : Y, (u c) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv : 0 ≤ ∑ c : Y, (v c) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq : |∑ c : Y, u c * v c| ^ 2 ≤
      (Real.sqrt (∑ c : Y, (u c) ^ 2) * Real.sqrt (∑ c : Y, (v c) ^ 2)) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt hu, Real.sq_sqrt hv]
    exact hcs
  have hrhs_nn : 0 ≤ Real.sqrt (∑ c : Y, (u c) ^ 2) * Real.sqrt (∑ c : Y, (v c) ^ 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith [abs_nonneg (∑ c : Y, u c * v c)]

private lemma sqrt_sum_sq_add_le {Y : Type*} [Fintype Y] (u v : Y → ℝ) :
    Real.sqrt (∑ c : Y, (u c + v c) ^ 2) ≤
      Real.sqrt (∑ c : Y, (u c) ^ 2) + Real.sqrt (∑ c : Y, (v c) ^ 2) := by
  have hu : 0 ≤ ∑ c : Y, (u c) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv : 0 ≤ ∑ c : Y, (v c) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnn : 0 ≤ Real.sqrt (∑ c : Y, (u c) ^ 2) + Real.sqrt (∑ c : Y, (v c) ^ 2) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [← Real.sqrt_sq hnn]
  refine Real.sqrt_le_sqrt ?_
  have hexp : ∑ c : Y, (u c + v c) ^ 2 =
      (∑ c : Y, (u c) ^ 2) + 2 * (∑ c : Y, u c * v c) + (∑ c : Y, (v c) ^ 2) := by
    have hpt : ∀ c : Y, (u c + v c) ^ 2 = (u c) ^ 2 + 2 * (u c * v c) + (v c) ^ 2 :=
      fun _ => by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp, add_sq, Real.sq_sqrt hu, Real.sq_sqrt hv]
  have hcs := (le_abs_self _).trans (abs_sum_mul_le_sqrt_mul_sqrt u v)
  linarith

private lemma sqrt_sum_sq_sub_le {Y : Type*} [Fintype Y] (u v : Y → ℝ) :
    Real.sqrt (∑ c : Y, (u c - v c) ^ 2) ≤
      Real.sqrt (∑ c : Y, (u c) ^ 2) + Real.sqrt (∑ c : Y, (v c) ^ 2) := by
  have hneg : (∑ c : Y, (-v c) ^ 2) = ∑ c : Y, (v c) ^ 2 :=
    Finset.sum_congr rfl fun _ _ => by ring
  have hsub : (∑ c : Y, (u c - v c) ^ 2) = ∑ c : Y, (u c + (-v c)) ^ 2 :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [hsub]
  simpa [hneg] using sqrt_sum_sq_add_le u (fun c => -v c)

/-- One-hot label encoding `y ↦ (c ↦ if c = y then 1 else 0)` over a finite label type `Y`. -/
def oneHotLabelEnc {Y : Type*} [DecidableEq Y] (y c : Y) : ℝ :=
  if c = y then 1 else 0

/-- Unregularized pointwise squared loss `(1 / 2) * ∑ c, (⟨W c, Φ x⟩ - enc y c)²` on `X × Y`. -/
def ridgeSqLoss {X Y J : Type*} [Fintype Y] [Fintype J]
    (Φ : X → J → ℝ) (enc : Y → Y → ℝ) (W : Y → J → ℝ) (z : X × Y) : ℝ :=
  (1 / 2 : ℝ) * ∑ c : Y, (spectralPred Φ W z.1 c - enc z.2 c) ^ 2

/-- Canonical unique empirical ridge minimizer `W_S* : Y → J → ℝ` for feature map `Φ`, label
encoding `enc`, weight decay `wd > 0`, and dataset `S : Fin n → X × Y` (`n ≥ 1`), grounded directly
on `Theorems.Optimization.SpectralGDAndEmpiricalRidge.empRidgeMinimizer`. -/
def empRidgeMinimizerXY {X Y J : Type*} [Fintype Y] [Fintype J]
    {n : ℕ} (hn : 1 ≤ n) (Φ : X → J → ℝ) (enc : Y → Y → ℝ) {wd : ℝ} (hwd : 0 < wd)
    (S : Fin n → X × Y) : Y → J → ℝ :=
  empRidgeMinimizer hn Φ hwd (fun i => ((S i).1, enc (S i).2))

/-- First-order stationarity of `empRidgeMinimizerXY`. -/
theorem empRidgeMinimizerXY_grad_eq_zero {X Y J : Type*} [Fintype Y] [Fintype J]
    {n : ℕ} (hn : 1 ≤ n) (Φ : X → J → ℝ) (enc : Y → Y → ℝ) {wd : ℝ} (hwd : 0 < wd)
    (S : Fin n → X × Y) :
    ∀ c j, empRidgeGrad Φ wd (fun i => ((S i).1, enc (S i).2))
      (empRidgeMinimizerXY hn Φ enc hwd S) c j = 0 :=
  empRidgeMinimizer_grad_zero hn Φ hwd (fun i => ((S i).1, enc (S i).2))

/-- Uniform Frobenius norm-squared bound `‖W_S*‖_F² ≤ B_y² / wd` for `empRidgeMinimizerXY`. -/
theorem empRidgeMinimizerXY_frobNormSq_le {X Y J : Type*} [Fintype Y] [Fintype J]
    {n : ℕ} (hn : 1 ≤ n) (Φ : X → J → ℝ) (enc : Y → Y → ℝ) {wd B_y : ℝ}
    (hwd : 0 < wd) (hBy : 0 ≤ B_y)
    (henc : ∀ y : Y, ∑ c : Y, (enc y c) ^ 2 ≤ B_y ^ 2)
    (S : Fin n → X × Y) :
    frobNormSq (empRidgeMinimizerXY hn Φ enc hwd S) ≤ B_y ^ 2 / wd :=
  (empRidgeMinimizer_norm_bound hn Φ hwd hBy (fun i => ((S i).1, enc (S i).2))
    (fun i => henc (S i).2) (empRidgeMinimizerXY hn Φ enc hwd S)
    (empRidgeMinimizerXY_grad_eq_zero hn Φ enc hwd S)).1

/-- Exact replace-one Frobenius stability of `empRidgeMinimizerXY` via
`SpectralGDAndEmpiricalRidge.empRidge_uniform_replaceOne_stability`:
`‖W_S* - W_{S'}*‖_F ≤ (2 * √R_sq * (B_y + √R_sq * (B_y / √wd))) / (n * wd)`. -/
theorem empRidgeMinimizerXY_replaceOne_frob_le {X Y J : Type*} [Fintype Y] [Fintype J]
    {n : ℕ} (hn : 1 ≤ n) (Φ : X → J → ℝ) (enc : Y → Y → ℝ) {wd R_sq B_y : ℝ}
    (hwd : 0 < wd) (hR : 0 ≤ R_sq) (hBy : 0 ≤ B_y)
    (hΦ : ∀ x : X, ∑ j : J, (Φ x j) ^ 2 ≤ R_sq)
    (henc : ∀ y : Y, ∑ c : Y, (enc y c) ^ 2 ≤ B_y ^ 2)
    (S : Fin n → X × Y) (i₀ : Fin n) (z' : X × Y) :
    Real.sqrt (frobNormSq (fun c j =>
      empRidgeMinimizerXY hn Φ enc hwd S c j -
        empRidgeMinimizerXY hn Φ enc hwd (Function.update S i₀ z') c j)) ≤
      (2 * Real.sqrt R_sq * (B_y + Real.sqrt R_sq * (B_y / Real.sqrt wd))) / ((n : ℝ) * wd) := by
  have hη0 : 0 < 1 / (R_sq + wd) := by positivity
  have hdiff : ∀ i : Fin n, i ≠ i₀ →
      ((S i).1, enc (S i).2) = ((Function.update S i₀ z' i).1, enc (Function.update S i₀ z' i).2) := by
    intro i hi
    rw [Function.update_of_ne hi]
  exact (empRidge_uniform_replaceOne_stability hn Φ hwd hR hBy hΦ hη0 le_rfl
    (fun i => ((S i).1, enc (S i).2))
    (fun i => ((Function.update S i₀ z' i).1, enc (Function.update S i₀ z' i).2))
    i₀ hdiff (fun i => henc (S i).2) (fun i => henc (Function.update S i₀ z' i).2)
    (empRidgeMinimizerXY hn Φ enc hwd S)
    (empRidgeMinimizerXY hn Φ enc hwd (Function.update S i₀ z'))
    (fun _ _ => 0)
    (empRidgeMinimizerXY_grad_eq_zero hn Φ enc hwd S)
    (empRidgeMinimizerXY_grad_eq_zero hn Φ enc hwd (Function.update S i₀ z'))).1

/-- **General-Space `n`-Independent Ridge Trained-Learner `NearTransfer` (Zero `[Fintype X]`):**
combines `StabilityTransfer.ridge_trained_learner_n_independent_near_transfer_general` with
`SpectralGDAndEmpiricalRidge.empRidge_uniform_replaceOne_stability`: for ANY measurable input space
`X`, `[0, B]`-bounded `L_w`-Frobenius-Lipschitz loss, and `n ≥ 1`, the sample size `n` cancels
identically, giving the `n`-independent bound `≤ (B + C / wd) * ε`. -/
theorem ridge_trained_learner_n_independent_transfer
    {X Y J : Type*} [MeasurableSpace X] [Fintype Y] [Fintype J] [MeasurableSpace Y]
    {n : ℕ} (hn : 1 ≤ n)
    (ρ ρ' : Measure (X × Y)) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ']
    (Φ : X → J → ℝ) (enc : Y → Y → ℝ)
    (loss : (Y → J → ℝ) → (X × Y) → ℝ)
    {wd R_sq B_y B L_w ε : ℝ}
    (hwd : 0 < wd) (hR : 0 ≤ R_sq) (hBy : 0 ≤ B_y) (hLw : 0 ≤ L_w)
    (hΦ : ∀ x : X, ∑ j : J, (Φ x j) ^ 2 ≤ R_sq)
    (henc : ∀ y : Y, ∑ c : Y, (enc y c) ^ 2 ≤ B_y ^ 2)
    (hmeas : Measurable (fun p : (Fin n → X × Y) × (X × Y) =>
      loss (empRidgeMinimizerXY hn Φ enc hwd p.1) p.2))
    (hbound : ∀ W z, 0 ≤ loss W z ∧ loss W z ≤ B)
    (hlip : ∀ W W' z, |loss W z - loss W' z| ≤
      L_w * Real.sqrt (frobNormSq (fun c j => W c j - W' c j)))
    (htv : (Metrics.tvDist ρ ρ').toReal ≤ ε) :
    |∫ S', StatLean.StatisticalLearning.risk ρ' loss (empRidgeMinimizerXY hn Φ enc hwd S')
        ∂(StatLean.StatisticalLearning.sampleLaw ρ' n) -
      ∫ S, StatLean.StatisticalLearning.risk ρ loss (empRidgeMinimizerXY hn Φ enc hwd S)
        ∂(StatLean.StatisticalLearning.sampleLaw ρ n)| ≤
      (B + (L_w * (2 * Real.sqrt R_sq * (B_y + Real.sqrt R_sq * (B_y / Real.sqrt wd)))) / wd) * ε := by
  let C : ℝ := L_w * (2 * Real.sqrt R_sq * (B_y + Real.sqrt R_sq * (B_y / Real.sqrt wd)))
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  have hstab : UniformReplaceOneStable (empRidgeMinimizerXY hn Φ enc hwd) loss (C / ((n : ℝ) * wd)) := by
    intro S i₀ z' z
    calc
      |loss (empRidgeMinimizerXY hn Φ enc hwd S) z -
          loss (empRidgeMinimizerXY hn Φ enc hwd (Function.update S i₀ z')) z|
          ≤ L_w * Real.sqrt (frobNormSq (fun c j =>
              empRidgeMinimizerXY hn Φ enc hwd S c j -
                empRidgeMinimizerXY hn Φ enc hwd (Function.update S i₀ z') c j)) :=
            hlip _ _ z
      _ ≤ L_w * ((2 * Real.sqrt R_sq * (B_y + Real.sqrt R_sq * (B_y / Real.sqrt wd))) /
            ((n : ℝ) * wd)) :=
            mul_le_mul_of_nonneg_left
              (empRidgeMinimizerXY_replaceOne_frob_le hn Φ enc hwd hR hBy hΦ henc S i₀ z') hLw
      _ = C / ((n : ℝ) * wd) := by dsimp only [C]; ring
  exact ridge_trained_learner_n_independent_near_transfer_general hn ρ ρ'
    (empRidgeMinimizerXY hn Φ enc hwd) loss hC_nn hwd hmeas hbound hstab htv

/-- **General-Space Unclipped Squared-Loss Empirical Ridge `n`-Independent `NearTransfer`:**
on the ridge minimizer norm ball `‖W_S*‖_F² ≤ B_y² / wd`, the exact unclipped squared loss
`ridgeSqLoss Φ enc` satisfies both the uniform bound `B = M_err² / 2` and replace-one stability
`(2 * R_sq * M_err²) / (n * wd)` with `M_err = B_y + √R_sq * (B_y / √wd)` — yielding a completely
`n`-independent trained-learner `NearTransfer` bound with zero external clipping or Lipschitz
hypotheses, over ANY measurable input space `X`. -/
theorem empRidge_sqLoss_n_independent_transfer
    {X Y J : Type*} [MeasurableSpace X] [Fintype Y] [Fintype J] [MeasurableSpace Y]
    {n : ℕ} (hn : 1 ≤ n)
    (ρ ρ' : Measure (X × Y)) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ']
    (Φ : X → J → ℝ) (enc : Y → Y → ℝ)
    {wd R_sq B_y ε : ℝ}
    (hwd : 0 < wd) (hR : 0 ≤ R_sq) (hBy : 0 ≤ B_y)
    (hΦ : ∀ x : X, ∑ j : J, (Φ x j) ^ 2 ≤ R_sq)
    (henc : ∀ y : Y, ∑ c : Y, (enc y c) ^ 2 ≤ B_y ^ 2)
    (hmeas : Measurable (fun p : (Fin n → X × Y) × (X × Y) =>
      ridgeSqLoss Φ enc (empRidgeMinimizerXY hn Φ enc hwd p.1) p.2))
    (htv : (Metrics.tvDist ρ ρ').toReal ≤ ε) :
    |∫ S', StatLean.StatisticalLearning.risk ρ' (ridgeSqLoss Φ enc)
          (empRidgeMinimizerXY hn Φ enc hwd S')
        ∂(StatLean.StatisticalLearning.sampleLaw ρ' n) -
      ∫ S, StatLean.StatisticalLearning.risk ρ (ridgeSqLoss Φ enc)
          (empRidgeMinimizerXY hn Φ enc hwd S)
        ∂(StatLean.StatisticalLearning.sampleLaw ρ n)| ≤
      ((B_y + Real.sqrt R_sq * (B_y / Real.sqrt wd)) ^ 2 / 2 +
        (2 * R_sq * (B_y + Real.sqrt R_sq * (B_y / Real.sqrt wd)) ^ 2) / wd) * ε := by
  set R : ℝ := Real.sqrt R_sq
  set M_err : ℝ := B_y + R * (B_y / Real.sqrt wd)
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hM_nn : 0 ≤ M_err := by dsimp only [M_err]; positivity
  let Θ_ball := {W : Y → J → ℝ // frobNormSq W ≤ B_y ^ 2 / wd}
  let A_ball : (Fin n → X × Y) → Θ_ball := fun S =>
    ⟨empRidgeMinimizerXY hn Φ enc hwd S, empRidgeMinimizerXY_frobNormSq_le hn Φ enc hwd hBy henc S⟩
  let L_ball : Θ_ball → (X × Y) → ℝ := fun W z => ridgeSqLoss Φ enc W.1 z
  have hres_le : ∀ (W : Θ_ball) (z : X × Y),
      Real.sqrt (∑ c : Y, (spectralPred Φ W.1 z.1 c - enc z.2 c) ^ 2) ≤ M_err := by
    intro W z
    have hpred_sq : ∑ c : Y, (spectralPred Φ W.1 z.1 c) ^ 2 ≤ (R * (B_y / Real.sqrt wd)) ^ 2 := by
      calc ∑ c : Y, (spectralPred Φ W.1 z.1 c) ^ 2
          ≤ R_sq * frobNormSq W.1 := spectralPred_sq_sum_le Φ W.1 z.1 (hΦ z.1)
        _ ≤ R_sq * (B_y ^ 2 / wd) := mul_le_mul_of_nonneg_left W.2 hR
        _ = (R * (B_y / Real.sqrt wd)) ^ 2 := by
            rw [mul_pow, div_pow, Real.sq_sqrt hR, Real.sq_sqrt hwd.le]
    have hpred_norm : Real.sqrt (∑ c : Y, (spectralPred Φ W.1 z.1 c) ^ 2) ≤
        R * (B_y / Real.sqrt wd) := by
      have hrhs_nn : 0 ≤ R * (B_y / Real.sqrt wd) := by positivity
      calc Real.sqrt (∑ c : Y, (spectralPred Φ W.1 z.1 c) ^ 2)
          ≤ Real.sqrt ((R * (B_y / Real.sqrt wd)) ^ 2) := Real.sqrt_le_sqrt hpred_sq
        _ = R * (B_y / Real.sqrt wd) := Real.sqrt_sq hrhs_nn
    have henc_norm : Real.sqrt (∑ c : Y, (enc z.2 c) ^ 2) ≤ B_y := by
      calc Real.sqrt (∑ c : Y, (enc z.2 c) ^ 2)
          ≤ Real.sqrt (B_y ^ 2) := Real.sqrt_le_sqrt (henc z.2)
        _ = B_y := Real.sqrt_sq hBy
    calc Real.sqrt (∑ c : Y, (spectralPred Φ W.1 z.1 c - enc z.2 c) ^ 2)
        ≤ Real.sqrt (∑ c : Y, (spectralPred Φ W.1 z.1 c) ^ 2) +
            Real.sqrt (∑ c : Y, (enc z.2 c) ^ 2) := sqrt_sum_sq_sub_le _ _
      _ ≤ R * (B_y / Real.sqrt wd) + B_y := add_le_add hpred_norm henc_norm
      _ = M_err := by dsimp only [M_err]; ring
  have hbound : ∀ (W : Θ_ball) (z : X × Y), 0 ≤ L_ball W z ∧ L_ball W z ≤ M_err ^ 2 / 2 := by
    intro W z
    dsimp only [L_ball, ridgeSqLoss]
    have hsum_nn : 0 ≤ ∑ c : Y, (spectralPred Φ W.1 z.1 c - enc z.2 c) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    constructor
    · positivity
    · have hsq : ∑ c : Y, (spectralPred Φ W.1 z.1 c - enc z.2 c) ^ 2 ≤ M_err ^ 2 := by
        rw [← Real.sq_sqrt hsum_nn]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hres_le W z) 2
      linarith
  have hstab : UniformReplaceOneStable A_ball L_ball ((2 * R_sq * M_err ^ 2) / ((n : ℝ) * wd)) := by
    intro S i₀ z' z
    let W := A_ball S
    let W' := A_ball (Function.update S i₀ z')
    let r : Y → ℝ := fun c => spectralPred Φ W.1 z.1 c - enc z.2 c
    let r' : Y → ℝ := fun c => spectralPred Φ W'.1 z.1 c - enc z.2 c
    have hdiff_eq : L_ball W z - L_ball W' z = (1 / 2 : ℝ) * ∑ c : Y, (r c + r' c) * (r c - r' c) := by
      dsimp only [L_ball, ridgeSqLoss, r, r']
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun c _ => by ring
    have hadd_norm : Real.sqrt (∑ c : Y, (r c + r' c) ^ 2) ≤ 2 * M_err := by
      calc Real.sqrt (∑ c : Y, (r c + r' c) ^ 2)
          ≤ Real.sqrt (∑ c : Y, (r c) ^ 2) + Real.sqrt (∑ c : Y, (r' c) ^ 2) :=
            sqrt_sum_sq_add_le r r'
        _ ≤ M_err + M_err := add_le_add (hres_le W z) (hres_le W' z)
        _ = 2 * M_err := by ring
    have hsub_pred : ∀ c : Y, r c - r' c =
        spectralPred Φ (fun c' j => W.1 c' j - W'.1 c' j) z.1 c := by
      intro c
      dsimp only [r, r']
      unfold spectralPred
      have h1 : (∑ j : J, W.1 c j * Φ z.1 j) - (∑ j : J, W'.1 c j * Φ z.1 j) =
          ∑ j : J, (W.1 c j - W'.1 c j) * Φ z.1 j := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      linarith
    have hsub_norm : Real.sqrt (∑ c : Y, (r c - r' c) ^ 2) ≤
        R * ((2 * R * M_err) / ((n : ℝ) * wd)) := by
      have hsq_le : ∑ c : Y, (r c - r' c) ^ 2 ≤
          R_sq * frobNormSq (fun c' j => W.1 c' j - W'.1 c' j) := by
        simp_rw [hsub_pred]
        exact spectralPred_sq_sum_le Φ _ z.1 (hΦ z.1)
      calc Real.sqrt (∑ c : Y, (r c - r' c) ^ 2)
          ≤ Real.sqrt (R_sq * frobNormSq (fun c' j => W.1 c' j - W'.1 c' j)) :=
            Real.sqrt_le_sqrt hsq_le
        _ = R * Real.sqrt (frobNormSq (fun c' j => W.1 c' j - W'.1 c' j)) :=
            Real.sqrt_mul hR _
        _ ≤ R * ((2 * R * M_err) / ((n : ℝ) * wd)) :=
            mul_le_mul_of_nonneg_left
              (empRidgeMinimizerXY_replaceOne_frob_le hn Φ enc hwd hR hBy hΦ henc S i₀ z') hR_nn
    rw [hdiff_eq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc (1 / 2 : ℝ) * |∑ c : Y, (r c + r' c) * (r c - r' c)|
        ≤ (1 / 2 : ℝ) * (Real.sqrt (∑ c : Y, (r c + r' c) ^ 2) *
            Real.sqrt (∑ c : Y, (r c - r' c) ^ 2)) :=
          mul_le_mul_of_nonneg_left (abs_sum_mul_le_sqrt_mul_sqrt _ _) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * ((2 * M_err) * (R * ((2 * R * M_err) / ((n : ℝ) * wd)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hadd_norm hsub_norm (Real.sqrt_nonneg _) (by positivity)) (by norm_num)
      _ = (2 * (R * R) * M_err ^ 2) / ((n : ℝ) * wd) := by ring
      _ = (2 * R_sq * M_err ^ 2) / ((n : ℝ) * wd) := by rw [Real.mul_self_sqrt hR]
  have hC_nn : 0 ≤ 2 * R_sq * M_err ^ 2 := by positivity
  exact ridge_trained_learner_n_independent_near_transfer_general hn ρ ρ' A_ball L_ball
    hC_nn hwd hmeas hbound hstab htv

/-- Finite-input specialization of `empRidge_sqLoss_n_independent_transfer` (measurability
discharged automatically by `[Fintype X] [MeasurableSingletonClass X]`). -/
theorem empRidge_sqLoss_n_independent_transfer_fintype
    {X Y J : Type*} [Fintype X] [Fintype Y] [Fintype J]
    [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    {n : ℕ} (hn : 1 ≤ n)
    (ρ ρ' : Measure (X × Y)) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ']
    (Φ : X → J → ℝ) (enc : Y → Y → ℝ)
    {wd R_sq B_y ε : ℝ}
    (hwd : 0 < wd) (hR : 0 ≤ R_sq) (hBy : 0 ≤ B_y)
    (hΦ : ∀ x : X, ∑ j : J, (Φ x j) ^ 2 ≤ R_sq)
    (henc : ∀ y : Y, ∑ c : Y, (enc y c) ^ 2 ≤ B_y ^ 2)
    (htv : (Metrics.tvDist ρ ρ').toReal ≤ ε) :
    |∫ S', StatLean.StatisticalLearning.risk ρ' (ridgeSqLoss Φ enc)
          (empRidgeMinimizerXY hn Φ enc hwd S')
        ∂(StatLean.StatisticalLearning.sampleLaw ρ' n) -
      ∫ S, StatLean.StatisticalLearning.risk ρ (ridgeSqLoss Φ enc)
          (empRidgeMinimizerXY hn Φ enc hwd S)
        ∂(StatLean.StatisticalLearning.sampleLaw ρ n)| ≤
      ((B_y + Real.sqrt R_sq * (B_y / Real.sqrt wd)) ^ 2 / 2 +
        (2 * R_sq * (B_y + Real.sqrt R_sq * (B_y / Real.sqrt wd)) ^ 2) / wd) * ε :=
  empRidge_sqLoss_n_independent_transfer hn ρ ρ' Φ enc hwd hR hBy hΦ henc
    (measurable_of_countable _) htv

end RidgeNIndependentBridge

/-! ## Section 3: General-Space Pure Differential Privacy Trained-Learner Transfer -/

section PureDPTransferBridge

/-- **General-Space Pure-DP Trained-Learner `NearTransfer` (Zero `[Fintype]`):**
any `ε_dp`-replace-one pure-DP Markov kernel learner `K : Kernel (Fin n → Z) Θ` (`0 ≤ ε_dp`) with
jointly measurable `[0, B]`-bounded loss transfers across probability distributions `ρ, ρ'` with
`(Metrics.tvDist ρ ρ').toReal ≤ ε` at expected risk shift at most
`(B + n * (B * (Real.exp ε_dp - 1))) * ε`. -/
theorem pureDPKernel_trained_learner_transfer
    {n : ℕ} {Z Θ : Type*} [MeasurableSpace Z] [MeasurableSpace Θ]
    (ρ ρ' : Measure Z) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ']
    (K : Kernel (Fin n → Z) Θ) [IsMarkovKernel K]
    (loss : Θ → Z → ℝ) {B ε_dp ε : ℝ}
    (hε : 0 ≤ ε_dp)
    (hmeas : Measurable (Function.uncurry loss))
    (hbound : ∀ θ z, 0 ≤ loss θ z ∧ loss θ z ≤ B)
    (hdp : PureDPKernel ReplaceOneNeighbor K ε_dp)
    (htv : (Metrics.tvDist ρ ρ').toReal ≤ ε) :
    |∫ S', (∫ θ, StatLean.StatisticalLearning.risk ρ' loss θ ∂(K S'))
        ∂(StatLean.StatisticalLearning.sampleLaw ρ' n) -
      ∫ S, (∫ θ, StatLean.StatisticalLearning.risk ρ loss θ ∂(K S))
        ∂(StatLean.StatisticalLearning.sampleLaw ρ n)| ≤
      (B + (n : ℝ) * (B * (Real.exp ε_dp - 1))) * ε :=
  pureDPKernel_trained_learner_near_transfer_general ρ ρ' K loss hε hmeas hbound hdp htv

/-- **General-Space Pure-DP `NearTask ε Kset` Transfer on `Objects.BatchSetup`:**
lifts `pureDPKernel_trained_learner_transfer` onto noisy Markov-kernel task neighborhoods
`NearTask ε Kset` over arbitrary measurable spaces `(X, Y, Θ)`. -/
theorem pureDPKernel_nearTask_transfer
    {n : ℕ} {X Y O Θ U : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace Θ]
    (s : BatchSetup X Y O Θ U n)
    [IsProbabilityMeasure s.world.population] [IsMarkovKernel s.world.task]
    (hiid : Sampling.IID (dataLaw s) s.sampling)
    {Kset : Set (Kernel X Y)} (hKset : ∀ κ ∈ Kset, IsMarkovKernel κ)
    {ε : ℝ≥0∞} (hε_fin : ε ≠ ⊤)
    (hnear : s ∈ (NearTask ε Kset : BatchRegion X Y O Θ U n))
    (K : Kernel (Fin n → X × Y) Θ) [IsMarkovKernel K]
    {B ε_dp b : ℝ} (hε_dp : 0 ≤ ε_dp)
    (hmeas : Measurable (Function.uncurry (pointLossReal s)))
    (hbound : ∀ θ z, 0 ≤ pointLossReal s θ z ∧ pointLossReal s θ z ≤ B)
    (hdp : PureDPKernel ReplaceOneNeighbor K ε_dp)
    (hK_bound : ∀ κ ∈ Kset,
      ∫ S, (∫ θ, StatLean.StatisticalLearning.risk (s.world.population ⊗ₘ κ) (pointLossReal s) θ ∂(K S))
        ∂(StatLean.StatisticalLearning.sampleLaw (s.world.population ⊗ₘ κ) n) ≤ b) :
    ∫ S, (∫ θ, realRisk s θ ∂(K S)) ∂s.sampling ≤
      b + (B + (n : ℝ) * (B * (Real.exp ε_dp - 1))) * ε.toReal := by
  have hprobData : IsProbabilityMeasure (dataLaw s) := by
    unfold dataLaw World.dataLaw
    infer_instance
  obtain ⟨z₀, _⟩ := MeasureTheory.nonempty_of_measure_ne_zero (μ := dataLaw s) (s := Set.univ)
    (by rw [measure_univ]; exact one_ne_zero)
  obtain ⟨θ₀, _⟩ := MeasureTheory.nonempty_of_measure_ne_zero (μ := K (fun _ => z₀)) (s := Set.univ)
    (by rw [measure_univ]; exact one_ne_zero)
  have hB0 : 0 ≤ B := (hbound θ₀ z₀).1.trans (hbound θ₀ z₀).2
  have hexp_nn : 0 ≤ B * (Real.exp ε_dp - 1) :=
    mul_nonneg hB0 (sub_nonneg.mpr (Real.one_le_exp hε_dp))
  have hcoef_nn : 0 ≤ B + (n : ℝ) * (B * (Real.exp ε_dp - 1)) :=
    add_nonneg hB0 (mul_nonneg (Nat.cast_nonneg n) hexp_nn)
  rw [hiid]
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set η : ℝ := δ / (B + (n : ℝ) * (B * (Real.exp ε_dp - 1)) + 1)
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hlt : kernelDistToSet s.world.population s.world.task Kset < ENNReal.ofReal (ε.toReal + η) := by
    have hε_eq : ENNReal.ofReal ε.toReal = ε := ENNReal.ofReal_toReal hε_fin
    have hε_lt : ε < ENNReal.ofReal (ε.toReal + η) := by
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hη_pos.le, hε_eq]
      exact ENNReal.lt_add_right hε_fin (ENNReal.ofReal_pos.mpr hη_pos).ne'
    exact lt_of_le_of_lt hnear hε_lt
  obtain ⟨κ, hκK, hκ_lt⟩ := exists_kernelTaskDist_lt_of_kernelDistToSet_lt hlt
  have hmk : IsMarkovKernel κ := hKset κ hκK
  have hdist_sym : kernelTaskDist s.world.population κ s.world.task ≤ ENNReal.ofReal (ε.toReal + η) := by
    rw [kernelTaskDist_comm]
    exact hκ_lt.le
  have htv_enn := (tvDist_dataLaw_le_kernelTaskDist s.world.population κ s.world.task).trans hdist_sym
  have htv : (Metrics.tvDist (s.world.population ⊗ₘ κ) (s.world.population ⊗ₘ s.world.task)).toReal ≤
      ε.toReal + η := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top htv_enn
    rwa [ENNReal.toReal_ofReal (add_nonneg ENNReal.toReal_nonneg hη_pos.le)] at h
  have htr := pureDPKernel_trained_learner_transfer
    (s.world.population ⊗ₘ κ) (s.world.population ⊗ₘ s.world.task) K (pointLossReal s)
    hε_dp hmeas hbound hdp htv
  have hdiff :
      (∫ S', (∫ θ, StatLean.StatisticalLearning.risk (s.world.population ⊗ₘ s.world.task)
            (pointLossReal s) θ ∂(K S'))
          ∂(StatLean.StatisticalLearning.sampleLaw (s.world.population ⊗ₘ s.world.task) n)) -
      (∫ S, (∫ θ, StatLean.StatisticalLearning.risk (s.world.population ⊗ₘ κ)
            (pointLossReal s) θ ∂(K S))
          ∂(StatLean.StatisticalLearning.sampleLaw (s.world.population ⊗ₘ κ) n)) ≤
      (B + (n : ℝ) * (B * (Real.exp ε_dp - 1))) * (ε.toReal + η) :=
    (le_abs_self _).trans htr
  have hη_mul : (B + (n : ℝ) * (B * (Real.exp ε_dp - 1))) * η ≤ δ := by
    dsimp only [η]
    have hden_pos : 0 < B + (n : ℝ) * (B * (Real.exp ε_dp - 1)) + 1 := by linarith
    rw [mul_div_assoc', div_le_iff₀ hden_pos]
    nlinarith
  have hκ_le := hK_bound κ hκK
  change (∫ S', (∫ θ, StatLean.StatisticalLearning.risk (s.world.population ⊗ₘ s.world.task)
        (pointLossReal s) θ ∂(K S'))
      ∂(StatLean.StatisticalLearning.sampleLaw (s.world.population ⊗ₘ s.world.task) n)) ≤ _
  linarith

end PureDPTransferBridge

/-! ## Section 4: Objective / Evaluation Surrogate Calibration (`Δ_eval`: Softmax CE → 0–1) -/

section SurrogateCalibrationBridge

/-- **White-Box Pointwise Softmax CE → 0–1 Margin Certificate:**
whenever `softmaxCELoss z y < Real.log 2`, softmax probability strictly exceeds `1 / 2`, class `y`
strictly dominates every competing class, and `strictZeroOneLoss z y = 0`. -/
theorem softmaxCE_margin_whitebox_cert
    {Y : Type*} [Fintype Y] (z : Y → ℝ) (y : Y)
    (hce : softmaxCELoss z y < Real.log 2) :
    (1 / 2 : ℝ) < softmaxProb z y ∧
    (∀ c : Y, c ≠ y → z c < z y) ∧
    strictZeroOneLoss z y = 0 :=
  softmaxCE_controls_zeroOne_margin z y hce

/-- **Finite-Space Softmax CE → 0–1 Calibration Transfer with Exact Tightness:**
re-exports `SurrogateCalibration.popZeroOneRisk_le_popSoftmaxCE_div_log2_fintype` paired with the
exact `ZMod 2` sharpness witness `zeroOne_le_softmaxCE_div_log2_tight`. -/
theorem softmaxCE_to_zeroOne_calibration_transfer
    {X Y : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (P : Measure (X × Y)) [IsFiniteMeasure P] (f : X → Y → ℝ) :
    (StatLean.StatisticalLearning.risk P (fun g xy => strictZeroOneLoss (g xy.1) xy.2) f ≤
      StatLean.StatisticalLearning.risk P (fun g xy => softmaxCELoss (g xy.1) xy.2) f /
        Real.log 2) ∧
    (strictZeroOneLoss (fun _ : ZMod 2 => (0 : ℝ)) (0 : ZMod 2) =
      softmaxCELoss (fun _ : ZMod 2 => (0 : ℝ)) (0 : ZMod 2) / Real.log 2 ∧
     strictZeroOneLoss (fun _ : ZMod 2 => (0 : ℝ)) (0 : ZMod 2) = 1) :=
  ⟨popZeroOneRisk_le_popSoftmaxCE_div_log2_fintype P f,
   zeroOne_le_softmaxCE_div_log2_tight⟩

/-- **Combined Surrogate Calibration + Noisy `NearTask ε K` Transfer on `Objects.Setup`:**
if `s ∈ NearTask ε K` (`ε ≠ ⊤`) has probability population, Markov task, softmax cross-entropy
training loss, and measurable strict `0-1` evaluation loss for predictor `θ`, and every exact
Markov retasking `κ ∈ K` achieves integrable training CE risk at most `b_ce`, then `s` achieves
strict `0-1` evaluation risk at most `b_ce / Real.log 2 + ε.toReal`. -/
theorem surrogateCalibration_nearTask_transfer
    {X Y Θ U T D : Type*} [Zero T]
    [MeasurableSpace X] [Fintype Y] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]
    (s : Setup X Y (Y → ℝ) Θ U T D)
    [IsProbabilityMeasure s.world.population] [IsMarkovKernel s.world.task]
    (hloss : s.loss = fun z y => (softmaxCELoss z y : EReal))
    {K : Set (Kernel X Y)} (hK : ∀ κ ∈ K, IsMarkovKernel κ)
    {ε : ℝ≥0∞} (hε : ε ≠ ⊤)
    (hnear : s ∈ (NearTask ε K : Region X Y (Y → ℝ) Θ U T D))
    (θ : Θ) {b_ce : ℝ}
    (hmeas01 : Measurable (fun z : X × Y => strictZeroOneLoss (s.model θ z.1) z.2))
    (hK_ce : ∀ κ ∈ K,
      Integrable (pointLossReal (s.withTask κ) θ) (dataLaw (s.withTask κ)) ∧
      realRisk (s.withTask κ) θ ≤ b_ce) :
    (∫ z, strictZeroOneLoss (s.model θ z.1) z.2 ∂(dataLaw s)) ≤
      b_ce / Real.log 2 + ε.toReal := by
  let s01 : Setup X Y (Y → ℝ) Θ U T D :=
    { s with loss := fun z y => (strictZeroOneLoss z y : EReal) }
  have hreg : s01 ∈ NoisyRiskRegular (1 : ℝ) θ := by
    refine ⟨inferInstance, inferInstance, fun o y => ?_, ?_⟩
    · simpa [s01] using strictZeroOneLoss_mem_Icc o y
    · convert hmeas01 using 1
      ext z
      simp [s01, pointLossReal, pointLoss]
  have hretask : s01 ∈ KernelRetaskBound K θ (b_ce / Real.log 2) := by
    intro κ hκK hmk
    have hce := hK_ce κ hκK
    have hprobData : IsProbabilityMeasure (dataLaw (s.withTask κ)) := by
      unfold dataLaw World.dataLaw Setup.withTask
      infer_instance
    have hint01 : Integrable (fun z : X × Y => strictZeroOneLoss (s.model θ z.1) z.2)
        (dataLaw (s.withTask κ)) :=
      Integrable.of_bound hmeas01.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_of_nonneg (strictZeroOneLoss_mem_Icc _ _).1]
          exact (strictZeroOneLoss_mem_Icc _ _).2)
    have hcal := setup_realRisk_zeroOne_le_softmaxCE_div_log2 (s.withTask κ) hloss θ hint01 hce.1
    have hdiv : realRisk (s.withTask κ) θ / Real.log 2 ≤ b_ce / Real.log 2 :=
      div_le_div_of_nonneg_right hce.2 (Real.log_pos (by norm_num)).le
    have hEq : realRisk (s01.withTask κ) θ =
        ∫ z, strictZeroOneLoss (s.model θ z.1) z.2 ∂(dataLaw (s.withTask κ)) := by
      unfold realRisk StatLean.StatisticalLearning.risk pointLossReal pointLoss
      simp [s01, Setup.withTask, dataLaw, World.dataLaw]
    rw [hEq]
    exact hcal.trans hdiv
  have hnear01 : s01 ∈ NearTask ε K := hnear
  have htr := realRisk_le_of_nearTask hK zero_le_one hε hnear01 hreg hretask
  have hEq0 : realRisk s01 θ = ∫ z, strictZeroOneLoss (s.model θ z.1) z.2 ∂(dataLaw s) := by
    unfold realRisk StatLean.StatisticalLearning.risk pointLossReal pointLoss
    simp [s01, dataLaw, World.dataLaw]
  simpa [hEq0, one_mul] using htr

end SurrogateCalibrationBridge

/-! ## Section 5: First-Class `Problems.NearTransferContract` Inhabitants across Transfer Channels -/

section NearTransferContracts

/-- **Regularity bundle for trained-learner stability `NearTransferContract` on `BatchSetup`.** -/
def TrainedStabilityRegular {n : ℕ} {X Y O Θ U : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    (A : (Fin n → X × Y) → Θ) (B β : ℝ) (s : BatchSetup X Y O Θ U n) : Prop :=
  IsProbabilityMeasure s.world.population ∧
  IsMarkovKernel s.world.task ∧
  Sampling.IID (dataLaw s) s.sampling ∧
  Measurable (fun p : (Fin n → X × Y) × (X × Y) => pointLossReal s (A p.1) p.2) ∧
  (∀ θ z, 0 ≤ pointLossReal s θ z ∧ pointLossReal s θ z ≤ B) ∧
  UniformReplaceOneStable A (pointLossReal s) β

/-- **`Problems.NearTransferContract` with `TransferChannel.trainedStability` on noisy `NearTask ε K`:**
carries explicit `ResidualAssumptions` (IID sampling, Markov kernel, bounded measurable loss, and
`β`-replace-one uniform loss stability). -/
def trainedStabilityNearTaskContract {n : ℕ} {X Y O Θ U : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    (K : Set (Kernel X Y)) (hK : ∀ κ ∈ K, IsMarkovKernel κ)
    (A : (Fin n → X × Y) → Θ) (B β : ℝ) (hβ : 0 ≤ β) :
    NearTransferContract (BatchSetup X Y O Θ U n) where
  channel := .trainedStability
  exactRegion := KernelTaskIn K
  nearRegion := fun ε => NearTask ε K
  exact_subset_near_zero := kernelTaskIn_subset_nearTask_zero
  near_mono := fun _ _ hle => NearTask.mono hle
  sameContext := fun s s' =>
    s'.world.population = s.world.population ∧
    s'.model = s.model ∧
    s'.loss = s.loss ∧
    Sampling.IID (dataLaw s') s'.sampling
  residual :=
    { labels :=
        [ "probability-population",
          "markov-task-kernel",
          "iid-training-sampling",
          "jointly-measurable-pointLossReal-of-trained-learner",
          "bounded-loss-in-[0,B]",
          "beta-uniform-replaceOne-loss-stability" ]
      holds := TrainedStabilityRegular A B β }
  observable := fun s => ∫ S, realRisk s (A S) ∂s.sampling
  penalty := fun ε => (B + (n : ℝ) * β) * ε.toReal
  penalty_zero := by simp
  transfer_sound := fun ε hε s b hs hreg hexact => by
    rcases hreg with ⟨hprobP, hmk, hiid, hmeas, hbdd, hstab⟩
    have : IsProbabilityMeasure s.world.population := hprobP
    have : IsMarkovKernel s.world.task := hmk
    refine trained_learner_nearTask_transfer s hiid hK hε hs A hmeas hbdd hstab hβ fun κ hκK => ?_
    let s' : BatchSetup X Y O Θ U n :=
      { s with
        world := { population := s.world.population, task := κ }
        sampling := StatLean.StatisticalLearning.sampleLaw (s.world.population ⊗ₘ κ) n }
    have hs'_mem : s' ∈ (KernelTaskIn K : BatchRegion X Y O Θ U n) := hκK
    have hs'_ctx : s'.world.population = s.world.population ∧ s'.model = s.model ∧
        s'.loss = s.loss ∧ Sampling.IID (dataLaw s') s'.sampling :=
      ⟨rfl, rfl, rfl, rfl⟩
    exact hexact s' hs'_mem hs'_ctx

/-- **`Problems.NearTransferContract` with `TransferChannel.trainedStability` on deterministic
`NearDetTask ε T`.** -/
def trainedStabilityNearDetTaskContract {n : ℕ} {X Y O Θ U : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    (T : Set (X → Y)) (hT : ∀ g ∈ T, Measurable g)
    (A : (Fin n → X × Y) → Θ) (B β : ℝ) (hβ : 0 ≤ β) :
    NearTransferContract (BatchSetup X Y O Θ U n) where
  channel := .trainedStability
  exactRegion := TaskIn T
  nearRegion := fun ε => NearDetTask ε T
  exact_subset_near_zero := taskIn_subset_nearDetTask_zero
  near_mono := fun _ _ hle => NearDetTask.mono hle
  sameContext := fun s s' =>
    s'.world.population = s.world.population ∧
    s'.model = s.model ∧
    s'.loss = s.loss ∧
    Sampling.IID (dataLaw s') s'.sampling
  residual :=
    { labels :=
        [ "probability-population",
          "iid-training-sampling",
          "jointly-measurable-pointLossReal-of-trained-learner",
          "bounded-loss-in-[0,B]",
          "beta-uniform-replaceOne-loss-stability" ]
      holds := fun s =>
        IsProbabilityMeasure s.world.population ∧
        Sampling.IID (dataLaw s) s.sampling ∧
        Measurable (fun p : (Fin n → X × Y) × (X × Y) => pointLossReal s (A p.1) p.2) ∧
        (∀ θ z, 0 ≤ pointLossReal s θ z ∧ pointLossReal s θ z ≤ B) ∧
        UniformReplaceOneStable A (pointLossReal s) β }
  observable := fun s => ∫ S, realRisk s (A S) ∂s.sampling
  penalty := fun ε => (B + (n : ℝ) * β) * ε.toReal
  penalty_zero := by simp
  transfer_sound := fun ε hε s b hs hreg hexact => by
    rcases hreg with ⟨hprobP, hiid, hmeas, hbdd, hstab⟩
    have : IsProbabilityMeasure s.world.population := hprobP
    refine trained_learner_nearDetTask_transfer s hiid hT hε hs A hmeas hbdd hstab hβ
      fun g hgT hg => ?_
    let s' : BatchSetup X Y O Θ U n :=
      { s with
        world := { population := s.world.population, task := Kernel.deterministic g hg }
        sampling := StatLean.StatisticalLearning.sampleLaw
          (s.world.population ⊗ₘ Kernel.deterministic g hg) n }
    have hs'_mem : s' ∈ (TaskIn T : BatchRegion X Y O Θ U n) :=
      ⟨g, hgT, fun x => Kernel.deterministic_apply hg x⟩
    exact hexact s' hs'_mem ⟨rfl, rfl, rfl, rfl⟩

/-- **`Problems.NearTransferContract` with `TransferChannel.trainedStability` (`n`-independent ridge
regime `β = C / (n * wd)`):** cancels `n` identically so the transfer penalty is `(B + C / wd) * ε.toReal`. -/
def trainedRidgeNIndependentContract {n : ℕ} (hn : 1 ≤ n) {X Y O Θ U : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    (K : Set (Kernel X Y)) (hK : ∀ κ ∈ K, IsMarkovKernel κ)
    (A : (Fin n → X × Y) → Θ) (B C wd : ℝ) (hC : 0 ≤ C) (hwd : 0 < wd) :
    NearTransferContract (BatchSetup X Y O Θ U n) where
  channel := .trainedStability
  exactRegion := KernelTaskIn K
  nearRegion := fun ε => NearTask ε K
  exact_subset_near_zero := kernelTaskIn_subset_nearTask_zero
  near_mono := fun _ _ hle => NearTask.mono hle
  sameContext := fun s s' =>
    s'.world.population = s.world.population ∧
    s'.model = s.model ∧
    s'.loss = s.loss ∧
    Sampling.IID (dataLaw s') s'.sampling
  residual :=
    { labels :=
        [ "probability-population",
          "markov-task-kernel",
          "iid-training-sampling",
          "jointly-measurable-pointLossReal-of-trained-learner",
          "bounded-loss-in-[0,B]",
          "ridge-stability-C-div-(n*wd)" ]
      holds := TrainedStabilityRegular A B (C / ((n : ℝ) * wd)) }
  observable := fun s => ∫ S, realRisk s (A S) ∂s.sampling
  penalty := fun ε => (B + C / wd) * ε.toReal
  penalty_zero := by simp
  transfer_sound := fun ε hε s b hs hreg hexact => by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hβ_nn : 0 ≤ C / ((n : ℝ) * wd) := div_nonneg hC (mul_nonneg hn_pos.le hwd.le)
    have hbase := (trainedStabilityNearTaskContract K hK A B (C / ((n : ℝ) * wd)) hβ_nn).transfer_sound
      ε hε s b hs hreg hexact
    have hcancel : (n : ℝ) * (C / ((n : ℝ) * wd)) = C / wd := by
      field_simp [ne_of_gt hn_pos, ne_of_gt hwd]
    simpa only [trainedStabilityNearTaskContract, hcancel] using hbase

/-- **`Problems.NearTransferContract` with `TransferChannel.trainedPureDP` on noisy `NearTask ε K`:**
carries explicit `ResidualAssumptions` (IID sampling, Markov kernel, jointly measurable `[0, B]`
loss, and `ε_dp`-replace-one Pure-DP Markov kernel learner). -/
def trainedPureDPNearTaskContract {n : ℕ} {X Y O Θ U : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace Θ]
    (Kset : Set (Kernel X Y)) (hKset : ∀ κ ∈ Kset, IsMarkovKernel κ)
    (K : Kernel (Fin n → X × Y) Θ) [IsMarkovKernel K]
    (B ε_dp : ℝ) (hε_dp : 0 ≤ ε_dp) :
    NearTransferContract (BatchSetup X Y O Θ U n) where
  channel := .trainedPureDP
  exactRegion := KernelTaskIn Kset
  nearRegion := fun ε => NearTask ε Kset
  exact_subset_near_zero := kernelTaskIn_subset_nearTask_zero
  near_mono := fun _ _ hle => NearTask.mono hle
  sameContext := fun s s' =>
    s'.world.population = s.world.population ∧
    s'.model = s.model ∧
    s'.loss = s.loss ∧
    Sampling.IID (dataLaw s') s'.sampling
  residual :=
    { labels :=
        [ "probability-population",
          "markov-task-kernel",
          "iid-training-sampling",
          "jointly-measurable-pointLossReal",
          "bounded-loss-in-[0,B]",
          "eps-dp-replaceOne-pureDP-kernel" ]
      holds := fun s =>
        IsProbabilityMeasure s.world.population ∧
        IsMarkovKernel s.world.task ∧
        Sampling.IID (dataLaw s) s.sampling ∧
        Measurable (Function.uncurry (pointLossReal s)) ∧
        (∀ θ z, 0 ≤ pointLossReal s θ z ∧ pointLossReal s θ z ≤ B) ∧
        PureDPKernel ReplaceOneNeighbor K ε_dp }
  observable := fun s => ∫ S, (∫ θ, realRisk s θ ∂(K S)) ∂s.sampling
  penalty := fun ε => (B + (n : ℝ) * (B * (Real.exp ε_dp - 1))) * ε.toReal
  penalty_zero := by simp
  transfer_sound := fun ε hε s b hs hreg hexact => by
    rcases hreg with ⟨hprobP, hmk, hiid, hmeas, hbdd, hdp⟩
    have : IsProbabilityMeasure s.world.population := hprobP
    have : IsMarkovKernel s.world.task := hmk
    refine pureDPKernel_nearTask_transfer s hiid hKset hε hs K hε_dp hmeas hbdd hdp fun κ hκK => ?_
    let s' : BatchSetup X Y O Θ U n :=
      { s with
        world := { population := s.world.population, task := κ }
        sampling := StatLean.StatisticalLearning.sampleLaw (s.world.population ⊗ₘ κ) n }
    exact hexact s' hκK ⟨rfl, rfl, rfl, rfl⟩

/-- **`Problems.NearTransferContract` with `TransferChannel.surrogateCalibration`:**
transfers strict `0-1` evaluation risk on softmax cross-entropy setups across noisy `NearTask ε K`
neighborhoods, pairing `SurrogateCalibration` (`0-1 ≤ CE / log 2`) with `[0, 1]`-bounded task
shift (`penalty ε = ε.toReal`). -/
def surrogateCalibrationNearTaskContract {X Y Θ U T D : Type*} [Zero T]
    [MeasurableSpace X] [Fintype Y] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]
    (K : Set (Kernel X Y)) (hK : ∀ κ ∈ K, IsMarkovKernel κ) (θ : Θ) :
    NearTransferContract (Setup X Y (Y → ℝ) Θ U T D) where
  channel := .surrogateCalibration
  exactRegion := KernelTaskIn K
  nearRegion := fun ε => NearTask ε K
  exact_subset_near_zero := kernelTaskIn_subset_nearTask_zero
  near_mono := fun _ _ hle => NearTask.mono hle
  sameContext := fun s s' =>
    s'.world.population = s.world.population ∧ s'.model = s.model ∧ s'.loss = s.loss
  residual :=
    { labels :=
        [ "probability-population",
          "markov-task-kernel",
          "softmax-cross-entropy-training-loss",
          "measurable-strictZeroOneLoss" ]
      holds := fun s =>
        IsProbabilityMeasure s.world.population ∧
        IsMarkovKernel s.world.task ∧
        s.loss = (fun z y => (softmaxCELoss z y : EReal)) ∧
        Measurable (fun z : X × Y => strictZeroOneLoss (s.model θ z.1) z.2) }
  observable := fun s => ∫ z, strictZeroOneLoss (s.model θ z.1) z.2 ∂(dataLaw s)
  penalty := fun ε => ε.toReal
  penalty_zero := by simp
  transfer_sound := fun ε hε s b hs hreg hexact => by
    rcases hreg with ⟨hprobP, hmk, _, hmeas01⟩
    have : IsProbabilityMeasure s.world.population := hprobP
    have : IsMarkovKernel s.world.task := hmk
    let s01 : Setup X Y (Y → ℝ) Θ U T D :=
      { s with loss := fun z y => (strictZeroOneLoss z y : EReal) }
    have hreg01 : s01 ∈ NoisyRiskRegular (1 : ℝ) θ := by
      refine ⟨hprobP, hmk, fun o y => ?_, ?_⟩
      · simpa [s01] using strictZeroOneLoss_mem_Icc o y
      · convert hmeas01 using 1
        ext z
        simp [s01, pointLossReal, pointLoss]
    have hretask01 : s01 ∈ KernelRetaskBound K θ b := by
      intro κ hκK _
      have hEq : realRisk (s01.withTask κ) θ =
          ∫ z, strictZeroOneLoss (s.model θ z.1) z.2 ∂(dataLaw (s.withTask κ)) := by
        unfold realRisk StatLean.StatisticalLearning.risk pointLossReal pointLoss
        simp [s01, Setup.withTask, dataLaw, World.dataLaw]
      rw [hEq]
      exact hexact (s.withTask κ) hκK ⟨rfl, rfl, rfl⟩
    have hs01 : s01 ∈ NearTask ε K := hs
    have htr := realRisk_le_of_nearTask hK zero_le_one hε hs01 hreg01 hretask01
    have hEq0 : realRisk s01 θ = ∫ z, strictZeroOneLoss (s.model θ z.1) z.2 ∂(dataLaw s) := by
      unfold realRisk StatLean.StatisticalLearning.risk pointLossReal pointLoss
      simp [s01, dataLaw, World.dataLaw]
    simpa [hEq0, one_mul] using htr

end NearTransferContracts

/-! ## Section 6: Coupled Product-Space Union & Conjunction Bounds (Folded from `CoreBridgeManifest`) -/

section CoupledBounds

/-- **Coupled probability-space union bound** combining independent localization and training events
on `(μ_loc.prod μ_train)` (folded cleanly from legacy `CoreBridgeManifest`). -/
theorem bridge_coupled_union_bound
    {Ω_loc Ω_train : Type*} [MeasurableSpace Ω_loc] [MeasurableSpace Ω_train]
    {μ_loc : Measure Ω_loc} {μ_train : Measure Ω_train}
    [IsProbabilityMeasure μ_loc] [IsProbabilityMeasure μ_train]
    {Bad_loc : Set Ω_loc} {Bad_train : Set Ω_train}
    {Bad_e2e : Set (Ω_loc × Ω_train)}
    {δ_loc δ_train : ℝ≥0∞}
    (hloc : μ_loc Bad_loc ≤ δ_loc)
    (htrain : μ_train Bad_train ≤ δ_train)
    (hcov : Bad_e2e ⊆ (Bad_loc ×ˢ Set.univ) ∪ (Set.univ ×ˢ Bad_train)) :
    (μ_loc.prod μ_train) Bad_e2e ≤ δ_loc + δ_train :=
  coupled_union_bound hloc htrain hcov

/-- **Conjunction precision on a coupled product space (`NearDetTask ε₁ T₁ ∩ NearDetTask ε₂ T₂`):**
honestly lands in the intersection of neighborhoods (NOT `NearDetTask ε (T₁ ∩ T₂)`, which requires
an explicit `Assumptions.Lattice.MetricRegularity` hypothesis; folded from `CoreBridgeManifest`). -/
theorem bridge_coupled_conjunction_bound
    {X Y O Θ U T D : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {Acc₁ : Ω₁ → Prop} {Acc₂ : Ω₂ → Prop}
    {s : Setup X Y O Θ U T D} {T₁ T₂ : Set (X → Y)} {ε₁ ε₂ δ₁ δ₂ : ℝ≥0∞}
    (h₁ : μ₁ {ω₁ | Acc₁ ω₁ ∧ s ∉ (NearDetTask ε₁ T₁ : Region X Y O Θ U T D)} ≤ δ₁)
    (h₂ : μ₂ {ω₂ | Acc₂ ω₂ ∧ s ∉ (NearDetTask ε₂ T₂ : Region X Y O Θ U T D)} ≤ δ₂) :
    (μ₁.prod μ₂)
      {p | Acc₁ p.1 ∧ Acc₂ p.2 ∧
        s ∉ ((NearDetTask ε₁ T₁ : Region X Y O Θ U T D) ∩
             (NearDetTask ε₂ T₂ : Region X Y O Θ U T D))} ≤
      δ₁ + δ₂ :=
  coupled_nearDetTask_conjunction_bound h₁ h₂

/-- **Noisy Markov-kernel conjunction bound on a coupled product space (`NearTask ε₁ K₁ ∩ NearTask ε₂ K₂`):**
generalizes `bridge_coupled_conjunction_bound` to noisy task neighborhoods (and can be upgraded to
`NearTask (c * (ε₁ + ε₂)) (K₁ ∩ K₂)` ONLY via `Assumptions.Lattice.nearTask_inter_of_metricRegularity`). -/
theorem bridge_coupled_nearTask_conjunction_bound
    {X Y O Θ U T D : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {Acc₁ : Ω₁ → Prop} {Acc₂ : Ω₂ → Prop}
    {s : Setup X Y O Θ U T D} {K₁ K₂ : Set (Kernel X Y)} {ε₁ ε₂ δ₁ δ₂ : ℝ≥0∞}
    (h₁ : μ₁ {ω₁ | Acc₁ ω₁ ∧ s ∉ (NearTask ε₁ K₁ : Region X Y O Θ U T D)} ≤ δ₁)
    (h₂ : μ₂ {ω₂ | Acc₂ ω₂ ∧ s ∉ (NearTask ε₂ K₂ : Region X Y O Θ U T D)} ≤ δ₂) :
    (μ₁.prod μ₂)
      {p | Acc₁ p.1 ∧ Acc₂ p.2 ∧
        s ∉ ((NearTask ε₁ K₁ : Region X Y O Θ U T D) ∩
             (NearTask ε₂ K₂ : Region X Y O Θ U T D))} ≤
      δ₁ + δ₂ := by
  refine bridge_coupled_union_bound h₁ h₂ ?_
  rintro ⟨ω₁, ω₂⟩ ⟨hacc₁, hacc₂, hnot⟩
  by_cases hs₁ : s ∈ (NearTask ε₁ K₁ : Region X Y O Θ U T D)
  · right
    refine ⟨trivial, hacc₂, ?_⟩
    intro hs₂
    exact hnot ⟨hs₁, hs₂⟩
  · left
    exact ⟨⟨hacc₁, hs₁⟩, trivial⟩

end CoupledBounds

/-! ## Section 7: Convex-Mixture Helpers & Exact Premise-Matched Non-Vacuity Witness -/

section BridgeExactWitnesses

lemma isProbabilityMeasure_convexMix {Z : Type*} [MeasurableSpace Z]
    (ρ ρ₀ : Measure Z) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ₀]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    IsProbabilityMeasure (ENNReal.ofReal (1 - α) • ρ + ENNReal.ofReal α • ρ₀) := by
  refine ⟨?_⟩
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hα1) hα0]
  norm_num

lemma tvDist_convexMix_le {Z : Type*} [MeasurableSpace Z]
    (ρ ρ₀ : Measure Z) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ₀]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    Metrics.tvDist ρ (ENNReal.ofReal (1 - α) • ρ + ENNReal.ofReal α • ρ₀) ≤
      ENNReal.ofReal α := by
  refine iSup₂_le fun s _ => ?_
  have hμ_ne : ENNReal.ofReal (1 - α) * ρ s ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ρ s)
  have hν_ne : ENNReal.ofReal α * ρ₀ s ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ρ₀ s)
  have hmix :
      ((ENNReal.ofReal (1 - α) • ρ + ENNReal.ofReal α • ρ₀) s).toReal =
        (1 - α) * (ρ s).toReal + α * (ρ₀ s).toReal := by
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    rw [ENNReal.toReal_add hμ_ne hν_ne, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hα1), ENNReal.toReal_ofReal hα0]
  have hdiff :
      (ρ s).toReal - ((ENNReal.ofReal (1 - α) • ρ + ENNReal.ofReal α • ρ₀) s).toReal =
        α * ((ρ s).toReal - (ρ₀ s).toReal) := by
    rw [hmix]
    ring
  have hρ_le : (ρ s).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := ρ) (s := s))
  have hρ₀_le : (ρ₀ s).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := ρ₀) (s := s))
  have habs1 : |(ρ s).toReal - (ρ₀ s).toReal| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [ENNReal.toReal_nonneg (a := ρ s), ENNReal.toReal_nonneg (a := ρ₀ s)]
  rw [hdiff, abs_mul, abs_of_nonneg hα0]
  exact ENNReal.ofReal_le_ofReal (by nlinarith)

lemma dataLaw_det_singleton {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (P : Measure X) [SFinite P] (f : X → Y) (hf : Measurable f) (x₀ : X) (y₀ : Y) :
    (P ⊗ₘ Kernel.deterministic f hf) {(x₀, y₀)} =
      if y₀ = f x₀ then P {x₀} else 0 := by
  rw [Measure.compProd_apply (measurableSet_singleton (x₀, y₀))]
  have hfn :
      (fun x : X => Kernel.deterministic f hf x (Prod.mk x ⁻¹' {(x₀, y₀)})) =
        Set.indicator {x₀} (fun _ => if y₀ = f x₀ then (1 : ℝ≥0∞) else 0) := by
    funext x
    by_cases hx : x = x₀
    · subst hx
      have hpre : Prod.mk x ⁻¹' {(x, y₀)} = {y₀} := by ext y; simp
      rw [hpre, Set.indicator_of_mem (Set.mem_singleton x),
        Kernel.deterministic_apply' hf x (measurableSet_singleton y₀)]
      simp only [Set.indicator_apply, Set.mem_singleton_iff, eq_comm]
    · have hpre : Prod.mk x ⁻¹' {(x₀, y₀)} = ∅ := by ext y; simp [hx]
      rw [hpre, Set.indicator_of_notMem (by simpa using hx)]
      simp
  rw [hfn, lintegral_indicator (measurableSet_singleton x₀), lintegral_const,
    Measure.restrict_apply_univ]
  split_ifs <;> simp

lemma tvDist_convexMix_pos_of_singleton {Z : Type*} [MeasurableSpace Z]
    [MeasurableSingletonClass Z]
    (ρ ρ₀ : Measure Z) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ₀]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {z₀ : Z}
    (hρ_pos : 0 < (ρ {z₀}).toReal) (hρ₀_zero : ρ₀ {z₀} = 0) :
    0 < Metrics.tvDist ρ (ENNReal.ofReal (1 - α) • ρ + ENNReal.ofReal α • ρ₀) := by
  have hmix :
      ((ENNReal.ofReal (1 - α) • ρ + ENNReal.ofReal α • ρ₀) {z₀}).toReal =
        (1 - α) * (ρ {z₀}).toReal := by
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, hρ₀_zero, mul_zero, add_zero]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hα1)]
  have hdiff :
      |(ρ {z₀}).toReal -
          ((ENNReal.ofReal (1 - α) • ρ + ENNReal.ofReal α • ρ₀) {z₀}).toReal| =
        α * (ρ {z₀}).toReal := by
    rw [hmix]
    have hsub : (ρ {z₀}).toReal - (1 - α) * (ρ {z₀}).toReal = α * (ρ {z₀}).toReal := by ring
    rw [hsub, abs_of_pos (mul_pos hα0 hρ_pos)]
  have hle := OpenTheory.Probability.abs_measure_real_sub_le_tvDist ρ
    (ENNReal.ofReal (1 - α) • ρ + ENNReal.ofReal α • ρ₀) (measurableSet_singleton z₀)
  rw [hdiff] at hle
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (mul_pos hα0 hρ_pos)) hle

lemma uniformOn_zmod5_prod_singleton (x₀ : ZMod 5 × ZMod 5) :
    (uniformOn (Set.univ : Set (ZMod 5 × ZMod 5))) {x₀} = (25 : ℝ≥0∞)⁻¹ := by
  rw [uniformOn_univ, Measure.count_singleton, Fintype.card_prod, ZMod.card]
  norm_num

/-- **Exact Premise-Matched Witness for `trained_learner_nearDetTask_transfer`:**
constructs a `WellPosed` IID `BatchSetup` on `ZMod 5 × ZMod 5 → ZMod 5` with `n = 2`, perturbed
target `f = Function.update (fun x => x.1 + x.2) (0, 0) 1` at exact distance `1 / 25 ≤ 1 / 4` from
`T = {fun x => x.1 + x.2}` (strictly inside `NearDetTask (1 / 4) T \ TaskIn T`), and a genuinely
non-constant `(1 / 4)`-uniformly loss-stable empirical learner `A`, certifying the non-trivial
bound `∫ S, realRisk s (A S) ∂s.sampling ≤ 3 / 5 + (1 + 2 * (1 / 4)) * (1 / 4) = 39 / 40 < 1`. -/
theorem witness_bridge_trained_near_region :
    ∃ (s : BatchSetup (ZMod 5 × ZMod 5) (ZMod 5) ℝ ℝ PUnit 2)
      (T : Set (ZMod 5 × ZMod 5 → ZMod 5))
      (A : (Fin 2 → (ZMod 5 × ZMod 5) × ZMod 5) → ℝ),
      s.WellPosed ∧
      Sampling.IID (dataLaw s) s.sampling ∧
      s ∈ (NearDetTask (ENNReal.ofReal (1 / 4 : ℝ)) T :
            BatchRegion (ZMod 5 × ZMod 5) (ZMod 5) ℝ ℝ PUnit 2) ∧
      s ∉ (TaskIn T : BatchRegion (ZMod 5 × ZMod 5) (ZMod 5) ℝ ℝ PUnit 2) ∧
      UniformReplaceOneStable A (pointLossReal s) (1 / 4 : ℝ) ∧
      (∫ S, realRisk s (A S) ∂s.sampling ≤
        (3 / 5 : ℝ) + ((1 : ℝ) + (2 : ℝ) * (1 / 4 : ℝ)) * (ENNReal.ofReal (1 / 4 : ℝ)).toReal) := by
  let P : Measure (ZMod 5 × ZMod 5) := uniformOn (Set.univ : Set (ZMod 5 × ZMod 5))
  have hP : IsProbabilityMeasure P :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) ⟨((0 : ZMod 5), (0 : ZMod 5)), Set.mem_univ _⟩
  let g₀ : ZMod 5 × ZMod 5 → ZMod 5 := fun x => x.1 + x.2
  let f : ZMod 5 × ZMod 5 → ZMod 5 := Function.update g₀ ((0 : ZMod 5), (0 : ZMod 5)) (1 : ZMod 5)
  let T : Set (ZMod 5 × ZMod 5 → ZMod 5) := {g₀}
  let alg : Algorithm ℕ (Fin 2 → (ZMod 5 × ZMod 5) × ZMod 5) PUnit ℝ :=
    { init := Measure.dirac PUnit.unit
      stateLaw := fun _ _ => Measure.dirac PUnit.unit
      stateLaw_zero := fun _ => rfl
      params := fun _ => 0 }
  let s : BatchSetup (ZMod 5 × ZMod 5) (ZMod 5) ℝ ℝ PUnit 2 :=
    { world :=
        { population := P
          task := Kernel.deterministic f (measurable_of_countable f) }
      sampling := StatLean.StatisticalLearning.sampleLaw
        (P ⊗ₘ Kernel.deterministic f (measurable_of_countable f)) 2
      model := fun θ _ => θ
      algorithm := alg
      loss := fun o y => ((min |o - (if y = (0 : ZMod 5) then (1 : ℝ) else 0)| 1 : ℝ) : EReal) }
  let A : (Fin 2 → (ZMod 5 × ZMod 5) × ZMod 5) → ℝ := fun S =>
    (∑ i : Fin 2, if (S i).2 = (0 : ZMod 5) then (1 : ℝ) else 0) / (4 : ℝ)
  have hprobData : IsProbabilityMeasure (P ⊗ₘ Kernel.deterministic f (measurable_of_countable f)) :=
    inferInstance
  have hwp : s.WellPosed :=
    { prob_population := hP
      markov_task := by dsimp [s]; infer_instance
      prob_sampling := by dsimp [s]; infer_instance
      prob_init := by dsimp [s, alg]; infer_instance
      prob_stateLaw := fun _ _ => by dsimp [s, alg]; infer_instance
      meas_stateLaw := fun _ => measurable_const
      meas_params := measurable_const
      nonempty_params := ⟨0⟩
      meas_pointLoss := by
        dsimp [s]
        refine continuous_coe_real_ereal.measurable.comp ?_
        have h1 : Measurable (fun p : ℝ × ((ZMod 5 × ZMod 5) × ZMod 5) =>
            p.1 - (if p.2.2 = (0 : ZMod 5) then (1 : ℝ) else 0)) :=
          measurable_fst.sub
            ((measurable_of_countable (fun y : ZMod 5 => if y = (0 : ZMod 5) then (1 : ℝ) else 0)).comp
              (measurable_snd.comp measurable_snd))
        exact (continuous_abs.measurable.comp h1).min measurable_const
      loss_ne_bot := fun _ _ => EReal.coe_ne_bot _ }
  have hiid : Sampling.IID (dataLaw s) s.sampling := rfl
  have hnear : s ∈ (NearDetTask (ENNReal.ofReal (1 / 4 : ℝ)) T :
      BatchRegion (ZMod 5 × ZMod 5) (ZMod 5) ℝ ℝ PUnit 2) := by
    refine ⟨f, fun x => Kernel.deterministic_apply (measurable_of_countable f) x, ?_⟩
    have hset : {x : ZMod 5 × ZMod 5 | f x ≠ g₀ x} = {((0 : ZMod 5), (0 : ZMod 5))} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, f]
      by_cases hx : x = ((0 : ZMod 5), (0 : ZMod 5))
      · subst hx
        simp only [Function.update_self, g₀, add_zero]
        decide
      · simp [hx]
    calc distToSet P f T
        ≤ taskDist P f g₀ := distToSet_le (Set.mem_singleton g₀)
      _ = P {((0 : ZMod 5), (0 : ZMod 5))} := by unfold taskDist; rw [hset]
      _ = (25 : ℝ≥0∞)⁻¹ := uniformOn_zmod5_prod_singleton ((0 : ZMod 5), (0 : ZMod 5))
      _ = ENNReal.ofReal (1 / 25 : ℝ) := by
          rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 25)]
          norm_num
      _ ≤ ENNReal.ofReal (1 / 4 : ℝ) := ENNReal.ofReal_le_ofReal (by norm_num)
  have hnot_in : s ∉ (TaskIn T : BatchRegion (ZMod 5 × ZMod 5) (ZMod 5) ℝ ℝ PUnit 2) := by
    rintro ⟨g, hgT, hdet⟩
    have hgeq : g = g₀ := Set.mem_singleton_iff.mp hgT
    subst hgeq
    have h0 := hdet ((0 : ZMod 5), (0 : ZMod 5))
    have h1 : s.world.task ((0 : ZMod 5), (0 : ZMod 5)) = Measure.dirac (1 : ZMod 5) := by
      change Kernel.deterministic f (measurable_of_countable f) ((0 : ZMod 5), (0 : ZMod 5)) = _
      rw [Kernel.deterministic_apply]
      simp [f]
    have h2 : Measure.dirac (1 : ZMod 5) = Measure.dirac (0 : ZMod 5) := by
      have hg0 : g₀ ((0 : ZMod 5), (0 : ZMod 5)) = (0 : ZMod 5) := by simp [g₀]
      rw [← h1, h0, hg0]
    have hmass := congrArg (fun μ : Measure (ZMod 5) => μ {(1 : ZMod 5)}) h2
    simp only [Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_apply,
      Set.mem_singleton_iff, Pi.one_apply, ↓reduceIte] at hmass
    have hne : (0 : ZMod 5) ≠ (1 : ZMod 5) := by decide
    simp [hne] at hmass
  have hpl : ∀ θ z, pointLossReal s θ z =
      min |θ - (if z.2 = (0 : ZMod 5) then (1 : ℝ) else 0)| 1 := fun _ _ => by
    simp [pointLossReal, pointLoss, s]
  have hbound : ∀ θ z, 0 ≤ pointLossReal s θ z ∧ pointLossReal s θ z ≤ (1 : ℝ) := by
    intro θ z
    rw [hpl]
    exact ⟨le_min (abs_nonneg _) zero_le_one, min_le_right _ _⟩
  have hstab : UniformReplaceOneStable A (pointLossReal s) (1 / 4 : ℝ) := by
    intro S i z' z
    have hclip : ∀ a b : ℝ, |min a 1 - min b 1| ≤ |a - b| := by
      intro a b
      rw [abs_le]
      rcases le_total a 1 with ha | ha <;> rcases le_total b 1 with hb | hb
      · rw [min_eq_left ha, min_eq_left hb]
        exact ⟨neg_abs_le _, le_abs_self _⟩
      · rw [min_eq_left ha, min_eq_right hb]
        constructor <;> linarith [neg_abs_le (a - b), le_abs_self (a - b)]
      · rw [min_eq_right ha, min_eq_left hb]
        constructor <;> linarith [neg_abs_le (a - b), le_abs_self (a - b)]
      · rw [min_eq_right ha, min_eq_right hb, sub_self]
        exact ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩
    let y : ℝ := if z.2 = (0 : ZMod 5) then 1 else 0
    have h1 : |pointLossReal s (A S) z - pointLossReal s (A (Function.update S i z')) z| ≤
        |A S - A (Function.update S i z')| := by
      rw [hpl, hpl]
      calc |min |A S - y| 1 - min |A (Function.update S i z') - y| 1|
          ≤ |(|A S - y|) - (|A (Function.update S i z') - y|)| := hclip _ _
        _ ≤ |(A S - y) - (A (Function.update S i z') - y)| := abs_abs_sub_abs_le_abs_sub _ _
        _ = |A S - A (Function.update S i z')| := by ring_nf
    have hsum_diff :
        (∑ j : Fin 2, if (S j).2 = (0 : ZMod 5) then (1 : ℝ) else 0) -
          (∑ j : Fin 2, if (Function.update S i z' j).2 = (0 : ZMod 5) then (1 : ℝ) else 0) =
        (if (S i).2 = (0 : ZMod 5) then (1 : ℝ) else 0) -
          (if z'.2 = (0 : ZMod 5) then (1 : ℝ) else 0) := by
      rw [← Finset.sum_sub_distrib,
        Finset.sum_eq_single i
          (fun j _ hj => by simp [Function.update_of_ne hj])
          (fun hi => absurd (Finset.mem_univ i) hi)]
      simp [Function.update_self]
    have h2 : |A S - A (Function.update S i z')| ≤ (1 / 4 : ℝ) := by
      dsimp only [A]
      rw [← sub_div, hsum_diff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      refine div_le_div_of_nonneg_right ?_ (by norm_num : (0 : ℝ) ≤ 4)
      by_cases hsi : (S i).2 = (0 : ZMod 5) <;> by_cases hz' : z'.2 = (0 : ZMod 5) <;>
        simp [hsi, hz']
    exact h1.trans h2
  have hT : ∀ g ∈ T, ∀ hg : Measurable g,
      ∫ S, StatLean.StatisticalLearning.risk
          (s.world.population ⊗ₘ Kernel.deterministic g hg) (pointLossReal s) (A S)
        ∂(StatLean.StatisticalLearning.sampleLaw
          (s.world.population ⊗ₘ Kernel.deterministic g hg) 2) ≤ (3 / 5 : ℝ) := by
    intro g hgT hg
    have hgeq : g = g₀ := Set.mem_singleton_iff.mp hgT
    subst hgeq
    let μg := P ⊗ₘ Kernel.deterministic g₀ hg
    have hμg_prob : IsProbabilityMeasure μg := inferInstance
    have hsamp_prob : IsProbabilityMeasure (StatLean.StatisticalLearning.sampleLaw μg 2) := by
      unfold StatLean.StatisticalLearning.sampleLaw; infer_instance
    have hA_bounds : ∀ S : Fin 2 → (ZMod 5 × ZMod 5) × ZMod 5, 0 ≤ A S ∧ A S ≤ (1 / 2 : ℝ) := by
      intro S
      dsimp only [A]
      constructor
      · refine div_nonneg ?_ (by norm_num)
        refine Finset.sum_nonneg fun i _ => ?_
        split_ifs <;> norm_num
      · have hsum_le :
            (∑ i : Fin 2, if (S i).2 = (0 : ZMod 5) then (1 : ℝ) else 0) ≤ 2 := by
          calc (∑ i : Fin 2, if (S i).2 = (0 : ZMod 5) then (1 : ℝ) else 0)
              ≤ ∑ _i : Fin 2, (1 : ℝ) := Finset.sum_le_sum fun i _ => by split_ifs <;> norm_num
            _ = 2 := by simp
        linarith
    have hrisk_le : ∀ S : Fin 2 → (ZMod 5 × ZMod 5) × ZMod 5,
        StatLean.StatisticalLearning.risk μg (pointLossReal s) (A S) ≤ (3 / 5 : ℝ) := by
      intro S
      have hAB := hA_bounds S
      unfold StatLean.StatisticalLearning.risk
      have hcomp :
          ∫ z, pointLossReal s (A S) z ∂μg = ∫ x, pointLossReal s (A S) (x, g₀ x) ∂P := by
        unfold μg
        rw [Measure.integral_compProd (Integrable.of_finite)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        rw [Kernel.deterministic_apply, integral_dirac]
      rw [hcomp]
      have hpt_le : ∀ x : ZMod 5 × ZMod 5,
          pointLossReal s (A S) (x, g₀ x) ≤
            if g₀ x = (0 : ZMod 5) then (1 : ℝ) else (1 / 2 : ℝ) := by
        intro x
        rw [hpl]
        by_cases hgx : g₀ x = (0 : ZMod 5)
        · simp only [hgx, ↓reduceIte]
          exact min_le_right _ _
        · simp only [hgx, ↓reduceIte, sub_zero]
          exact (min_le_left _ _).trans (by rw [abs_of_nonneg hAB.1]; exact hAB.2)
      have hint_le :
          ∫ x, pointLossReal s (A S) (x, g₀ x) ∂P ≤
            ∫ x, (if g₀ x = (0 : ZMod 5) then (1 : ℝ) else (1 / 2 : ℝ)) ∂P :=
        integral_mono Integrable.of_finite Integrable.of_finite hpt_le
      have hint_val :
          ∫ x, (if g₀ x = (0 : ZMod 5) then (1 : ℝ) else (1 / 2 : ℝ)) ∂P = (3 / 5 : ℝ) := by
        rw [integral_fintype Integrable.of_finite]
        have hP_real : ∀ x : ZMod 5 × ZMod 5, P.real {x} = (1 / 25 : ℝ) := fun x => by
          rw [Measure.real, uniformOn_zmod5_prod_singleton x, ENNReal.toReal_inv]; norm_num
        simp_rw [smul_eq_mul, hP_real, ← Finset.mul_sum]
        have hsum15 :
            (∑ x : ZMod 5 × ZMod 5,
              if g₀ x = (0 : ZMod 5) then (1 : ℝ) else (1 / 2 : ℝ)) = (15 : ℝ) := by
          rw [Fintype.sum_prod_type]
          have hrow : ∀ a : ZMod 5,
              (∑ b : ZMod 5, if g₀ (a, b) = (0 : ZMod 5) then (1 : ℝ) else (1 / 2 : ℝ)) = 3 := by
            intro a
            have hpt : ∀ b : ZMod 5,
                (if g₀ (a, b) = (0 : ZMod 5) then (1 : ℝ) else (1 / 2 : ℝ)) =
                  (1 / 2 : ℝ) + if b = -a then (1 / 2 : ℝ) else 0 := by
              intro b
              have hiff : g₀ (a, b) = (0 : ZMod 5) ↔ b = -a := by
                simp only [g₀]
                exact ⟨eq_neg_of_add_eq_zero_right, fun h => by rw [h, add_neg_cancel]⟩
              by_cases hb : b = -a
              · rw [hiff.mpr hb, hb]; simp only [↓reduceIte]; norm_num
              · have hga : g₀ (a, b) ≠ (0 : ZMod 5) := mt hiff.mp hb
                simp only [hga, hb, ↓reduceIte]; norm_num
            simp_rw [hpt]
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
            simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, ZMod.card,
              nsmul_eq_mul]
            norm_num
          simp_rw [hrow, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
          norm_num
        rw [hsum15]; norm_num
      linarith
    calc ∫ S, StatLean.StatisticalLearning.risk μg (pointLossReal s) (A S)
            ∂(StatLean.StatisticalLearning.sampleLaw μg 2)
        ≤ ∫ _S, (3 / 5 : ℝ) ∂(StatLean.StatisticalLearning.sampleLaw μg 2) :=
          integral_mono Integrable.of_finite (integrable_const _) hrisk_le
      _ = (3 / 5 : ℝ) := by simp [integral_const]
  have htr := trained_learner_nearDetTask_transfer s hiid (fun g _ => measurable_of_countable g)
    ENNReal.ofReal_ne_top hnear A (measurable_of_countable _) hbound hstab
    (by norm_num : (0 : ℝ) ≤ 1 / 4) hT
  exact ⟨s, T, A, hwp, hiid, hnear, hnot_in, hstab, htr⟩

end BridgeExactWitnesses

/-! ## Section 8: First-Class `TheoremFamily` Exports & Kernel-Checked `Dominates` Hierarchy -/

section TheoremFamiliesAndDominance

/-- Shared guarantee signature for trained-learner expectation-shift transfer theorems. -/
def trainedTransferSignature : GuaranteeSignature where
  observable := .populationRisk
  operator := .sensitivityShift
  quantifier := .expectation
  modality := .upper

/-- **General Measurable-Space Trained-Learner Stability `TheoremFamily`** on `NearTask ε K`. -/
def trainedStabilityNearTaskFamily {n : ℕ} {X Y O Θ U : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    (K : Set (Kernel X Y)) (hK : ∀ κ ∈ K, IsMarkovKernel κ)
    (A : (Fin n → X × Y) → Θ) (B β b : ℝ) (hβ : 0 ≤ β) (ε : ℝ≥0∞) (hε : ε ≠ ⊤) :
    TheoremFamily (BatchSetup X Y O Θ U n) where
  region := NearTask ε K ∩
    {s | TrainedStabilityRegular A B β s ∧
      ∀ κ ∈ K,
        ∫ S, StatLean.StatisticalLearning.risk (s.world.population ⊗ₘ κ) (pointLossReal s) (A S)
          ∂(StatLean.StatisticalLearning.sampleLaw (s.world.population ⊗ₘ κ) n) ≤ b}
  conclusion := fun s => ∫ S, realRisk s (A S) ∂s.sampling ≤ b + (B + (n : ℝ) * β) * ε.toReal
  family := .bridge
  signature := trainedTransferSignature
  proved := fun s ⟨hnear, hreg, hKb⟩ => by
    rcases hreg with ⟨hprobP, hmk, hiid, hmeas, hbdd, hstab⟩
    have : IsProbabilityMeasure s.world.population := hprobP
    have : IsMarkovKernel s.world.task := hmk
    exact trained_learner_nearTask_transfer s hiid hK hε hnear A hmeas hbdd hstab hβ hKb

/-- **Finite-Space Specialization `ClaimSpec`** of trained-learner stability transfer on `NearTask ε K`
(drops manual measurability, discharged automatically by `[Fintype X] [Fintype Y]`). -/
def trainedStabilityFintypeSpec {n : ℕ} {X Y O Θ U : Type*}
    [Fintype X] [Fintype Y] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y] [MeasurableSpace U]
    (K : Set (Kernel X Y)) (A : (Fin n → X × Y) → Θ) (B β b : ℝ) (ε : ℝ≥0∞) :
    ClaimSpec (BatchSetup X Y O Θ U n) where
  region := NearTask ε K ∩
    {s | IsProbabilityMeasure s.world.population ∧
      IsMarkovKernel s.world.task ∧
      Sampling.IID (dataLaw s) s.sampling ∧
      (∀ θ z, 0 ≤ pointLossReal s θ z ∧ pointLossReal s θ z ≤ B) ∧
      UniformReplaceOneStable A (pointLossReal s) β ∧
      ∀ κ ∈ K,
        ∫ S, StatLean.StatisticalLearning.risk (s.world.population ⊗ₘ κ) (pointLossReal s) (A S)
          ∂(StatLean.StatisticalLearning.sampleLaw (s.world.population ⊗ₘ κ) n) ≤ b}
  conclusion := fun s => ∫ S, realRisk s (A S) ∂s.sampling ≤ b + (B + (n : ℝ) * β) * ε.toReal
  family := .bridge
  signature := trainedTransferSignature

/-- **Kernel-checked dominance (`General Measurable ⪰ [Fintype]`):**
the general measurable-space trained-learner stability transfer family dominates its `[Fintype]`
specialization. -/
theorem generalMeasurable_trainedStability_dominates_fintype {n : ℕ} {X Y O Θ U : Type*}
    [Fintype X] [Fintype Y] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y] [MeasurableSpace U]
    (K : Set (Kernel X Y)) (hK : ∀ κ ∈ K, IsMarkovKernel κ)
    (A : (Fin n → X × Y) → Θ) (B β b : ℝ) (hβ : 0 ≤ β) (ε : ℝ≥0∞) (hε : ε ≠ ⊤) :
    Dominates
      (trainedStabilityNearTaskFamily (O := O) (U := U) K hK A B β b hβ ε hε).toClaimSpec
      (trainedStabilityFintypeSpec (O := O) (U := U) K A B β b ε) := by
  refine ⟨?_, fun _ _ h => h⟩
  rintro s ⟨hnear, hprobP, hmk, hiid, hbdd, hstab, hKb⟩
  exact ⟨hnear, ⟨hprobP, hmk, hiid, measurable_of_countable _, hbdd, hstab⟩, hKb⟩

/-- **Deterministic-Task `NearDetTask ε T` Trained-Learner Stability `TheoremFamily`.** -/
def trainedStabilityNearDetTaskFamily {n : ℕ} {X Y O Θ U : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    (T : Set (X → Y)) (hT : ∀ g ∈ T, Measurable g)
    (A : (Fin n → X × Y) → Θ) (B β b : ℝ) (hβ : 0 ≤ β) (ε : ℝ≥0∞) (hε : ε ≠ ⊤) :
    TheoremFamily (BatchSetup X Y O Θ U n) where
  region := NearDetTask ε T ∩
    {s | IsProbabilityMeasure s.world.population ∧
      Sampling.IID (dataLaw s) s.sampling ∧
      Measurable (fun p : (Fin n → X × Y) × (X × Y) => pointLossReal s (A p.1) p.2) ∧
      (∀ θ z, 0 ≤ pointLossReal s θ z ∧ pointLossReal s θ z ≤ B) ∧
      UniformReplaceOneStable A (pointLossReal s) β ∧
      ∀ g ∈ T, ∀ hg : Measurable g,
        ∫ S, StatLean.StatisticalLearning.risk
            (s.world.population ⊗ₘ Kernel.deterministic g hg) (pointLossReal s) (A S)
          ∂(StatLean.StatisticalLearning.sampleLaw
            (s.world.population ⊗ₘ Kernel.deterministic g hg) n) ≤ b}
  conclusion := fun s => ∫ S, realRisk s (A S) ∂s.sampling ≤ b + (B + (n : ℝ) * β) * ε.toReal
  family := .bridge
  signature := trainedTransferSignature
  proved := fun s ⟨hnear, hprobP, hiid, hmeas, hbdd, hstab, hTb⟩ => by
    have : IsProbabilityMeasure s.world.population := hprobP
    exact trained_learner_nearDetTask_transfer s hiid hT hε hnear A hmeas hbdd hstab hβ hTb

/-- **Kernel-checked dominance (`Noisy NearTask ⪰ Deterministic NearDetTask`):**
under `[MeasurableEq Y]`, noisy Markov-kernel trained stability transfer dominates deterministic
`NearDetTask` trained stability transfer. -/
theorem noisyTrainedStability_dominates_detTrainedStability {n : ℕ} {X Y O Θ U : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq Y] [MeasurableSpace U]
    (T : Set (X → Y)) (hT : ∀ g ∈ T, Measurable g)
    (A : (Fin n → X × Y) → Θ) (B β b : ℝ) (hβ : 0 ≤ β) (ε : ℝ≥0∞) (hε : ε ≠ ⊤) :
    Dominates
      (trainedStabilityNearTaskFamily (O := O) (U := U) (detKernelSet T)
        (fun _ h => isMarkovKernel_of_mem_detKernelSet h) A B β b hβ ε hε).toClaimSpec
      (trainedStabilityNearDetTaskFamily (O := O) (U := U) T hT A B β b hβ ε hε).toClaimSpec := by
  refine ⟨?_, fun _ _ h => h⟩
  rintro s ⟨hnear, hprobP, hiid, hmeas, hbdd, hstab, hTb⟩
  have hnearK : s ∈ NearTask ε (detKernelSet T) :=
    nearDetTask_subset_nearTask_of_measurable hT ε hnear
  obtain ⟨f, hfdet, -⟩ := hnear
  have hmk : IsMarkovKernel s.world.task := Task.Deterministic.isMarkovKernel hfdet
  refine ⟨hnearK, ⟨hprobP, hmk, hiid, hmeas, hbdd, hstab⟩, fun κ hκ => ?_⟩
  obtain ⟨g, hgT, hgdet⟩ := hκ
  have hκeq : κ = Kernel.deterministic g (hT g hgT) := Task.Deterministic.eq_deterministic hgdet
  rw [hκeq]
  exact hTb g hgT (hT g hgT)

/-- **`n`-Independent Ridge Stability Transfer `TheoremFamily`** (`≤ b + (B + C / wd) * ε.toReal`). -/
def ridgeNIndependentTransferFamily {n : ℕ} (hn : 1 ≤ n) {X Y O Θ U : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    (K : Set (Kernel X Y)) (hK : ∀ κ ∈ K, IsMarkovKernel κ)
    (A : (Fin n → X × Y) → Θ) (B C wd b : ℝ) (hC : 0 ≤ C) (hwd : 0 < wd)
    (ε : ℝ≥0∞) (hε : ε ≠ ⊤) :
    TheoremFamily (BatchSetup X Y O Θ U n) where
  region := NearTask ε K ∩
    {s | TrainedStabilityRegular A B (C / ((n : ℝ) * wd)) s ∧
      ∀ κ ∈ K,
        ∫ S, StatLean.StatisticalLearning.risk (s.world.population ⊗ₘ κ) (pointLossReal s) (A S)
          ∂(StatLean.StatisticalLearning.sampleLaw (s.world.population ⊗ₘ κ) n) ≤ b}
  conclusion := fun s => ∫ S, realRisk s (A S) ∂s.sampling ≤ b + (B + C / wd) * ε.toReal
  family := .bridge
  signature := trainedTransferSignature
  proved := fun s ⟨hnear, hreg, hKb⟩ => by
    let hcontract := trainedRidgeNIndependentContract (O := O) (U := U) hn K hK A B C wd hC hwd
    refine hcontract.transfer_sound ε hε s b hnear hreg fun s' hs' hctx => ?_
    rcases hctx with ⟨hpop, hmod, hloss, hiid'⟩
    have hpl : pointLossReal s' = pointLossReal s := by
      funext θ z; simp [pointLossReal, pointLoss, hmod, hloss]
    have hlaw' : dataLaw s' = s.world.population ⊗ₘ s'.world.task := by
      unfold dataLaw World.dataLaw; rw [hpop]
    have hsamp' : s'.sampling = StatLean.StatisticalLearning.sampleLaw (s.world.population ⊗ₘ s'.world.task) n := by
      rw [hiid', hlaw']
    have hrisk' : ∀ θ, realRisk s' θ =
        StatLean.StatisticalLearning.risk (s.world.population ⊗ₘ s'.world.task) (pointLossReal s) θ := fun θ => by
      unfold realRisk; rw [hlaw', hpl]
    change ∫ S, realRisk s' (A S) ∂s'.sampling ≤ b
    simp_rw [hsamp', hrisk']
    exact hKb s'.world.task hs'

/-- **Naive Linear-in-`n` Dataset-TV Transfer `ClaimSpec`** (`≤ b + B * (n + 1) * ε.toReal`) on the
ridge stability region. -/
def naiveLinearNTransferSpec {n : ℕ} {X Y O Θ U : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    (K : Set (Kernel X Y)) (A : (Fin n → X × Y) → Θ) (B C wd b : ℝ) (ε : ℝ≥0∞) :
    ClaimSpec (BatchSetup X Y O Θ U n) where
  region := NearTask ε K ∩
    {s | TrainedStabilityRegular A B (C / ((n : ℝ) * wd)) s ∧
      ∀ κ ∈ K,
        ∫ S, StatLean.StatisticalLearning.risk (s.world.population ⊗ₘ κ) (pointLossReal s) (A S)
          ∂(StatLean.StatisticalLearning.sampleLaw (s.world.population ⊗ₘ κ) n) ≤ b}
  conclusion := fun s =>
    ∫ S, realRisk s (A S) ∂s.sampling ≤ b + B * ((n : ℝ) + 1) * ε.toReal
  family := .bridge
  signature := trainedTransferSignature

/-- **Kernel-checked dominance (`n`-Independent Ridge Transfer ⪰ Naive Linear-in-`n` Transfer):**
whenever `C / wd ≤ n * B` (equivalently `C / (B * wd) ≤ n`, which holds for all sufficiently large
sample sizes `n`), `ridgeNIndependentTransferFamily` formally dominates the naive linear-in-`n`
dataset-TV bound `b + B * (n + 1) * ε.toReal`. -/
theorem ridge_n_independent_transfer_dominates_naive_linear {n : ℕ} (hn : 1 ≤ n)
    {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    (K : Set (Kernel X Y)) (hK : ∀ κ ∈ K, IsMarkovKernel κ)
    (A : (Fin n → X × Y) → Θ) (B C wd b : ℝ) (hC : 0 ≤ C) (hwd : 0 < wd)
    (hregime : C / wd ≤ (n : ℝ) * B) (ε : ℝ≥0∞) (hε : ε ≠ ⊤) :
    Dominates
      (ridgeNIndependentTransferFamily (O := O) (U := U) hn K hK A B C wd b hC hwd ε hε).toClaimSpec
      (naiveLinearNTransferSpec (O := O) (U := U) K A B C wd b ε) := by
  refine ⟨Set.Subset.rfl, fun s _ hridge => ?_⟩
  have hcoef : B + C / wd ≤ B * ((n : ℝ) + 1) := by linarith
  have hmul : (B + C / wd) * ε.toReal ≤ B * ((n : ℝ) + 1) * ε.toReal :=
    mul_le_mul_of_nonneg_right hcoef ENNReal.toReal_nonneg
  exact hridge.trans (by linarith)

/-- **General Measurable-Space Pure-DP Trained-Learner Transfer `TheoremFamily`**. -/
def trainedPureDPNearTaskFamily {n : ℕ} {X Y O Θ U : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace Θ]
    (Kset : Set (Kernel X Y)) (hKset : ∀ κ ∈ Kset, IsMarkovKernel κ)
    (K : Kernel (Fin n → X × Y) Θ) [IsMarkovKernel K]
    (B ε_dp b : ℝ) (hε_dp : 0 ≤ ε_dp) (ε : ℝ≥0∞) (hε : ε ≠ ⊤) :
    TheoremFamily (BatchSetup X Y O Θ U n) where
  region := NearTask ε Kset ∩
    {s | IsProbabilityMeasure s.world.population ∧
      IsMarkovKernel s.world.task ∧
      Sampling.IID (dataLaw s) s.sampling ∧
      Measurable (Function.uncurry (pointLossReal s)) ∧
      (∀ θ z, 0 ≤ pointLossReal s θ z ∧ pointLossReal s θ z ≤ B) ∧
      PureDPKernel ReplaceOneNeighbor K ε_dp ∧
      ∀ κ ∈ Kset,
        ∫ S, (∫ θ, StatLean.StatisticalLearning.risk (s.world.population ⊗ₘ κ) (pointLossReal s) θ ∂(K S))
          ∂(StatLean.StatisticalLearning.sampleLaw (s.world.population ⊗ₘ κ) n) ≤ b}
  conclusion := fun s =>
    ∫ S, (∫ θ, realRisk s θ ∂(K S)) ∂s.sampling ≤
      b + (B + (n : ℝ) * (B * (Real.exp ε_dp - 1))) * ε.toReal
  family := .bridge
  signature := trainedTransferSignature
  proved := fun s ⟨hnear, hprobP, hmk, hiid, hmeas, hbdd, hdp, hKb⟩ => by
    have : IsProbabilityMeasure s.world.population := hprobP
    have : IsMarkovKernel s.world.task := hmk
    exact pureDPKernel_nearTask_transfer s hiid hKset hε hnear K hε_dp hmeas hbdd hdp hKb

/-- **Finite-Space Specialization `ClaimSpec`** of Pure-DP trained-learner transfer. -/
def trainedPureDPFintypeSpec {n : ℕ} {X Y O Θ U : Type*}
    [Fintype X] [Fintype Y] [Fintype Θ]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace Θ]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y] [MeasurableSingletonClass Θ]
    (Kset : Set (Kernel X Y)) (K : Kernel (Fin n → X × Y) Θ) (B ε_dp b : ℝ) (ε : ℝ≥0∞) :
    ClaimSpec (BatchSetup X Y O Θ U n) where
  region := NearTask ε Kset ∩
    {s | IsProbabilityMeasure s.world.population ∧
      IsMarkovKernel s.world.task ∧
      Sampling.IID (dataLaw s) s.sampling ∧
      (∀ θ z, 0 ≤ pointLossReal s θ z ∧ pointLossReal s θ z ≤ B) ∧
      PureDPKernel ReplaceOneNeighbor K ε_dp ∧
      ∀ κ ∈ Kset,
        ∫ S, (∫ θ, StatLean.StatisticalLearning.risk (s.world.population ⊗ₘ κ) (pointLossReal s) θ ∂(K S))
          ∂(StatLean.StatisticalLearning.sampleLaw (s.world.population ⊗ₘ κ) n) ≤ b}
  conclusion := fun s =>
    ∫ S, (∫ θ, realRisk s θ ∂(K S)) ∂s.sampling ≤
      b + (B + (n : ℝ) * (B * (Real.exp ε_dp - 1))) * ε.toReal
  family := .bridge
  signature := trainedTransferSignature

/-- **Kernel-checked dominance (`General Measurable Pure-DP ⪰ [Fintype] Pure-DP`)**. -/
theorem generalMeasurable_pureDPTransfer_dominates_fintype {n : ℕ} {X Y O Θ U : Type*}
    [Fintype X] [Fintype Y] [Fintype Θ]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace Θ]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y] [MeasurableSingletonClass Θ]
    (Kset : Set (Kernel X Y)) (hKset : ∀ κ ∈ Kset, IsMarkovKernel κ)
    (K : Kernel (Fin n → X × Y) Θ) [IsMarkovKernel K]
    (B ε_dp b : ℝ) (hε_dp : 0 ≤ ε_dp) (ε : ℝ≥0∞) (hε : ε ≠ ⊤) :
    Dominates
      (trainedPureDPNearTaskFamily (O := O) (U := U) Kset hKset K B ε_dp b hε_dp ε hε).toClaimSpec
      (trainedPureDPFintypeSpec (O := O) (U := U) Kset K B ε_dp b ε) := by
  refine ⟨?_, fun _ _ h => h⟩
  rintro s ⟨hnear, hprobP, hmk, hiid, hbdd, hdp, hKb⟩
  exact ⟨hnear, hprobP, hmk, hiid, measurable_of_countable _, hbdd, hdp, hKb⟩

/-- **Surrogate Calibration + Noisy `NearTask ε K` `TheoremFamily`**. -/
def surrogateCalibrationNearTaskFamily {X Y Θ U T D : Type*} [Zero T]
    [MeasurableSpace X] [Fintype Y] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]
    (K : Set (Kernel X Y)) (hK : ∀ κ ∈ K, IsMarkovKernel κ)
    (θ : Θ) (b_ce : ℝ) (ε : ℝ≥0∞) (hε : ε ≠ ⊤) :
    TheoremFamily (Setup X Y (Y → ℝ) Θ U T D) where
  region := NearTask ε K ∩
    {s | IsProbabilityMeasure s.world.population ∧
      IsMarkovKernel s.world.task ∧
      s.loss = (fun z y => (softmaxCELoss z y : EReal)) ∧
      Measurable (fun z : X × Y => strictZeroOneLoss (s.model θ z.1) z.2) ∧
      ∀ κ ∈ K,
        Integrable (pointLossReal (s.withTask κ) θ) (dataLaw (s.withTask κ)) ∧
        realRisk (s.withTask κ) θ ≤ b_ce}
  conclusion := fun s =>
    (∫ z, strictZeroOneLoss (s.model θ z.1) z.2 ∂(dataLaw s)) ≤ b_ce / Real.log 2 + ε.toReal
  family := .bridge
  signature :=
    { observable := .calibration
      operator := .sensitivityShift
      quantifier := .deterministic
      modality := .upper }
  proved := fun s ⟨hnear, hprobP, hmk, hloss, hmeas01, hKce⟩ => by
    have : IsProbabilityMeasure s.world.population := hprobP
    have : IsMarkovKernel s.world.task := hmk
    exact surrogateCalibration_nearTask_transfer s hloss hK hε hnear θ hmeas01 hKce

end TheoremFamiliesAndDominance

end OpenTheory.Theorems.Bridge.TrainedTransfer
