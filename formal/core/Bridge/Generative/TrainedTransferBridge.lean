import Theory.Generative.CoupledStabilityAndRobustness
import Theory.Generative.ModArithPredictiveDynamics
import Bridge.Generative.Rules
import Bridge.Transfer
import Assumptions.Basic
import Assumptions.Near
import Assumptions.Sampling
import Assumptions.Instances.RelabelledModularAddition
import Assumptions.Instances.FoldedModularAddition
import Foundations.Probability.TotalVariation
import Foundations.Probability.Pinsker

/-! # Trained-Learner Stability, Ridge, DP, Surrogate Calibration & Adversarial Robustness Bridge (`Bridge/Generative/TrainedTransferBridge.lean`)

Exposes kernel-proved `Bridge`-layer theorems closing the trained-learner transfer gap of
`FOUNDATIONS.md §5.4` ("never apply fixed-parameter `Holds.near` directly to trained learners
without an explicit stability/distribution transfer theorem on a coupled probability space")
together with finite-space surrogate calibration and white-box certified adversarial robustness:

1. **Trained-Learner Stability `NearTransfer` (`TV`, `taskDist`, `Near ε T`, and Pinsker `KL`):**
   * `bridge_trained_learner_stability_near_transfer`: coupled optimal-transport bound
     `|E_{S'}[risk_{ρ'}(A S')] - E_S[risk_ρ(A S)]| ≤ (B + n * β) * ε`.
   * `bridge_trained_learner_taskDist_transfer`: deterministic-task `Assumptions.taskDist` lift
     `taskDist P f g ≤ ENNReal.ofReal ε → |E[risk_g] - E[risk_f]| ≤ (B + n * β) * ε`.
   * `bridge_trained_learner_near_region_transfer`: `Setting`-level transfer on `Near ε T`
     for IID trained learners, transferring a region risk ceiling `b` on `T` to
     `b + (B + n * β) * ε.toReal`.
   * `bridge_trained_learner_kl_transfer`: Pinsker-lifted KL-neighborhood transfer
     `≤ (B + n * β) * √((klDiv ρ ρ').toReal / 2)`.
2. **`n`-Independent Empirical Ridge Trained-Learner Transfer (General + Task 1 / Task 2 Fourier):**
   * `bridge_ridge_trained_learner_n_independent_transfer`: combines
     `CoupledStabilityAndRobustness.ridge_trained_learner_n_independent_near_transfer` with
     `ModArithPredictiveDynamics.empRidge_uniform_replaceOne_stability` (`C = L_w * (2 * R * M_err)`),
     cancelling `n` identically to yield `≤ (B + C / wd) * ε`.
   * `bridge_empRidge_sqLoss_n_independent_transfer`: unclipped squared-loss empirical ridge
     `NearTransfer` with both `B = M_err^2 / 2` and `C = 2 * R_sq * M_err^2` proved from first
     principles on the ridge norm ball.
   * `bridge_fourier_ridge_n_independent_transfer_task1` &
     `bridge_fourier_ridge_n_independent_transfer_task2`: concrete Task 1 (`ZMod p`) and Task 2
     (`ZMod q`) specializations on `fourierFeatureMap` with `R = √p` and `B_y = 1`.
3. **Pure Differential Privacy Trained-Learner Transfer:**
   * `bridge_pureDP_trained_learner_transfer`: `ε_dp`-pure-DP randomized learner transfer
     `≤ (B + n * (B * (Real.exp ε_dp - 1))) * ε`.
4. **Objective / Evaluation Surrogate Calibration (`Δ_eval`: Softmax CE → 0–1 Risk):**
   * `bridge_softmaxCE_to_zeroOne_calibration_transfer`: finite-space population calibration
     `popZeroOneRisk ≤ popSoftmaxCERisk / Real.log 2` with exact `ZMod 2` tightness witness.
   * `bridge_softmaxCE_margin_whitebox_cert`: pointwise white-box margin certificate.
5. **White-Box Certified Adversarial Perturbation Robustness Brackets (`ℓ_2` / `ℓ_∞`):**
   * `bridge_adversarial_robustness_cert_task1`: establishes an open-gap certified robustness
     bracket `[1/(50 √p), √2]` in `ℓ_2` (`O(√p)` gap between the certified radius and the `√2`
     attack) and `[1/(50 p), 1]` in `ℓ_∞` for `fourierQuadMLP π` on Task 1.
   * `bridge_adversarial_robustness_cert_task2`: establishes an open-gap certified robustness
     bracket `[1/(50 (p/q + 1) √p), √2]` in `ℓ_2` (`O(p^{3/2}/q)` gap between the certified radius
     and the `√2` attack) and `[1/(50 (p/q + 1) p), 1]` in `ℓ_∞` for
     `foldModHead ∘ fourierQuadMLP π_in` on Task 2.
6. **Exact Premise-Matched Non-Vacuity Witnesses (`Exists`-headed):**
   * `witness_bridge_trained_near_region`: concrete `ZMod 5 × ZMod 5 → ZMod 5` setting strictly
     inside `Near (1/4) T \ TaskIn T` with a `(1/4)`-uniformly loss-stable empirical ridge learner
     directly invoking `bridge_trained_learner_near_region_transfer`.
   * `witness_bridge_fourier_ridge_transfer_task1`: concrete `p = 5`, `n = 2`, `wd = 1` pair of
     distinct probability laws (`0 < tvDist ρ ρ' ≤ 1/4`) directly invoking
     `bridge_fourier_ridge_n_independent_transfer_task1`.
   * `witness_bridge_fourier_ridge_transfer_task2`: concrete `p = 5, q = 2`, `n = 2`, `wd = 1`
     pair of distinct probability laws (`0 < tvDist ρ ρ' ≤ 1/4`) directly invoking
     `bridge_fourier_ridge_n_independent_transfer_task2`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped Classical ENNReal NNReal

namespace OpenTheory.Bridge.Generative.TrainedTransferBridge

open OpenTheory.Assumptions
open OpenTheory.Probability
open OpenTheory.Generative
open OpenTheory.Generative.CoupledStabilityAndRobustness
open OpenTheory.Generative.ModArithPredictiveDynamics
open OpenTheory.Generative.ModArithDynamics
open OpenTheory.Generative.ModArithArchitectures
open OpenTheory.Generative.RelabelledModAddNeural
open OpenTheory.Assumptions.Instances.RelabelledModularAddition
open OpenTheory.Assumptions.Instances.FoldedModularAddition

/-! ## Section 1: Trained-Learner Stability `NearTransfer` (`TV`, `taskDist`, `Near`, `KL`) -/

section TrainedLearnerStabilityBridge

/-- **Bridge Theorem 1A (Trained-Learner Stability `NearTransfer`):**
on any finite example space `Z`, transferring a `β`-uniformly loss-stable trained learner `A`
with `[0, B]`-bounded loss between distributions `ρ` and `ρ'` with `(tvDist ρ ρ').toReal ≤ ε`
incurs expected risk shift at most `(B + n * β) * ε` (via explicit optimal maximal coupling and
Hamming telescoping, tightening the naive `B * (n + 1) * ε` baseline). -/
theorem bridge_trained_learner_stability_near_transfer
    {n : ℕ} {Z Θ : Type*} [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (ρ ρ' : Measure Z) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ']
    (A : (Fin n → Z) → Θ) (loss : Θ → Z → ℝ) {B β ε : ℝ}
    (hbound : ∀ θ z, 0 ≤ loss θ z ∧ loss θ z ≤ B)
    (hstab : UniformLossStable A loss β)
    (hβ : 0 ≤ β)
    (htv : (Probability.tvDist ρ ρ').toReal ≤ ε) :
    |∫ S', StatLean.StatisticalLearning.risk ρ' loss (A S')
        ∂(StatLean.StatisticalLearning.sampleLaw ρ' n) -
      ∫ S, StatLean.StatisticalLearning.risk ρ loss (A S)
        ∂(StatLean.StatisticalLearning.sampleLaw ρ n)| ≤
      (B + (n : ℝ) * β) * ε :=
  trained_learner_stability_near_transfer ρ ρ' A loss hbound hstab hβ htv

/-- **Bridge Theorem 1B (Deterministic-Task `Assumptions.taskDist` Trained-Learner Transfer):**
bridges `Assumptions.taskDist P f g ≤ ENNReal.ofReal ε` directly into stability-backed
trained-learner expected risk transfer (`≤ (B + n * β) * ε`). -/
theorem bridge_trained_learner_taskDist_transfer
    {n : ℕ} {X Y Θ : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (P : Measure X) [IsProbabilityMeasure P]
    (f g : X → Y) (A : (Fin n → X × Y) → Θ) (loss : Θ → X × Y → ℝ) {B β ε : ℝ}
    (hε : 0 ≤ ε)
    (hbound : ∀ θ z, 0 ≤ loss θ z ∧ loss θ z ≤ B)
    (hstab : UniformLossStable A loss β)
    (hβ : 0 ≤ β)
    (hdist : taskDist P f g ≤ ENNReal.ofReal ε) :
    |∫ S', StatLean.StatisticalLearning.risk
          (dataLaw P (Kernel.deterministic g (measurable_of_countable g))) loss (A S')
        ∂(StatLean.StatisticalLearning.sampleLaw
          (dataLaw P (Kernel.deterministic g (measurable_of_countable g))) n) -
      ∫ S, StatLean.StatisticalLearning.risk
          (dataLaw P (Kernel.deterministic f (measurable_of_countable f))) loss (A S)
        ∂(StatLean.StatisticalLearning.sampleLaw
          (dataLaw P (Kernel.deterministic f (measurable_of_countable f))) n)| ≤
      (B + (n : ℝ) * β) * ε :=
  trained_learner_stability_taskDist_transfer P f g A loss hε hbound hstab hβ hdist

/-- **Bridge Theorem 1C (`Near ε T` Region Trained-Learner Transfer — `FOUNDATIONS.md §5.4`):**
for any finite setting `s ∈ Near ε T` (`ε ≠ ⊤`) with IID sampling `Sampling.IID s.law s.sampling`,
`[0, B]`-bounded `s.pointLoss`, and `β`-uniformly loss-stable trained learner `A`, if every exact
target `g ∈ T` enjoys expected trained risk at most `b`, then `s` satisfies
`E_{S ~ s.sampling}[s.risk (A S)] ≤ b + (B + n * β) * ε.toReal`. -/
theorem bridge_trained_learner_near_region_transfer
    {n : ℕ} {X Y O Θ U : Type*}
    [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (s : Setting X Y O Θ U n) [IsProbabilityMeasure s.population]
    (hiid : Sampling.IID s.law s.sampling)
    {T : Set (X → Y)} {ε : ℝ≥0∞} (hε : ε ≠ ⊤)
    (hnear : s ∈ (Near ε T : Region X Y O Θ U n))
    (A : (Fin n → X × Y) → Θ) {B β b : ℝ}
    (hbound : ∀ θ z, 0 ≤ s.pointLoss θ z ∧ s.pointLoss θ z ≤ B)
    (hstab : UniformLossStable A s.pointLoss β)
    (hβ : 0 ≤ β)
    (hT : ∀ g ∈ T,
      ∫ S, StatLean.StatisticalLearning.risk
          (dataLaw s.population (Kernel.deterministic g (measurable_of_countable g)))
          s.pointLoss (A S)
        ∂(StatLean.StatisticalLearning.sampleLaw
          (dataLaw s.population (Kernel.deterministic g (measurable_of_countable g))) n) ≤ b) :
    ∫ S, s.risk (A S) ∂s.sampling ≤ b + (B + (n : ℝ) * β) * ε.toReal := by
  rcases hnear with ⟨f, hf_det, hdist⟩
  have htask_eq : s.task = Kernel.deterministic f (measurable_of_countable f) := by
    ext x u
    rw [hf_det x, Kernel.deterministic_apply]
  have hlaw_eq : s.law = dataLaw s.population (Kernel.deterministic f (measurable_of_countable f)) := by
    unfold Setting.law
    rw [htask_eq]
  have hsamp_eq : s.sampling =
      StatLean.StatisticalLearning.sampleLaw
        (dataLaw s.population (Kernel.deterministic f (measurable_of_countable f))) n := by
    rw [hiid, hlaw_eq]
  have hrisk_eq : ∀ θ : Θ, s.risk θ =
      StatLean.StatisticalLearning.risk
        (dataLaw s.population (Kernel.deterministic f (measurable_of_countable f)))
        s.pointLoss θ := by
    intro θ
    unfold Setting.risk
    rw [hlaw_eq]
  simp_rw [hsamp_eq, hrisk_eq]
  obtain ⟨x₀⟩ :=
    MeasureTheory.nonempty_of_measure_ne_zero (μ := s.population) (s := Set.univ)
      (by rw [measure_univ]; exact one_ne_zero)
  have hB0 : 0 ≤ B := by
    have h0 := hbound (A (fun _ => (x₀, f x₀))) (x₀, f x₀)
    exact le_trans h0.1 h0.2
  have hcoef_nn : 0 ≤ B + (n : ℝ) * β := add_nonneg hB0 (mul_nonneg (Nat.cast_nonneg n) hβ)
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hη_pos : 0 < δ / (B + (n : ℝ) * β + 1) := by positivity
  set η : ℝ := δ / (B + (n : ℝ) * β + 1)
  have hlt : distToSet s.population f T < ENNReal.ofReal (ε.toReal + η) := by
    have hε_eq : ENNReal.ofReal ε.toReal = ε := ENNReal.ofReal_toReal hε
    have hε_lt : ε < ENNReal.ofReal (ε.toReal + η) := by
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hη_pos.le, hε_eq]
      exact ENNReal.lt_add_right hε (ENNReal.ofReal_pos.mpr hη_pos).ne'
    exact lt_of_le_of_lt hdist hε_lt
  obtain ⟨g, hgT, hgf_lt⟩ := exists_taskDist_lt_of_distToSet_lt hlt
  have hdist_gf : taskDist s.population g f ≤ ENNReal.ofReal (ε.toReal + η) := by
    rw [taskDist_comm]
    exact le_of_lt hgf_lt
  have htr := bridge_trained_learner_taskDist_transfer s.population g f A s.pointLoss
    (add_nonneg ENNReal.toReal_nonneg hη_pos.le) hbound hstab hβ hdist_gf
  have hdiff :
      ∫ S', StatLean.StatisticalLearning.risk
          (dataLaw s.population (Kernel.deterministic f (measurable_of_countable f)))
          s.pointLoss (A S')
        ∂(StatLean.StatisticalLearning.sampleLaw
          (dataLaw s.population (Kernel.deterministic f (measurable_of_countable f))) n) -
      ∫ S, StatLean.StatisticalLearning.risk
          (dataLaw s.population (Kernel.deterministic g (measurable_of_countable g)))
          s.pointLoss (A S)
        ∂(StatLean.StatisticalLearning.sampleLaw
          (dataLaw s.population (Kernel.deterministic g (measurable_of_countable g))) n) ≤
      (B + (n : ℝ) * β) * (ε.toReal + η) :=
    (le_abs_self _).trans htr
  have hη_mul : (B + (n : ℝ) * β) * η ≤ δ := by
    dsimp only [η]
    have hden_pos : 0 < B + (n : ℝ) * β + 1 := by linarith
    rw [mul_div_assoc', div_le_iff₀ hden_pos]
    nlinarith
  have hg_le := hT g hgT
  linarith

/-- **Bridge Theorem 1D (Pinsker-Lifted KL-Neighborhood Trained-Learner Transfer):**
combining `bridge_trained_learner_stability_near_transfer` with Pinsker's inequality lifts
stability-backed trained-learner transfer to `InformationTheory.klDiv` neighborhoods. -/
theorem bridge_trained_learner_kl_transfer
    {n : ℕ} {Z Θ : Type*} [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (ρ ρ' : Measure Z) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ']
    (A : (Fin n → Z) → Θ) (loss : Θ → Z → ℝ) {B β : ℝ}
    (hbound : ∀ θ z, 0 ≤ loss θ z ∧ loss θ z ≤ B)
    (hstab : UniformLossStable A loss β)
    (hβ : 0 ≤ β)
    (hkl : InformationTheory.klDiv ρ ρ' ≠ ⊤) :
    |∫ S', StatLean.StatisticalLearning.risk ρ' loss (A S')
        ∂(StatLean.StatisticalLearning.sampleLaw ρ' n) -
      ∫ S, StatLean.StatisticalLearning.risk ρ loss (A S)
        ∂(StatLean.StatisticalLearning.sampleLaw ρ n)| ≤
      (B + (n : ℝ) * β) * Real.sqrt ((InformationTheory.klDiv ρ ρ').toReal / 2) :=
  trained_learner_stability_kl_transfer ρ ρ' A loss hbound hstab hβ hkl

end TrainedLearnerStabilityBridge

/-! ## Section 2: `n`-Independent Ridge Trained-Learner Transfer (General + Task 1 & Task 2 Fourier) -/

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
  have hneg : (∑ c : Y, (-v c) ^ 2) = ∑ c : Y, (v c) ^ 2 := by
    refine Finset.sum_congr rfl fun c _ => by ring
  have hsub : (∑ c : Y, (u c - v c) ^ 2) = ∑ c : Y, (u c + (-v c)) ^ 2 := by
    refine Finset.sum_congr rfl fun c _ => by ring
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
encoding `enc`, weight decay `wd > 0`, and dataset `S : Fin n → X × Y` (`n ≥ 1`), extracted
from `ModArithPredictiveDynamics.existsUnique_empRidgeMinimizer`. -/
def empRidgeMinimizer {X Y J : Type*} [Fintype Y] [Fintype J]
    {n : ℕ} (hn : 1 ≤ n) (Φ : X → J → ℝ) (enc : Y → Y → ℝ) {wd : ℝ} (hwd : 0 < wd)
    (S : Fin n → X × Y) : Y → J → ℝ :=
  (existsUnique_empRidgeMinimizer hn Φ hwd (fun i => ((S i).1, enc (S i).2))).exists.choose

/-- First-order stationarity of `empRidgeMinimizer`. -/
theorem empRidgeMinimizer_grad_eq_zero {X Y J : Type*} [Fintype Y] [Fintype J]
    {n : ℕ} (hn : 1 ≤ n) (Φ : X → J → ℝ) (enc : Y → Y → ℝ) {wd : ℝ} (hwd : 0 < wd)
    (S : Fin n → X × Y) :
    ∀ c j, empRidgeGrad Φ wd (fun i => ((S i).1, enc (S i).2))
      (empRidgeMinimizer hn Φ enc hwd S) c j = 0 :=
  (existsUnique_empRidgeMinimizer hn Φ hwd (fun i => ((S i).1, enc (S i).2))).exists.choose_spec.1

/-- Uniform Frobenius norm-squared bound `‖W_S*‖_F² ≤ B_y² / wd` for `empRidgeMinimizer`. -/
theorem empRidgeMinimizer_frobNormSq_le {X Y J : Type*} [Fintype Y] [Fintype J]
    {n : ℕ} (hn : 1 ≤ n) (Φ : X → J → ℝ) (enc : Y → Y → ℝ) {wd B_y : ℝ}
    (hwd : 0 < wd) (hBy : 0 ≤ B_y)
    (henc : ∀ y : Y, ∑ c : Y, (enc y c) ^ 2 ≤ B_y ^ 2)
    (S : Fin n → X × Y) :
    frobNormSq (empRidgeMinimizer hn Φ enc hwd S) ≤ B_y ^ 2 / wd :=
  (empRidgeMinimizer_norm_bound hn Φ hwd hBy (fun i => ((S i).1, enc (S i).2))
    (fun i => henc (S i).2) (empRidgeMinimizer hn Φ enc hwd S)
    (empRidgeMinimizer_grad_eq_zero hn Φ enc hwd S)).1

/-- Exact replace-one Frobenius stability of `empRidgeMinimizer` via
`ModArithPredictiveDynamics.empRidge_uniform_replaceOne_stability`:
`‖W_S* - W_{S'}*‖_F ≤ (2 * √R_sq * (B_y + √R_sq * (B_y / √wd))) / (n * wd)`. -/
theorem empRidgeMinimizer_replaceOne_frob_le {X Y J : Type*} [Fintype Y] [Fintype J]
    {n : ℕ} (hn : 1 ≤ n) (Φ : X → J → ℝ) (enc : Y → Y → ℝ) {wd R_sq B_y : ℝ}
    (hwd : 0 < wd) (hR : 0 ≤ R_sq) (hBy : 0 ≤ B_y)
    (hΦ : ∀ x : X, ∑ j : J, (Φ x j) ^ 2 ≤ R_sq)
    (henc : ∀ y : Y, ∑ c : Y, (enc y c) ^ 2 ≤ B_y ^ 2)
    (S : Fin n → X × Y) (i₀ : Fin n) (z' : X × Y) :
    Real.sqrt (frobNormSq (fun c j =>
      empRidgeMinimizer hn Φ enc hwd S c j -
        empRidgeMinimizer hn Φ enc hwd (Function.update S i₀ z') c j)) ≤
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
    (empRidgeMinimizer hn Φ enc hwd S)
    (empRidgeMinimizer hn Φ enc hwd (Function.update S i₀ z'))
    (fun _ _ => 0)
    (empRidgeMinimizer_grad_eq_zero hn Φ enc hwd S)
    (empRidgeMinimizer_grad_eq_zero hn Φ enc hwd (Function.update S i₀ z'))).1

/-- **Bridge Theorem 2A (`n`-Independent Ridge Trained-Learner `NearTransfer`):**
combines `CoupledStabilityAndRobustness.ridge_trained_learner_n_independent_near_transfer` with
`ModArithPredictiveDynamics.empRidge_uniform_replaceOne_stability` (`C = L_w * (2 * R * M_err)`
where `R = √R_sq` and `M_err = B_y + R * (B_y / √wd)`). For any `[0, B]`-bounded,
`L_w`-Frobenius-Lipschitz loss, the sample size `n` cancels identically, giving the completely
`n`-independent trained-learner `NearTransfer` bound `≤ (B + C / wd) * ε`. -/
theorem bridge_ridge_trained_learner_n_independent_transfer
    {X Y J : Type*} [Fintype X] [Fintype Y] [Fintype J]
    [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    {n : ℕ} (hn : 1 ≤ n)
    (ρ ρ' : Measure (X × Y)) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ']
    (Φ : X → J → ℝ) (enc : Y → Y → ℝ)
    (loss : (Y → J → ℝ) → (X × Y) → ℝ)
    {wd R_sq B_y B L_w ε : ℝ}
    (hwd : 0 < wd) (hR : 0 ≤ R_sq) (hBy : 0 ≤ B_y) (hLw : 0 ≤ L_w)
    (hΦ : ∀ x : X, ∑ j : J, (Φ x j) ^ 2 ≤ R_sq)
    (henc : ∀ y : Y, ∑ c : Y, (enc y c) ^ 2 ≤ B_y ^ 2)
    (hbound : ∀ W z, 0 ≤ loss W z ∧ loss W z ≤ B)
    (hlip : ∀ W W' z, |loss W z - loss W' z| ≤
      L_w * Real.sqrt (frobNormSq (fun c j => W c j - W' c j)))
    (htv : (Probability.tvDist ρ ρ').toReal ≤ ε) :
    |∫ S', StatLean.StatisticalLearning.risk ρ' loss (empRidgeMinimizer hn Φ enc hwd S')
        ∂(StatLean.StatisticalLearning.sampleLaw ρ' n) -
      ∫ S, StatLean.StatisticalLearning.risk ρ loss (empRidgeMinimizer hn Φ enc hwd S)
        ∂(StatLean.StatisticalLearning.sampleLaw ρ n)| ≤
      (B + (L_w * (2 * Real.sqrt R_sq * (B_y + Real.sqrt R_sq * (B_y / Real.sqrt wd)))) / wd) * ε := by
  let C : ℝ := L_w * (2 * Real.sqrt R_sq * (B_y + Real.sqrt R_sq * (B_y / Real.sqrt wd)))
  have hC_nn : 0 ≤ C := by
    dsimp only [C]
    positivity
  have hstab : UniformLossStable (empRidgeMinimizer hn Φ enc hwd) loss (C / ((n : ℝ) * wd)) := by
    intro S i₀ z' z
    calc
      |loss (empRidgeMinimizer hn Φ enc hwd S) z -
          loss (empRidgeMinimizer hn Φ enc hwd (Function.update S i₀ z')) z|
          ≤ L_w * Real.sqrt (frobNormSq (fun c j =>
              empRidgeMinimizer hn Φ enc hwd S c j -
                empRidgeMinimizer hn Φ enc hwd (Function.update S i₀ z') c j)) :=
            hlip _ _ z
      _ ≤ L_w * ((2 * Real.sqrt R_sq * (B_y + Real.sqrt R_sq * (B_y / Real.sqrt wd))) /
            ((n : ℝ) * wd)) :=
            mul_le_mul_of_nonneg_left
              (empRidgeMinimizer_replaceOne_frob_le hn Φ enc hwd hR hBy hΦ henc S i₀ z') hLw
      _ = C / ((n : ℝ) * wd) := by
            dsimp only [C]; ring
  exact ridge_trained_learner_n_independent_near_transfer hn ρ ρ'
    (empRidgeMinimizer hn Φ enc hwd) loss hC_nn hwd hbound hstab htv

/-- **Bridge Theorem 2B (Unclipped Squared-Loss Empirical Ridge `n`-Independent `NearTransfer`):**
on the ridge minimizer norm ball `‖W_S*‖_F² ≤ B_y² / wd`, the exact unclipped squared loss
`ridgeSqLoss Φ enc` satisfies both the uniform bound `B = M_err² / 2` and replace-one stability
`(2 * R_sq * M_err²) / (n * wd)` with `M_err = B_y + √R_sq * (B_y / √wd)` — yielding a completely
`n`-independent trained-learner `NearTransfer` bound with zero external clipping or Lipschitz
hypotheses. -/
theorem bridge_empRidge_sqLoss_n_independent_transfer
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
    (htv : (Probability.tvDist ρ ρ').toReal ≤ ε) :
    |∫ S', StatLean.StatisticalLearning.risk ρ' (ridgeSqLoss Φ enc)
          (empRidgeMinimizer hn Φ enc hwd S')
        ∂(StatLean.StatisticalLearning.sampleLaw ρ' n) -
      ∫ S, StatLean.StatisticalLearning.risk ρ (ridgeSqLoss Φ enc)
          (empRidgeMinimizer hn Φ enc hwd S)
        ∂(StatLean.StatisticalLearning.sampleLaw ρ n)| ≤
      ((B_y + Real.sqrt R_sq * (B_y / Real.sqrt wd)) ^ 2 / 2 +
        (2 * R_sq * (B_y + Real.sqrt R_sq * (B_y / Real.sqrt wd)) ^ 2) / wd) * ε := by
  set R : ℝ := Real.sqrt R_sq
  set M_err : ℝ := B_y + R * (B_y / Real.sqrt wd)
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hM_nn : 0 ≤ M_err := by dsimp only [M_err]; positivity
  let Θ_ball := {W : Y → J → ℝ // frobNormSq W ≤ B_y ^ 2 / wd}
  let A_ball : (Fin n → X × Y) → Θ_ball := fun S =>
    ⟨empRidgeMinimizer hn Φ enc hwd S, empRidgeMinimizer_frobNormSq_le hn Φ enc hwd hBy henc S⟩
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
  have hstab : UniformLossStable A_ball L_ball ((2 * R_sq * M_err ^ 2) / ((n : ℝ) * wd)) := by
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
              (empRidgeMinimizer_replaceOne_frob_le hn Φ enc hwd hR hBy hΦ henc S i₀ z') hR_nn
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
  exact ridge_trained_learner_n_independent_near_transfer hn ρ ρ' A_ball L_ball
    hC_nn hwd hbound hstab htv

/-- **Bridge Theorem 2C (Concrete Task 1 `fourierFeatureMap` `n`-Independent Ridge Transfer):**
specializing `bridge_empRidge_sqLoss_n_independent_transfer` to Task 1
(`ZMod p × ZMod p → ZMod p`) with `fourierFeatureMap π` (`‖Φ(x)‖² = p`, so `R = √p`) and one-hot
labels (`B_y = 1`) proves a completely `n`-independent trained-learner `NearTransfer` bound. -/
theorem bridge_fourier_ridge_n_independent_transfer_task1
    {p n : ℕ} [NeZero p] (hn : 1 ≤ n)
    (π : Equiv.Perm (ZMod p))
    (ρ ρ' : Measure ((ZMod p × ZMod p) × ZMod p))
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ']
    {wd ε : ℝ} (hwd : 0 < wd)
    (htv : (Probability.tvDist ρ ρ').toReal ≤ ε) :
    |∫ S', StatLean.StatisticalLearning.risk ρ'
          (ridgeSqLoss (fourierFeatureMap π) oneHotLabelEnc)
          (empRidgeMinimizer hn (fourierFeatureMap π) oneHotLabelEnc hwd S')
        ∂(StatLean.StatisticalLearning.sampleLaw ρ' n) -
      ∫ S, StatLean.StatisticalLearning.risk ρ
          (ridgeSqLoss (fourierFeatureMap π) oneHotLabelEnc)
          (empRidgeMinimizer hn (fourierFeatureMap π) oneHotLabelEnc hwd S)
        ∂(StatLean.StatisticalLearning.sampleLaw ρ n)| ≤
      ((1 + Real.sqrt (p : ℝ) / Real.sqrt wd) ^ 2 / 2 +
        (2 * (p : ℝ) * (1 + Real.sqrt (p : ℝ) / Real.sqrt wd) ^ 2) / wd) * ε := by
  have hΦ : ∀ x : ZMod p × ZMod p, ∑ j : Fin (2 * p), (fourierFeatureMap π x j) ^ 2 ≤ (p : ℝ) :=
    fun x => le_of_eq (fourierFeatureMap_normSq π x)
  have henc : ∀ y : ZMod p, ∑ c : ZMod p, (oneHotLabelEnc y c) ^ 2 ≤ (1 : ℝ) ^ 2 := by
    intro y
    unfold oneHotLabelEnc
    have hpt : ∀ c : ZMod p, (if c = y then (1 : ℝ) else 0) ^ 2 =
        if c = y then (1 : ℝ) else 0 := by intro c; split_ifs <;> norm_num
    simp_rw [hpt]
    simp
  have htr := bridge_empRidge_sqLoss_n_independent_transfer hn ρ ρ'
    (fourierFeatureMap π) oneHotLabelEnc hwd (Nat.cast_nonneg p) (by norm_num : (0 : ℝ) ≤ 1)
    hΦ henc htv
  have hsimp :
      ((1 + Real.sqrt (p : ℝ) * (1 / Real.sqrt wd)) ^ 2 / 2 +
        (2 * (p : ℝ) * (1 + Real.sqrt (p : ℝ) * (1 / Real.sqrt wd)) ^ 2) / wd) * ε =
      ((1 + Real.sqrt (p : ℝ) / Real.sqrt wd) ^ 2 / 2 +
        (2 * (p : ℝ) * (1 + Real.sqrt (p : ℝ) / Real.sqrt wd) ^ 2) / wd) * ε := by ring
  rwa [hsimp] at htr

/-- **Bridge Theorem 2D (Concrete Task 2 `fourierFeatureMap` `n`-Independent Ridge Transfer):**
specializing `bridge_empRidge_sqLoss_n_independent_transfer` to Task 2
(`ZMod p × ZMod p → ZMod q`) with `fourierFeatureMap π_in` (`‖Φ(x)‖² = p`, so `R = √p`) and
one-hot labels (`B_y = 1`) proves a completely `n`-independent trained-learner `NearTransfer`
bound. -/
theorem bridge_fourier_ridge_n_independent_transfer_task2
    {p q n : ℕ} [NeZero p] [NeZero q] (hn : 1 ≤ n)
    (π_in : Equiv.Perm (ZMod p))
    (ρ ρ' : Measure ((ZMod p × ZMod p) × ZMod q))
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ']
    {wd ε : ℝ} (hwd : 0 < wd)
    (htv : (Probability.tvDist ρ ρ').toReal ≤ ε) :
    |∫ S', StatLean.StatisticalLearning.risk ρ'
          (ridgeSqLoss (fourierFeatureMap π_in) oneHotLabelEnc)
          (empRidgeMinimizer hn (fourierFeatureMap π_in) oneHotLabelEnc hwd S')
        ∂(StatLean.StatisticalLearning.sampleLaw ρ' n) -
      ∫ S, StatLean.StatisticalLearning.risk ρ
          (ridgeSqLoss (fourierFeatureMap π_in) oneHotLabelEnc)
          (empRidgeMinimizer hn (fourierFeatureMap π_in) oneHotLabelEnc hwd S)
        ∂(StatLean.StatisticalLearning.sampleLaw ρ n)| ≤
      ((1 + Real.sqrt (p : ℝ) / Real.sqrt wd) ^ 2 / 2 +
        (2 * (p : ℝ) * (1 + Real.sqrt (p : ℝ) / Real.sqrt wd) ^ 2) / wd) * ε := by
  have hΦ : ∀ x : ZMod p × ZMod p, ∑ j : Fin (2 * p), (fourierFeatureMap π_in x j) ^ 2 ≤ (p : ℝ) :=
    fun x => le_of_eq (fourierFeatureMap_normSq π_in x)
  have henc : ∀ y : ZMod q, ∑ c : ZMod q, (oneHotLabelEnc y c) ^ 2 ≤ (1 : ℝ) ^ 2 := by
    intro y
    unfold oneHotLabelEnc
    have hpt : ∀ c : ZMod q, (if c = y then (1 : ℝ) else 0) ^ 2 =
        if c = y then (1 : ℝ) else 0 := by intro c; split_ifs <;> norm_num
    simp_rw [hpt]
    simp
  have htr := bridge_empRidge_sqLoss_n_independent_transfer hn ρ ρ'
    (fourierFeatureMap π_in) oneHotLabelEnc hwd (Nat.cast_nonneg p) (by norm_num : (0 : ℝ) ≤ 1)
    hΦ henc htv
  have hsimp :
      ((1 + Real.sqrt (p : ℝ) * (1 / Real.sqrt wd)) ^ 2 / 2 +
        (2 * (p : ℝ) * (1 + Real.sqrt (p : ℝ) * (1 / Real.sqrt wd)) ^ 2) / wd) * ε =
      ((1 + Real.sqrt (p : ℝ) / Real.sqrt wd) ^ 2 / 2 +
        (2 * (p : ℝ) * (1 + Real.sqrt (p : ℝ) / Real.sqrt wd) ^ 2) / wd) * ε := by ring
  rwa [hsimp] at htr

end RidgeNIndependentBridge

/-! ## Section 3: Pure Differential Privacy Trained-Learner Transfer -/

section PureDPTransferBridge

/-- **Bridge Theorem 3 (Pure-DP Trained-Learner `NearTransfer`):**
any `ε_dp`-pure-DP randomized learner (`0 ≤ ε_dp`) with `[0, B]`-bounded loss transfers across
distributions `ρ, ρ'` with `(tvDist ρ ρ').toReal ≤ ε` with expected risk shift at most
`(B + n * (B * (Real.exp ε_dp - 1))) * ε`. -/
theorem bridge_pureDP_trained_learner_transfer
    {n : ℕ} {Z Θ : Type*} [Fintype Z] [Fintype Θ]
    [MeasurableSpace Z] [MeasurableSpace Θ]
    [MeasurableSingletonClass Z] [MeasurableSingletonClass Θ]
    (ρ ρ' : Measure Z) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ']
    (A : (Fin n → Z) → Measure Θ) [∀ S, IsProbabilityMeasure (A S)]
    (loss : Θ → Z → ℝ) {B ε_dp ε : ℝ}
    (hε : 0 ≤ ε_dp)
    (hbound : ∀ θ z, 0 ≤ loss θ z ∧ loss θ z ≤ B)
    (hdp : PureDP A ε_dp)
    (htv : (Probability.tvDist ρ ρ').toReal ≤ ε) :
    |∫ S', (∫ θ, StatLean.StatisticalLearning.risk ρ' loss θ ∂(A S'))
        ∂(StatLean.StatisticalLearning.sampleLaw ρ' n) -
      ∫ S, (∫ θ, StatLean.StatisticalLearning.risk ρ loss θ ∂(A S))
        ∂(StatLean.StatisticalLearning.sampleLaw ρ n)| ≤
      (B + (n : ℝ) * (B * (Real.exp ε_dp - 1))) * ε :=
  pureDP_trained_learner_near_transfer ρ ρ' A loss hε hbound hdp htv

end PureDPTransferBridge

/-! ## Section 4: Objective / Evaluation Surrogate Calibration (`Δ_eval`: Softmax CE → 0–1) -/

section SurrogateCalibrationBridge

/-- **Bridge Theorem 4A (White-Box Pointwise Softmax CE → 0–1 Margin Certificate):**
whenever a logit vector `z : Y → ℝ` achieves `softmaxCELoss z y < Real.log 2`, its softmax
probability strictly exceeds `1 / 2`, class `y` strictly dominates every competing class, and
strict 0–1 classification loss vanishes (`strictZeroOneLoss z y = 0`). -/
theorem bridge_softmaxCE_margin_whitebox_cert
    {Y : Type*} [Fintype Y] (z : Y → ℝ) (y : Y)
    (hce : softmaxCELoss z y < Real.log 2) :
    (1 / 2 : ℝ) < softmaxProb z y ∧
    (∀ c : Y, c ≠ y → z c < z y) ∧
    strictZeroOneLoss z y = 0 :=
  softmaxCE_controls_zeroOne_margin z y hce

/-- **Bridge Theorem 4B (Finite-Space Softmax CE → 0–1 Calibration Transfer with Exact Tightness):**
for ANY finite spaces `X, Y`, ANY finite measure `P` on `X × Y`, and ANY score function
`f : X → Y → ℝ`, population strict 0–1 classification risk is bounded by population softmax
cross-entropy risk divided by `Real.log 2`, AND the constant `1 / Real.log 2` is attained with
exact equality on `ZMod 2`. -/
theorem bridge_softmaxCE_to_zeroOne_calibration_transfer
    {X Y : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (P : Measure (X × Y)) [IsFiniteMeasure P] (f : X → Y → ℝ) :
    (StatLean.StatisticalLearning.risk P
        (fun g xy => (softmaxEvalMixin Y).evalMetric (g xy.1) xy.2) f ≤
      StatLean.StatisticalLearning.risk P
        (fun g xy => (softmaxEvalMixin Y).trainLoss (g xy.1) xy.2) f / Real.log 2) ∧
    (strictZeroOneLoss (fun _ : ZMod 2 => (0 : ℝ)) (0 : ZMod 2) =
      softmaxCELoss (fun _ : ZMod 2 => (0 : ℝ)) (0 : ZMod 2) / Real.log 2 ∧
     strictZeroOneLoss (fun _ : ZMod 2 => (0 : ℝ)) (0 : ZMod 2) = 1) :=
  ⟨popZeroOneRisk_le_popSoftmaxCE_div_log2_fintype P f,
   zeroOne_le_softmaxCE_div_log2_tight⟩

end SurrogateCalibrationBridge

/-! ## Section 5: White-Box Certified Adversarial Perturbation Robustness Brackets (`ℓ_2` / `ℓ_∞`) -/

section AdversarialRobustnessBridge

/-- **Bridge Theorem 5A (White-Box Certified `ℓ_2` / `ℓ_∞` Adversarial Robustness Bracket for Task 1):**
for every `p ≥ 2`, every permutation `π : Equiv.Perm (ZMod p)`, and every input `(a, b)`:
1. Certified `ℓ_2` radius `1 / (50 * √p)`: zero adversarial error throughout the ball;
2. Certified `ℓ_∞` radius `1 / (50 * p)`: zero adversarial error throughout the cube;
3. Attack witness at `ℓ_2` distance `√2` (`ℓ_∞` distance `≤ 1`): 100% adversarial error,
   establishing an open-gap certified robustness bracket `[1 / (50 * √p), √2]` in `ℓ_2`
   (leaving an `O(√p)` gap between the certified radius and the `√2` attack) and
   `[1 / (50 * p), 1]` in `ℓ_∞`. -/
theorem bridge_adversarial_robustness_cert_task1
    {p : ℕ} [NeZero p] (hp : 2 ≤ p)
    (π : Equiv.Perm (ZMod p)) (a b : ZMod p) :
    (∀ δ_a δ_b : ZMod p → ℝ,
      l2NormVec δ_a ≤ 1 / (50 * Real.sqrt (p : ℝ)) →
      l2NormVec δ_b ≤ 1 / (50 * Real.sqrt (p : ℝ)) →
      strictZeroOneLoss
        (quadLogitsVec (fourierQuadMLP π)
          (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i))
        (relabelTarget π (a, b)) = 0) ∧
    (∀ δ_a δ_b : ZMod p → ℝ,
      (∀ i : ZMod p, |δ_a i| ≤ 1 / (50 * (p : ℝ))) →
      (∀ i : ZMod p, |δ_b i| ≤ 1 / (50 * (p : ℝ))) →
      strictZeroOneLoss
        (quadLogitsVec (fourierQuadMLP π)
          (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i))
        (relabelTarget π (a, b)) = 0) ∧
    (∃ δ_a δ_b : ZMod p → ℝ,
      l2NormVec δ_a = Real.sqrt 2 ∧ l2NormVec δ_b = 0 ∧
      (∀ i : ZMod p, |δ_a i| ≤ 1 ∧ |δ_b i| ≤ 1) ∧
      strictZeroOneLoss
        (quadLogitsVec (fourierQuadMLP π)
          (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i))
        (relabelTarget π (a, b)) = 1) := by
  refine ⟨fun δ_a δ_b hδa hδb =>
      (fourier_circuit_certified_robust_radius_task1 π a b δ_a δ_b hδa hδb).2,
    fun δ_a δ_b hδa hδb =>
      fourier_circuit_certified_robust_linf_task1 π a b δ_a δ_b hδa hδb, ?_⟩
  have hclean : ∀ a' b' : ZMod p,
      strictZeroOneLoss (quadLogitsVec (fourierQuadMLP π) (oneHot a') (oneHot b'))
        (relabelTarget π (a', b')) = 0 := by
    intro a' b'
    have h0 : l2NormVec (fun _ : ZMod p => (0 : ℝ)) ≤ 1 / (50 * Real.sqrt (p : ℝ)) := by
      unfold l2NormVec l2NormSqVec
      simp only [zero_pow two_ne_zero, Finset.sum_const_zero, Real.sqrt_zero]
      positivity
    simpa only [add_zero] using
      (fourier_circuit_certified_robust_radius_task1 π a' b' (fun _ => 0) (fun _ => 0) h0 h0).2
  exact adversarial_attack_succeeds_at_distance_sqrt2_task1 hp π
    (quadLogitsVec (fourierQuadMLP π)) hclean a b

/-- **Bridge Theorem 5B (White-Box Certified `ℓ_2` / `ℓ_∞` Adversarial Robustness Bracket for Task 2):**
for every `2 ≤ q ≤ p`, every `(π_in, π_out)`, and every input `(a, b)`:
1. Certified `ℓ_2` radius `1 / (50 * (p / q + 1) * √p)`: zero adversarial error throughout the ball;
2. Certified `ℓ_∞` radius `1 / (50 * (p / q + 1) * p)`: zero adversarial error throughout the cube;
3. Attack witness at `ℓ_2` distance `√2` (`ℓ_∞` distance `≤ 1`): 100% adversarial error,
   establishing an open-gap certified robustness bracket `[1 / (50 * (p / q + 1) * √p), √2]` in `ℓ_2`
   (leaving an `O(p^{3/2} / q)` gap between the certified radius and the `√2` attack) and
   `[1 / (50 * (p / q + 1) * p), 1]` in `ℓ_∞`. -/
theorem bridge_adversarial_robustness_cert_task2
    {p q : ℕ} [NeZero p] [NeZero q] (hq : 2 ≤ q) (hqp : q ≤ p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) (a b : ZMod p) :
    (∀ δ_a δ_b : ZMod p → ℝ,
      l2NormVec δ_a ≤ 1 / (50 * ((p / q + 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ)) →
      l2NormVec δ_b ≤ 1 / (50 * ((p / q + 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ)) →
      strictZeroOneLoss
        (foldModHead p q π_in π_out
          (quadLogitsVec (fourierQuadMLP π_in)
            (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i)))
        (relabelFoldTarget p q π_in π_out (a, b)) = 0) ∧
    (∀ δ_a δ_b : ZMod p → ℝ,
      (∀ i : ZMod p, |δ_a i| ≤ 1 / (50 * ((p / q + 1 : ℕ) : ℝ) * (p : ℝ))) →
      (∀ i : ZMod p, |δ_b i| ≤ 1 / (50 * ((p / q + 1 : ℕ) : ℝ) * (p : ℝ))) →
      strictZeroOneLoss
        (foldModHead p q π_in π_out
          (quadLogitsVec (fourierQuadMLP π_in)
            (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i)))
        (relabelFoldTarget p q π_in π_out (a, b)) = 0) ∧
    (∃ δ_a δ_b : ZMod p → ℝ,
      l2NormVec δ_a = Real.sqrt 2 ∧ l2NormVec δ_b = 0 ∧
      (∀ i : ZMod p, |δ_a i| ≤ 1 ∧ |δ_b i| ≤ 1) ∧
      strictZeroOneLoss
        (foldModHead p q π_in π_out
          (quadLogitsVec (fourierQuadMLP π_in)
            (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i)))
        (relabelFoldTarget p q π_in π_out (a, b)) = 1) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have hF_pos : (0 : ℝ) < ((p / q + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hl2_of_linf : ∀ δ : ZMod p → ℝ,
      (∀ i : ZMod p, |δ i| ≤ 1 / (50 * ((p / q + 1 : ℕ) : ℝ) * (p : ℝ))) →
      l2NormVec δ ≤ 1 / (50 * ((p / q + 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ)) := by
    intro δ hδ
    unfold l2NormVec l2NormSqVec
    have hsq : ∑ i : ZMod p, (δ i) ^ 2 ≤
        (1 / (50 * ((p / q + 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ))) ^ 2 := by
      calc ∑ i : ZMod p, (δ i) ^ 2
          ≤ ∑ _i : ZMod p, (1 / (50 * ((p / q + 1 : ℕ) : ℝ) * (p : ℝ))) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [← sq_abs (δ i)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hδ i) 2
        _ = (p : ℝ) * (1 / (50 * ((p / q + 1 : ℕ) : ℝ) * (p : ℝ))) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        _ = (1 / (50 * ((p / q + 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ))) ^ 2 := by
            simp only [div_pow, one_pow, mul_pow, Real.sq_sqrt hp_pos.le]
            field_simp [ne_of_gt hp_pos, ne_of_gt hF_pos]
    calc Real.sqrt (∑ i : ZMod p, (δ i) ^ 2)
        ≤ Real.sqrt ((1 / (50 * ((p / q + 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ))) ^ 2) :=
          Real.sqrt_le_sqrt hsq
      _ = 1 / (50 * ((p / q + 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ)) := Real.sqrt_sq (by positivity)
  refine ⟨fun δ_a δ_b hδa hδb =>
      (fourier_circuit_certified_robust_radius_task2 π_in π_out a b δ_a δ_b hδa hδb).2,
    fun δ_a δ_b hδa hδb =>
      (fourier_circuit_certified_robust_radius_task2 π_in π_out a b δ_a δ_b
        (hl2_of_linf δ_a hδa) (hl2_of_linf δ_b hδb)).2, ?_⟩
  let g : (ZMod p → ℝ) → (ZMod p → ℝ) → (ZMod q → ℝ) :=
    fun x y => foldModHead p q π_in π_out (quadLogitsVec (fourierQuadMLP π_in) x y)
  have hclean : ∀ a' b' : ZMod p,
      strictZeroOneLoss (g (oneHot a') (oneHot b'))
        (relabelFoldTarget p q π_in π_out (a', b')) = 0 := by
    intro a' b'
    have h0 : l2NormVec (fun _ : ZMod p => (0 : ℝ)) ≤
        1 / (50 * ((p / q + 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ)) := by
      unfold l2NormVec l2NormSqVec
      simp only [zero_pow two_ne_zero, Finset.sum_const_zero, Real.sqrt_zero]
      positivity
    simpa only [g, add_zero] using
      (fourier_circuit_certified_robust_radius_task2 π_in π_out a' b'
        (fun _ => 0) (fun _ => 0) h0 h0).2
  exact adversarial_attack_succeeds_at_distance_sqrt2_task2 hq hqp π_in π_out g hclean a b

end AdversarialRobustnessBridge

/-! ## Section 6: Exact Premise-Matched Bridge Non-Vacuity Witnesses -/

section BridgeExactWitnesses

private lemma isProbabilityMeasure_convexMix {Z : Type*} [MeasurableSpace Z]
    (ρ ρ₀ : Measure Z) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ₀]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    IsProbabilityMeasure (ENNReal.ofReal (1 - α) • ρ + ENNReal.ofReal α • ρ₀) := by
  refine ⟨?_⟩
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hα1) hα0]
  norm_num

private lemma tvDist_convexMix_le {Z : Type*} [MeasurableSpace Z]
    (ρ ρ₀ : Measure Z) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ₀]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    Probability.tvDist ρ (ENNReal.ofReal (1 - α) • ρ + ENNReal.ofReal α • ρ₀) ≤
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

private lemma dataLaw_det_singleton {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (P : Measure X) [SFinite P] (f : X → Y) (hf : Measurable f) (x₀ : X) (y₀ : Y) :
    dataLaw P (Kernel.deterministic f hf) {(x₀, y₀)} =
      if y₀ = f x₀ then P {x₀} else 0 := by
  unfold dataLaw
  rw [Measure.compProd_apply (measurableSet_singleton (x₀, y₀))]
  have hfn :
      (fun x : X => Kernel.deterministic f hf x (Prod.mk x ⁻¹' {(x₀, y₀)})) =
        Set.indicator {x₀} (fun _ => if y₀ = f x₀ then (1 : ℝ≥0∞) else 0) := by
    funext x
    by_cases hx : x = x₀
    · subst hx
      have hpre : Prod.mk x ⁻¹' {(x, y₀)} = {y₀} := by
        ext y
        simp
      rw [hpre, Set.indicator_of_mem (Set.mem_singleton x),
        Kernel.deterministic_apply' hf x (measurableSet_singleton y₀)]
      simp only [Set.indicator_apply, Set.mem_singleton_iff, eq_comm]
    · have hpre : Prod.mk x ⁻¹' {(x₀, y₀)} = ∅ := by
        ext y
        simp [hx]
      rw [hpre, Set.indicator_of_notMem (by simpa using hx)]
      simp
  rw [hfn, lintegral_indicator (measurableSet_singleton x₀), lintegral_const,
    Measure.restrict_apply_univ]
  split_ifs <;> simp

private lemma tvDist_convexMix_pos_of_singleton {Z : Type*} [MeasurableSpace Z]
    [MeasurableSingletonClass Z]
    (ρ ρ₀ : Measure Z) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ₀]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {z₀ : Z}
    (hρ_pos : 0 < (ρ {z₀}).toReal) (hρ₀_zero : ρ₀ {z₀} = 0) :
    0 < Probability.tvDist ρ (ENNReal.ofReal (1 - α) • ρ + ENNReal.ofReal α • ρ₀) := by
  have hμ_ne : ENNReal.ofReal (1 - α) * ρ {z₀} ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ρ {z₀})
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
  have hle := Probability.abs_measure_real_sub_le_tvDist ρ
    (ENNReal.ofReal (1 - α) • ρ + ENNReal.ofReal α • ρ₀) (measurableSet_singleton z₀)
  rw [hdiff] at hle
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (mul_pos hα0 hρ_pos)) hle

private lemma uniformOn_zmod5_prod_singleton (x₀ : ZMod 5 × ZMod 5) :
    (uniformOn (Set.univ : Set (ZMod 5 × ZMod 5))) {x₀} = (25 : ℝ≥0∞)⁻¹ := by
  rw [uniformOn_univ, Measure.count_singleton, Fintype.card_prod, ZMod.card]
  norm_num

/-- **Exact Premise-Matched Witness for `bridge_trained_learner_near_region_transfer`:**
explicitly constructs a finite IID `Setting` on `ZMod 5 × ZMod 5 → ZMod 5` with `n = 2`,
perturbed target `f = Function.update (relabelTarget 1) (0, 0) 1` at exact distance
`taskDist = 1 / 25 ≤ 1 / 4` from `T = {relabelTarget 1}` (so `s ∈ Near (1 / 4) T` while
`s ∉ TaskIn T`), and a genuinely non-constant `(1 / 4)`-`UniformLossStable` closed-form
empirical ridge learner `A` satisfying `E[risk_g(A S)] ≤ 3 / 5` on `T`, directly invoking
`bridge_trained_learner_near_region_transfer` to certify the non-trivial bound
`E[s.risk(A S)] ≤ 3 / 5 + (1 + 2 * (1 / 4)) * (1 / 4) = 39 / 40 < 1`. -/
theorem witness_bridge_trained_near_region :
    ∃ (s : Setting (ZMod 5 × ZMod 5) (ZMod 5) ℝ ℝ PUnit 2)
      (T : Set (ZMod 5 × ZMod 5 → ZMod 5))
      (A : (Fin 2 → (ZMod 5 × ZMod 5) × ZMod 5) → ℝ),
      IsProbabilityMeasure s.population ∧
      Sampling.IID s.law s.sampling ∧
      s ∈ (Near (ENNReal.ofReal (1 / 4 : ℝ)) T :
            Region (ZMod 5 × ZMod 5) (ZMod 5) ℝ ℝ PUnit 2) ∧
      s ∉ (TaskIn T : Region (ZMod 5 × ZMod 5) (ZMod 5) ℝ ℝ PUnit 2) ∧
      UniformLossStable A s.pointLoss (1 / 4 : ℝ) ∧
      (∀ g ∈ T,
        ∫ S, StatLean.StatisticalLearning.risk
            (dataLaw s.population (Kernel.deterministic g (measurable_of_countable g)))
            s.pointLoss (A S)
          ∂(StatLean.StatisticalLearning.sampleLaw
            (dataLaw s.population (Kernel.deterministic g (measurable_of_countable g))) 2) ≤
          (3 / 5 : ℝ)) ∧
      (∫ S, s.risk (A S) ∂s.sampling ≤
        (3 / 5 : ℝ) + ((1 : ℝ) + (2 : ℝ) * (1 / 4 : ℝ)) * (ENNReal.ofReal (1 / 4 : ℝ)).toReal) := by
  let P : Measure (ZMod 5 × ZMod 5) := uniformOn (Set.univ : Set (ZMod 5 × ZMod 5))
  have hP : IsProbabilityMeasure P :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) ⟨((0 : ZMod 5), (0 : ZMod 5)), Set.mem_univ _⟩
  let g₀ : ZMod 5 × ZMod 5 → ZMod 5 := relabelTarget (p := 5) 1
  let f : ZMod 5 × ZMod 5 → ZMod 5 := Function.update g₀ ((0 : ZMod 5), (0 : ZMod 5)) (1 : ZMod 5)
  let T : Set (ZMod 5 × ZMod 5 → ZMod 5) := {g₀}
  let s : Setting (ZMod 5 × ZMod 5) (ZMod 5) ℝ ℝ PUnit 2 :=
    { population := P
      task := Kernel.deterministic f (measurable_of_countable f)
      sampling := StatLean.StatisticalLearning.sampleLaw
        (dataLaw P (Kernel.deterministic f (measurable_of_countable f))) 2
      model := fun θ _ => θ
      algorithm :=
        { init := Measure.dirac PUnit.unit
          step := fun _ _ _ => Measure.dirac PUnit.unit
          params := fun _ => 0 }
      loss := fun o y => min |o - (if y = (0 : ZMod 5) then (1 : ℝ) else 0)| 1 }
  let A : (Fin 2 → (ZMod 5 × ZMod 5) × ZMod 5) → ℝ := fun S =>
    (∑ i : Fin 2, if (S i).2 = (0 : ZMod 5) then (1 : ℝ) else 0) / (4 : ℝ)
  have hs_pop : IsProbabilityMeasure s.population := hP
  have hiid : Sampling.IID s.law s.sampling := rfl
  have hnear : s ∈ (Near (ENNReal.ofReal (1 / 4 : ℝ)) T :
      Region (ZMod 5 × ZMod 5) (ZMod 5) ℝ ℝ PUnit 2) := by
    refine ⟨f, fun x => Kernel.deterministic_apply (measurable_of_countable f) x, ?_⟩
    have hset : {x : ZMod 5 × ZMod 5 | f x ≠ g₀ x} = {((0 : ZMod 5), (0 : ZMod 5))} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, f]
      by_cases hx : x = ((0 : ZMod 5), (0 : ZMod 5))
      · subst hx
        simp only [Function.update_self, g₀, relabelTarget_one, add_zero]
        decide
      · simp [hx]
    have hdist : distToSet P f T ≤ ENNReal.ofReal (1 / 4 : ℝ) := by
      calc distToSet P f T
          ≤ taskDist P f g₀ := distToSet_le (Set.mem_singleton g₀)
        _ = P {((0 : ZMod 5), (0 : ZMod 5))} := by
            unfold taskDist
            rw [hset]
        _ = (25 : ℝ≥0∞)⁻¹ := uniformOn_zmod5_prod_singleton ((0 : ZMod 5), (0 : ZMod 5))
        _ = ENNReal.ofReal (1 / 25 : ℝ) := by
            rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 25)]
            norm_num
        _ ≤ ENNReal.ofReal (1 / 4 : ℝ) := ENNReal.ofReal_le_ofReal (by norm_num)
    exact hdist
  have hnot_in : s ∉ (TaskIn T : Region (ZMod 5 × ZMod 5) (ZMod 5) ℝ ℝ PUnit 2) := by
    rintro ⟨g, hgT, hdet⟩
    have hgeq : g = g₀ := Set.mem_singleton_iff.mp hgT
    subst hgeq
    have h0 := hdet ((0 : ZMod 5), (0 : ZMod 5))
    have h1 : s.task ((0 : ZMod 5), (0 : ZMod 5)) = Measure.dirac (1 : ZMod 5) := by
      change Kernel.deterministic f (measurable_of_countable f) ((0 : ZMod 5), (0 : ZMod 5)) = _
      rw [Kernel.deterministic_apply]
      simp [f]
    have h2 : Measure.dirac (1 : ZMod 5) = Measure.dirac (0 : ZMod 5) := by
      have hg0 : g₀ ((0 : ZMod 5), (0 : ZMod 5)) = (0 : ZMod 5) := by
        simp [g₀, relabelTarget_one]
      rw [← h1, h0, hg0]
    have hmass := congrArg (fun μ : Measure (ZMod 5) => μ {(1 : ZMod 5)}) h2
    simp only [Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_apply,
      Set.mem_singleton_iff, Pi.one_apply, ↓reduceIte] at hmass
    have hne : (0 : ZMod 5) ≠ (1 : ZMod 5) := by decide
    simp [hne] at hmass
  have hbound : ∀ θ z, 0 ≤ s.pointLoss θ z ∧ s.pointLoss θ z ≤ (1 : ℝ) := by
    intro θ z
    change 0 ≤ min |θ - (if z.2 = (0 : ZMod 5) then (1 : ℝ) else 0)| 1 ∧
      min |θ - (if z.2 = (0 : ZMod 5) then (1 : ℝ) else 0)| 1 ≤ 1
    exact ⟨le_min (abs_nonneg _) zero_le_one, min_le_right _ _⟩
  have hstab : UniformLossStable A s.pointLoss (1 / 4 : ℝ) := by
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
    have h1 : |s.pointLoss (A S) z - s.pointLoss (A (Function.update S i z')) z| ≤
        |A S - A (Function.update S i z')| := by
      calc |s.pointLoss (A S) z - s.pointLoss (A (Function.update S i z')) z|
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
  have hT : ∀ g ∈ T,
      ∫ S, StatLean.StatisticalLearning.risk
          (dataLaw s.population (Kernel.deterministic g (measurable_of_countable g)))
          s.pointLoss (A S)
        ∂(StatLean.StatisticalLearning.sampleLaw
          (dataLaw s.population (Kernel.deterministic g (measurable_of_countable g))) 2) ≤
        (3 / 5 : ℝ) := by
    intro g hgT
    have hgeq : g = g₀ := Set.mem_singleton_iff.mp hgT
    subst hgeq
    let μg := dataLaw P (Kernel.deterministic g₀ (measurable_of_countable g₀))
    have hμg_prob : IsProbabilityMeasure μg := by
      unfold μg dataLaw
      infer_instance
    have hsamp_prob : IsProbabilityMeasure (StatLean.StatisticalLearning.sampleLaw μg 2) := by
      unfold StatLean.StatisticalLearning.sampleLaw
      infer_instance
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
              ≤ ∑ _i : Fin 2, (1 : ℝ) := by
                refine Finset.sum_le_sum fun i _ => ?_
                split_ifs <;> norm_num
            _ = 2 := by simp
        linarith
    have hrisk_le : ∀ S : Fin 2 → (ZMod 5 × ZMod 5) × ZMod 5,
        StatLean.StatisticalLearning.risk μg s.pointLoss (A S) ≤ (3 / 5 : ℝ) := by
      intro S
      have hAB := hA_bounds S
      unfold StatLean.StatisticalLearning.risk
      have hcomp :
          ∫ z, s.pointLoss (A S) z ∂μg = ∫ x, s.pointLoss (A S) (x, g₀ x) ∂P := by
        unfold μg dataLaw
        rw [Measure.integral_compProd (Integrable.of_finite)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        rw [Kernel.deterministic_apply, integral_dirac]
      rw [hcomp]
      have hpt_le : ∀ x : ZMod 5 × ZMod 5,
          s.pointLoss (A S) (x, g₀ x) ≤ if g₀ x = (0 : ZMod 5) then (1 : ℝ) else (1 / 2 : ℝ) := by
        intro x
        change min |A S - (if g₀ x = (0 : ZMod 5) then (1 : ℝ) else 0)| 1 ≤ _
        by_cases hgx : g₀ x = (0 : ZMod 5)
        · simp only [hgx, ↓reduceIte]
          exact min_le_right _ _
        · simp only [hgx, ↓reduceIte, sub_zero]
          exact (min_le_left _ _).trans (by rw [abs_of_nonneg hAB.1]; exact hAB.2)
      have hint_le :
          ∫ x, s.pointLoss (A S) (x, g₀ x) ∂P ≤
            ∫ x, (if g₀ x = (0 : ZMod 5) then (1 : ℝ) else (1 / 2 : ℝ)) ∂P :=
        integral_mono Integrable.of_finite Integrable.of_finite hpt_le
      have hint_val :
          ∫ x, (if g₀ x = (0 : ZMod 5) then (1 : ℝ) else (1 / 2 : ℝ)) ∂P = (3 / 5 : ℝ) := by
        rw [integral_fintype Integrable.of_finite]
        have hP_real : ∀ x : ZMod 5 × ZMod 5, P.real {x} = (1 / 25 : ℝ) := by
          intro x
          rw [Measure.real, uniformOn_zmod5_prod_singleton x, ENNReal.toReal_inv]
          norm_num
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
                simp only [g₀, relabelTarget_one]
                constructor
                · intro h; exact eq_neg_of_add_eq_zero_right h
                · intro h; rw [h, add_neg_cancel]
              by_cases hb : b = -a
              · have hga : g₀ (a, b) = (0 : ZMod 5) := hiff.mpr hb
                rw [hga, hb]
                simp only [↓reduceIte]
                norm_num
              · have hga : g₀ (a, b) ≠ (0 : ZMod 5) := mt hiff.mp hb
                simp only [hga, hb, ↓reduceIte]
                norm_num
            simp_rw [hpt]
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
            simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, ZMod.card,
              nsmul_eq_mul]
            norm_num
          simp_rw [hrow, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
          norm_num
        rw [hsum15]
        norm_num
      linarith
    calc ∫ S, StatLean.StatisticalLearning.risk μg s.pointLoss (A S)
            ∂(StatLean.StatisticalLearning.sampleLaw μg 2)
        ≤ ∫ _S, (3 / 5 : ℝ) ∂(StatLean.StatisticalLearning.sampleLaw μg 2) :=
          integral_mono Integrable.of_finite (integrable_const _) hrisk_le
      _ = (3 / 5 : ℝ) := by
          simp [integral_const]
  have htr := bridge_trained_learner_near_region_transfer s hiid ENNReal.ofReal_ne_top hnear
    A hbound hstab (by norm_num : (0 : ℝ) ≤ 1 / 4) hT
  exact ⟨s, T, A, hs_pop, hiid, hnear, hnot_in, hstab, hT, htr⟩

/-- **Exact Premise-Matched Witness for `bridge_fourier_ridge_n_independent_transfer_task1`:**
explicitly constructs `p = 5` (`Nat.Prime 5`), `n = 2`, `wd = 1`, `π = 1`, and two distinct
probability laws `ρ` (the exact Task-1 data law for `π = 1`) and `ρ'` (a `(1/4)`-contaminated
mixture with `π' = Equiv.swap 0 1`) on `(ZMod 5 × ZMod 5) × ZMod 5` satisfying
`0 < tvDist ρ ρ' ≤ ENNReal.ofReal (1 / 4)`, directly invoking
`bridge_fourier_ridge_n_independent_transfer_task1`. -/
theorem witness_bridge_fourier_ridge_transfer_task1 :
    ∃ (π : Equiv.Perm (ZMod 5))
      (ρ ρ' : Measure ((ZMod 5 × ZMod 5) × ZMod 5)),
      Nat.Prime 5 ∧
      IsProbabilityMeasure ρ ∧
      IsProbabilityMeasure ρ' ∧
      0 < Probability.tvDist ρ ρ' ∧
      Probability.tvDist ρ ρ' ≤ ENNReal.ofReal (1 / 4 : ℝ) ∧
      |∫ S', StatLean.StatisticalLearning.risk ρ'
            (ridgeSqLoss (fourierFeatureMap π) oneHotLabelEnc)
            (empRidgeMinimizer (Nat.le_succ 1) (fourierFeatureMap π) oneHotLabelEnc zero_lt_one S')
          ∂(StatLean.StatisticalLearning.sampleLaw ρ' 2) -
        ∫ S, StatLean.StatisticalLearning.risk ρ
            (ridgeSqLoss (fourierFeatureMap π) oneHotLabelEnc)
            (empRidgeMinimizer (Nat.le_succ 1) (fourierFeatureMap π) oneHotLabelEnc zero_lt_one S)
          ∂(StatLean.StatisticalLearning.sampleLaw ρ 2)| ≤
        ((1 + Real.sqrt (5 : ℝ) / Real.sqrt (1 : ℝ)) ^ 2 / 2 +
          (2 * (5 : ℝ) * (1 + Real.sqrt (5 : ℝ) / Real.sqrt (1 : ℝ)) ^ 2) / (1 : ℝ)) *
          (1 / 4 : ℝ) := by
  have hp5 : Nat.Prime 5 := by decide
  let P : Measure (ZMod 5 × ZMod 5) := uniformOn (Set.univ : Set (ZMod 5 × ZMod 5))
  have hP : IsProbabilityMeasure P :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) ⟨((0 : ZMod 5), (0 : ZMod 5)), Set.mem_univ _⟩
  let π : Equiv.Perm (ZMod 5) := 1
  let π' : Equiv.Perm (ZMod 5) := Equiv.swap (0 : ZMod 5) (1 : ZMod 5)
  let ρ : Measure ((ZMod 5 × ZMod 5) × ZMod 5) := dataLaw P (relabelTask (p := 5) π)
  let ρ₀ : Measure ((ZMod 5 × ZMod 5) × ZMod 5) := dataLaw P (relabelTask (p := 5) π')
  let ρ' : Measure ((ZMod 5 × ZMod 5) × ZMod 5) :=
    ENNReal.ofReal (1 - (1 / 4 : ℝ)) • ρ + ENNReal.ofReal (1 / 4 : ℝ) • ρ₀
  have hρ : IsProbabilityMeasure ρ := by
    unfold ρ dataLaw
    infer_instance
  have hρ₀ : IsProbabilityMeasure ρ₀ := by
    unfold ρ₀ dataLaw
    infer_instance
  have hρ' : IsProbabilityMeasure ρ' :=
    isProbabilityMeasure_convexMix ρ ρ₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have htv_le : Probability.tvDist ρ ρ' ≤ ENNReal.ofReal (1 / 4 : ℝ) :=
    tvDist_convexMix_le ρ ρ₀ (by norm_num) (by norm_num)
  have htv_toReal : (Probability.tvDist ρ ρ').toReal ≤ (1 / 4 : ℝ) := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top htv_le
    rwa [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4)] at h1
  have hρ_pt : 0 < (ρ {(((0 : ZMod 5), (0 : ZMod 5)), (0 : ZMod 5))}).toReal := by
    have heq : ρ {(((0 : ZMod 5), (0 : ZMod 5)), (0 : ZMod 5))} = (25 : ℝ≥0∞)⁻¹ := by
      unfold ρ relabelTask
      rw [dataLaw_det_singleton]
      have hval : relabelTarget π ((0 : ZMod 5), (0 : ZMod 5)) = (0 : ZMod 5) := by
        simp [π, relabelTarget_one]
      rw [hval]
      simp only [↓reduceIte]
      exact uniformOn_zmod5_prod_singleton ((0 : ZMod 5), (0 : ZMod 5))
    rw [heq, ENNReal.toReal_inv]
    norm_num
  have hρ₀_pt : ρ₀ {(((0 : ZMod 5), (0 : ZMod 5)), (0 : ZMod 5))} = 0 := by
    unfold ρ₀ relabelTask
    rw [dataLaw_det_singleton]
    have hval : (0 : ZMod 5) ≠ relabelTarget π' ((0 : ZMod 5), (0 : ZMod 5)) := by
      change (0 : ZMod 5) ≠ π' (π'.symm 0 + π'.symm 0)
      dsimp only [π']
      decide
    split_ifs with h
    · exact absurd h hval
    · rfl
  have htv_pos : 0 < Probability.tvDist ρ ρ' :=
    tvDist_convexMix_pos_of_singleton ρ ρ₀ (by norm_num) (by norm_num) hρ_pt hρ₀_pt
  have htr := bridge_fourier_ridge_n_independent_transfer_task1 (p := 5) (n := 2)
    (Nat.le_succ 1) π ρ ρ' (wd := (1 : ℝ)) (ε := (1 / 4 : ℝ)) zero_lt_one htv_toReal
  exact ⟨π, ρ, ρ', hp5, hρ, hρ', htv_pos, htv_le, htr⟩

/-- **Exact Premise-Matched Witness for `bridge_fourier_ridge_n_independent_transfer_task2`:**
explicitly constructs `p = 5, q = 2` (`Nat.Prime 5`, `Nat.Prime 2`, `2 < 5`), `n = 2`, `wd = 1`,
`π_in = 1`, and two distinct probability laws `ρ` (the exact Task-2 data law for `(1, 1)`) and
`ρ'` (a `(1/4)`-contaminated mixture with output-flipped Task-2 data law `(1, Equiv.swap 0 1)`)
on `(ZMod 5 × ZMod 5) × ZMod 2` satisfying `0 < tvDist ρ ρ' ≤ ENNReal.ofReal (1 / 4)`, directly
invoking `bridge_fourier_ridge_n_independent_transfer_task2`. -/
theorem witness_bridge_fourier_ridge_transfer_task2 :
    ∃ (π_in : Equiv.Perm (ZMod 5))
      (ρ ρ' : Measure ((ZMod 5 × ZMod 5) × ZMod 2)),
      Nat.Prime 5 ∧
      Nat.Prime 2 ∧
      (2 : ℕ) < 5 ∧
      IsProbabilityMeasure ρ ∧
      IsProbabilityMeasure ρ' ∧
      0 < Probability.tvDist ρ ρ' ∧
      Probability.tvDist ρ ρ' ≤ ENNReal.ofReal (1 / 4 : ℝ) ∧
      |∫ S', StatLean.StatisticalLearning.risk ρ'
            (ridgeSqLoss (fourierFeatureMap π_in) oneHotLabelEnc)
            (empRidgeMinimizer (Nat.le_succ 1) (fourierFeatureMap π_in) oneHotLabelEnc zero_lt_one S')
          ∂(StatLean.StatisticalLearning.sampleLaw ρ' 2) -
        ∫ S, StatLean.StatisticalLearning.risk ρ
            (ridgeSqLoss (fourierFeatureMap π_in) oneHotLabelEnc)
            (empRidgeMinimizer (Nat.le_succ 1) (fourierFeatureMap π_in) oneHotLabelEnc zero_lt_one S)
          ∂(StatLean.StatisticalLearning.sampleLaw ρ 2)| ≤
        ((1 + Real.sqrt (5 : ℝ) / Real.sqrt (1 : ℝ)) ^ 2 / 2 +
          (2 * (5 : ℝ) * (1 + Real.sqrt (5 : ℝ) / Real.sqrt (1 : ℝ)) ^ 2) / (1 : ℝ)) *
          (1 / 4 : ℝ) := by
  have hp5 : Nat.Prime 5 := by decide
  have hq2 : Nat.Prime 2 := by decide
  have h2lt5 : (2 : ℕ) < 5 := by decide
  let P : Measure (ZMod 5 × ZMod 5) := uniformOn (Set.univ : Set (ZMod 5 × ZMod 5))
  have hP : IsProbabilityMeasure P :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) ⟨((0 : ZMod 5), (0 : ZMod 5)), Set.mem_univ _⟩
  let π_in : Equiv.Perm (ZMod 5) := 1
  let ρ : Measure ((ZMod 5 × ZMod 5) × ZMod 2) :=
    dataLaw P (relabelFoldedTask (p := 5) (q := 2) π_in 1)
  let ρ₀ : Measure ((ZMod 5 × ZMod 5) × ZMod 2) :=
    dataLaw P (relabelFoldedTask (p := 5) (q := 2) π_in (Equiv.swap (0 : ZMod 2) (1 : ZMod 2)))
  let ρ' : Measure ((ZMod 5 × ZMod 5) × ZMod 2) :=
    ENNReal.ofReal (1 - (1 / 4 : ℝ)) • ρ + ENNReal.ofReal (1 / 4 : ℝ) • ρ₀
  have hρ : IsProbabilityMeasure ρ := by
    unfold ρ dataLaw
    infer_instance
  have hρ₀ : IsProbabilityMeasure ρ₀ := by
    unfold ρ₀ dataLaw
    infer_instance
  have hρ' : IsProbabilityMeasure ρ' :=
    isProbabilityMeasure_convexMix ρ ρ₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have htv_le : Probability.tvDist ρ ρ' ≤ ENNReal.ofReal (1 / 4 : ℝ) :=
    tvDist_convexMix_le ρ ρ₀ (by norm_num) (by norm_num)
  have htv_toReal : (Probability.tvDist ρ ρ').toReal ≤ (1 / 4 : ℝ) := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top htv_le
    rwa [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4)] at h1
  have hρ_pt : 0 < (ρ {(((0 : ZMod 5), (0 : ZMod 5)), (0 : ZMod 2))}).toReal := by
    have heq : ρ {(((0 : ZMod 5), (0 : ZMod 5)), (0 : ZMod 2))} = (25 : ℝ≥0∞)⁻¹ := by
      unfold ρ relabelFoldedTask
      rw [dataLaw_det_singleton]
      have hval : relabelFoldedTarget (p := 5) (q := 2) π_in 1 ((0 : ZMod 5), (0 : ZMod 5)) =
          (0 : ZMod 2) := by
        simp only [π_in, relabelFoldedTarget, foldedModAdd, Instances.FoldedModularAddition.foldMod,
          addMod]
        decide
      rw [hval]
      simp only [↓reduceIte]
      exact uniformOn_zmod5_prod_singleton ((0 : ZMod 5), (0 : ZMod 5))
    rw [heq, ENNReal.toReal_inv]
    norm_num
  have hρ₀_pt : ρ₀ {(((0 : ZMod 5), (0 : ZMod 5)), (0 : ZMod 2))} = 0 := by
    unfold ρ₀ relabelFoldedTask
    rw [dataLaw_det_singleton]
    have hval : (0 : ZMod 2) ≠
        relabelFoldedTarget (p := 5) (q := 2) π_in (Equiv.swap (0 : ZMod 2) (1 : ZMod 2))
          ((0 : ZMod 5), (0 : ZMod 5)) := by
      simp only [π_in, relabelFoldedTarget, foldedModAdd, Instances.FoldedModularAddition.foldMod,
        addMod]
      decide
    split_ifs with h
    · exact absurd h hval
    · rfl
  have htv_pos : 0 < Probability.tvDist ρ ρ' :=
    tvDist_convexMix_pos_of_singleton ρ ρ₀ (by norm_num) (by norm_num) hρ_pt hρ₀_pt
  have htr := bridge_fourier_ridge_n_independent_transfer_task2 (p := 5) (q := 2) (n := 2)
    (Nat.le_succ 1) π_in ρ ρ' (wd := (1 : ℝ)) (ε := (1 / 4 : ℝ)) zero_lt_one htv_toReal
  exact ⟨π_in, ρ, ρ', hp5, hq2, h2lt5, hρ, hρ', htv_pos, htv_le, htr⟩

end BridgeExactWitnesses

end OpenTheory.Bridge.Generative.TrainedTransferBridge
