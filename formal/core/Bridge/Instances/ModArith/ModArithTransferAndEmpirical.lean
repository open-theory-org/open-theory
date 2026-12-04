import Assumptions.Basic
import Assumptions.Near
import Assumptions.Sampling
import Assumptions.Instances.RelabelledModularAddition
import Assumptions.Instances.FoldedModularAddition
import Foundations.Probability.TotalVariation
import Foundations.Probability.Pinsker
import Foundations.Probability.BinomialTail
import Theory.Generative.EmpiricalRidgeAndSpectralGD
import Theory.Generative.CoupledStabilityAndRobustness
import Theory.Instances.ModArith.RelabelledModAddNeural
import Theory.Instances.ModArith.ModArithArchitectures
import Theory.Instances.ModArith.ModArithDynamics
import Theory.Instances.ModArith.ModArithPredictiveDynamics
import Theory.Instances.ModArith.ModArithRobustness
import Bridge.Tester
import Bridge.Transfer
import Bridge.Linearity
import Bridge.Generative.Rules
import Bridge.Generative.TrainedTransferBridge
import Bridge.Generative.EmpiricalBridgeCert
import Bridge.Instances.ModArith.GroupLawTester
import Bridge.Instances.ModArith.FoldedModTester

/-! # Modular-Addition Bridge Transfer, White-Box Checkers & Perturbed Mod-17 Empirical Certificate

Layer-3 Modular Addition Bridge specializations split cleanly from `TrainedTransferBridge`,
`EmpiricalBridgeCert`, and `BridgePropagation`:
1. Computable `Bool` white-box checkers (`checkNatFoldedSampleRatio`, `checkRelabelRowAgreement`,
   `checkRelabelRealizable`, `checkFoldedRealizable`) + soundness theorems + drop-one countermodels.
2. Concrete Task 1 & Task 2 `fourierFeatureMap` `n`-independent ridge `NearTransfer` + witnesses.
3. White-box certified `ℓ₂`/`ℓ_∞` adversarial robustness brackets for Task 1 & Task 2 Fourier models.
4. Concrete Certified Instance A: Perturbed Modular Addition (`p = 17`, `ε_pert ≤ 1/100`) end-to-end
   coupled product-space empirical Bridge certificate (`perturbedModAdd17_end_to_end_cert` &
   `perturbedModAdd17_comm_sharp_end_to_end_cert`).
-/

open MeasureTheory ProbabilityTheory Finset StatLean.StatisticalLearning
open scoped ENNReal NNReal

namespace OpenTheory.Bridge.Instances.ModArith.TransferAndEmpirical

open OpenTheory.Assumptions
open OpenTheory.Probability
open OpenTheory.Generative
open OpenTheory.Generative.EmpiricalRidgeAndSpectralGD
open OpenTheory.Generative.CoupledStabilityAndRobustness
open OpenTheory.Generative.RelabelledModAddNeural
open OpenTheory.Generative.ModArithArchitectures
open OpenTheory.Generative.ModArithDynamics
open OpenTheory.Generative.ModArithPredictiveDynamics
open OpenTheory.Instances.ModArith.Robustness
open OpenTheory.Assumptions.Instances.RelabelledModularAddition
open OpenTheory.Assumptions.Instances.FoldedModularAddition
open OpenTheory.Bridge.Generative.TrainedTransferBridge
open OpenTheory.Bridge.Generative.EmpiricalBridgeCert
open OpenTheory.Bridge.Generative.GroupLawTester
open OpenTheory.Bridge.Generative.FoldedModTester

/-! ## Section 1: Computable White-Box Modular-Addition Checkers -/

/-- Natural-number triple `(pMod, qMod, nSample)` for the folded modular-addition sample-size
threshold check. -/
structure FoldedRatioSpec where
  pMod : ℕ
  qMod : ℕ
  nSample : ℕ
  deriving DecidableEq, Repr


/-- Executable `Bool` checker for the exact integer form of the folded modular-addition sample-size
threshold `(n : ℝ) ≤ (p : ℝ) * (p : ℝ) / (8 * (q : ℝ))`. -/
def checkNatFoldedSampleRatio (spec : FoldedRatioSpec) : Bool :=
  decide (if spec.qMod = 0 then spec.nSample = 0 else 8 * spec.qMod * spec.nSample ≤ spec.pMod * spec.pMod)

/-- Executable `Bool` checker for single-row agreement of two relabelled modular-addition targets
over finite `ZMod p`. -/
def checkRelabelRowAgreement (p : ℕ) [NeZero p]
    (π₁ π₂ : Equiv.Perm (ZMod p)) (a : ZMod p) : Bool :=
  decide (a ≠ π₁ 0) &&
    decide (∀ b : ZMod p, b ≠ π₁ 0 →
      π₁ (π₁.symm a + π₁.symm b) = π₂ (π₂.symm a + π₂.symm b))

/-- Executable `Bool` checker for realizability of a finite labeled sequence by some
relabelled modular-addition target over `ZMod p`. -/
def checkRelabelRealizable (p T : ℕ) [NeZero p]
    (seq : Fin T → (ZMod p × ZMod p) × ZMod p) : Bool :=
  decide (∃ π : Equiv.Perm (ZMod p),
    ∀ t : Fin T, π (π.symm (seq t).1.1 + π.symm (seq t).1.2) = (seq t).2)

/-- Executable `Bool` checker for realizability of a finite labeled sequence by some
folded modular-addition target over `ZMod p × ZMod p → ZMod qMod`. -/
def checkFoldedRealizable (p qMod T : ℕ) [NeZero p] [NeZero qMod]
    (seq : Fin T → (ZMod p × ZMod p) × ZMod qMod) : Bool :=
  decide (∃ (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod qMod)),
    ∀ t : Fin T,
      π_out ((((π_in.symm (seq t).1.1 + π_in.symm (seq t).1.2).val : ℕ) : ZMod qMod)) = (seq t).2)


/-- **Executable white-box finite `ZMod p` row-agreement check**: `checkRelabelRowAgreement`
certifies `a ≠ π₁ 0` and full row agreement across `ZMod p` in finite decidable arithmetic. -/
theorem bridge_whitebox_zmod_row_agreement (p : ℕ) [NeZero p]
    (π₁ π₂ : Equiv.Perm (ZMod p)) (a : ZMod p)
    (hchk : checkRelabelRowAgreement p π₁ π₂ a = true) :
    a ≠ π₁ 0 ∧
      ∀ b : ZMod p, b ≠ π₁ 0 →
        Assumptions.Instances.RelabelledModularAddition.relabelTarget π₁ (a, b) =
          Assumptions.Instances.RelabelledModularAddition.relabelTarget π₂ (a, b) := by
  unfold checkRelabelRowAgreement at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  refine ⟨hchk.1, fun b hb => ?_⟩
  exact hchk.2 b hb

/-- **Executable white-box finite `ZMod p` realizability check**: `checkRelabelRealizable`
decides realizability of a finite trace by `RelabelledModularAddition.hypothesisClass p`. -/
theorem bridge_whitebox_relabel_realizable (p T : ℕ) [NeZero p]
    (seq : Fin T → (ZMod p × ZMod p) × ZMod p)
    (hchk : checkRelabelRealizable p T seq = true) :
    ∃ f ∈ Assumptions.Instances.RelabelledModularAddition.hypothesisClass p,
      ∀ t : Fin T, f (seq t).1 = (seq t).2 := by
  unfold checkRelabelRealizable at hchk
  simp only [decide_eq_true_eq] at hchk
  rcases hchk with ⟨π, hπ⟩
  exact ⟨Assumptions.Instances.RelabelledModularAddition.relabelTarget π, ⟨π, rfl⟩, hπ⟩

/-- **Executable white-box finite folded-mod realizability check**: `checkFoldedRealizable`
decides realizability of a finite trace by `FoldedModularAddition.foldedHypothesisClass p qMod`. -/
theorem bridge_whitebox_folded_realizable (p qMod T : ℕ) [NeZero p] [NeZero qMod]
    (seq : Fin T → (ZMod p × ZMod p) × ZMod qMod)
    (hchk : checkFoldedRealizable p qMod T seq = true) :
    ∃ f ∈ Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass p qMod,
      ∀ t : Fin T, f (seq t).1 = (seq t).2 := by
  unfold checkFoldedRealizable at hchk
  simp only [decide_eq_true_eq] at hchk
  rcases hchk with ⟨π_in, π_out, hπ⟩
  refine ⟨Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget π_in π_out,
    ⟨(π_in, π_out), rfl⟩, fun t => ?_⟩
  exact hπ t


/-- **Executable white-box folded sample-ratio check**: `checkNatFoldedSampleRatio spec`
runs purely in computable `ℕ` arithmetic and is equivalent to
`(spec.nSample : ℝ) ≤ (spec.pMod : ℝ) * (spec.pMod : ℝ) / (8 * (spec.qMod : ℝ))`. -/
theorem bridge_whitebox_nat_folded_sample_ratio (spec : FoldedRatioSpec) :
    checkNatFoldedSampleRatio spec = true ↔
      (spec.nSample : ℝ) ≤ (spec.pMod : ℝ) * (spec.pMod : ℝ) / (8 * (spec.qMod : ℝ)) := by
  unfold checkNatFoldedSampleRatio
  rw [decide_eq_true_eq]
  by_cases hq : spec.qMod = 0
  · simp only [hq, ↓reduceIte, Nat.cast_zero, mul_zero, div_zero]
    constructor
    · intro hn; simp [hn]
    · intro h
      have h0 : (spec.nSample : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg spec.nSample)
      exact Nat.cast_eq_zero.mp h0
  · simp only [hq, ↓reduceIte]
    have hq_pos : (0 : ℝ) < 8 * (spec.qMod : ℝ) := by
      have hqp : 0 < spec.qMod := Nat.pos_of_ne_zero hq
      positivity
    rw [le_div_iff₀ hq_pos]
    constructor
    · intro h
      have hr : ((8 * spec.qMod * spec.nSample : ℕ) : ℝ) ≤ ((spec.pMod * spec.pMod : ℕ) : ℝ) := by
        exact_mod_cast h
      push_cast at hr
      linarith
    · intro h
      have hr : ((8 * spec.qMod * spec.nSample : ℕ) : ℝ) ≤ ((spec.pMod * spec.pMod : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast hr


/-- Domain-matched witness for computable Modular-Addition white-box checkers. -/
theorem witness_modArith_extended_whitebox :
    checkNatFoldedSampleRatio ⟨5, 3, 1⟩ = true ∧
    checkRelabelRowAgreement 5 (Equiv.refl (ZMod 5)) (Equiv.refl (ZMod 5)) 1 = true ∧
    checkRelabelRealizable 2 1 (fun _ => ((0, 0), 0)) = true ∧
    checkFoldedRealizable 3 2 1 (fun _ => ((0, 0), 0)) = true := by
  have h2 : checkNatFoldedSampleRatio ⟨5, 3, 1⟩ = true := by decide
  have h3 : checkRelabelRowAgreement 5 (Equiv.refl (ZMod 5)) (Equiv.refl (ZMod 5)) 1 = true := by
    decide
  have h4 : checkRelabelRealizable 2 1 (fun _ => ((0, 0), 0)) = true := by
    unfold checkRelabelRealizable
    rw [decide_eq_true_eq]
    exact ⟨Equiv.refl (ZMod 2), fun t => by simp⟩
  have h5 : checkFoldedRealizable 3 2 1 (fun _ => ((0, 0), 0)) = true := by
    unfold checkFoldedRealizable
    rw [decide_eq_true_eq]
    exact ⟨Equiv.refl (ZMod 3), Equiv.refl (ZMod 2), fun t => by simp⟩
  exact ⟨h2, h3, h4, h5⟩

/-- **Drop `2 ≤ p` from `nseq_relabel_blr_fails`**: at `p = 1`, `ZMod 1` is a singleton, so
`linearityCheck (relabelTarget (Equiv.swap 0 1)) ((0, 0), (0, 0))` holds trivially. -/
theorem cm_relabel_blr_fails_drop_ge2 :
    ∃ (p : ℕ), ¬ (2 ≤ p) ∧
      OpenTheory.Bridge.linearityCheck
        (Assumptions.Instances.RelabelledModularAddition.relabelTarget (p := p) (Equiv.swap 0 1))
        ((0, 0), (0, 0)) := by
  let p : ℕ := 1
  have hlt : ¬ (2 ≤ p) := by omega
  refine ⟨p, hlt, ?_⟩
  unfold OpenTheory.Bridge.linearityCheck
  exact Subsingleton.elim _ _

/-- **Drop `q < p` from `nseq_folded_groupLawTester_rejects`**: at `p = 3, q = 3`,
`foldedModAdd 3 3 (a, b) = a + b` is left-cancellative, refuting the left-cancellation failure
conjunct of `groupLawTester_rejects_foldedModAdd`. -/
theorem cm_folded_groupLawTester_rejects_drop_q_lt_p :
    ∃ (p qMod : ℕ) (_ : NeZero p) (_ : NeZero qMod),
      ¬ (qMod < p) ∧
      ¬ (∃ (a b₁ b₂ : ZMod p), b₁ ≠ b₂ ∧
          Assumptions.Instances.FoldedModularAddition.foldedModAdd p qMod (a, b₁) =
            Assumptions.Instances.FoldedModularAddition.foldedModAdd p qMod (a, b₂)) := by
  refine ⟨3, 3, inferInstance, inferInstance, by omega, ?_⟩
  rintro ⟨a, b₁, b₂, hne, heq⟩
  have hcast : ∀ s : ZMod 3,
      Assumptions.Instances.FoldedModularAddition.foldMod 3 3 s = s := by
    intro s
    unfold Assumptions.Instances.FoldedModularAddition.foldMod
    exact ZMod.natCast_zmod_val s
  unfold Assumptions.Instances.FoldedModularAddition.foldedModAdd at heq
  rw [hcast, hcast] at heq
  exact hne (add_left_cancel heq)


noncomputable section
open scoped Classical

/-! ## Section 2: Task 1 & Task 2 Fourier `n`-Independent Ridge Transfer & Adversarial Robustness -/

section ModArithTrainedTransfer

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

end ModArithTrainedTransfer

/-! ## Section 3: Concrete Certified Instance A — Perturbed Modular Addition (`p = 17`, `ε_pert ≤ 1/100`) -/

section ConcreteModAdd17

/-- Unit-normalized Fourier feature map `Φ_unit(x) = (1 / √p) * fourierFeatureMap π x`, satisfying
exact dimension-free norm squared `∑ j, (Φ_unit x j)² = 1` for every `p ≥ 1`. -/
def unitFourierFeatureMap {p : ℕ} [NeZero p] (π : Equiv.Perm (ZMod p))
    (x : ZMod p × ZMod p) (j : Fin (2 * p)) : ℝ :=
  (1 / Real.sqrt (p : ℝ)) * fourierFeatureMap π x j

theorem unitFourierFeatureMap_normSq {p : ℕ} [NeZero p] (π : Equiv.Perm (ZMod p))
    (x : ZMod p × ZMod p) :
    ∑ j : Fin (2 * p), (unitFourierFeatureMap π x j) ^ 2 = 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  have hpt : ∀ j : Fin (2 * p),
      (unitFourierFeatureMap π x j) ^ 2 = (1 / (p : ℝ)) * (fourierFeatureMap π x j) ^ 2 := by
    intro j
    unfold unitFourierFeatureMap
    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hp_pos.le]
  simp_rw [hpt, ← Finset.mul_sum, fourierFeatureMap_normSq π x]
  field_simp [ne_of_gt hp_pos]


/-- Concrete perturbed modular addition table on `ZMod 17`: corrupts exactly `2` of the `289`
entries (`(0, 0)` and `(1, 1)`), so `taskDist = 2 / 289 < 1 / 100` while breaking left cancellation
so the task lies strictly outside `hypothesisClass 17`. -/
def perturbedModAdd17 (x : ZMod 17 × ZMod 17) : ZMod 17 :=
  if x = (0, 0) ∨ x = (1, 1) then x.1 + x.2 + 1 else x.1 + x.2

/-- `perturbedModAdd17` lies strictly outside `hypothesisClass 17` (it fails left cancellation at
`a = 0, b = 0, c = 1`). -/
theorem perturbedModAdd17_not_mem_hypothesisClass :
    perturbedModAdd17 ∉ hypothesisClass 17 := by
  intro hmem
  have hchk := relabelGroupCheck_of_mem_hypothesisClass hmem ((0 : ZMod 17), (0 : ZMod 17), (1 : ZMod 17))
  have hlc : perturbedModAdd17 (0, 0) = perturbedModAdd17 (0, 1) → (0 : ZMod 17) = 1 := hchk.2.2
  have heq : perturbedModAdd17 (0, 0) = perturbedModAdd17 (0, 1) := by decide
  exact (by decide : (0 : ZMod 17) ≠ 1) (hlc heq)

/-- `perturbedModAdd17` lies in `symmetricClass 17` (both corrupted entries lie on the diagonal)
and within `2 / 289 ≤ 1 / 100` of `hypothesisClass 17` under the uniform population. -/
theorem perturbedModAdd17_distToSet_le :
    perturbedModAdd17 ∈ symmetricClass 17 ∧
    distToSet (uniformOn (Set.univ : Set (ZMod 17 × ZMod 17)))
      perturbedModAdd17 (hypothesisClass 17) ≤ ENNReal.ofReal (1 / 100) := by
  constructor
  · intro a b
    unfold perturbedModAdd17
    have hsym : ((a, b) = ((0 : ZMod 17), 0) ∨ (a, b) = (1, 1)) ↔
        ((b, a) = ((0 : ZMod 17), 0) ∨ (b, a) = (1, 1)) := by
      simp [Prod.ext_iff, and_comm]
    by_cases h : (a, b) = (0, 0) ∨ (a, b) = (1, 1)
    · have h' : (b, a) = (0, 0) ∨ (b, a) = (1, 1) := hsym.mp h
      simp only [h, h', ↓reduceIte]
      ring
    · have h' : ¬ ((b, a) = (0, 0) ∨ (b, a) = (1, 1)) := fun hc => h (hsym.mpr hc)
      simp only [h, h', ↓reduceIte]
      ring
  · have hmem : relabelTarget (Equiv.refl (ZMod 17)) ∈ hypothesisClass 17 :=
      ⟨Equiv.refl (ZMod 17), rfl⟩
    refine (distToSet_le hmem).trans ?_
    rw [taskDist_uniformOn]
    have hfilt : (Finset.univ.filter fun x : ZMod 17 × ZMod 17 =>
        perturbedModAdd17 x ≠ relabelTarget (Equiv.refl (ZMod 17)) x) =
        {((0 : ZMod 17), (0 : ZMod 17)), ((1 : ZMod 17), (1 : ZMod 17))} := by
      ext x
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      simp only [Finset.mem_univ, true_and]
      unfold perturbedModAdd17 relabelTarget
      simp only [Equiv.refl_symm, Equiv.refl_apply]
      by_cases hx : x = (0, 0) ∨ x = (1, 1)
      · simp only [hx, ↓reduceIte, iff_true]
        intro hEq
        have h1 : (1 : ZMod 17) = 0 := by
          have := congrArg (fun z : ZMod 17 => z - (x.1 + x.2)) hEq
          simpa using this
        exact (by decide : (1 : ZMod 17) ≠ 0) h1
      · simp only [hx, ↓reduceIte, ne_eq, not_true_eq_false]
    have hcard : #(Finset.univ.filter fun x : ZMod 17 × ZMod 17 =>
        perturbedModAdd17 x ≠ relabelTarget (Equiv.refl (ZMod 17)) x) = 2 := by
      rw [hfilt, Finset.card_pair]
      decide
    have htot : Fintype.card (ZMod 17 × ZMod 17) = 289 := by
      rw [Fintype.card_prod, ZMod.card]
    rw [hcard, htot]
    exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- Concrete ridge norm-ball parameter space `{W : ZMod 17 → Fin 34 → ℝ // frobNormSq W ≤ 1}` for
`p = 17, wd = 1, B_y = 1`. -/
abbrev RidgeBall17 := {W : ZMod 17 → Fin (2 * 17) → ℝ // frobNormSq W ≤ 1}

/-- Concrete empirical `Setting` for `p = 17` perturbed modular addition with `n = 10000` IID
training samples, normalized Fourier features `unitFourierFeatureMap π`, and squared loss on the
white-box certified ridge norm ball `RidgeBall17`. -/
def perturbedModAdd17Setting (π : Equiv.Perm (ZMod 17))
    (f_emp : ZMod 17 × ZMod 17 → ZMod 17) :
    Setting (ZMod 17 × ZMod 17) (ZMod 17) (ZMod 17 → ℝ) RidgeBall17 Unit 10000 where
  population := uniformOn (Set.univ : Set (ZMod 17 × ZMod 17))
  task := Kernel.deterministic f_emp (measurable_of_countable f_emp)
  sampling := sampleLaw
    (dataLaw (uniformOn (Set.univ : Set (ZMod 17 × ZMod 17)))
      (Kernel.deterministic f_emp (measurable_of_countable f_emp))) 10000
  model := fun W x => spectralPred (unitFourierFeatureMap π) W.1 x
  algorithm :=
    { init := Measure.dirac ()
      step := fun _ _ _ => Measure.dirac ()
      params := fun _ => ⟨fun _ _ => 0, by unfold frobNormSq; simp⟩ }
  loss := fun o y => (1 / 2 : ℝ) * ∑ c : ZMod 17, (o c - oneHotLabelEnc y c) ^ 2

/-- Concrete white-box empirical ridge learner mapping any `10000`-sample dataset on `ZMod 17` into
the certified norm ball `RidgeBall17` (`wd = 1`). -/
def ridgeLearner17 (π : Equiv.Perm (ZMod 17)) :
    (Fin 10000 → (ZMod 17 × ZMod 17) × ZMod 17) → RidgeBall17 :=
  fun S =>
    ⟨empRidgeMinimizer (by norm_num : 1 ≤ 10000) (unitFourierFeatureMap π) oneHotLabelEnc
        (by norm_num : (0 : ℝ) < 1) S,
     by
       have h := empRidgeMinimizer_frobNormSq_le (by norm_num : 1 ≤ 10000)
         (unitFourierFeatureMap π) oneHotLabelEnc (wd := 1) (B_y := 1)
         (by norm_num) (by norm_num)
         (fun y => by
           unfold oneHotLabelEnc
           have hpt : ∀ c : ZMod 17, (if c = y then (1 : ℝ) else 0) ^ 2 =
               if c = y then 1 else 0 := by intro c; split_ifs <;> norm_num
           simp_rw [hpt]; simp) S
       simpa using h⟩

private lemma exp_neg_le_one_div_twenty {x : ℝ} (hx : 3 ≤ x) :
    Real.exp (-x) ≤ (1 / 20 : ℝ) := by
  rw [Real.exp_neg]
  have hpow : (20 : ℝ) ≤ Real.exp 3 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 10
    have hnum : (20 : ℝ) ≤ ∑ i ∈ Finset.range 10, (3 : ℝ) ^ i / (i.factorial : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact hnum.trans hsum
  have hexp_ge : (20 : ℝ) ≤ Real.exp x := hpow.trans (Real.exp_le_exp.mpr hx)
  exact (inv_le_comm₀ (Real.exp_pos x) (by norm_num)).mpr (by linarith)

private lemma ridgeLearner17_whitebox_bounds (π : Equiv.Perm (ZMod 17))
    (f_emp : ZMod 17 × ZMod 17 → ZMod 17) :
    (∀ W z, 0 ≤ (perturbedModAdd17Setting π f_emp).pointLoss W z ∧
      (perturbedModAdd17Setting π f_emp).pointLoss W z ≤ 2) ∧
    UniformLossStable (ridgeLearner17 π) (perturbedModAdd17Setting π f_emp).pointLoss
      (8 / ((10000 : ℝ) * 1)) := by
  have henc_eq : ∀ y : ZMod 17, ∑ c : ZMod 17, (oneHotLabelEnc y c) ^ 2 = 1 := by
    intro y
    unfold oneHotLabelEnc
    have hpt : ∀ c : ZMod 17, (if c = y then (1 : ℝ) else 0) ^ 2 = if c = y then 1 else 0 := by
      intro c; split_ifs <;> norm_num
    simp_rw [hpt]; simp
  have hΦ : ∀ x : ZMod 17 × ZMod 17, ∑ j : Fin (2 * 17), (unitFourierFeatureMap π x j) ^ 2 ≤ 1 :=
    fun x => le_of_eq (unitFourierFeatureMap_normSq π x)
  have hcs : ∀ (u v : ZMod 17 → ℝ), |∑ c : ZMod 17, u c * v c| ≤
      Real.sqrt (∑ c : ZMod 17, (u c) ^ 2) * Real.sqrt (∑ c : ZMod 17, (v c) ^ 2) := by
    intro u v
    have hu : 0 ≤ ∑ c : ZMod 17, (u c) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hv : 0 ≤ ∑ c : ZMod 17, (v c) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsq : |∑ c : ZMod 17, u c * v c| ^ 2 ≤
        (Real.sqrt (∑ c : ZMod 17, (u c) ^ 2) * Real.sqrt (∑ c : ZMod 17, (v c) ^ 2)) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt hu, Real.sq_sqrt hv]
      exact Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod 17)) u v
    nlinarith [abs_nonneg (∑ c : ZMod 17, u c * v c),
      mul_nonneg (Real.sqrt_nonneg (∑ c : ZMod 17, (u c) ^ 2))
        (Real.sqrt_nonneg (∑ c : ZMod 17, (v c) ^ 2))]
  have hres_le : ∀ (W : RidgeBall17) (z : (ZMod 17 × ZMod 17) × ZMod 17),
      Real.sqrt (∑ c : ZMod 17, (spectralPred (unitFourierFeatureMap π) W.1 z.1 c -
        oneHotLabelEnc z.2 c) ^ 2) ≤ 2 := by
    intro W z
    have hpred_sq :
        ∑ c : ZMod 17, (spectralPred (unitFourierFeatureMap π) W.1 z.1 c) ^ 2 ≤ 1 := by
      calc ∑ c : ZMod 17, (spectralPred (unitFourierFeatureMap π) W.1 z.1 c) ^ 2
          ≤ 1 * frobNormSq W.1 := spectralPred_sq_sum_le _ W.1 z.1 (hΦ z.1)
        _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left W.2 (by norm_num)
        _ = 1 := one_mul 1
    have hpred_norm :
        Real.sqrt (∑ c : ZMod 17, (spectralPred (unitFourierFeatureMap π) W.1 z.1 c) ^ 2) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt hpred_sq
    have hu : 0 ≤ ∑ c : ZMod 17, (spectralPred (unitFourierFeatureMap π) W.1 z.1 c) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hv : 0 ≤ ∑ c : ZMod 17, (oneHotLabelEnc z.2 c) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnn : 0 ≤ Real.sqrt (∑ c : ZMod 17, (spectralPred (unitFourierFeatureMap π) W.1 z.1 c) ^ 2) +
        Real.sqrt (∑ c : ZMod 17, (oneHotLabelEnc z.2 c) ^ 2) := by positivity
    have htri :
        Real.sqrt (∑ c : ZMod 17, (spectralPred (unitFourierFeatureMap π) W.1 z.1 c -
          oneHotLabelEnc z.2 c) ^ 2) ≤
        Real.sqrt (∑ c : ZMod 17, (spectralPred (unitFourierFeatureMap π) W.1 z.1 c) ^ 2) +
        Real.sqrt (∑ c : ZMod 17, (oneHotLabelEnc z.2 c) ^ 2) := by
      rw [← Real.sqrt_sq hnn]
      refine Real.sqrt_le_sqrt ?_
      have hexp :
          ∑ c : ZMod 17, (spectralPred (unitFourierFeatureMap π) W.1 z.1 c - oneHotLabelEnc z.2 c) ^ 2 =
            (∑ c : ZMod 17, (spectralPred (unitFourierFeatureMap π) W.1 z.1 c) ^ 2) -
            2 * (∑ c : ZMod 17, spectralPred (unitFourierFeatureMap π) W.1 z.1 c * oneHotLabelEnc z.2 c) +
            (∑ c : ZMod 17, (oneHotLabelEnc z.2 c) ^ 2) := by
        have hpt : ∀ c : ZMod 17,
            (spectralPred (unitFourierFeatureMap π) W.1 z.1 c - oneHotLabelEnc z.2 c) ^ 2 =
              (spectralPred (unitFourierFeatureMap π) W.1 z.1 c) ^ 2 -
              2 * (spectralPred (unitFourierFeatureMap π) W.1 z.1 c * oneHotLabelEnc z.2 c) +
              (oneHotLabelEnc z.2 c) ^ 2 := fun _ => by ring
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hexp, add_sq, Real.sq_sqrt hu, Real.sq_sqrt hv]
      linarith [neg_le_abs (∑ c : ZMod 17, spectralPred (unitFourierFeatureMap π) W.1 z.1 c * oneHotLabelEnc z.2 c),
        hcs (fun c => spectralPred (unitFourierFeatureMap π) W.1 z.1 c) (oneHotLabelEnc z.2)]
    rw [henc_eq z.2, Real.sqrt_one] at htri
    linarith
  constructor
  · intro W z
    change 0 ≤ (1 / 2 : ℝ) * ∑ c : ZMod 17,
        (spectralPred (unitFourierFeatureMap π) W.1 z.1 c - oneHotLabelEnc z.2 c) ^ 2 ∧
      (1 / 2 : ℝ) * ∑ c : ZMod 17,
        (spectralPred (unitFourierFeatureMap π) W.1 z.1 c - oneHotLabelEnc z.2 c) ^ 2 ≤ 2
    have hsum_nn : 0 ≤ ∑ c : ZMod 17,
        (spectralPred (unitFourierFeatureMap π) W.1 z.1 c - oneHotLabelEnc z.2 c) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine ⟨by positivity, ?_⟩
    have hsq : ∑ c : ZMod 17,
        (spectralPred (unitFourierFeatureMap π) W.1 z.1 c - oneHotLabelEnc z.2 c) ^ 2 ≤ 4 := by
      rw [← Real.sq_sqrt hsum_nn]
      have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [h4]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hres_le W z) 2
    linarith
  · intro S i₀ z' z
    let W := ridgeLearner17 π S
    let W' := ridgeLearner17 π (Function.update S i₀ z')
    let r : ZMod 17 → ℝ := fun c => spectralPred (unitFourierFeatureMap π) W.1 z.1 c - oneHotLabelEnc z.2 c
    let r' : ZMod 17 → ℝ := fun c => spectralPred (unitFourierFeatureMap π) W'.1 z.1 c - oneHotLabelEnc z.2 c
    have hdiff_eq :
        (perturbedModAdd17Setting π f_emp).pointLoss W z -
          (perturbedModAdd17Setting π f_emp).pointLoss W' z =
        (1 / 2 : ℝ) * ∑ c : ZMod 17, (r c + r' c) * (r c - r' c) := by
      change (1 / 2 : ℝ) * (∑ c : ZMod 17, (r c) ^ 2) - (1 / 2 : ℝ) * (∑ c : ZMod 17, (r' c) ^ 2) = _
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun c _ => by ring
    have hadd_norm : Real.sqrt (∑ c : ZMod 17, (r c + r' c) ^ 2) ≤ 4 := by
      have hu : 0 ≤ ∑ c : ZMod 17, (r c) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hv : 0 ≤ ∑ c : ZMod 17, (r' c) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hnn : 0 ≤ Real.sqrt (∑ c : ZMod 17, (r c) ^ 2) + Real.sqrt (∑ c : ZMod 17, (r' c) ^ 2) := by positivity
      have htri : Real.sqrt (∑ c : ZMod 17, (r c + r' c) ^ 2) ≤
          Real.sqrt (∑ c : ZMod 17, (r c) ^ 2) + Real.sqrt (∑ c : ZMod 17, (r' c) ^ 2) := by
        rw [← Real.sqrt_sq hnn]
        refine Real.sqrt_le_sqrt ?_
        have hexp : ∑ c : ZMod 17, (r c + r' c) ^ 2 =
            (∑ c : ZMod 17, (r c) ^ 2) + 2 * (∑ c : ZMod 17, r c * r' c) + (∑ c : ZMod 17, (r' c) ^ 2) := by
          have hpt : ∀ c : ZMod 17, (r c + r' c) ^ 2 = (r c) ^ 2 + 2 * (r c * r' c) + (r' c) ^ 2 :=
            fun _ => by ring
          simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hexp, add_sq, Real.sq_sqrt hu, Real.sq_sqrt hv]
        linarith [(le_abs_self _).trans (hcs r r')]
      linarith [hres_le W z, hres_le W' z]
    have hsub_pred : ∀ c : ZMod 17, r c - r' c =
        spectralPred (unitFourierFeatureMap π) (fun c' j => W.1 c' j - W'.1 c' j) z.1 c := by
      intro c
      dsimp only [r, r']
      unfold spectralPred
      have h1 : (∑ j : Fin (2 * 17), W.1 c j * unitFourierFeatureMap π z.1 j) -
          (∑ j : Fin (2 * 17), W'.1 c j * unitFourierFeatureMap π z.1 j) =
          ∑ j : Fin (2 * 17), (W.1 c j - W'.1 c j) * unitFourierFeatureMap π z.1 j := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      linarith
    have hsub_norm : Real.sqrt (∑ c : ZMod 17, (r c - r' c) ^ 2) ≤ 4 / (10000 : ℝ) := by
      have hsq_le : ∑ c : ZMod 17, (r c - r' c) ^ 2 ≤
          1 * frobNormSq (fun c' j => W.1 c' j - W'.1 c' j) := by
        simp_rw [hsub_pred]
        exact spectralPred_sq_sum_le _ _ z.1 (hΦ z.1)
      have hfrob := empRidgeMinimizer_replaceOne_frob_le (by norm_num : 1 ≤ 10000)
        (unitFourierFeatureMap π) oneHotLabelEnc (wd := 1) (R_sq := 1) (B_y := 1)
        (by norm_num) (by norm_num) (by norm_num) hΦ (fun y => by rw [henc_eq y]; norm_num) S i₀ z'
      have hfrob' : Real.sqrt (frobNormSq (fun c' j => W.1 c' j - W'.1 c' j)) ≤ 4 / (10000 : ℝ) := by
        have hnum : (2 * Real.sqrt 1 * (1 + Real.sqrt 1 * (1 / Real.sqrt 1))) /
            (((10000 : ℕ) : ℝ) * 1) = 4 / (10000 : ℝ) := by norm_num
        rwa [hnum] at hfrob
      calc Real.sqrt (∑ c : ZMod 17, (r c - r' c) ^ 2)
          ≤ Real.sqrt (frobNormSq (fun c' j => W.1 c' j - W'.1 c' j)) :=
            Real.sqrt_le_sqrt (by simpa using hsq_le)
        _ ≤ 4 / (10000 : ℝ) := hfrob'
    rw [hdiff_eq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc (1 / 2 : ℝ) * |∑ c : ZMod 17, (r c + r' c) * (r c - r' c)|
        ≤ (1 / 2 : ℝ) * (Real.sqrt (∑ c : ZMod 17, (r c + r' c) ^ 2) *
            Real.sqrt (∑ c : ZMod 17, (r c - r' c) ^ 2)) :=
          mul_le_mul_of_nonneg_left (hcs _ _) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * (4 * (4 / (10000 : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hadd_norm hsub_norm (Real.sqrt_nonneg _) (by norm_num)) (by norm_num)
      _ = 8 / ((10000 : ℝ) * 1) := by norm_num

/-- **Concrete Certified Instance A1 (Perturbed Modular Addition `p = 17`, Full Group-Law Tester):**
instantiates the full white-box (`B = 2, C = 8, wd = 1, n = 10000`) + black-box
(`GroupLawTester.relabelGroupCheck`, `c = 17^3 = 4913`, `τ = 0`, `t = 1 / 491300`, `ε_hat = 1/100`,
`m_loc = 400000000000`, `δ_loc ≤ 1/20`) + coupled McDiarmid stability transfer (`η = 1/5`,
`δ_train ≤ 1/20`) pipeline for ANY unknown target `f_emp` (in particular `perturbedModAdd17`):
1. On `(sampleLaw Q 400000000000).prod s_emp.sampling`, accepting while realized trained risk exceeds
   `8008 / 10000` (`= 0.5008 + 0.10 + 0.20`) has joint probability at most `1 / 10` (`1/20 + 1/20`);
2. The certified ceiling `8008 / 10000` is **strictly non-vacuous** below the 17-class chance
   baseline `16 / 17` (`0.8008 < 0.9412 < 1`);
3. By contrast, naive dataset-TV transfer `0.5008 + 2 * (10000 + 1) * (1 / 100)` exceeds `200 > 1`
   (completely vacuous). -/
theorem perturbedModAdd17_end_to_end_cert
    (π : Equiv.Perm (ZMod 17)) (f_emp : ZMod 17 × ZMod 17 → ZMod 17) :
    ((sampleLaw (uniformOn (Set.univ : Set (ZMod 17 × ZMod 17 × ZMod 17))) 400000000000).prod
        (perturbedModAdd17Setting π f_emp).sampling)
        {p | Bridge.Accepts relabelGroupCheck f_emp 0 p.1 ∧
          (8008 / 10000 : ℝ) < (perturbedModAdd17Setting π f_emp).risk (ridgeLearner17 π p.2)} ≤
      ENNReal.ofReal (1 / 10) ∧
    ((8008 / 10000 : ℝ) < (16 / 17 : ℝ)) ∧
    ((200 : ℝ) < (1 / 2 + 8 / 10000 : ℝ) + 2 * ((10000 : ℝ) + 1) * (1 / 100)) := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  let s_emp := perturbedModAdd17Setting π f_emp
  let Q : Measure (ZMod 17 × ZMod 17 × ZMod 17) := uniformOn Set.univ
  have hres : ResidualAssumptions s_emp Q f_emp :=
    { queryAccessIID := inferInstance
      trainAccessIID := rfl
      labelFidelityA4 := fun x => Kernel.deterministic_apply (measurable_of_countable f_emp) x
      populationProb := by
        change IsProbabilityMeasure (uniformOn (Set.univ : Set (ZMod 17 × ZMod 17)))
        infer_instance }
  obtain ⟨hbound, hstab⟩ := ridgeLearner17_whitebox_bounds π f_emp
  have hR : ∀ g ∈ hypothesisClass 17,
      ∫ S, risk (dataLaw s_emp.population (Kernel.deterministic g (measurable_of_countable g)))
          s_emp.pointLoss (ridgeLearner17 π S)
        ∂(sampleLaw (dataLaw s_emp.population (Kernel.deterministic g (measurable_of_countable g))) 10000) ≤
        (1 / 2 + 8 / 10000 : ℝ) := by
    intro g _
    let ρ_g := dataLaw s_emp.population (Kernel.deterministic g (measurable_of_countable g))
    have : IsProbabilityMeasure ρ_g := by
      change IsProbabilityMeasure ((uniformOn (Set.univ : Set (ZMod 17 × ZMod 17))) ⊗ₘ
        Kernel.deterministic g (measurable_of_countable g))
      infer_instance
    have h := empRidgeMinimizer_expected_risk_le_half_add_stability
      (by norm_num : 1 ≤ 10000) ρ_g (unitFourierFeatureMap π) (wd := 1) (R_sq := 1)
      (by norm_num) (by norm_num) (fun x => le_of_eq (unitFourierFeatureMap_normSq π x))
    have hnum : (1 / 2 : ℝ) + (2 * 1 * (1 + Real.sqrt 1 / Real.sqrt 1) ^ 2) /
        (((10000 : ℕ) : ℝ) * 1) = 1 / 2 + 8 / 10000 := by norm_num
    rw [hnum] at h
    have hpoint : ∀ S, risk ρ_g s_emp.pointLoss (ridgeLearner17 π S) =
        risk ρ_g (ridgeSqLoss (unitFourierFeatureMap π) oneHotLabelEnc)
          (empRidgeMinimizer (by norm_num : 1 ≤ 10000) (unitFourierFeatureMap π) oneHotLabelEnc
            (by norm_num : (0 : ℝ) < 1) S) := fun _ => rfl
    change ∫ S, risk ρ_g s_emp.pointLoss (ridgeLearner17 π S) ∂sampleLaw ρ_g 10000 ≤ _
    simp_rw [hpoint]
    exact h
  have hmain := empirical_bridge_end_to_end_guarantee (by norm_num : 1 ≤ 10000)
    (m_loc := 400000000000) s_emp Q f_emp hres
    (c := ((17 ^ 3 : ℕ) : ℝ≥0∞)) (ENNReal.natCast_ne_top _)
    relabelGroupCheck_localToGlobal_prime (Set.toFinite _).measurableSet
    (ridgeLearner17 π) (B := 2) (C := 8) (wd := 1) (b := 1 / 2 + 8 / 10000)
    (τ := 0) (t := 1 / 491300) (η := 1 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbound hstab hR
  have hε_eq :
      ((((17 ^ 3 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((0 : ℝ) + 1 / 491300)).toReal) = (1 / 100 : ℝ) := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hthresh :
      (1 / 2 + 8 / 10000 : ℝ) + (2 + 8 / 1) *
        ((((17 ^ 3 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((0 : ℝ) + 1 / 491300)).toReal) + 1 / 5 =
        8008 / 10000 := by
    rw [hε_eq]
    norm_num
  rw [hthresh] at hmain
  have hloc_le : Real.exp (-2 * (400000000000 : ℝ) * (1 / 491300 : ℝ) ^ 2) ≤ 1 / 20 := by
    have h3 : (3 : ℝ) ≤ 2 * (400000000000 : ℝ) * (1 / 491300 : ℝ) ^ 2 := by norm_num
    have heq : -2 * (400000000000 : ℝ) * (1 / 491300 : ℝ) ^ 2 =
        -(2 * (400000000000 : ℝ) * (1 / 491300 : ℝ) ^ 2) := by ring
    rw [heq]
    exact exp_neg_le_one_div_twenty h3
  have htr_le : Real.exp (-2 * (10000 : ℝ) * (1 : ℝ) ^ 2 * (1 / 5 : ℝ) ^ 2 / (8 : ℝ) ^ 2) ≤ 1 / 20 := by
    have h3 : (3 : ℝ) ≤ 2 * (10000 : ℝ) * (1 : ℝ) ^ 2 * (1 / 5 : ℝ) ^ 2 / (8 : ℝ) ^ 2 := by norm_num
    have heq : -2 * (10000 : ℝ) * (1 : ℝ) ^ 2 * (1 / 5 : ℝ) ^ 2 / (8 : ℝ) ^ 2 =
        -(2 * (10000 : ℝ) * (1 : ℝ) ^ 2 * (1 / 5 : ℝ) ^ 2 / (8 : ℝ) ^ 2) := by ring
    rw [heq]
    exact exp_neg_le_one_div_twenty h3
  refine ⟨hmain.trans ?_, by norm_num, by norm_num⟩
  calc ENNReal.ofReal (Real.exp (-2 * (400000000000 : ℝ) * (1 / 491300 : ℝ) ^ 2)) +
        ENNReal.ofReal (Real.exp (-2 * (10000 : ℝ) * (1 : ℝ) ^ 2 * (1 / 5 : ℝ) ^ 2 / (8 : ℝ) ^ 2))
      ≤ ENNReal.ofReal (1 / 20) + ENNReal.ofReal (1 / 20) :=
        add_le_add (ENNReal.ofReal_le_ofReal hloc_le) (ENNReal.ofReal_le_ofReal htr_le)
    _ = ENNReal.ofReal (1 / 10) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num

/-- **Concrete Certified Instance A2 (Sharp Dimension-Free `commCheck` at `m_loc = 4000` Queries):**
using `GroupLawTester.commCheck_localToGlobal_half` (`c = 1/2`, independent of `p = 17`), only
`m_loc = 4000` pair queries certify `ε_hat = (1/2) * (1/50) = 1/100` at `δ_loc ≤ 1/20`, coupling
with `ridgeLearner17` (`n = 10000, wd = 1, η = 1/5, δ_train ≤ 1/20`) on `perturbedModAdd17` to give
the identical non-vacuous bound `8008 / 10000 < 16 / 17` at joint confidence `≥ 90%`. -/
theorem perturbedModAdd17_comm_sharp_end_to_end_cert
    (π : Equiv.Perm (ZMod 17)) (f_emp : ZMod 17 × ZMod 17 → ZMod 17) :
    ((sampleLaw (uniformOn (Set.univ : Set (ZMod 17 × ZMod 17))) 4000).prod
        (perturbedModAdd17Setting π f_emp).sampling)
        {p | Bridge.Accepts commCheck f_emp 0 p.1 ∧
          (8008 / 10000 : ℝ) < (perturbedModAdd17Setting π f_emp).risk (ridgeLearner17 π p.2)} ≤
      ENNReal.ofReal (1 / 10) := by
  let s_emp := perturbedModAdd17Setting π f_emp
  let Q : Measure (ZMod 17 × ZMod 17) := uniformOn Set.univ
  have hres : ResidualAssumptions s_emp Q f_emp :=
    { queryAccessIID := inferInstance
      trainAccessIID := rfl
      labelFidelityA4 := fun x => Kernel.deterministic_apply (measurable_of_countable f_emp) x
      populationProb := by
        change IsProbabilityMeasure (uniformOn (Set.univ : Set (ZMod 17 × ZMod 17)))
        infer_instance }
  obtain ⟨hbound, hstab⟩ := ridgeLearner17_whitebox_bounds π f_emp
  have hR : ∀ g ∈ symmetricClass 17,
      ∫ S, risk (dataLaw s_emp.population (Kernel.deterministic g (measurable_of_countable g)))
          s_emp.pointLoss (ridgeLearner17 π S)
        ∂(sampleLaw (dataLaw s_emp.population (Kernel.deterministic g (measurable_of_countable g))) 10000) ≤
        (1 / 2 + 8 / 10000 : ℝ) := by
    intro g _
    let ρ_g := dataLaw s_emp.population (Kernel.deterministic g (measurable_of_countable g))
    have : IsProbabilityMeasure ρ_g := by
      change IsProbabilityMeasure ((uniformOn (Set.univ : Set (ZMod 17 × ZMod 17))) ⊗ₘ
        Kernel.deterministic g (measurable_of_countable g))
      infer_instance
    have h := empRidgeMinimizer_expected_risk_le_half_add_stability
      (by norm_num : 1 ≤ 10000) ρ_g (unitFourierFeatureMap π) (wd := 1) (R_sq := 1)
      (by norm_num) (by norm_num) (fun x => le_of_eq (unitFourierFeatureMap_normSq π x))
    have hnum : (1 / 2 : ℝ) + (2 * 1 * (1 + Real.sqrt 1 / Real.sqrt 1) ^ 2) /
        (((10000 : ℕ) : ℝ) * 1) = 1 / 2 + 8 / 10000 := by norm_num
    rw [hnum] at h
    have hpoint : ∀ S, risk ρ_g s_emp.pointLoss (ridgeLearner17 π S) =
        risk ρ_g (ridgeSqLoss (unitFourierFeatureMap π) oneHotLabelEnc)
          (empRidgeMinimizer (by norm_num : 1 ≤ 10000) (unitFourierFeatureMap π) oneHotLabelEnc
            (by norm_num : (0 : ℝ) < 1) S) := fun _ => rfl
    change ∫ S, risk ρ_g s_emp.pointLoss (ridgeLearner17 π S) ∂sampleLaw ρ_g 10000 ≤ _
    simp_rw [hpoint]
    exact h
  have hmain := empirical_bridge_end_to_end_guarantee (by norm_num : 1 ≤ 10000)
    (m_loc := 4000) s_emp Q f_emp hres
    (c := ENNReal.ofReal (1 / 2)) ENNReal.ofReal_ne_top
    commCheck_localToGlobal_half (Set.toFinite _).measurableSet
    (ridgeLearner17 π) (B := 2) (C := 8) (wd := 1) (b := 1 / 2 + 8 / 10000)
    (τ := 0) (t := 1 / 50) (η := 1 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbound hstab hR
  have hε_eq : (ENNReal.ofReal (1 / 2) * ENNReal.ofReal ((0 : ℝ) + 1 / 50)).toReal = (1 / 100 : ℝ) := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hthresh :
      (1 / 2 + 8 / 10000 : ℝ) + (2 + 8 / 1) *
        (ENNReal.ofReal (1 / 2) * ENNReal.ofReal ((0 : ℝ) + 1 / 50)).toReal + 1 / 5 =
        8008 / 10000 := by
    rw [hε_eq]
    norm_num
  rw [hthresh] at hmain
  have hloc_le : Real.exp (-2 * (4000 : ℝ) * (1 / 50 : ℝ) ^ 2) ≤ 1 / 20 := by
    have h3 : (3 : ℝ) ≤ 2 * (4000 : ℝ) * (1 / 50 : ℝ) ^ 2 := by norm_num
    have heq : -2 * (4000 : ℝ) * (1 / 50 : ℝ) ^ 2 = -(2 * (4000 : ℝ) * (1 / 50 : ℝ) ^ 2) := by ring
    rw [heq]
    exact exp_neg_le_one_div_twenty h3
  have htr_le : Real.exp (-2 * (10000 : ℝ) * (1 : ℝ) ^ 2 * (1 / 5 : ℝ) ^ 2 / (8 : ℝ) ^ 2) ≤ 1 / 20 := by
    have h3 : (3 : ℝ) ≤ 2 * (10000 : ℝ) * (1 : ℝ) ^ 2 * (1 / 5 : ℝ) ^ 2 / (8 : ℝ) ^ 2 := by norm_num
    have heq : -2 * (10000 : ℝ) * (1 : ℝ) ^ 2 * (1 / 5 : ℝ) ^ 2 / (8 : ℝ) ^ 2 =
        -(2 * (10000 : ℝ) * (1 : ℝ) ^ 2 * (1 / 5 : ℝ) ^ 2 / (8 : ℝ) ^ 2) := by ring
    rw [heq]
    exact exp_neg_le_one_div_twenty h3
  refine hmain.trans ?_
  calc ENNReal.ofReal (Real.exp (-2 * (4000 : ℝ) * (1 / 50 : ℝ) ^ 2)) +
        ENNReal.ofReal (Real.exp (-2 * (10000 : ℝ) * (1 : ℝ) ^ 2 * (1 / 5 : ℝ) ^ 2 / (8 : ℝ) ^ 2))
      ≤ ENNReal.ofReal (1 / 20) + ENNReal.ofReal (1 / 20) :=
        add_le_add (ENNReal.ofReal_le_ofReal hloc_le) (ENNReal.ofReal_le_ofReal htr_le)
    _ = ENNReal.ofReal (1 / 10) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num

end ConcreteModAdd17

end

end OpenTheory.Bridge.Instances.ModArith.TransferAndEmpirical
