import Objects.Setup
import Objects.Derived
import Objects.Metrics
import Objects.Optimizer.Algorithm
import Assumptions.Lattice
import Assumptions.World.Population
import Assumptions.World.Task
import Assumptions.World.Sampling
import Assumptions.Joint
import Assumptions.Instances.ModArith
import Foundations.LinearAlgebra.Frobenius
import Foundations.Probability.TotalVariation
import Problems.Taxonomy
import Problems.Guarantees
import Problems.Dominance
import Problems.BridgeContract
import Theorems.Optimization.SpectralGDAndEmpiricalRidge
import Theorems.Generalization.SurrogateCalibration
import Theorems.Bridge.Basic
import Theorems.Bridge.WhiteBox
import Theorems.Bridge.TrainedTransfer
import Theorems.Bridge.EmpiricalCert
import Theorems.Instances.ModArith.RelabelledModAddNeural
import Theorems.Instances.ModArith.Architectures
import Theorems.Instances.ModArith.Dynamics
import Theorems.Instances.ModArith.PredictiveDynamics
import Theorems.Instances.ModArith.Robustness
import Theorems.Instances.ModArith.Bridge.GroupLawTester
import Theorems.Instances.ModArith.Bridge.FoldedModTester

/-! # Modular-Addition Bridge Transfer, White-Box Certificates & Perturbed Mod-17 Empirical Pipeline

Layer 5 (`Theorems.Instances.ModArith.Bridge.TransferAndEmpirical`) grounds all Modular Arithmetic
Bridge specializations directly onto the canonical Stage 2/3/4 spine (`Objects.{Setup,Derived,Metrics}`,
`Assumptions.{Lattice,Joint.Stability,Instances.ModArith}`, `Problems.{WhiteBoxCert,NearTransferContract,
CoupledEmpiricalBridgeContract,TheoremFamily,Dominates}`, `Theorems.Bridge.{Basic,WhiteBox,
TrainedTransfer,EmpiricalCert}`, and `Theorems.Instances.ModArith.*`) with zero legacy imports:

1. **Computable `Bool` White-Box Checkers & `Problems.WhiteBoxCert` Inhabitants**:
   `checkNatFoldedSampleRatio`, `checkRelabelRowAgreement`, `checkRelabelRealizable`, and
   `checkFoldedRealizable` packaged as `Problems.WhiteBoxCert`s (`foldedSampleRatioWhiteBoxCert`,
   `relabelRowAgreementWhiteBoxCert`, `relabelRealizableWhiteBoxCert`,
   `foldedRealizableWhiteBoxCert`) plus computable witness `witness_modArith_extended_whitebox` and
   drop-one countermodels (`cm_relabel_blr_fails_drop_ge2`,
   `cm_folded_groupLawTester_rejects_drop_q_lt_p`).
2. **Task 1 & Task 2 Fourier `n`-Independent Ridge Transfer & `Problems.NearTransferContract`**:
   specializes `Theorems.Bridge.TrainedTransfer.empRidge_sqLoss_n_independent_transfer_fintype` to
   `fourierFeatureMap` (`‖Φ(x)‖² = p`), inhabits `Problems.NearTransferContract` across
   `TransferChannel.trainedStability` (`fourierRidgeTask1_nearTransferContract`,
   `fourierRidgeTask2_nearTransferContract`), and gives explicit `p = 5` non-vacuity witnesses
   (`witness_fourier_ridge_transfer_task1`, `witness_fourier_ridge_transfer_task2`).
3. **White-Box Certified `ℓ₂`/`ℓ_∞` Adversarial Robustness Brackets & `Objects.Derived` Grounding**:
   Task 1 & Task 2 certified brackets directly grounded onto `Objects.Derived.embeddedCertifiedRadius`
   and `Objects.Derived.advEnnRisk` under `ThreatModel.ball` (including Task 2 `advEnnRisk = 0`),
   packaged as `Problems.WhiteBoxCert`s.
4. **Concrete Certified Instance A — Perturbed Modular Addition (`p = 17`, `ε_pert ≤ 1 / 100`)**:
   inhabits `Problems.CoupledEmpiricalBridgeContract` with explicit `empiricalBridgeResidual` for
   both the full prime-order `relabelGroupCheck` pipeline (`m_loc = 400000000000`) and the sharp
   dimension-free `commCheck` pipeline (`m_loc = 4000`), certifying the non-vacuous ceiling
   `8008 / 10000 < 16 / 17` at `≥ 90%` joint confidence while naive dataset-TV transfer exceeds `200`.
5. **`Problems.TheoremFamily` Exports & Kernel-Checked `Problems.Dominates` Edges**:
   exports 7 `TheoremFamily` records and 6 kernel-checked `Dominates` edges separating
   `n`-independent Fourier ridge transfer from naive linear-in-`n` transfer, non-vacuous coupled
   Mod-17 empirical Bridge bounds from naive dataset-TV bounds, and zero adversarial risk
   (`advEnnRisk = 0`) from zero clean risk (`ennRisk = 0`).
-/

open MeasureTheory ProbabilityTheory Finset StatLean.StatisticalLearning
open OpenTheory.Objects OpenTheory.Objects.Metrics OpenTheory.Objects.Derived
open OpenTheory.Objects.Optimizer OpenTheory.Assumptions.Lattice
open OpenTheory.Assumptions.World OpenTheory.Assumptions.Joint
open OpenTheory.Assumptions.Instances.ModArith OpenTheory.Problems
open OpenTheory.Foundations.LinearAlgebra
open OpenTheory.Theorems.Optimization.SpectralGDAndEmpiricalRidge
open OpenTheory.Theorems.Generalization.SurrogateCalibration
open OpenTheory.Theorems.Bridge OpenTheory.Theorems.Bridge.WhiteBox
open OpenTheory.Theorems.Bridge.TrainedTransfer OpenTheory.Theorems.Bridge.EmpiricalCert
open OpenTheory.Theorems.Instances.ModArith.RelabelledModAddNeural
open OpenTheory.Theorems.Instances.ModArith.Architectures
open OpenTheory.Theorems.Instances.ModArith.Dynamics
open OpenTheory.Theorems.Instances.ModArith.PredictiveDynamics
open OpenTheory.Theorems.Instances.ModArith.Robustness
open OpenTheory.Theorems.Instances.ModArith.Bridge.GroupLawTester
open OpenTheory.Theorems.Instances.ModArith.Bridge.FoldedModTester
open scoped ENNReal NNReal

namespace OpenTheory.Theorems.Instances.ModArith.Bridge.TransferAndEmpirical

/-! ## Section 1: Computable White-Box Modular-Addition Checkers & Drop-One Countermodels -/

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
  decide (if spec.qMod = 0 then spec.nSample = 0
    else 8 * spec.qMod * spec.nSample ≤ spec.pMod * spec.pMod)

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
      π_out ((((π_in.symm (seq t).1.1 + π_in.symm (seq t).1.2).val : ℕ) : ZMod qMod)) =
        (seq t).2)

/-- **Executable white-box finite `ZMod p` row-agreement check**: `checkRelabelRowAgreement`
certifies `a ≠ π₁ 0` and full row agreement across `ZMod p` in finite decidable arithmetic. -/
theorem bridge_whitebox_zmod_row_agreement (p : ℕ) [NeZero p]
    (π₁ π₂ : Equiv.Perm (ZMod p)) (a : ZMod p)
    (hchk : checkRelabelRowAgreement p π₁ π₂ a = true) :
    a ≠ π₁ 0 ∧
      ∀ b : ZMod p, b ≠ π₁ 0 →
        relabelTarget π₁ (a, b) = relabelTarget π₂ (a, b) := by
  unfold checkRelabelRowAgreement at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  refine ⟨hchk.1, fun b hb => ?_⟩
  exact hchk.2 b hb

/-- **Executable white-box finite `ZMod p` realizability check**: `checkRelabelRealizable`
decides realizability of a finite trace by `relabelHypothesisClass p`. -/
theorem bridge_whitebox_relabel_realizable (p T : ℕ) [NeZero p]
    (seq : Fin T → (ZMod p × ZMod p) × ZMod p)
    (hchk : checkRelabelRealizable p T seq = true) :
    ∃ f ∈ relabelHypothesisClass p, ∀ t : Fin T, f (seq t).1 = (seq t).2 := by
  unfold checkRelabelRealizable at hchk
  simp only [decide_eq_true_eq] at hchk
  rcases hchk with ⟨π, hπ⟩
  exact ⟨relabelTarget π, ⟨π, rfl⟩, hπ⟩

/-- **Executable white-box finite folded-mod realizability check**: `checkFoldedRealizable`
decides realizability of a finite trace by `foldedHypothesisClass p qMod`. -/
theorem bridge_whitebox_folded_realizable (p qMod T : ℕ) [NeZero p] [NeZero qMod]
    (seq : Fin T → (ZMod p × ZMod p) × ZMod qMod)
    (hchk : checkFoldedRealizable p qMod T seq = true) :
    ∃ f ∈ foldedHypothesisClass p qMod, ∀ t : Fin T, f (seq t).1 = (seq t).2 := by
  unfold checkFoldedRealizable at hchk
  simp only [decide_eq_true_eq] at hchk
  rcases hchk with ⟨π_in, π_out, hπ⟩
  refine ⟨relabelFoldedTarget π_in π_out, ⟨(π_in, π_out), rfl⟩, fun t => ?_⟩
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
      have hr : ((8 * spec.qMod * spec.nSample : ℕ) : ℝ) ≤
          ((spec.pMod * spec.pMod : ℕ) : ℝ) := by
        exact_mod_cast h
      push_cast at hr
      linarith
    · intro h
      have hr : ((8 * spec.qMod * spec.nSample : ℕ) : ℝ) ≤
          ((spec.pMod * spec.pMod : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast hr

/-- **`Problems.WhiteBoxCert`** for the computable folded modular-addition sample-ratio check. -/
def foldedSampleRatioWhiteBoxCert :
    WhiteBoxCert (fun spec : FoldedRatioSpec =>
      (spec.nSample : ℝ) ≤ (spec.pMod : ℝ) * (spec.pMod : ℝ) / (8 * (spec.qMod : ℝ))) where
  check := checkNatFoldedSampleRatio
  sound := fun spec h => (bridge_whitebox_nat_folded_sample_ratio spec).mp h

/-- **`Problems.WhiteBoxCert`** for finite `ZMod p` row agreement of two relabellings. -/
def relabelRowAgreementWhiteBoxCert (p : ℕ) [NeZero p] :
    WhiteBoxCert (fun triple : Equiv.Perm (ZMod p) × Equiv.Perm (ZMod p) × ZMod p =>
      triple.2.2 ≠ triple.1 0 ∧
        ∀ b : ZMod p, b ≠ triple.1 0 →
          relabelTarget triple.1 (triple.2.2, b) = relabelTarget triple.2.1 (triple.2.2, b)) where
  check := fun triple => checkRelabelRowAgreement p triple.1 triple.2.1 triple.2.2
  sound := fun triple h => bridge_whitebox_zmod_row_agreement p triple.1 triple.2.1 triple.2.2 h

/-- **`Problems.WhiteBoxCert`** for finite-trace realizability by `relabelHypothesisClass p`. -/
def relabelRealizableWhiteBoxCert (p T : ℕ) [NeZero p] :
    WhiteBoxCert (fun seq : Fin T → (ZMod p × ZMod p) × ZMod p =>
      ∃ f ∈ relabelHypothesisClass p, ∀ t : Fin T, f (seq t).1 = (seq t).2) where
  check := checkRelabelRealizable p T
  sound := fun seq h => bridge_whitebox_relabel_realizable p T seq h

/-- **`Problems.WhiteBoxCert`** for finite-trace realizability by `foldedHypothesisClass p qMod`. -/
def foldedRealizableWhiteBoxCert (p qMod T : ℕ) [NeZero p] [NeZero qMod] :
    WhiteBoxCert (fun seq : Fin T → (ZMod p × ZMod p) × ZMod qMod =>
      ∃ f ∈ foldedHypothesisClass p qMod, ∀ t : Fin T, f (seq t).1 = (seq t).2) where
  check := checkFoldedRealizable p qMod T
  sound := fun seq h => bridge_whitebox_folded_realizable p qMod T seq h

/-- Domain-matched witness for all four computable Modular-Addition white-box checkers. -/
theorem witness_modArith_extended_whitebox :
    foldedSampleRatioWhiteBoxCert.check ⟨5, 3, 1⟩ = true ∧
    (relabelRowAgreementWhiteBoxCert 5).check (Equiv.refl (ZMod 5), Equiv.refl (ZMod 5), 1) =
      true ∧
    (relabelRealizableWhiteBoxCert 2 1).check (fun _ => ((0, 0), 0)) = true ∧
    (foldedRealizableWhiteBoxCert 3 2 1).check (fun _ => ((0, 0), 0)) = true := by
  have h1 : foldedSampleRatioWhiteBoxCert.check ⟨5, 3, 1⟩ = true := by decide
  have h2 : (relabelRowAgreementWhiteBoxCert 5).check
      (Equiv.refl (ZMod 5), Equiv.refl (ZMod 5), 1) = true := by decide
  have h3 : (relabelRealizableWhiteBoxCert 2 1).check (fun _ => ((0, 0), 0)) = true := by
    unfold relabelRealizableWhiteBoxCert checkRelabelRealizable
    rw [decide_eq_true_eq]
    exact ⟨Equiv.refl (ZMod 2), fun _ => by simp⟩
  have h4 : (foldedRealizableWhiteBoxCert 3 2 1).check (fun _ => ((0, 0), 0)) = true := by
    unfold foldedRealizableWhiteBoxCert checkFoldedRealizable
    rw [decide_eq_true_eq]
    exact ⟨Equiv.refl (ZMod 3), Equiv.refl (ZMod 2), fun _ => by simp⟩
  exact ⟨h1, h2, h3, h4⟩

/-- Concrete boundary point at `p = 1`: `ZMod 1` is a singleton, so `linearityCheck` passes on
`relabelTarget (Equiv.swap 0 1)` at `((0, 0), (0, 0))` even though `2 ≤ p` fails. -/
theorem relabel_blr_holds_at_p1 :
    ¬ (2 ≤ (1 : ℕ)) ∧
      linearityCheck
        (relabelTarget (p := 1) (Equiv.swap (0 : ZMod 1) 1))
        ((0, 0), (0, 0)) := by
  refine ⟨by omega, ?_⟩
  unfold linearityCheck
  exact Subsingleton.elim _ _

/-- **Drop `2 ≤ p` countermodel**: dropping `2 ≤ p` from BLR failure for relabelled modular
addition is false across all `p` with `[NeZero p]`, witnessed at `p = 1`. -/
theorem cm_relabel_blr_fails_drop_ge2 :
    ¬ (∀ (p : ℕ) [NeZero p],
      ¬ linearityCheck
        (relabelTarget (p := p) (Equiv.swap (0 : ZMod p) 1))
        ((0, 0), (0, 0))) := by
  intro hall
  exact hall 1 relabel_blr_holds_at_p1.2

/-- Concrete boundary point at `p = 3, qMod = 3`: `foldedTarget 3 3 (a, b) = a + b` is
left-cancellative, so the left-cancellation failure conjunct of `groupLawTester_rejects_foldedModAdd`
fails when `qMod < p` is dropped. -/
theorem folded_leftCancel_holds_at_3_3 :
    ¬ ((3 : ℕ) < 3) ∧
      ¬ (∃ (a b₁ b₂ : ZMod 3), b₁ ≠ b₂ ∧
          foldedTarget 3 3 (a, b₁) = foldedTarget 3 3 (a, b₂)) := by
  refine ⟨by omega, ?_⟩
  rintro ⟨a, b₁, b₂, hne, heq⟩
  have hcast : ∀ s : ZMod 3, foldMod 3 3 s = s := fun s => ZMod.natCast_zmod_val s
  unfold foldedTarget addTarget at heq
  rw [hcast, hcast] at heq
  exact hne (add_left_cancel heq)

/-- **Drop `qMod < p` countermodel**: dropping `qMod < p` from `groupLawTester_rejects_foldedModAdd`
is false across all `[NeZero p] [NeZero qMod]`, witnessed at `(3, 3)`. -/
theorem cm_folded_groupLawTester_rejects_drop_q_lt_p :
    ¬ (∀ (p qMod : ℕ) [NeZero p] [NeZero qMod],
      ∃ (a b₁ b₂ : ZMod p), b₁ ≠ b₂ ∧
        foldedTarget p qMod (a, b₁) = foldedTarget p qMod (a, b₂)) := by
  intro hall
  exact folded_leftCancel_holds_at_3_3.2 (hall 3 3)

noncomputable section
open scoped Classical

/-! ## Section 2: Task 1 & Task 2 Fourier `n`-Independent Ridge Transfer, `NearTransferContract` & Witnesses -/

section ModArithTrainedTransfer

private lemma oneHotLabelEnc_sq_sum_eq_one {Y : Type*} [Fintype Y] [DecidableEq Y] (y : Y) :
    ∑ c : Y, (oneHotLabelEnc y c) ^ 2 = 1 := by
  unfold oneHotLabelEnc
  have hpt : ∀ c : Y, (if c = y then (1 : ℝ) else 0) ^ 2 = if c = y then 1 else 0 := by
    intro c; split_ifs <;> norm_num
  simp_rw [hpt]
  simp

/-- **Task 1 `fourierFeatureMap` `n`-Independent Ridge Transfer**:
specializing `empRidge_sqLoss_n_independent_transfer_fintype` to Task 1
(`ZMod p × ZMod p → ZMod p`) with `fourierFeatureMap π` (`‖Φ(x)‖² = p`, so `R = √p`) and one-hot
labels (`B_y = 1`) proves an `n`-independent trained-learner `NearTransfer` bound. -/
theorem bridge_fourier_ridge_n_independent_transfer_task1
    {p n : ℕ} [NeZero p] (hn : 1 ≤ n)
    (π : Equiv.Perm (ZMod p))
    (ρ ρ' : Measure ((ZMod p × ZMod p) × ZMod p))
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ']
    {wd ε : ℝ} (hwd : 0 < wd)
    (htv : (Metrics.tvDist ρ ρ').toReal ≤ ε) :
    |∫ S', StatLean.StatisticalLearning.risk ρ'
          (ridgeSqLoss (fourierFeatureMap π) oneHotLabelEnc)
          (empRidgeMinimizerXY hn (fourierFeatureMap π) oneHotLabelEnc hwd S')
        ∂(StatLean.StatisticalLearning.sampleLaw ρ' n) -
      ∫ S, StatLean.StatisticalLearning.risk ρ
          (ridgeSqLoss (fourierFeatureMap π) oneHotLabelEnc)
          (empRidgeMinimizerXY hn (fourierFeatureMap π) oneHotLabelEnc hwd S)
        ∂(StatLean.StatisticalLearning.sampleLaw ρ n)| ≤
      ((1 + Real.sqrt (p : ℝ) / Real.sqrt wd) ^ 2 / 2 +
        (2 * (p : ℝ) * (1 + Real.sqrt (p : ℝ) / Real.sqrt wd) ^ 2) / wd) * ε := by
  have hΦ : ∀ x : ZMod p × ZMod p, ∑ j : Fin (2 * p), (fourierFeatureMap π x j) ^ 2 ≤ (p : ℝ) :=
    fun x => le_of_eq (fourierFeatureMap_normSq π x)
  have henc : ∀ y : ZMod p, ∑ c : ZMod p, (oneHotLabelEnc y c) ^ 2 ≤ (1 : ℝ) ^ 2 := fun y => by
    rw [oneHotLabelEnc_sq_sum_eq_one]; norm_num
  have htr := empRidge_sqLoss_n_independent_transfer_fintype hn ρ ρ'
    (fourierFeatureMap π) oneHotLabelEnc hwd (Nat.cast_nonneg p) (by norm_num : (0 : ℝ) ≤ 1)
    hΦ henc htv
  have hsimp :
      ((1 + Real.sqrt (p : ℝ) * (1 / Real.sqrt wd)) ^ 2 / 2 +
        (2 * (p : ℝ) * (1 + Real.sqrt (p : ℝ) * (1 / Real.sqrt wd)) ^ 2) / wd) * ε =
      ((1 + Real.sqrt (p : ℝ) / Real.sqrt wd) ^ 2 / 2 +
        (2 * (p : ℝ) * (1 + Real.sqrt (p : ℝ) / Real.sqrt wd) ^ 2) / wd) * ε := by ring
  rwa [hsimp] at htr

/-- **Task 2 `fourierFeatureMap` `n`-Independent Ridge Transfer**:
specializing `empRidge_sqLoss_n_independent_transfer_fintype` to Task 2
(`ZMod p × ZMod p → ZMod qMod`) with `fourierFeatureMap π_in` (`‖Φ(x)‖² = p`) and one-hot labels
(`B_y = 1`) proves an `n`-independent trained-learner `NearTransfer` bound. -/
theorem bridge_fourier_ridge_n_independent_transfer_task2
    {p qMod n : ℕ} [NeZero p] [NeZero qMod] (hn : 1 ≤ n)
    (π_in : Equiv.Perm (ZMod p))
    (ρ ρ' : Measure ((ZMod p × ZMod p) × ZMod qMod))
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ']
    {wd ε : ℝ} (hwd : 0 < wd)
    (htv : (Metrics.tvDist ρ ρ').toReal ≤ ε) :
    |∫ S', StatLean.StatisticalLearning.risk ρ'
          (ridgeSqLoss (fourierFeatureMap π_in) oneHotLabelEnc)
          (empRidgeMinimizerXY hn (fourierFeatureMap π_in) oneHotLabelEnc hwd S')
        ∂(StatLean.StatisticalLearning.sampleLaw ρ' n) -
      ∫ S, StatLean.StatisticalLearning.risk ρ
          (ridgeSqLoss (fourierFeatureMap π_in) oneHotLabelEnc)
          (empRidgeMinimizerXY hn (fourierFeatureMap π_in) oneHotLabelEnc hwd S)
        ∂(StatLean.StatisticalLearning.sampleLaw ρ n)| ≤
      ((1 + Real.sqrt (p : ℝ) / Real.sqrt wd) ^ 2 / 2 +
        (2 * (p : ℝ) * (1 + Real.sqrt (p : ℝ) / Real.sqrt wd) ^ 2) / wd) * ε := by
  have hΦ : ∀ x : ZMod p × ZMod p, ∑ j : Fin (2 * p), (fourierFeatureMap π_in x j) ^ 2 ≤ (p : ℝ) :=
    fun x => le_of_eq (fourierFeatureMap_normSq π_in x)
  have henc : ∀ y : ZMod qMod, ∑ c : ZMod qMod, (oneHotLabelEnc y c) ^ 2 ≤ (1 : ℝ) ^ 2 :=
    fun y => by rw [oneHotLabelEnc_sq_sum_eq_one]; norm_num
  have htr := empRidge_sqLoss_n_independent_transfer_fintype hn ρ ρ'
    (fourierFeatureMap π_in) oneHotLabelEnc hwd (Nat.cast_nonneg p) (by norm_num : (0 : ℝ) ≤ 1)
    hΦ henc htv
  have hsimp :
      ((1 + Real.sqrt (p : ℝ) * (1 / Real.sqrt wd)) ^ 2 / 2 +
        (2 * (p : ℝ) * (1 + Real.sqrt (p : ℝ) * (1 / Real.sqrt wd)) ^ 2) / wd) * ε =
      ((1 + Real.sqrt (p : ℝ) / Real.sqrt wd) ^ 2 / 2 +
        (2 * (p : ℝ) * (1 + Real.sqrt (p : ℝ) / Real.sqrt wd) ^ 2) / wd) * ε := by ring
  rwa [hsimp] at htr

/-- Certified ridge Frobenius-norm ball `{W : Y → Fin (2 * p) → ℝ // frobNormSq W ≤ 1 / wd}` for
Fourier features with one-hot label encoding (`B_y = 1`). -/
abbrev FourierRidgeBall (p : ℕ) (Y : Type*) [Fintype Y] (wd : ℝ) :=
  {W : Y → Fin (2 * p) → ℝ // frobNormSq W ≤ 1 / wd}

/-- Empirical ridge learner with `fourierFeatureMap π` landing inside `FourierRidgeBall p Y wd`. -/
def fourierRidgeBallLearner {p n : ℕ} [NeZero p] (hn : 1 ≤ n)
    {Y : Type*} [Fintype Y] [DecidableEq Y]
    (π : Equiv.Perm (ZMod p)) {wd : ℝ} (hwd : 0 < wd) :
    (Fin n → (ZMod p × ZMod p) × Y) → FourierRidgeBall p Y wd :=
  fun S =>
    ⟨empRidgeMinimizerXY hn (fourierFeatureMap π) oneHotLabelEnc hwd S, by
      have h := empRidgeMinimizerXY_frobNormSq_le hn (fourierFeatureMap π) oneHotLabelEnc
        hwd (by norm_num : (0 : ℝ) ≤ 1)
        (fun y => by rw [oneHotLabelEnc_sq_sum_eq_one]; norm_num) S
      simpa using h⟩

/-- **`Problems.NearTransferContract` (`TransferChannel.trainedStability`) for Task 1 Fourier
Ridge (`n`-independent penalty):** directly instantiates `trainedRidgeNIndependentContract` over
the exact relabelled modular-addition kernel family `{relabelTask π | π : Equiv.Perm (ZMod p)}`
with explicit `ResidualAssumptions` and `n`-independent penalty `(B + C / wd) * ε.toReal`. -/
def fourierRidgeTask1_nearTransferContract {p n : ℕ} [NeZero p] (hn : 1 ≤ n)
    {U : Type*} [MeasurableSpace U]
    (π : Equiv.Perm (ZMod p)) {wd : ℝ} (hwd : 0 < wd) :
    NearTransferContract
      (BatchSetup (ZMod p × ZMod p) (ZMod p) (ZMod p → ℝ)
        (FourierRidgeBall p (ZMod p) wd) U n) :=
  trainedRidgeNIndependentContract hn
    (Set.range (relabelTask (p := p)))
    (by rintro _ ⟨π', rfl⟩; exact instIsMarkovKernelRelabelTask π')
    (fourierRidgeBallLearner hn π hwd)
    ((1 + Real.sqrt (p : ℝ) / Real.sqrt wd) ^ 2 / 2)
    (2 * (p : ℝ) * (1 + Real.sqrt (p : ℝ) / Real.sqrt wd) ^ 2)
    wd (by positivity) hwd

/-- **`Problems.NearTransferContract` (`TransferChannel.trainedStability`) for Task 2 Fourier
Ridge (`n`-independent penalty):** instantiates `trainedRidgeNIndependentContract` over the exact
folded modular-addition kernel family `{relabelFoldedTask π_in π_out}` with explicit
`ResidualAssumptions` and `n`-independent penalty `(B + C / wd) * ε.toReal`. -/
def fourierRidgeTask2_nearTransferContract {p qMod n : ℕ} [NeZero p] [NeZero qMod] (hn : 1 ≤ n)
    {U : Type*} [MeasurableSpace U]
    (π_in : Equiv.Perm (ZMod p)) {wd : ℝ} (hwd : 0 < wd) :
    NearTransferContract
      (BatchSetup (ZMod p × ZMod p) (ZMod qMod) (ZMod qMod → ℝ)
        (FourierRidgeBall p (ZMod qMod) wd) U n) :=
  trainedRidgeNIndependentContract hn
    (Set.range (fun pair : Equiv.Perm (ZMod p) × Equiv.Perm (ZMod qMod) =>
      relabelFoldedTask pair.1 pair.2))
    (by rintro _ ⟨⟨π₁, π₂⟩, rfl⟩; exact instIsMarkovKernelRelabelFoldedTask π₁ π₂)
    (fourierRidgeBallLearner hn π_in hwd)
    ((1 + Real.sqrt (p : ℝ) / Real.sqrt wd) ^ 2 / 2)
    (2 * (p : ℝ) * (1 + Real.sqrt (p : ℝ) / Real.sqrt wd) ^ 2)
    wd (by positivity) hwd

/-- Uniform input population on `ZMod 5 × ZMod 5` used for the concrete `p = 5` non-vacuity
witnesses. -/
def taskWitnessPop5 : Measure (ZMod 5 × ZMod 5) :=
  uniformOn (Set.univ : Set (ZMod 5 × ZMod 5))

instance instIsProbabilityMeasureTaskWitnessPop5 : IsProbabilityMeasure taskWitnessPop5 :=
  isProbabilityMeasure_uniformOn (Set.toFinite _) ⟨((0 : ZMod 5), (0 : ZMod 5)), Set.mem_univ _⟩

/-- Exact Task-1 data law on `ZMod 5` for `π = 1`. -/
def task1WitnessLaw : Measure ((ZMod 5 × ZMod 5) × ZMod 5) :=
  taskWitnessPop5 ⊗ₘ relabelTask (p := 5) 1

/-- `(1 / 4)`-contaminated Task-1 data law on `ZMod 5` mixing `π = 1` with `Equiv.swap 0 1`. -/
def task1WitnessContamLaw : Measure ((ZMod 5 × ZMod 5) × ZMod 5) :=
  ENNReal.ofReal (1 - (1 / 4 : ℝ)) • task1WitnessLaw +
    ENNReal.ofReal (1 / 4 : ℝ) •
      (taskWitnessPop5 ⊗ₘ relabelTask (p := 5) (Equiv.swap (0 : ZMod 5) (1 : ZMod 5)))

/-- Exact Task-2 data law on `(ZMod 5 × ZMod 5) × ZMod 2` for `(1, 1)`. -/
def task2WitnessLaw : Measure ((ZMod 5 × ZMod 5) × ZMod 2) :=
  taskWitnessPop5 ⊗ₘ relabelFoldedTask (p := 5) (qMod := 2) 1 1

/-- `(1 / 4)`-contaminated Task-2 data law mixing `(1, 1)` with output-flipped `(1, swap 0 1)`. -/
def task2WitnessContamLaw : Measure ((ZMod 5 × ZMod 5) × ZMod 2) :=
  ENNReal.ofReal (1 - (1 / 4 : ℝ)) • task2WitnessLaw +
    ENNReal.ofReal (1 / 4 : ℝ) •
      (taskWitnessPop5 ⊗ₘ
        relabelFoldedTask (p := 5) (qMod := 2) 1 (Equiv.swap (0 : ZMod 2) (1 : ZMod 2)))

/-- **Exact Premise-Matched Witness for `bridge_fourier_ridge_n_independent_transfer_task1`**:
at `p = 5`, `n = 2`, `wd = 1`, `π = 1`, `task1WitnessLaw` and `task1WitnessContamLaw` are distinct
probability laws with `0 < tvDist ≤ ENNReal.ofReal (1 / 4)` satisfying the exact `n`-independent
Task-1 Fourier ridge transfer inequality. -/
theorem witness_bridge_fourier_ridge_transfer_task1 :
    Nat.Prime 5 ∧
    IsProbabilityMeasure task1WitnessLaw ∧
    IsProbabilityMeasure task1WitnessContamLaw ∧
    0 < Metrics.tvDist task1WitnessLaw task1WitnessContamLaw ∧
    Metrics.tvDist task1WitnessLaw task1WitnessContamLaw ≤ ENNReal.ofReal (1 / 4 : ℝ) ∧
    |∫ S', StatLean.StatisticalLearning.risk task1WitnessContamLaw
          (ridgeSqLoss (fourierFeatureMap (1 : Equiv.Perm (ZMod 5))) oneHotLabelEnc)
          (empRidgeMinimizerXY (Nat.le_succ 1) (fourierFeatureMap (1 : Equiv.Perm (ZMod 5)))
            oneHotLabelEnc zero_lt_one S')
        ∂(StatLean.StatisticalLearning.sampleLaw task1WitnessContamLaw 2) -
      ∫ S, StatLean.StatisticalLearning.risk task1WitnessLaw
          (ridgeSqLoss (fourierFeatureMap (1 : Equiv.Perm (ZMod 5))) oneHotLabelEnc)
          (empRidgeMinimizerXY (Nat.le_succ 1) (fourierFeatureMap (1 : Equiv.Perm (ZMod 5)))
            oneHotLabelEnc zero_lt_one S)
        ∂(StatLean.StatisticalLearning.sampleLaw task1WitnessLaw 2)| ≤
      ((1 + Real.sqrt (5 : ℝ) / Real.sqrt (1 : ℝ)) ^ 2 / 2 +
        (2 * (5 : ℝ) * (1 + Real.sqrt (5 : ℝ) / Real.sqrt (1 : ℝ)) ^ 2) / (1 : ℝ)) *
        (1 / 4 : ℝ) := by
  have hp5 : Nat.Prime 5 := by decide
  let ρ₀ : Measure ((ZMod 5 × ZMod 5) × ZMod 5) :=
    taskWitnessPop5 ⊗ₘ relabelTask (p := 5) (Equiv.swap (0 : ZMod 5) (1 : ZMod 5))
  have hρ : IsProbabilityMeasure task1WitnessLaw := by
    unfold task1WitnessLaw; infer_instance
  have hρ₀ : IsProbabilityMeasure ρ₀ := by
    unfold ρ₀; infer_instance
  have hρ' : IsProbabilityMeasure task1WitnessContamLaw :=
    isProbabilityMeasure_convexMix task1WitnessLaw ρ₀
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have htv_le : Metrics.tvDist task1WitnessLaw task1WitnessContamLaw ≤ ENNReal.ofReal (1 / 4 : ℝ) :=
    tvDist_convexMix_le task1WitnessLaw ρ₀ (by norm_num) (by norm_num)
  have htv_toReal : (Metrics.tvDist task1WitnessLaw task1WitnessContamLaw).toReal ≤ (1 / 4 : ℝ) := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top htv_le
    rwa [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4)] at h1
  have hρ_pt : 0 < (task1WitnessLaw {(((0 : ZMod 5), (0 : ZMod 5)), (0 : ZMod 5))}).toReal := by
    have heq : task1WitnessLaw {(((0 : ZMod 5), (0 : ZMod 5)), (0 : ZMod 5))} = (25 : ℝ≥0∞)⁻¹ := by
      unfold task1WitnessLaw relabelTask
      rw [dataLaw_det_singleton]
      have hval : relabelTarget (1 : Equiv.Perm (ZMod 5)) ((0 : ZMod 5), (0 : ZMod 5)) =
          (0 : ZMod 5) := by
        simp [relabelTarget_one, addTarget]
      rw [hval]
      simp only [↓reduceIte]
      exact uniformOn_zmod5_prod_singleton ((0 : ZMod 5), (0 : ZMod 5))
    rw [heq, ENNReal.toReal_inv]
    norm_num
  have hρ₀_pt : ρ₀ {(((0 : ZMod 5), (0 : ZMod 5)), (0 : ZMod 5))} = 0 := by
    unfold ρ₀ relabelTask
    rw [dataLaw_det_singleton]
    have hval : (0 : ZMod 5) ≠
        relabelTarget (Equiv.swap (0 : ZMod 5) (1 : ZMod 5)) ((0 : ZMod 5), (0 : ZMod 5)) := by
      change (0 : ZMod 5) ≠ (Equiv.swap (0 : ZMod 5) 1)
        ((Equiv.swap (0 : ZMod 5) 1).symm 0 + (Equiv.swap (0 : ZMod 5) 1).symm 0)
      decide
    split_ifs with h
    · exact absurd h hval
    · rfl
  have htv_pos : 0 < Metrics.tvDist task1WitnessLaw task1WitnessContamLaw :=
    tvDist_convexMix_pos_of_singleton task1WitnessLaw ρ₀ (by norm_num) (by norm_num) hρ_pt hρ₀_pt
  have htr := bridge_fourier_ridge_n_independent_transfer_task1 (p := 5) (n := 2)
    (Nat.le_succ 1) (1 : Equiv.Perm (ZMod 5)) task1WitnessLaw task1WitnessContamLaw
    (wd := (1 : ℝ)) (ε := (1 / 4 : ℝ)) zero_lt_one htv_toReal
  exact ⟨hp5, hρ, hρ', htv_pos, htv_le, htr⟩

/-- **Exact Premise-Matched Witness for `bridge_fourier_ridge_n_independent_transfer_task2`**:
at `p = 5, qMod = 2`, `n = 2`, `wd = 1`, `π_in = 1`, `task2WitnessLaw` and `task2WitnessContamLaw`
are distinct probability laws with `0 < tvDist ≤ ENNReal.ofReal (1 / 4)` satisfying the exact
`n`-independent Task-2 Fourier ridge transfer inequality. -/
theorem witness_bridge_fourier_ridge_transfer_task2 :
    Nat.Prime 5 ∧
    Nat.Prime 2 ∧
    (2 : ℕ) < 5 ∧
    IsProbabilityMeasure task2WitnessLaw ∧
    IsProbabilityMeasure task2WitnessContamLaw ∧
    0 < Metrics.tvDist task2WitnessLaw task2WitnessContamLaw ∧
    Metrics.tvDist task2WitnessLaw task2WitnessContamLaw ≤ ENNReal.ofReal (1 / 4 : ℝ) ∧
    |∫ S', StatLean.StatisticalLearning.risk task2WitnessContamLaw
          (ridgeSqLoss (fourierFeatureMap (1 : Equiv.Perm (ZMod 5))) oneHotLabelEnc)
          (empRidgeMinimizerXY (Nat.le_succ 1) (fourierFeatureMap (1 : Equiv.Perm (ZMod 5)))
            oneHotLabelEnc zero_lt_one S')
        ∂(StatLean.StatisticalLearning.sampleLaw task2WitnessContamLaw 2) -
      ∫ S, StatLean.StatisticalLearning.risk task2WitnessLaw
          (ridgeSqLoss (fourierFeatureMap (1 : Equiv.Perm (ZMod 5))) oneHotLabelEnc)
          (empRidgeMinimizerXY (Nat.le_succ 1) (fourierFeatureMap (1 : Equiv.Perm (ZMod 5)))
            oneHotLabelEnc zero_lt_one S)
        ∂(StatLean.StatisticalLearning.sampleLaw task2WitnessLaw 2)| ≤
      ((1 + Real.sqrt (5 : ℝ) / Real.sqrt (1 : ℝ)) ^ 2 / 2 +
        (2 * (5 : ℝ) * (1 + Real.sqrt (5 : ℝ) / Real.sqrt (1 : ℝ)) ^ 2) / (1 : ℝ)) *
        (1 / 4 : ℝ) := by
  have hp5 : Nat.Prime 5 := by decide
  have hq2 : Nat.Prime 2 := by decide
  have h2lt5 : (2 : ℕ) < 5 := by decide
  let ρ₀ : Measure ((ZMod 5 × ZMod 5) × ZMod 2) :=
    taskWitnessPop5 ⊗ₘ
      relabelFoldedTask (p := 5) (qMod := 2) 1 (Equiv.swap (0 : ZMod 2) (1 : ZMod 2))
  have hρ : IsProbabilityMeasure task2WitnessLaw := by
    unfold task2WitnessLaw; infer_instance
  have hρ₀ : IsProbabilityMeasure ρ₀ := by
    unfold ρ₀; infer_instance
  have hρ' : IsProbabilityMeasure task2WitnessContamLaw :=
    isProbabilityMeasure_convexMix task2WitnessLaw ρ₀
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have htv_le : Metrics.tvDist task2WitnessLaw task2WitnessContamLaw ≤ ENNReal.ofReal (1 / 4 : ℝ) :=
    tvDist_convexMix_le task2WitnessLaw ρ₀ (by norm_num) (by norm_num)
  have htv_toReal : (Metrics.tvDist task2WitnessLaw task2WitnessContamLaw).toReal ≤ (1 / 4 : ℝ) := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top htv_le
    rwa [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4)] at h1
  have hρ_pt : 0 < (task2WitnessLaw {(((0 : ZMod 5), (0 : ZMod 5)), (0 : ZMod 2))}).toReal := by
    have heq : task2WitnessLaw {(((0 : ZMod 5), (0 : ZMod 5)), (0 : ZMod 2))} = (25 : ℝ≥0∞)⁻¹ := by
      unfold task2WitnessLaw relabelFoldedTask
      rw [dataLaw_det_singleton]
      have hval : relabelFoldedTarget (p := 5) (qMod := 2) 1 1 ((0 : ZMod 5), (0 : ZMod 5)) =
          (0 : ZMod 2) := by
        simp only [relabelFoldedTarget, foldedTarget, foldMod, addTarget]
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
        relabelFoldedTarget (p := 5) (qMod := 2) 1 (Equiv.swap (0 : ZMod 2) (1 : ZMod 2))
          ((0 : ZMod 5), (0 : ZMod 5)) := by
      simp only [relabelFoldedTarget, foldedTarget, foldMod, addTarget]
      decide
    split_ifs with h
    · exact absurd h hval
    · rfl
  have htv_pos : 0 < Metrics.tvDist task2WitnessLaw task2WitnessContamLaw :=
    tvDist_convexMix_pos_of_singleton task2WitnessLaw ρ₀ (by norm_num) (by norm_num) hρ_pt hρ₀_pt
  have htr := bridge_fourier_ridge_n_independent_transfer_task2 (p := 5) (qMod := 2) (n := 2)
    (Nat.le_succ 1) (1 : Equiv.Perm (ZMod 5)) task2WitnessLaw task2WitnessContamLaw
    (wd := (1 : ℝ)) (ε := (1 / 4 : ℝ)) zero_lt_one htv_toReal
  exact ⟨hp5, hq2, h2lt5, hρ, hρ', htv_pos, htv_le, htr⟩

end ModArithTrainedTransfer

/-! ## Section 3: White-Box Certified Adversarial Robustness Brackets (`Objects.Derived`) -/

section AdversarialRobustnessBridge

/-- **White-Box Certified `ℓ₂` / `ℓ_∞` Adversarial Robustness Bracket for Task 1**:
combines `fourier_circuit_certified_robust_radius_task1` (`ℓ₂` radius `1 / (50 √p)`),
`fourier_circuit_certified_robust_linf_task1` (`ℓ_∞` radius `1 / (50 p)`), and
`adversarial_attack_succeeds_at_distance_sqrt2_task1` (`√2` attack witness). -/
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

/-- **White-Box Certified `ℓ₂` / `ℓ_∞` Adversarial Robustness Bracket for Task 2**:
combines `fourier_circuit_certified_robust_radius_task2` (`ℓ₂` radius `1 / (50 * (p/q + 1) * √p)`),
the `ℓ_∞ → ℓ₂` embedding (`ℓ_∞` radius `1 / (50 * (p/q + 1) * p)`), and
`adversarial_attack_succeeds_at_distance_sqrt2_task2` (`√2` attack witness). -/
theorem bridge_adversarial_robustness_cert_task2
    {p qMod : ℕ} [NeZero p] [NeZero qMod] (hq : 2 ≤ qMod) (hqp : qMod ≤ p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod qMod)) (a b : ZMod p) :
    (∀ δ_a δ_b : ZMod p → ℝ,
      l2NormVec δ_a ≤ 1 / (50 * ((p / qMod + 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ)) →
      l2NormVec δ_b ≤ 1 / (50 * ((p / qMod + 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ)) →
      strictZeroOneLoss
        (foldModHead p qMod π_in π_out
          (quadLogitsVec (fourierQuadMLP π_in)
            (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i)))
        (relabelFoldTarget p qMod π_in π_out (a, b)) = 0) ∧
    (∀ δ_a δ_b : ZMod p → ℝ,
      (∀ i : ZMod p, |δ_a i| ≤ 1 / (50 * ((p / qMod + 1 : ℕ) : ℝ) * (p : ℝ))) →
      (∀ i : ZMod p, |δ_b i| ≤ 1 / (50 * ((p / qMod + 1 : ℕ) : ℝ) * (p : ℝ))) →
      strictZeroOneLoss
        (foldModHead p qMod π_in π_out
          (quadLogitsVec (fourierQuadMLP π_in)
            (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i)))
        (relabelFoldTarget p qMod π_in π_out (a, b)) = 0) ∧
    (∃ δ_a δ_b : ZMod p → ℝ,
      l2NormVec δ_a = Real.sqrt 2 ∧ l2NormVec δ_b = 0 ∧
      (∀ i : ZMod p, |δ_a i| ≤ 1 ∧ |δ_b i| ≤ 1) ∧
      strictZeroOneLoss
        (foldModHead p qMod π_in π_out
          (quadLogitsVec (fourierQuadMLP π_in)
            (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i)))
        (relabelFoldTarget p qMod π_in π_out (a, b)) = 1) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have hF_pos : (0 : ℝ) < ((p / qMod + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hl2_of_linf : ∀ δ : ZMod p → ℝ,
      (∀ i : ZMod p, |δ i| ≤ 1 / (50 * ((p / qMod + 1 : ℕ) : ℝ) * (p : ℝ))) →
      l2NormVec δ ≤ 1 / (50 * ((p / qMod + 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ)) := by
    intro δ hδ
    unfold l2NormVec l2NormSqVec
    have hsq : ∑ i : ZMod p, (δ i) ^ 2 ≤
        (1 / (50 * ((p / qMod + 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ))) ^ 2 := by
      calc ∑ i : ZMod p, (δ i) ^ 2
          ≤ ∑ _i : ZMod p, (1 / (50 * ((p / qMod + 1 : ℕ) : ℝ) * (p : ℝ))) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [← sq_abs (δ i)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hδ i) 2
        _ = (p : ℝ) * (1 / (50 * ((p / qMod + 1 : ℕ) : ℝ) * (p : ℝ))) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        _ = (1 / (50 * ((p / qMod + 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ))) ^ 2 := by
            simp only [div_pow, one_pow, mul_pow, Real.sq_sqrt hp_pos.le]
            field_simp [ne_of_gt hp_pos, ne_of_gt hF_pos]
    calc Real.sqrt (∑ i : ZMod p, (δ i) ^ 2)
        ≤ Real.sqrt ((1 / (50 * ((p / qMod + 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ))) ^ 2) :=
          Real.sqrt_le_sqrt hsq
      _ = 1 / (50 * ((p / qMod + 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ)) :=
          Real.sqrt_sq (by positivity)
  refine ⟨fun δ_a δ_b hδa hδb =>
      (fourier_circuit_certified_robust_radius_task2 π_in π_out a b δ_a δ_b hδa hδb).2,
    fun δ_a δ_b hδa hδb =>
      (fourier_circuit_certified_robust_radius_task2 π_in π_out a b δ_a δ_b
        (hl2_of_linf δ_a hδa) (hl2_of_linf δ_b hδb)).2, ?_⟩
  let g : (ZMod p → ℝ) → (ZMod p → ℝ) → (ZMod qMod → ℝ) :=
    fun x y => foldModHead p qMod π_in π_out (quadLogitsVec (fourierQuadMLP π_in) x y)
  have hclean : ∀ a' b' : ZMod p,
      strictZeroOneLoss (g (oneHot a') (oneHot b'))
        (relabelFoldTarget p qMod π_in π_out (a', b')) = 0 := by
    intro a' b'
    have h0 : l2NormVec (fun _ : ZMod p => (0 : ℝ)) ≤
        1 / (50 * ((p / qMod + 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ)) := by
      unfold l2NormVec l2NormSqVec
      simp only [zero_pow two_ne_zero, Finset.sum_const_zero, Real.sqrt_zero]
      positivity
    simpa only [g, add_zero] using
      (fourier_circuit_certified_robust_radius_task2 π_in π_out a' b'
        (fun _ => 0) (fun _ => 0) h0 h0).2
  exact adversarial_attack_succeeds_at_distance_sqrt2_task2 hq hqp π_in π_out g hclean a b

private theorem euclid_dist_eq_l2NormVec_local {p : ℕ} [NeZero p]
    (u v : EuclideanSpace ℝ (ZMod p)) :
    dist u v = l2NormVec (fun i => u.ofLp i - v.ofLp i) := by
  rw [EuclideanSpace.dist_eq]
  unfold l2NormVec l2NormSqVec
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.dist_eq, sq_abs]

/-- **Canonical `Objects.Derived.advEnnRisk` Zero-Adversarial-Risk Theorem (Task 2)**:
on any `Setup` over `OneHotEuclidPair p` whose `dataLaw` is supported on clean embedded
`(oneHotPairEuclid (a, b), relabelFoldTarget p qMod π_in π_out (a, b))` pairs, whose model is
`foldedQuadLogitsEuclid π_in π_out`, and whose loss matches `strictZeroOneLoss`, the population
adversarial risk `advEnnRisk` under `ThreatModel.ball (1 / (50 * (p / qMod + 1) * √p))` is
identically `0`. -/
theorem fourier_circuit_advEnnRisk_zero_task2 {p qMod : ℕ} [NeZero p] [NeZero qMod]
    {U T D : Type*} [Zero T] [MeasurableSpace U] [MeasurableSpace D]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod qMod))
    (s : Setup (OneHotEuclidPair p) (ZMod qMod) (ZMod qMod → ℝ) (QuadMLP p (4 * p)) U T D)
    (hmodel : s.model = foldedQuadLogitsEuclid (q := qMod) π_in π_out)
    (hloss : ∀ z y, s.loss z y = (strictZeroOneLoss z y : EReal))
    (hsupp : ∀ᵐ xy ∂(dataLaw s),
      ∃ a b : ZMod p, xy = (oneHotPairEuclid (a, b), relabelFoldTarget p qMod π_in π_out (a, b))) :
    advEnnRisk s
      (ThreatModel.ball (1 / (50 * ((p / qMod + 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ))) (by positivity))
      (fourierQuadMLP π_in) = 0 := by
  have hpt_zero : ∀ᵐ xy ∂(dataLaw s),
      advPointLossENN s
        (ThreatModel.ball (1 / (50 * ((p / qMod + 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ))) (by positivity))
        (fourierQuadMLP π_in) xy = 0 := by
    filter_upwards [hsupp] with xy hxy
    rcases hxy with ⟨a, b, rfl⟩
    apply le_antisymm _ bot_le
    unfold advPointLossENN ThreatModel.ball
    dsimp only
    refine iSup_le fun e' => iSup_le fun he' => ?_
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff,
      euclid_dist_eq_l2NormVec_local, euclid_dist_eq_l2NormVec_local] at he'
    let δ_a : ZMod p → ℝ := fun i => e'.1.ofLp i - oneHot a i
    let δ_b : ZMod p → ℝ := fun i => e'.2.ofLp i - oneHot b i
    have hfa : e'.1.ofLp = fun i => oneHot a i + δ_a i := by funext i; simp [δ_a]
    have hfb : e'.2.ofLp = fun i => oneHot b i + δ_b i := by funext i; simp [δ_b]
    unfold pointLossENN pointLoss
    rw [hmodel, hloss]
    unfold foldedQuadLogitsEuclid
    rw [hfa, hfb]
    have h0 := (fourier_circuit_certified_robust_radius_task2 π_in π_out a b δ_a δ_b
      he'.1 he'.2).2
    rw [h0]
    simp
  unfold advEnnRisk
  rw [lintegral_eq_zero_iff']
  · exact hpt_zero
  · exact AEMeasurable.congr (f := fun _ => (0 : ℝ≥0∞)) aemeasurable_const
      (hpt_zero.mono fun _ h => h.symm)

/-- **`Problems.WhiteBoxCert`** certifying the full Task-1 `embeddedCertifiedRadius` bracket
`[1 / (50 √p), √2]` from the decidable modulus check `2 ≤ p`. -/
def fourierCircuitTask1RobustWhiteBoxCert :
    WhiteBoxCert (fun p : ℕ =>
      ∃ (_ : NeZero p), ∀ (π : Equiv.Perm (ZMod p)) (a b : ZMod p),
        ENNReal.ofReal (1 / (50 * Real.sqrt (p : ℝ))) ≤
          embeddedCertifiedRadius (oneHotPairEuclid (p := p))
            (quadLogitsEuclid (fourierQuadMLP π))
            (fun z y => strictZeroOneLoss z y = 0)
            (a, b) (relabelTarget π (a, b)) ∧
        embeddedCertifiedRadius (oneHotPairEuclid (p := p))
            (quadLogitsEuclid (fourierQuadMLP π))
            (fun z y => strictZeroOneLoss z y = 0)
            (a, b) (relabelTarget π (a, b)) ≤
          ENNReal.ofReal (Real.sqrt 2)) where
  check := fun p => decide (2 ≤ p)
  sound := fun p h => by
    have hp : 2 ≤ p := of_decide_eq_true h
    have : NeZero p := ⟨by omega⟩
    exact ⟨inferInstance, fun π a b => fourier_circuit_embeddedCertifiedRadius_task1 hp π a b⟩

/-- **`Problems.WhiteBoxCert`** certifying the full Task-2 `embeddedCertifiedRadius` bracket
`[1 / (50 * (p / q + 1) * √p), √2]` from the decidable modulus check `2 ≤ q ∧ q ≤ p`. -/
def fourierCircuitTask2RobustWhiteBoxCert :
    WhiteBoxCert (fun pq : ℕ × ℕ =>
      ∃ (_ : NeZero pq.1) (_ : NeZero pq.2),
        ∀ (π_in : Equiv.Perm (ZMod pq.1)) (π_out : Equiv.Perm (ZMod pq.2)) (a b : ZMod pq.1),
          ENNReal.ofReal (1 / (50 * ((pq.1 / pq.2 + 1 : ℕ) : ℝ) * Real.sqrt (pq.1 : ℝ))) ≤
            embeddedCertifiedRadius (oneHotPairEuclid (p := pq.1))
              (foldedQuadLogitsEuclid (q := pq.2) π_in π_out (fourierQuadMLP π_in))
              (fun z y => strictZeroOneLoss z y = 0)
              (a, b) (relabelFoldTarget pq.1 pq.2 π_in π_out (a, b)) ∧
          embeddedCertifiedRadius (oneHotPairEuclid (p := pq.1))
              (foldedQuadLogitsEuclid (q := pq.2) π_in π_out (fourierQuadMLP π_in))
              (fun z y => strictZeroOneLoss z y = 0)
              (a, b) (relabelFoldTarget pq.1 pq.2 π_in π_out (a, b)) ≤
            ENNReal.ofReal (Real.sqrt 2)) where
  check := fun pq => decide (2 ≤ pq.2 ∧ pq.2 ≤ pq.1)
  sound := fun pq h => by
    obtain ⟨hq, hqp⟩ := of_decide_eq_true h
    have : NeZero pq.1 := ⟨by omega⟩
    have : NeZero pq.2 := ⟨by omega⟩
    exact ⟨inferInstance, inferInstance, fun π_in π_out a b =>
      fourier_circuit_embeddedCertifiedRadius_task2 hq hqp π_in π_out a b⟩

end AdversarialRobustnessBridge

/-! ## Section 4: Concrete Certified Instance A — Perturbed Modular Addition (`p = 17`, `ε_pert ≤ 1 / 100`) -/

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
so the task lies strictly outside `relabelHypothesisClass 17`. -/
def perturbedModAdd17 (x : ZMod 17 × ZMod 17) : ZMod 17 :=
  if x = (0, 0) ∨ x = (1, 1) then x.1 + x.2 + 1 else x.1 + x.2

/-- `perturbedModAdd17` lies strictly outside `relabelHypothesisClass 17` (it fails left
cancellation at `a = 0, b = 0, c = 1`). -/
theorem perturbedModAdd17_not_mem_relabelHypothesisClass :
    perturbedModAdd17 ∉ relabelHypothesisClass 17 := by
  intro hmem
  have hchk := relabelGroupCheck_of_mem_relabelHypothesisClass hmem
    ((0 : ZMod 17), (0 : ZMod 17), (1 : ZMod 17))
  have hlc : perturbedModAdd17 (0, 0) = perturbedModAdd17 (0, 1) → (0 : ZMod 17) = 1 := hchk.2.2
  have heq : perturbedModAdd17 (0, 0) = perturbedModAdd17 (0, 1) := by decide
  exact (by decide : (0 : ZMod 17) ≠ 1) (hlc heq)

/-- `perturbedModAdd17` lies in `symmetricClass 17` (both corrupted entries lie on the diagonal)
and within `2 / 289 ≤ 1 / 100` of `relabelHypothesisClass 17` under the uniform population. -/
theorem perturbedModAdd17_distToSet_le :
    perturbedModAdd17 ∈ symmetricClass 17 ∧
    distToSet (uniformOn (Set.univ : Set (ZMod 17 × ZMod 17)))
      perturbedModAdd17 (relabelHypothesisClass 17) ≤ ENNReal.ofReal (1 / 100) := by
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
  · have hmem : relabelTarget (Equiv.refl (ZMod 17)) ∈ relabelHypothesisClass 17 :=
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

/-- Concrete empirical `Objects.BatchSetup` for `p = 17` perturbed modular addition with `n = 10000`
IID training samples, normalized Fourier features `unitFourierFeatureMap π`, and squared loss on
the white-box certified ridge norm ball `RidgeBall17`. -/
def perturbedModAdd17Setup (π : Equiv.Perm (ZMod 17))
    (f_emp : ZMod 17 × ZMod 17 → ZMod 17) :
    BatchSetup (ZMod 17 × ZMod 17) (ZMod 17) (ZMod 17 → ℝ) RidgeBall17 Unit 10000 where
  world :=
    { population := uniformOn (Set.univ : Set (ZMod 17 × ZMod 17))
      task := Kernel.deterministic f_emp (measurable_of_countable f_emp) }
  sampling := sampleLaw
    ((uniformOn (Set.univ : Set (ZMod 17 × ZMod 17))) ⊗ₘ
      Kernel.deterministic f_emp (measurable_of_countable f_emp)) 10000
  model := fun W x => spectralPred (unitFourierFeatureMap π) W.1 x
  algorithm :=
    { init := Measure.dirac ()
      stateLaw := fun _ _ => Measure.dirac ()
      stateLaw_zero := fun _ => rfl
      params := fun _ => ⟨fun _ _ => 0, by unfold frobNormSq; simp⟩ }
  loss := fun o y => (((1 / 2 : ℝ) * ∑ c : ZMod 17, (o c - oneHotLabelEnc y c) ^ 2) : EReal)

private lemma pointLossReal_perturbedModAdd17Setup_eq
    (π : Equiv.Perm (ZMod 17)) (f_emp : ZMod 17 × ZMod 17 → ZMod 17)
    (W : RidgeBall17) (z : (ZMod 17 × ZMod 17) × ZMod 17) :
    pointLossReal (perturbedModAdd17Setup π f_emp) W z =
      ridgeSqLoss (unitFourierFeatureMap π) oneHotLabelEnc W.1 z := by
  unfold pointLossReal pointLoss perturbedModAdd17Setup ridgeSqLoss
  exact EReal.toReal_coe _

/-- Concrete white-box empirical ridge learner mapping any `10000`-sample dataset on `ZMod 17` into
the certified norm ball `RidgeBall17` (`wd = 1`). -/
def ridgeLearner17 (π : Equiv.Perm (ZMod 17)) :
    (Fin 10000 → (ZMod 17 × ZMod 17) × ZMod 17) → RidgeBall17 :=
  fun S =>
    ⟨empRidgeMinimizerXY (by norm_num : 1 ≤ 10000) (unitFourierFeatureMap π) oneHotLabelEnc
        (by norm_num : (0 : ℝ) < 1) S,
     by
       have h := empRidgeMinimizerXY_frobNormSq_le (by norm_num : 1 ≤ 10000)
         (unitFourierFeatureMap π) oneHotLabelEnc (wd := 1) (B_y := 1)
         (by norm_num) (by norm_num)
         (fun y => by rw [oneHotLabelEnc_sq_sum_eq_one]; norm_num) S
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

private lemma abs_sum_mul_le_sqrt_mul_sqrt_mod17 {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    |∑ i : ι, u i * v i| ≤ Real.sqrt (∑ i : ι, (u i) ^ 2) * Real.sqrt (∑ i : ι, (v i) ^ 2) := by
  have hu : 0 ≤ ∑ i : ι, (u i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv : 0 ≤ ∑ i : ι, (v i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq : |∑ i : ι, u i * v i| ^ 2 ≤
      (Real.sqrt (∑ i : ι, (u i) ^ 2) * Real.sqrt (∑ i : ι, (v i) ^ 2)) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt hu, Real.sq_sqrt hv]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  nlinarith [abs_nonneg (∑ i : ι, u i * v i),
    mul_nonneg (Real.sqrt_nonneg (∑ i : ι, (u i) ^ 2)) (Real.sqrt_nonneg (∑ i : ι, (v i) ^ 2))]

/-- White-box certified loss bound `[0, 2]` and `8 / (10000 * 1)`-uniform replace-one stability for
`ridgeLearner17 π` on `perturbedModAdd17Setup π f_emp`. -/
theorem ridgeLearner17_whitebox_bounds (π : Equiv.Perm (ZMod 17))
    (f_emp : ZMod 17 × ZMod 17 → ZMod 17) :
    (∀ W z, 0 ≤ pointLossReal (perturbedModAdd17Setup π f_emp) W z ∧
      pointLossReal (perturbedModAdd17Setup π f_emp) W z ≤ 2) ∧
    UniformReplaceOneStable (ridgeLearner17 π)
      (pointLossReal (perturbedModAdd17Setup π f_emp)) (8 / ((10000 : ℝ) * 1)) := by
  have henc_eq : ∀ y : ZMod 17, ∑ c : ZMod 17, (oneHotLabelEnc y c) ^ 2 = 1 :=
    oneHotLabelEnc_sq_sum_eq_one
  have hΦ : ∀ x : ZMod 17 × ZMod 17, ∑ j : Fin (2 * 17), (unitFourierFeatureMap π x j) ^ 2 ≤ 1 :=
    fun x => le_of_eq (unitFourierFeatureMap_normSq π x)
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
    have hnn : 0 ≤
        Real.sqrt (∑ c : ZMod 17, (spectralPred (unitFourierFeatureMap π) W.1 z.1 c) ^ 2) +
        Real.sqrt (∑ c : ZMod 17, (oneHotLabelEnc z.2 c) ^ 2) := by positivity
    have htri :
        Real.sqrt (∑ c : ZMod 17, (spectralPred (unitFourierFeatureMap π) W.1 z.1 c -
          oneHotLabelEnc z.2 c) ^ 2) ≤
        Real.sqrt (∑ c : ZMod 17, (spectralPred (unitFourierFeatureMap π) W.1 z.1 c) ^ 2) +
        Real.sqrt (∑ c : ZMod 17, (oneHotLabelEnc z.2 c) ^ 2) := by
      rw [← Real.sqrt_sq hnn]
      refine Real.sqrt_le_sqrt ?_
      have hexp :
          ∑ c : ZMod 17,
            (spectralPred (unitFourierFeatureMap π) W.1 z.1 c - oneHotLabelEnc z.2 c) ^ 2 =
            (∑ c : ZMod 17, (spectralPred (unitFourierFeatureMap π) W.1 z.1 c) ^ 2) -
            2 * (∑ c : ZMod 17,
              spectralPred (unitFourierFeatureMap π) W.1 z.1 c * oneHotLabelEnc z.2 c) +
            (∑ c : ZMod 17, (oneHotLabelEnc z.2 c) ^ 2) := by
        have hpt : ∀ c : ZMod 17,
            (spectralPred (unitFourierFeatureMap π) W.1 z.1 c - oneHotLabelEnc z.2 c) ^ 2 =
              (spectralPred (unitFourierFeatureMap π) W.1 z.1 c) ^ 2 -
              2 * (spectralPred (unitFourierFeatureMap π) W.1 z.1 c * oneHotLabelEnc z.2 c) +
              (oneHotLabelEnc z.2 c) ^ 2 := fun _ => by ring
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hexp, add_sq, Real.sq_sqrt hu, Real.sq_sqrt hv]
      linarith [neg_le_abs
          (∑ c : ZMod 17, spectralPred (unitFourierFeatureMap π) W.1 z.1 c * oneHotLabelEnc z.2 c),
        abs_sum_mul_le_sqrt_mul_sqrt_mod17
          (fun c => spectralPred (unitFourierFeatureMap π) W.1 z.1 c) (oneHotLabelEnc z.2)]
    rw [henc_eq z.2, Real.sqrt_one] at htri
    linarith
  constructor
  · intro W z
    rw [pointLossReal_perturbedModAdd17Setup_eq]
    unfold ridgeSqLoss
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
    rw [pointLossReal_perturbedModAdd17Setup_eq, pointLossReal_perturbedModAdd17Setup_eq]
    let W := ridgeLearner17 π S
    let W' := ridgeLearner17 π (Function.update S i₀ z')
    let r : ZMod 17 → ℝ :=
      fun c => spectralPred (unitFourierFeatureMap π) W.1 z.1 c - oneHotLabelEnc z.2 c
    let r' : ZMod 17 → ℝ :=
      fun c => spectralPred (unitFourierFeatureMap π) W'.1 z.1 c - oneHotLabelEnc z.2 c
    have hdiff_eq :
        ridgeSqLoss (unitFourierFeatureMap π) oneHotLabelEnc W.1 z -
          ridgeSqLoss (unitFourierFeatureMap π) oneHotLabelEnc W'.1 z =
        (1 / 2 : ℝ) * ∑ c : ZMod 17, (r c + r' c) * (r c - r' c) := by
      change (1 / 2 : ℝ) * (∑ c : ZMod 17, (r c) ^ 2) -
        (1 / 2 : ℝ) * (∑ c : ZMod 17, (r' c) ^ 2) = _
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun c _ => by ring
    have hadd_norm : Real.sqrt (∑ c : ZMod 17, (r c + r' c) ^ 2) ≤ 4 := by
      have hu : 0 ≤ ∑ c : ZMod 17, (r c) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hv : 0 ≤ ∑ c : ZMod 17, (r' c) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hnn : 0 ≤ Real.sqrt (∑ c : ZMod 17, (r c) ^ 2) +
          Real.sqrt (∑ c : ZMod 17, (r' c) ^ 2) := by positivity
      have htri : Real.sqrt (∑ c : ZMod 17, (r c + r' c) ^ 2) ≤
          Real.sqrt (∑ c : ZMod 17, (r c) ^ 2) + Real.sqrt (∑ c : ZMod 17, (r' c) ^ 2) := by
        rw [← Real.sqrt_sq hnn]
        refine Real.sqrt_le_sqrt ?_
        have hexp : ∑ c : ZMod 17, (r c + r' c) ^ 2 =
            (∑ c : ZMod 17, (r c) ^ 2) + 2 * (∑ c : ZMod 17, r c * r' c) +
            (∑ c : ZMod 17, (r' c) ^ 2) := by
          have hpt : ∀ c : ZMod 17, (r c + r' c) ^ 2 = (r c) ^ 2 + 2 * (r c * r' c) + (r' c) ^ 2 :=
            fun _ => by ring
          simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hexp, add_sq, Real.sq_sqrt hu, Real.sq_sqrt hv]
        linarith [(le_abs_self _).trans (abs_sum_mul_le_sqrt_mul_sqrt_mod17 r r')]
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
      have hfrob := empRidgeMinimizerXY_replaceOne_frob_le (by norm_num : 1 ≤ 10000)
        (unitFourierFeatureMap π) oneHotLabelEnc (wd := 1) (R_sq := 1) (B_y := 1)
        (by norm_num) (by norm_num) (by norm_num) hΦ
        (fun y => by rw [henc_eq y]; norm_num) S i₀ z'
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
          mul_le_mul_of_nonneg_left (abs_sum_mul_le_sqrt_mul_sqrt_mod17 _ _) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * (4 * (4 / (10000 : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hadd_norm hsub_norm (Real.sqrt_nonneg _) (by norm_num)) (by norm_num)
      _ = 8 / ((10000 : ℝ) * 1) := by norm_num

private lemma ridgeLearner17_expected_risk_le
    (π : Equiv.Perm (ZMod 17)) (f_emp g : ZMod 17 × ZMod 17 → ZMod 17)
    (hg : Measurable g) :
    ∫ S, risk ((perturbedModAdd17Setup π f_emp).world.population ⊗ₘ Kernel.deterministic g hg)
        (pointLossReal (perturbedModAdd17Setup π f_emp)) (ridgeLearner17 π S)
      ∂(sampleLaw ((perturbedModAdd17Setup π f_emp).world.population ⊗ₘ Kernel.deterministic g hg)
        10000) ≤
      (1 / 2 + 8 / 10000 : ℝ) := by
  let ρ_g := (perturbedModAdd17Setup π f_emp).world.population ⊗ₘ Kernel.deterministic g hg
  have : IsProbabilityMeasure ρ_g := by
    change IsProbabilityMeasure ((uniformOn (Set.univ : Set (ZMod 17 × ZMod 17))) ⊗ₘ
      Kernel.deterministic g hg)
    infer_instance
  have h := empRidgeMinimizerXY_expected_risk_le_half_add_stability_fintype
    (by norm_num : 1 ≤ 10000) ρ_g (unitFourierFeatureMap π) (wd := 1) (R_sq := 1)
    (by norm_num) (by norm_num) (fun x => le_of_eq (unitFourierFeatureMap_normSq π x))
  have hnum : (1 / 2 : ℝ) + (2 * 1 * (1 + Real.sqrt 1 / Real.sqrt 1) ^ 2) /
      (((10000 : ℕ) : ℝ) * 1) = 1 / 2 + 8 / 10000 := by norm_num
  rw [hnum] at h
  have hpoint : ∀ S, risk ρ_g (pointLossReal (perturbedModAdd17Setup π f_emp)) (ridgeLearner17 π S) =
      risk ρ_g (ridgeSqLoss (unitFourierFeatureMap π) oneHotLabelEnc)
        (empRidgeMinimizerXY (by norm_num : 1 ≤ 10000) (unitFourierFeatureMap π) oneHotLabelEnc
          (by norm_num : (0 : ℝ) < 1) S) := fun S => by
    unfold risk
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    exact pointLossReal_perturbedModAdd17Setup_eq π f_emp (ridgeLearner17 π S) z
  change ∫ S, risk ρ_g (pointLossReal (perturbedModAdd17Setup π f_emp)) (ridgeLearner17 π S)
      ∂sampleLaw ρ_g 10000 ≤ _
  simp_rw [hpoint]
  exact h

private lemma perturbedModAdd17Setup_residual {𝒬 : Type*} [MeasurableSpace 𝒬]
    (π : Equiv.Perm (ZMod 17)) (f_emp : ZMod 17 × ZMod 17 → ZMod 17)
    (Q : Measure 𝒬) [IsProbabilityMeasure Q] :
    (empiricalBridgeResidual (O := ZMod 17 → ℝ) (Θ := RidgeBall17) (U := Unit) (n := 10000)
      Q f_emp).holds (perturbedModAdd17Setup π f_emp) :=
  ⟨inferInstance, rfl, fun x => Kernel.deterministic_apply (measurable_of_countable f_emp) x,
    by
      change IsProbabilityMeasure (uniformOn (Set.univ : Set (ZMod 17 × ZMod 17)))
      infer_instance⟩

private lemma perturbedModAdd17Setup_train_tail
    (π : Equiv.Perm (ZMod 17)) (f_emp : ZMod 17 × ZMod 17 → ZMod 17) :
    (perturbedModAdd17Setup π f_emp).sampling
        {S | (∫ S', realRisk (perturbedModAdd17Setup π f_emp) (ridgeLearner17 π S')
            ∂(perturbedModAdd17Setup π f_emp).sampling) + (1 / 5 : ℝ) <
          realRisk (perturbedModAdd17Setup π f_emp) (ridgeLearner17 π S)} ≤
      ENNReal.ofReal (Real.exp (-2 * (10000 : ℝ) * (1 : ℝ) ^ 2 * (1 / 5 : ℝ) ^ 2 / (8 : ℝ) ^ 2)) := by
  have hpop : IsProbabilityMeasure (perturbedModAdd17Setup π f_emp).world.population := by
    change IsProbabilityMeasure (uniformOn (Set.univ : Set (ZMod 17 × ZMod 17)))
    infer_instance
  have hmk : IsMarkovKernel (perturbedModAdd17Setup π f_emp).world.task := by
    change IsMarkovKernel (Kernel.deterministic f_emp (measurable_of_countable f_emp))
    infer_instance
  have hprobData : IsProbabilityMeasure (dataLaw (perturbedModAdd17Setup π f_emp)) := by
    unfold dataLaw World.dataLaw; infer_instance
  have hstab := (ridgeLearner17_whitebox_bounds π f_emp).2
  change sampleLaw (dataLaw (perturbedModAdd17Setup π f_emp)) 10000 _ ≤ _
  refine (measure_mono ?_).trans
    (ridge_stability_risk_concentration (dataLaw (perturbedModAdd17Setup π f_emp))
      (by norm_num : 1 ≤ 10000) (ridgeLearner17 π)
      (pointLossReal (perturbedModAdd17Setup π f_emp))
      (by norm_num : (0 : ℝ) < 8) (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 1 / 5)
      hstab)
  intro S hS
  simp only [Set.mem_ofPred_eq] at hS ⊢
  exact le_of_lt hS

private instance instIsProbabilityMeasurePerturbedModAdd17Sampling
    (π : Equiv.Perm (ZMod 17)) (f_emp : ZMod 17 × ZMod 17 → ZMod 17) :
    IsProbabilityMeasure (perturbedModAdd17Setup π f_emp).sampling := by
  have hpop : IsProbabilityMeasure (uniformOn (Set.univ : Set (ZMod 17 × ZMod 17))) :=
    inferInstance
  have hmk : IsMarkovKernel (Kernel.deterministic f_emp (measurable_of_countable f_emp)) :=
    inferInstance
  have hdata : IsProbabilityMeasure ((uniformOn (Set.univ : Set (ZMod 17 × ZMod 17))) ⊗ₘ
      Kernel.deterministic f_emp (measurable_of_countable f_emp)) := inferInstance
  change IsProbabilityMeasure (sampleLaw _ 10000)
  infer_instance

/-- **`Problems.CoupledEmpiricalBridgeContract` for Perturbed Mod-17 (Full Group-Law Tester,
`m_loc = 400000000000`):** explicitly inhabits the coupled product-space contract with
`empiricalBridgeResidual`, `relabelGroupCheck`, and `ridgeLearner17 π`. -/
def perturbedModAdd17_groupLaw_coupledContract
    (π : Equiv.Perm (ZMod 17)) (f_emp : ZMod 17 × ZMod 17 → ZMod 17) :
    CoupledEmpiricalBridgeContract
      (Fin 400000000000 → ZMod 17 × ZMod 17 × ZMod 17)
      (Fin 10000 → (ZMod 17 × ZMod 17) × ZMod 17) :=
  haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
  empiricalBridgeCoupledContract (n := 10000) (m_loc := 400000000000)
    (by norm_num : 1 ≤ 10000)
    (perturbedModAdd17Setup π f_emp)
    (uniformOn (Set.univ : Set (ZMod 17 × ZMod 17 × ZMod 17)))
    f_emp (measurable_of_countable f_emp)
    (c := ((17 ^ 3 : ℕ) : ℝ≥0∞)) (ENNReal.natCast_ne_top _)
    (fun g _ => measurable_of_countable g)
    (relabelGroupCheck_localToGlobal_prime (p := 17))
    (Set.toFinite _).measurableSet
    (ridgeLearner17 π)
    (B := 2) (C := 8) (wd := 1) (b := 1 / 2 + 8 / 10000)
    (τ := 0) (t := 1 / 491300) (η := 1 / 5)
    (by norm_num) (by norm_num) (by norm_num)
    (measurable_of_countable _)
    (ridgeLearner17_whitebox_bounds π f_emp).1
    (ridgeLearner17_whitebox_bounds π f_emp).2
    (fun g _ hg => ridgeLearner17_expected_risk_le π f_emp g hg)
    (perturbedModAdd17Setup_train_tail π f_emp)

/-- **`Problems.CoupledEmpiricalBridgeContract` for Perturbed Mod-17 (Sharp Dimension-Free
`commCheck`, `m_loc = 4000`):** explicitly inhabits the coupled product-space contract with
`empiricalBridgeResidual`, `commCheck` (`c = 1 / 2`), and `ridgeLearner17 π`. -/
def perturbedModAdd17_comm_coupledContract
    (π : Equiv.Perm (ZMod 17)) (f_emp : ZMod 17 × ZMod 17 → ZMod 17) :
    CoupledEmpiricalBridgeContract
      (Fin 4000 → ZMod 17 × ZMod 17)
      (Fin 10000 → (ZMod 17 × ZMod 17) × ZMod 17) :=
  empiricalBridgeCoupledContract (n := 10000) (m_loc := 4000)
    (by norm_num : 1 ≤ 10000)
    (perturbedModAdd17Setup π f_emp)
    (uniformOn (Set.univ : Set (ZMod 17 × ZMod 17)))
    f_emp (measurable_of_countable f_emp)
    (c := ENNReal.ofReal (1 / 2)) ENNReal.ofReal_ne_top
    (fun g _ => measurable_of_countable g)
    (commCheck_localToGlobal_half (p := 17))
    (Set.toFinite _).measurableSet
    (ridgeLearner17 π)
    (B := 2) (C := 8) (wd := 1) (b := 1 / 2 + 8 / 10000)
    (τ := 0) (t := 1 / 50) (η := 1 / 5)
    (by norm_num) (by norm_num) (by norm_num)
    (measurable_of_countable _)
    (ridgeLearner17_whitebox_bounds π f_emp).1
    (ridgeLearner17_whitebox_bounds π f_emp).2
    (fun g _ hg => ridgeLearner17_expected_risk_le π f_emp g hg)
    (perturbedModAdd17Setup_train_tail π f_emp)

/-- **Concrete Certified Instance A1 (Perturbed Modular Addition `p = 17`, Full Group-Law Tester):**
instantiates `perturbedModAdd17_groupLaw_coupledContract.joint_failure_le` (equivalently
`empirical_bridge_end_to_end_guarantee`) for ANY unknown target `f_emp` (in particular
`perturbedModAdd17`):
1. Accepting while realized trained risk exceeds `8008 / 10000` has joint probability at most
   `1 / 10` (`1 / 20 + 1 / 20`);
2. The certified ceiling `8008 / 10000` is strictly non-vacuous below 17-class chance `16 / 17`;
3. Naive dataset-TV transfer exceeds `200 > 1` (completely vacuous). -/
theorem perturbedModAdd17_end_to_end_cert
    (π : Equiv.Perm (ZMod 17)) (f_emp : ZMod 17 × ZMod 17 → ZMod 17) :
    ((sampleLaw (uniformOn (Set.univ : Set (ZMod 17 × ZMod 17 × ZMod 17))) 400000000000).prod
        (perturbedModAdd17Setup π f_emp).sampling)
        {p | Accepts relabelGroupCheck f_emp 0 p.1 ∧
          (8008 / 10000 : ℝ) <
            realRisk (perturbedModAdd17Setup π f_emp) (ridgeLearner17 π p.2)} ≤
      ENNReal.ofReal (1 / 10) ∧
    ((8008 / 10000 : ℝ) < (16 / 17 : ℝ)) ∧
    ((200 : ℝ) < (1 / 2 + 8 / 10000 : ℝ) + 2 * ((10000 : ℝ) + 1) * (1 / 100)) := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  let s_emp := perturbedModAdd17Setup π f_emp
  let Q : Measure (ZMod 17 × ZMod 17 × ZMod 17) := uniformOn Set.univ
  have hres := perturbedModAdd17Setup_residual π f_emp Q
  obtain ⟨hbound, hstab⟩ := ridgeLearner17_whitebox_bounds π f_emp
  have hmain := empirical_bridge_end_to_end_guarantee (by norm_num : 1 ≤ 10000)
    (m_loc := 400000000000) s_emp Q f_emp hres
    (c := ((17 ^ 3 : ℕ) : ℝ≥0∞)) (ENNReal.natCast_ne_top _)
    (relabelGroupCheck_localToGlobal_prime (p := 17)) (Set.toFinite _).measurableSet
    (ridgeLearner17 π) (B := 2) (C := 8) (wd := 1) (b := 1 / 2 + 8 / 10000)
    (τ := 0) (t := 1 / 491300) (η := 1 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbound hstab
    (fun g _ hg => ridgeLearner17_expected_risk_le π f_emp g hg)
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
  have htr_le :
      Real.exp (-2 * (10000 : ℝ) * (1 : ℝ) ^ 2 * (1 / 5 : ℝ) ^ 2 / (8 : ℝ) ^ 2) ≤ 1 / 20 := by
    have h3 : (3 : ℝ) ≤ 2 * (10000 : ℝ) * (1 : ℝ) ^ 2 * (1 / 5 : ℝ) ^ 2 / (8 : ℝ) ^ 2 := by
      norm_num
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
using `commCheck_localToGlobal_half` (`c = 1 / 2`, independent of `p = 17`), only `m_loc = 4000`
pair queries certify `ε_hat = 1 / 100` at `δ_loc ≤ 1 / 20`, giving the identical non-vacuous bound
`8008 / 10000 < 16 / 17` at joint confidence `≥ 90%`. -/
theorem perturbedModAdd17_comm_sharp_end_to_end_cert
    (π : Equiv.Perm (ZMod 17)) (f_emp : ZMod 17 × ZMod 17 → ZMod 17) :
    ((sampleLaw (uniformOn (Set.univ : Set (ZMod 17 × ZMod 17))) 4000).prod
        (perturbedModAdd17Setup π f_emp).sampling)
        {p | Accepts commCheck f_emp 0 p.1 ∧
          (8008 / 10000 : ℝ) <
            realRisk (perturbedModAdd17Setup π f_emp) (ridgeLearner17 π p.2)} ≤
      ENNReal.ofReal (1 / 10) := by
  let s_emp := perturbedModAdd17Setup π f_emp
  let Q : Measure (ZMod 17 × ZMod 17) := uniformOn Set.univ
  have hres := perturbedModAdd17Setup_residual π f_emp Q
  obtain ⟨hbound, hstab⟩ := ridgeLearner17_whitebox_bounds π f_emp
  have hmain := empirical_bridge_end_to_end_guarantee (by norm_num : 1 ≤ 10000)
    (m_loc := 4000) s_emp Q f_emp hres
    (c := ENNReal.ofReal (1 / 2)) ENNReal.ofReal_ne_top
    (commCheck_localToGlobal_half (p := 17)) (Set.toFinite _).measurableSet
    (ridgeLearner17 π) (B := 2) (C := 8) (wd := 1) (b := 1 / 2 + 8 / 10000)
    (τ := 0) (t := 1 / 50) (η := 1 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbound hstab
    (fun g _ hg => ridgeLearner17_expected_risk_le π f_emp g hg)
  have hε_eq :
      (ENNReal.ofReal (1 / 2) * ENNReal.ofReal ((0 : ℝ) + 1 / 50)).toReal = (1 / 100 : ℝ) := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by norm_num)]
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
    have heq : -2 * (4000 : ℝ) * (1 / 50 : ℝ) ^ 2 = -(2 * (4000 : ℝ) * (1 / 50 : ℝ) ^ 2) := by
      ring
    rw [heq]
    exact exp_neg_le_one_div_twenty h3
  have htr_le :
      Real.exp (-2 * (10000 : ℝ) * (1 : ℝ) ^ 2 * (1 / 5 : ℝ) ^ 2 / (8 : ℝ) ^ 2) ≤ 1 / 20 := by
    have h3 : (3 : ℝ) ≤ 2 * (10000 : ℝ) * (1 : ℝ) ^ 2 * (1 / 5 : ℝ) ^ 2 / (8 : ℝ) ^ 2 := by
      norm_num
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

/-! ## Section 5: `Problems.TheoremFamily` Exports & Kernel-Checked `Problems.Dominates` Edges -/

section TheoremFamiliesAndDominance

/-- **`TheoremFamily` (White-Box Folded Sample-Ratio Certificate)**: computable integer check
certifying `(nSample : ℝ) ≤ pMod² / (8 * qMod)`. -/
def whiteBoxFoldedRatioFamily : TheoremFamily FoldedRatioSpec where
  region := {spec | foldedSampleRatioWhiteBoxCert.check spec = true}
  conclusion := fun spec =>
    (spec.nSample : ℝ) ≤ (spec.pMod : ℝ) * (spec.pMod : ℝ) / (8 * (spec.qMod : ℝ))
  family := .bridge
  signature := whiteBoxSignature
  proved := fun spec h => foldedSampleRatioWhiteBoxCert.sound spec h

/-- **`TheoremFamily` (Task-1 `n`-Independent Fourier Ridge Near-Transfer)**: instantiates
`ridgeNIndependentTransferFamily` onto the relabelled modular-addition kernel family with
`fourierRidgeBallLearner hn π hwd`. -/
def fourierRidgeTask1TransferFamily {p n : ℕ} [NeZero p] (hn : 1 ≤ n)
    {U : Type*} [MeasurableSpace U]
    (π : Equiv.Perm (ZMod p)) {wd : ℝ} (hwd : 0 < wd)
    (b : ℝ) (ε : ℝ≥0∞) (hε : ε ≠ ⊤) :
    TheoremFamily
      (BatchSetup (ZMod p × ZMod p) (ZMod p) (ZMod p → ℝ)
        (FourierRidgeBall p (ZMod p) wd) U n) :=
  ridgeNIndependentTransferFamily hn
    (Set.range (relabelTask (p := p)))
    (by rintro _ ⟨π', rfl⟩; exact instIsMarkovKernelRelabelTask π')
    (fourierRidgeBallLearner hn π hwd)
    ((1 + Real.sqrt (p : ℝ) / Real.sqrt wd) ^ 2 / 2)
    (2 * (p : ℝ) * (1 + Real.sqrt (p : ℝ) / Real.sqrt wd) ^ 2)
    wd b (by positivity) hwd ε hε

/-- **`TheoremFamily` (Task-2 `n`-Independent Fourier Ridge Near-Transfer)**: instantiates
`ridgeNIndependentTransferFamily` onto the folded modular-addition kernel family with
`fourierRidgeBallLearner hn π_in hwd`. -/
def fourierRidgeTask2TransferFamily {p qMod n : ℕ} [NeZero p] [NeZero qMod] (hn : 1 ≤ n)
    {U : Type*} [MeasurableSpace U]
    (π_in : Equiv.Perm (ZMod p)) {wd : ℝ} (hwd : 0 < wd)
    (b : ℝ) (ε : ℝ≥0∞) (hε : ε ≠ ⊤) :
    TheoremFamily
      (BatchSetup (ZMod p × ZMod p) (ZMod qMod) (ZMod qMod → ℝ)
        (FourierRidgeBall p (ZMod qMod) wd) U n) :=
  ridgeNIndependentTransferFamily hn
    (Set.range (fun pair : Equiv.Perm (ZMod p) × Equiv.Perm (ZMod qMod) =>
      relabelFoldedTask pair.1 pair.2))
    (by rintro _ ⟨⟨π₁, π₂⟩, rfl⟩; exact instIsMarkovKernelRelabelFoldedTask π₁ π₂)
    (fourierRidgeBallLearner hn π_in hwd)
    ((1 + Real.sqrt (p : ℝ) / Real.sqrt wd) ^ 2 / 2)
    (2 * (p : ℝ) * (1 + Real.sqrt (p : ℝ) / Real.sqrt wd) ^ 2)
    wd b (by positivity) hwd ε hε

/-- **Kernel-checked Dominance (Task-1 `n`-Independent Ridge Transfer `⪰` Naive Linear-in-`n`)**:
whenever `2 * p * (1 + √p / √wd)² / wd ≤ n * ((1 + √p / √wd)² / 2)`, Task-1 Fourier ridge
stability transfer dominates naive `(B * (n + 1)) * ε` dataset-TV transfer. -/
theorem fourierRidgeTask1_dominates_naiveLinear {p n : ℕ} [NeZero p] (hn : 1 ≤ n)
    {U : Type*} [MeasurableSpace U]
    (π : Equiv.Perm (ZMod p)) {wd : ℝ} (hwd : 0 < wd)
    (b : ℝ) (ε : ℝ≥0∞) (hε : ε ≠ ⊤)
    (hdom : (2 * (p : ℝ) * (1 + Real.sqrt (p : ℝ) / Real.sqrt wd) ^ 2) / wd ≤
      (n : ℝ) * ((1 + Real.sqrt (p : ℝ) / Real.sqrt wd) ^ 2 / 2)) :
    Dominates
      (fourierRidgeTask1TransferFamily (U := U) hn π hwd b ε hε).toClaimSpec
      (naiveLinearNTransferSpec (O := ZMod p → ℝ) (U := U)
        (Set.range (relabelTask (p := p)))
        (fourierRidgeBallLearner hn π hwd)
        ((1 + Real.sqrt (p : ℝ) / Real.sqrt wd) ^ 2 / 2)
        (2 * (p : ℝ) * (1 + Real.sqrt (p : ℝ) / Real.sqrt wd) ^ 2)
        wd b ε) :=
  ridge_n_independent_transfer_dominates_naive_linear hn
    (Set.range (relabelTask (p := p)))
    (by rintro _ ⟨π', rfl⟩; exact instIsMarkovKernelRelabelTask π')
    (fourierRidgeBallLearner hn π hwd)
    ((1 + Real.sqrt (p : ℝ) / Real.sqrt wd) ^ 2 / 2)
    (2 * (p : ℝ) * (1 + Real.sqrt (p : ℝ) / Real.sqrt wd) ^ 2)
    wd b (by positivity) hwd hdom ε hε

/-- **Kernel-checked Dominance (Task-2 `n`-Independent Ridge Transfer `⪰` Naive Linear-in-`n`)**:
whenever `2 * p * (1 + √p / √wd)² / wd ≤ n * ((1 + √p / √wd)² / 2)`, Task-2 Fourier ridge
stability transfer dominates naive `(B * (n + 1)) * ε` dataset-TV transfer. -/
theorem fourierRidgeTask2_dominates_naiveLinear {p qMod n : ℕ} [NeZero p] [NeZero qMod]
    (hn : 1 ≤ n) {U : Type*} [MeasurableSpace U]
    (π_in : Equiv.Perm (ZMod p)) {wd : ℝ} (hwd : 0 < wd)
    (b : ℝ) (ε : ℝ≥0∞) (hε : ε ≠ ⊤)
    (hdom : (2 * (p : ℝ) * (1 + Real.sqrt (p : ℝ) / Real.sqrt wd) ^ 2) / wd ≤
      (n : ℝ) * ((1 + Real.sqrt (p : ℝ) / Real.sqrt wd) ^ 2 / 2)) :
    Dominates
      (fourierRidgeTask2TransferFamily (qMod := qMod) (U := U) hn π_in hwd b ε hε).toClaimSpec
      (naiveLinearNTransferSpec (O := ZMod qMod → ℝ) (U := U)
        (Set.range (fun pair : Equiv.Perm (ZMod p) × Equiv.Perm (ZMod qMod) =>
          relabelFoldedTask pair.1 pair.2))
        (fourierRidgeBallLearner hn π_in hwd)
        ((1 + Real.sqrt (p : ℝ) / Real.sqrt wd) ^ 2 / 2)
        (2 * (p : ℝ) * (1 + Real.sqrt (p : ℝ) / Real.sqrt wd) ^ 2)
        wd b ε) :=
  ridge_n_independent_transfer_dominates_naive_linear hn
    (Set.range (fun pair : Equiv.Perm (ZMod p) × Equiv.Perm (ZMod qMod) =>
      relabelFoldedTask pair.1 pair.2))
    (by rintro _ ⟨⟨π₁, π₂⟩, rfl⟩; exact instIsMarkovKernelRelabelFoldedTask π₁ π₂)
    (fourierRidgeBallLearner hn π_in hwd)
    ((1 + Real.sqrt (p : ℝ) / Real.sqrt wd) ^ 2 / 2)
    (2 * (p : ℝ) * (1 + Real.sqrt (p : ℝ) / Real.sqrt wd) ^ 2)
    wd b (by positivity) hwd hdom ε hε

/-- **`TheoremFamily` (Perturbed Mod-17 Full Group-Law End-to-End Empirical Certificate)**:
uniform over every unknown target `f_emp : ZMod 17 × ZMod 17 → ZMod 17`, certifies the
non-vacuous risk ceiling `8008 / 10000 < 16 / 17` at `≥ 90%` joint probability. -/
def perturbedModAdd17GroupLawFamily (π : Equiv.Perm (ZMod 17)) :
    TheoremFamily (ZMod 17 × ZMod 17 → ZMod 17) where
  region := Set.univ
  conclusion := fun f_emp =>
    ((sampleLaw (uniformOn (Set.univ : Set (ZMod 17 × ZMod 17 × ZMod 17))) 400000000000).prod
        (perturbedModAdd17Setup π f_emp).sampling)
        {p | Accepts relabelGroupCheck f_emp 0 p.1 ∧
          (8008 / 10000 : ℝ) <
            realRisk (perturbedModAdd17Setup π f_emp) (ridgeLearner17 π p.2)} ≤
      ENNReal.ofReal (1 / 10)
  family := .bridge
  signature := ⟨.populationRisk, .valueBound, .highProb, .upper⟩
  proved := fun f_emp _ => (perturbedModAdd17_end_to_end_cert π f_emp).1

/-- **`TheoremFamily` (Perturbed Mod-17 Sharp `commCheck` Empirical Certificate, `m_loc = 4000`)**:
uniform over every unknown target `f_emp : ZMod 17 × ZMod 17 → ZMod 17`, certifies the identical
non-vacuous ceiling `8008 / 10000 < 16 / 17` with only `4000` pair queries. -/
def perturbedModAdd17CommSharpFamily (π : Equiv.Perm (ZMod 17)) :
    TheoremFamily (ZMod 17 × ZMod 17 → ZMod 17) where
  region := Set.univ
  conclusion := fun f_emp =>
    ((sampleLaw (uniformOn (Set.univ : Set (ZMod 17 × ZMod 17))) 4000).prod
        (perturbedModAdd17Setup π f_emp).sampling)
        {p | Accepts commCheck f_emp 0 p.1 ∧
          (8008 / 10000 : ℝ) <
            realRisk (perturbedModAdd17Setup π f_emp) (ridgeLearner17 π p.2)} ≤
      ENNReal.ofReal (1 / 10)
  family := .bridge
  signature := ⟨.populationRisk, .valueBound, .highProb, .upper⟩
  proved := fun f_emp _ => perturbedModAdd17_comm_sharp_end_to_end_cert π f_emp

/-- **Kernel-checked Dominance (Perturbed Mod-17 Group-Law Cert `⪰` Naive Dataset-TV Ceiling)**:
the non-vacuous `8008 / 10000` empirical Bridge bound dominates the vacuous naive dataset-TV
ceiling `(1 / 2 + 8 / 10000) + 2 * (10000 + 1) * (1 / 100) + 1 / 5 > 200`. -/
theorem perturbedModAdd17GroupLaw_dominates_naiveTV (π : Equiv.Perm (ZMod 17)) :
    Dominates
      (perturbedModAdd17GroupLawFamily π).toClaimSpec
      { (perturbedModAdd17GroupLawFamily π).toClaimSpec with
        conclusion := fun f_emp =>
          ((sampleLaw (uniformOn (Set.univ : Set (ZMod 17 × ZMod 17 × ZMod 17))) 400000000000).prod
              (perturbedModAdd17Setup π f_emp).sampling)
              {p | Accepts relabelGroupCheck f_emp 0 p.1 ∧
                (1 / 2 + 8 / 10000 : ℝ) + 2 * ((10000 : ℝ) + 1) * (1 / 100) + 1 / 5 <
                  realRisk (perturbedModAdd17Setup π f_emp) (ridgeLearner17 π p.2)} ≤
            ENNReal.ofReal (1 / 10) } := by
  refine ⟨fun _ _ => trivial, fun f_emp _ h => ?_⟩
  refine (measure_mono ?_).trans h
  rintro ⟨qs, S⟩ ⟨hacc, hgt⟩
  refine ⟨hacc, ?_⟩
  linarith

/-- **Kernel-checked Dominance (Perturbed Mod-17 Sharp `commCheck` Cert `⪰` Naive Dataset-TV)**:
the `4000`-query `commCheck` empirical Bridge bound (`8008 / 10000 < 16 / 17`) dominates the
vacuous naive dataset-TV ceiling (`> 200`). -/
theorem perturbedModAdd17CommSharp_dominates_naiveTV (π : Equiv.Perm (ZMod 17)) :
    Dominates
      (perturbedModAdd17CommSharpFamily π).toClaimSpec
      { (perturbedModAdd17CommSharpFamily π).toClaimSpec with
        conclusion := fun f_emp =>
          ((sampleLaw (uniformOn (Set.univ : Set (ZMod 17 × ZMod 17))) 4000).prod
              (perturbedModAdd17Setup π f_emp).sampling)
              {p | Accepts commCheck f_emp 0 p.1 ∧
                (1 / 2 + 8 / 10000 : ℝ) + 2 * ((10000 : ℝ) + 1) * (1 / 100) + 1 / 5 <
                  realRisk (perturbedModAdd17Setup π f_emp) (ridgeLearner17 π p.2)} ≤
            ENNReal.ofReal (1 / 10) } := by
  refine ⟨fun _ _ => trivial, fun f_emp _ h => ?_⟩
  refine (measure_mono ?_).trans h
  rintro ⟨qs, S⟩ ⟨hacc, hgt⟩
  refine ⟨hacc, ?_⟩
  linarith

/-- **`TheoremFamily` (Task-2 Zero Adversarial Risk `advEnnRisk = 0`)**: grounded directly onto
`Objects.Derived.advEnnRisk` and `ThreatModel.ball (1 / (50 * (p / qMod + 1) * √p))`. -/
def modArithTask2AdvRiskZeroFamily {p qMod : ℕ} [NeZero p] [NeZero qMod]
    {U T D : Type*} [Zero T] [MeasurableSpace U] [MeasurableSpace D]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod qMod)) :
    TheoremFamily (Setup (OneHotEuclidPair p) (ZMod qMod) (ZMod qMod → ℝ)
      (QuadMLP p (4 * p)) U T D) where
  region := fun s =>
    s.model = foldedQuadLogitsEuclid (q := qMod) π_in π_out ∧
    (∀ z y, s.loss z y = (strictZeroOneLoss z y : EReal)) ∧
    (∀ᵐ xy ∂(dataLaw s),
      ∃ a b : ZMod p, xy = (oneHotPairEuclid (a, b), relabelFoldTarget p qMod π_in π_out (a, b)))
  conclusion := fun s =>
    advEnnRisk s
      (ThreatModel.ball (1 / (50 * ((p / qMod + 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ))) (by positivity))
      (fourierQuadMLP π_in) = 0
  family := .bridge
  signature := ⟨.perturbationRobustness, .valueBound, .deterministic, .exact⟩
  proved := fun s ⟨hm, hl, hsupp⟩ =>
    fourier_circuit_advEnnRisk_zero_task2 π_in π_out s hm hl hsupp

/-- **`TheoremFamily` (Task-2 Clean `ennRisk = 0` on the same embedded region)**. -/
def modArithTask2CleanRiskZeroFamily {p qMod : ℕ} [NeZero p] [NeZero qMod]
    {U T D : Type*} [Zero T] [MeasurableSpace U] [MeasurableSpace D]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod qMod)) :
    TheoremFamily (Setup (OneHotEuclidPair p) (ZMod qMod) (ZMod qMod → ℝ)
      (QuadMLP p (4 * p)) U T D) where
  region := fun s =>
    s.model = foldedQuadLogitsEuclid (q := qMod) π_in π_out ∧
    (∀ z y, s.loss z y = (strictZeroOneLoss z y : EReal)) ∧
    (∀ᵐ xy ∂(dataLaw s),
      ∃ a b : ZMod p, xy = (oneHotPairEuclid (a, b), relabelFoldTarget p qMod π_in π_out (a, b)))
  conclusion := fun s => ennRisk s (fourierQuadMLP π_in) = 0
  family := .bridge
  signature := ⟨.populationRisk, .valueBound, .deterministic, .exact⟩
  proved := fun s hs =>
    le_antisymm
      ((ennRisk_le_advEnnRisk s
        (ThreatModel.ball (1 / (50 * ((p / qMod + 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ))) (by positivity))
        (fourierQuadMLP π_in)).trans
        (le_of_eq ((modArithTask2AdvRiskZeroFamily π_in π_out).proved s hs)))
      bot_le

/-- **Kernel-checked Dominance (Task-2 Zero Adversarial Risk `⪰` Clean Zero Risk)**:
zero `advEnnRisk` under `ThreatModel.ball (1 / (50 * (p / qMod + 1) * √p))` implies zero clean
population `ennRisk` via `Objects.Derived.ennRisk_le_advEnnRisk`. -/
theorem modArithTask2AdvRiskZero_dominates_cleanRiskZero {p qMod : ℕ} [NeZero p] [NeZero qMod]
    {U T D : Type*} [Zero T] [MeasurableSpace U] [MeasurableSpace D]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod qMod)) :
    Dominates
      (modArithTask2AdvRiskZeroFamily (U := U) (T := T) (D := D) π_in π_out).toClaimSpec
      (modArithTask2CleanRiskZeroFamily (U := U) (T := T) (D := D) π_in π_out).toClaimSpec := by
  refine ⟨fun _ hs => hs, fun s _ hadv => ?_⟩
  exact le_antisymm
    ((ennRisk_le_advEnnRisk s
      (ThreatModel.ball (1 / (50 * ((p / qMod + 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ))) (by positivity))
      (fourierQuadMLP π_in)).trans (le_of_eq hadv))
    bot_le

/-- **Kernel-checked Dominance (White-Box Exact Ratio `p² / (8 q)` `⪰` Relaxed Ratio `p² / (4 q)`)**:
passing `foldedSampleRatioWhiteBoxCert` (`nSample ≤ pMod² / (8 * qMod)`) implies any relaxed
`pMod² / (4 * qMod)` sample-ratio bound. -/
theorem whiteBoxFoldedRatio_dominates_quarter :
    Dominates
      whiteBoxFoldedRatioFamily.toClaimSpec
      { whiteBoxFoldedRatioFamily.toClaimSpec with
        conclusion := fun spec =>
          (spec.nSample : ℝ) ≤ (spec.pMod : ℝ) * (spec.pMod : ℝ) / (4 * (spec.qMod : ℝ)) } := by
  refine ⟨fun _ h => h, fun spec _ hle => ?_⟩
  change (spec.nSample : ℝ) ≤ (spec.pMod : ℝ) * (spec.pMod : ℝ) / (8 * (spec.qMod : ℝ)) at hle
  by_cases hq : spec.qMod = 0
  · simp only [hq, Nat.cast_zero, mul_zero, div_zero] at hle ⊢
    exact hle
  · have hq_pos : (0 : ℝ) < (spec.qMod : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)
    have hnum_nn : (0 : ℝ) ≤ (spec.pMod : ℝ) * (spec.pMod : ℝ) := by positivity
    calc (spec.nSample : ℝ)
        ≤ (spec.pMod : ℝ) * (spec.pMod : ℝ) / (8 * (spec.qMod : ℝ)) := hle
      _ ≤ (spec.pMod : ℝ) * (spec.pMod : ℝ) / (4 * (spec.qMod : ℝ)) := by
          apply div_le_div_of_nonneg_left hnum_nn (by positivity)
          linarith

end TheoremFamiliesAndDominance

end

end OpenTheory.Theorems.Instances.ModArith.Bridge.TransferAndEmpirical
