import Assumptions.Sampling
import Assumptions.Objective
import Assumptions.Architecture
import Theory.Learning.PACBayes
import Theory.Learning.OccamBinomial
import StatLean.StatisticalLearning.FiniteClass.UniformConvergence

/-! # T4 statistics on the IID region

The classical generalization bounds of the library, stated on a `Setting` through the atlas
primitives of their region rather than on a bare loss class. Each is the existing theorem with
`D = s.law`, `ℓ = s.pointLoss` and the dataset law `s.sampling = sampleLaw s.law n`
(`Sampling.IID`).

| Theorem | Region | Source |
| --- | --- | --- |
| `sampling_count_le` | `IID` | `BinomialTail.sampleLaw_count_le` |
| `uniformDeviation_le` | `IID`, `Bounded01`, `FiniteClass` | StatLean `finiteClass_measure_uniformDeviation_le` |
| `catoni_pacBayes` | `IID`, `Bounded01`, `FiniteClass` | `PACBayes.catoni_pacBayes` |
| `occam_binomial` | `IID`, `ZeroOne`, `CountableClass` | `BinomialTail.occam_binomial` |

A loss bounded in `[0, 1]` makes every `s.pointLoss θ` take values in `[0, 1]`; a `0-1` loss makes
them `{0, 1}`-valued. -/

noncomputable section
open MeasureTheory ProbabilityTheory StatLean.StatisticalLearning
open scoped ENNReal

namespace OpenTheory.Regions

open Assumptions

variable {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
  {n : ℕ}

/-- The `0-1` loss takes the values `0` and `1` only. -/
theorem pointLoss_zero_or_one [DecidableEq Y] (s : Setting X Y Y Θ U n)
    (hloss : Objective.ZeroOne s.loss) (θ : Θ) (z : X × Y) :
    s.pointLoss θ z = 0 ∨ s.pointLoss θ z = 1 := by
  unfold Objective.ZeroOne at hloss
  simp only [Setting.pointLoss, hloss]
  split_ifs <;> simp

/-- **T4: exact binomial law of a held-out count.** On IID data, the number of examples in a
measurable event `E` is binomial with parameter `s.law E`. -/
theorem sampling_count_le (s : Setting X Y O Θ U n) [IsProbabilityMeasure s.law]
    (hS : Sampling.IID s.law s.sampling) {E : Set (X × Y)} (hE : MeasurableSet E) (k : ℕ) :
    s.sampling {d | BinomialTail.count E d ≤ k} =
      ENNReal.ofReal (BinomialTail.binomCdf n k (s.law.real E)) := by
  rw [hS]
  exact BinomialTail.sampleLaw_count_le hE k

/-- **T4: uniform deviation over a finite architecture.** On IID data with a loss in `[0, 1]`,
the empirical risk of every parameter is within `ε` of its risk, except with probability
`2 |Θ| exp (-2 n ε²)`. -/
theorem uniformDeviation_le (s : Setting X Y O Θ U n) [IsProbabilityMeasure s.law]
    (hS : Sampling.IID s.law s.sampling) (hloss : Objective.Bounded01 s.loss)
    (hfin : Architecture.FiniteClass s.model) (hmeas : ∀ θ, Measurable (s.pointLoss θ))
    (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    s.sampling {d | ∃ θ, ε < |s.empRisk d θ - s.risk θ|} ≤
      ENNReal.ofReal (2 * Nat.card Θ * Real.exp (-2 * n * ε ^ 2)) := by
  have : Finite Θ := hfin
  have := Fintype.ofFinite Θ
  have h := finiteClass_measure_uniformDeviation_le (D := s.law) (ℓ := s.pointLoss)
    (Finset.univ : Finset Θ) (fun θ _ z => hloss _ _) (fun θ _ => hmeas θ) hn hε
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at h
  rw [hS]
  refine (measure_mono fun d hd => ?_).trans h
  obtain ⟨θ, hθ⟩ := hd
  exact ⟨θ, Finset.mem_univ _, hθ⟩

/-- **T4: Catoni's PAC-Bayes bound on a finite architecture.** On IID data with a loss in
`[0, 1]` and a positive prior `π` on the parameters, with probability at least `1 - δ` every
posterior satisfies Catoni's inequality (`PACBayes.badEvent` is the event that one does not). -/
theorem catoni_pacBayes (s : Setting X Y O Θ U n) [IsProbabilityMeasure s.law]
    (hS : Sampling.IID s.law s.sampling) (hloss : Objective.Bounded01 s.loss)
    (hfin : Architecture.FiniteClass s.model) (hmeas : ∀ θ, Measurable (s.pointLoss θ))
    (t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    letI : Fintype Θ := @Fintype.ofFinite Θ hfin
    ∀ π : Θ → ℝ, (∀ θ, 0 < π θ) → ∑ θ, π θ = 1 →
      s.sampling (PACBayes.badEvent s.pointLoss s.law π n t δ) ≤ ENNReal.ofReal δ := by
  let : Fintype Θ := @Fintype.ofFinite Θ hfin
  intro π hπ hπ1
  rw [hS]
  exact PACBayes.catoni_pacBayes (fun θ z => hloss _ _) hmeas hπ hπ1 n t hδ

/-- **T4: binomial Occam bound on a countable architecture.** On IID data with the `0-1` loss and
prior weights `w` summing to at most one, the event that some parameter has its held-out error
count in its lower `δ · w θ` binomial tail has probability at most `δ`. -/
theorem occam_binomial [DecidableEq Y] (s : Setting X Y Y Θ U n) [IsProbabilityMeasure s.law]
    (hS : Sampling.IID s.law s.sampling) (hloss : Objective.ZeroOne s.loss)
    (hcount : Architecture.CountableClass s.model) (hmeas : ∀ θ, Measurable (s.pointLoss θ))
    {w : Θ → ℝ≥0∞} (hw : ∑' θ, w θ ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    s.sampling (BinomialTail.occamEvent s.pointLoss s.law w n δ) ≤ ENNReal.ofReal δ := by
  have : Countable Θ := hcount
  rw [hS]
  exact BinomialTail.occam_binomial (pointLoss_zero_or_one s hloss) hmeas hw hδ

end OpenTheory.Regions
