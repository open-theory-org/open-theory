import Theory.Pillars
import Theory.Regions.Statistics
import Assumptions.Population

/-! # T6 universality: the held-out error law depends only on the risk

Pillar T6 asks which quantities do not depend on the details of the region
(`Pillars.Universal R Q ε`: `Q` varies by at most `ε` over `R`).

`universal_heldout_errors`: on IID data with the `0-1` loss, the law of the number of errors of a
fixed parameter `θ` on the dataset is `Binomial(n, r)`, where `r` is the risk of `θ`, whatever the
population, the task, the architecture or the algorithm. So over the region of settings where `θ`
has risk `r`, the cumulative distribution of the error count is the same function (`ε = 0`).

This universality is why a held-out certificate (`BinomialTail.clopperPearson`, the theorem card
`demo-heldout-certificate`) needs no structural assumption on the task: the only unknown is `r`.
The proof is `BinomialTail.sampleLaw_count_le` with the error event `{z | s.pointLoss θ z = 1}`,
whose mass is the risk (`BinomialTail.risk_eq_measureReal`). -/

noncomputable section
open MeasureTheory ProbabilityTheory

namespace OpenTheory.Regions

open Assumptions Pillars

variable {X Y Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
  {n : ℕ}

/-- On IID data with the `0-1` loss, the number of errors of `θ` on the dataset is binomial with
parameter the risk of `θ`. -/
theorem sampling_numErrors_le [DecidableEq Y] (s : Setting X Y Y Θ U n)
    [IsProbabilityMeasure s.law] (hS : Sampling.IID s.law s.sampling)
    (hloss : Objective.ZeroOne s.loss) {θ : Θ} (hθ : Measurable (s.pointLoss θ)) (k : ℕ) :
    s.sampling {d | BinomialTail.numErrors s.pointLoss d θ ≤ k} =
      ENNReal.ofReal (BinomialTail.binomCdf n k (s.risk θ)) := by
  have h01 := pointLoss_zero_or_one s hloss θ
  rw [Setting.risk, BinomialTail.risk_eq_measureReal h01 hθ]
  exact sampling_count_le s hS (BinomialTail.measurableSet_errors hθ) k

/-- **T6: the held-out error law is universal.** Over all IID settings with the `0-1` loss in
which the parameter `θ` has risk `r`, the probability of at most `k` errors of `θ` on the dataset
is the same: it does not depend on the population, the task, the architecture or the algorithm. -/
theorem universal_heldout_errors [DecidableEq Y] (θ : Θ) (r : ℝ) (k : ℕ) :
    Universal {s : Setting X Y Y Θ U n | Sampling.IID s.law s.sampling ∧
        Population.Probability s.population ∧ IsMarkovKernel s.task ∧
        Objective.ZeroOne s.loss ∧ Measurable (s.pointLoss θ) ∧ s.risk θ = r}
      (fun s => (s.sampling {d | BinomialTail.numErrors s.pointLoss d θ ≤ k}).toReal) 0 := by
  have hval : ∀ s : Setting X Y Y Θ U n, (Sampling.IID s.law s.sampling ∧
      Population.Probability s.population ∧ IsMarkovKernel s.task ∧
      Objective.ZeroOne s.loss ∧ Measurable (s.pointLoss θ) ∧ s.risk θ = r) →
      (s.sampling {d | BinomialTail.numErrors s.pointLoss d θ ≤ k}).toReal =
        (ENNReal.ofReal (BinomialTail.binomCdf n k r)).toReal := by
    rintro s ⟨hS, hP, hκ, hloss, hθ, hr⟩
    have : IsProbabilityMeasure s.population := hP
    have : IsProbabilityMeasure s.law := by
      unfold Setting.law dataLaw
      infer_instance
    rw [sampling_numErrors_le s hS hloss hθ k, hr]
  intro s hs s' hs'
  simp only [hval s hs, hval s' hs', sub_self, abs_zero, le_refl]

end OpenTheory.Regions
