import Assumptions.Sampling
import Foundations.Probability.BinomialTail

/-! # Demo: what holds for a real dataset with no structure assumption

For a real task (MNIST, a held-out benchmark) the task and population axes are *unknown*: no
tester has located them in any region. The guarantees that still apply are those that need no
structure on those axes. The exact one is the held-out (test-set) binomial certificate of
`Foundations.Probability.BinomialTail`, restated here on a `Setting`:

* the population is any probability law and the task any Markov kernel (by
  `Assumptions.exists_population_task`, every law of one example is of this form);
* the only assumption is on the sampling axis: the held-out set `s.sampling` is `n` IID draws
  (`Sampling.IID`) from the law of one example, independent of the fixed parameters `θ`. The
  risk is measured on that same law;
* the loss of `θ` takes values in `{0, 1}`.

`heldout_certificate` is the fixed-threshold form (`BinomialTail.testSet_bound`).
`heldout_clopperPearson` is uniform in the observed error count (`BinomialTail.clopperPearson`).

**The IID assumption is not established by a split.** The kernel-checked certificate
of `examples/certified_accuracy` in open-theory-certifier (`DemoCert.certificate`, scikit-learn 8×8 digits) applies the first
form, with the error count recomputed by the kernel. Its 397 held-out rows come from a seeded
permutation of a fixed corpus of 1797 images, drawn without replacement. Its bound (6.06% at
95%) is therefore an upper confidence bound on the risk under an explicit **IID superpopulation
assumption**: the held-out rows are treated as IID draws from the deployment law. A
finite-population statement about the corpus itself would need design-based sampling
(`Foundations.Probability.DesignSampling`).

The contrast with `Bridge.Demo.SparseParity` is the point of the demo: there, a located region
gives a guarantee for the *trained* parameters before any test data; here, without structure,
only a held-out test of fixed parameters certifies anything. -/

noncomputable section
open MeasureTheory ProbabilityTheory StatLean.StatisticalLearning
open scoped ENNReal

namespace OpenTheory.Bridge.Demo

open Assumptions BinomialTail

variable {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
  {n : ℕ}

/-- **Structure-free held-out certificate.** For any probability population and any task
kernel, if the held-out set of `s` is `n` IID examples and the loss of the fixed parameters `θ`
is `{0, 1}`-valued, then for `P(Bin(n, p) ≤ k) ≤ δ` and `n q ≤ k`, the probability that the
held-out error is at most `q` while the population risk exceeds `p` is at most `δ`. -/
theorem heldout_certificate (s : Setting X Y O Θ U n) [IsProbabilityMeasure s.population]
    [IsMarkovKernel s.task] (hS : Sampling.IID s.law s.sampling) {θ : Θ}
    (h01 : ∀ z, s.pointLoss θ z = 0 ∨ s.pointLoss θ z = 1) (hmeas : Measurable (s.pointLoss θ))
    {k : ℕ} {p q δ : ℝ} (hp : 0 ≤ p) (hq : n * q ≤ k) (hcdf : binomCdf n k p ≤ δ) :
    s.sampling {S | s.empRisk S θ ≤ q ∧ p < s.risk θ} ≤ ENNReal.ofReal δ := by
  have : IsProbabilityMeasure s.law := by
    unfold Setting.law dataLaw
    infer_instance
  rw [hS]
  exact testSet_bound h01 hmeas hp hq hcdf

/-- **Structure-free Clopper–Pearson certificate**, uniform in the observed error count: with
probability at least `1 - δ` over the IID held-out set, the observed number of errors of `θ` is
not in the lower `δ`-tail of `Binomial(n, risk θ)`. -/
theorem heldout_clopperPearson (s : Setting X Y O Θ U n) [IsProbabilityMeasure s.population]
    [IsMarkovKernel s.task] (hS : Sampling.IID s.law s.sampling) {θ : Θ}
    (h01 : ∀ z, s.pointLoss θ z = 0 ∨ s.pointLoss θ z = 1) (hmeas : Measurable (s.pointLoss θ))
    (δ : ℝ) :
    s.sampling {S | binomCdf n (numErrors s.pointLoss S θ) (s.risk θ) ≤ δ} ≤
      ENNReal.ofReal δ := by
  have : IsProbabilityMeasure s.law := by
    unfold Setting.law dataLaw
    infer_instance
  rw [hS]
  exact clopperPearson h01 hmeas δ

end OpenTheory.Bridge.Demo
