import Specs.Instances
import Assumptions.Sampling

/-!
# Specification guarantees on the assumption space

The specification guarantees of `Specs.Instances` phrased on the atlas assumption space: a claim's
statistical assumptions are a region of `Assumptions.Setting`, while its protocol and binding
assumptions lie outside the setting.
-/

open MeasureTheory ProbabilityTheory

namespace OpenTheory

/-- **`heldout-error` on a setting.** On every setting whose dataset is IID from its own law
(atlas primitive `iid`), the held-out certificate of a fixed parameter `θ` with a `{0,1}` loss is
`Sound`: the probability that the sample admits a count `k` and a bound `p` passing the exact
binomial test while the population error rate exceeds `p` is at most `δ`. -/
theorem heldOut_sound_setting {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] {n : ℕ} (s : Assumptions.Setting X Y O Θ U n)
    [IsProbabilityMeasure s.population] [IsMarkovKernel s.task]
    (hS : Assumptions.Sampling.IID s.law s.sampling) {θ : Θ}
    (h01 : ∀ z, s.pointLoss θ z = 0 ∨ s.pointLoss θ z = 1) (hmeas : Measurable (s.pointLoss θ))
    (δ : ℝ) :
    Sound s.sampling
      (fun S (kp : ℕ × ℝ) => BinomialTail.numErrors s.pointLoss S θ ≤ kp.1 ∧ 0 ≤ kp.2 ∧
        BinomialTail.binomCdf n kp.1 kp.2 ≤ δ)
      (fun kp => (⟨.property fun θ z => s.pointLoss θ z = 1, .distribution inferInstance s.law,
        .meanLe kp.2⟩ : Spec Θ (X × Y)).Target θ) δ := by
  have : IsProbabilityMeasure s.law := by
    unfold Assumptions.Setting.law Assumptions.dataLaw
    infer_instance
  rw [hS]
  exact heldOut_sound (ℓ := s.pointLoss) (h := θ) (n := n) h01 hmeas δ s.law

end OpenTheory
