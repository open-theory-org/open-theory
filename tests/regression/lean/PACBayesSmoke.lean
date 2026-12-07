import Specs.QuantizedMLP.PACBayes

-- The PAC-Bayes theorem must hold simultaneously for every posterior on an
-- arbitrary finite space, for any full-support prior and any temperature.
open MeasureTheory StatLean.StatisticalLearning OpenTheory.PACBayes

example {Z H : Type*} [MeasurableSpace Z] [Fintype H] (D : Measure Z) [IsProbabilityMeasure D]
    (ℓ : H → Z → ℝ) (hrange : ∀ h z, ℓ h z ∈ Set.Icc (0 : ℝ) 1)
    (hmeas : ∀ h, Measurable (ℓ h)) (π : H → ℝ) (hπ : ∀ h, 0 < π h) (hπ1 : ∑ h, π h = 1)
    (n : ℕ) (t δ : ℝ) (hδ : 0 < δ) :
    sampleLaw D n {s | ∃ Q, IsDist Q ∧ t * n * expect Q (empRisk ℓ s) + kl Q π +
      Real.log (1 / δ) < n * catoni t (expect Q (risk D ℓ))} ≤ ENNReal.ofReal δ :=
  catoni_pacBayes hrange hmeas hπ hπ1 n t hδ

-- The Occam bound covers any data-dependent learner, charged by its code length.
example {Z H : Type*} [MeasurableSpace Z] [Fintype H] [DecidableEq H] (D : Measure Z)
    [IsProbabilityMeasure D] (ℓ : H → Z → ℝ) (hrange : ∀ h z, ℓ h z ∈ Set.Icc (0 : ℝ) 1)
    (hmeas : ∀ h, Measurable (ℓ h)) (π : H → ℝ) (hπ : ∀ h, 0 < π h) (hπ1 : ∑ h, π h = 1)
    (n : ℕ) (learner : (Fin n → Z) → H) (t δ : ℝ) (hδ : 0 < δ) :
    sampleLaw D n {s | t * n * empRisk ℓ s (learner s) + Real.log (1 / π (learner s)) +
      Real.log (1 / δ) < n * catoni t (risk D ℓ (learner s))} ≤ ENNReal.ofReal δ :=
  occam_catoni hrange hmeas hπ hπ1 learner t hδ

-- Inverting the link is exact.
example (t p c : ℝ) (ht : 0 < t) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    catoni t p ≤ c ↔ p ≤ (1 - Real.exp (-c)) / (1 - Real.exp (-t)) :=
  catoni_le_iff ht hp

open OpenTheory.QuantizedMLP

-- The generic Dirac-posterior PAC-Bayes certificate for any quantized MLP.
example (P : OpenTheory.Population Observation) (a : Arch)
    (c : Code a.parameterCount 4) {m n : ℕ} (hm : 2 ≤ m) (hn : 0 < n) (T : Finset ℝ)
    (hT : T.Nonempty) {δ t q γ c' E L B : ℝ} (hδ : 0 < δ) (ht : t ∈ T) (ht0 : 0 < t)
    (hγ : Real.log (1 / (δ / T.card)) ≤ γ)
    (hc : t * q + (a.parameterCount * ((3 / 2 ^ m) / (1 - 3 / 2 ^ m)) + γ) / n ≤ c')
    (hc0 : 0 ≤ c') (hE : Real.exp c' ≤ E) (hL : L ≤ Real.exp t) (hL1 : 1 < L)
    (hB : (1 - 1 / E) / (1 - 1 / L) ≤ B) :
    sampleLaw P.law n {s | empRisk (classificationLoss a) s c ≤ q ∧
      B < P.risk (classificationLoss a c)} ≤ ENNReal.ofReal δ :=
  dirac_certificate P a c hm hn T hT hδ ht ht0 hγ hc hc0 hE hL hL1 hB

#print axioms OpenTheory.PACBayes.catoni_pacBayes
#print axioms OpenTheory.PACBayes.kl_prodDist
#print axioms OpenTheory.QuantizedMLP.mlp_pacBayes
#print axioms OpenTheory.QuantizedMLP.dirac_certificate
