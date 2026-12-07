import Specs.HeldOut
import Theory.Learning.OccamBinomial

-- The error count of a fixed set under an IID sample is exactly binomial.
open MeasureTheory StatLean.StatisticalLearning OpenTheory.BinomialTail

example {Z : Type*} [MeasurableSpace Z] (D : Measure Z) [IsProbabilityMeasure D] {E : Set Z}
    (hE : MeasurableSet E) (n k : ℕ) :
    sampleLaw D n {s | count E s ≤ k} = ENNReal.ofReal (binomCdf n k (D.real E)) :=
  sampleLaw_count_le hE k

-- Uniform in the observed count: no threshold is fixed in advance.
example {Z H : Type*} [MeasurableSpace Z] (D : Measure Z) [IsProbabilityMeasure D]
    (ℓ : H → Z → ℝ) (h : H) (h01 : ∀ z, ℓ h z = 0 ∨ ℓ h z = 1) (hmeas : Measurable (ℓ h))
    (n : ℕ) (δ : ℝ) :
    sampleLaw D n {s | binomCdf n (numErrors ℓ s h) (risk D ℓ h) ≤ δ} ≤ ENNReal.ofReal δ :=
  clopperPearson h01 hmeas δ

-- Small sanity values: P(Bin(2, 1/2) ≤ 0) = 1/4 and P(Bin(2, 1/2) ≤ 1) = 3/4.
example : binomCdf 2 0 (1 / 2) = 1 / 4 := by norm_num [binomCdf]
example : binomCdf 2 1 (1 / 2) = 3 / 4 := by norm_num [binomCdf, Finset.sum_range_succ]

open OpenTheory.HeldOut OpenTheory.QuantizedMLP

-- The HeldOut.Claim template and its quantized-MLP builder depend only on standard axioms.
example (a : Arch) (codes : List ℕ) (hlen : codes.length = a.parameterCount)
    (rows : List Observation) {k num den d : ℕ}
    (hcount : errorCountOfWeights a (weightsOfList codes) rows ≤ k)
    (hab : num ≤ den) (hden : 0 < den) (hd : 0 < d)
    (htail : d * tailNumerator rows.length k num den ≤ den ^ rows.length) :
    Claim (classificationLoss a) (codeOfList a.parameterCount codes)
      (OpenTheory.HeldOut.QuantizedMLP.sampleOf rows) k ((num : ℝ) / den) (1 / d) :=
  OpenTheory.HeldOut.QuantizedMLP.claim a codes hlen rows hcount hab hden hd htail

#print axioms OpenTheory.BinomialTail.sampleLaw_count_le
#print axioms OpenTheory.BinomialTail.clopperPearson
#print axioms OpenTheory.HeldOut.Claim.of_tail
#print axioms OpenTheory.HeldOut.QuantizedMLP.claim

-- Occam: any countable space, any data-dependent choice, weights summing to ≤ 1.
example {Z H : Type*} [MeasurableSpace Z] [Countable H] (D : MeasureTheory.Measure Z)
    [MeasureTheory.IsProbabilityMeasure D] (ℓ : H → Z → ℝ) (h01 : ∀ h z, ℓ h z = 0 ∨ ℓ h z = 1)
    (hmeas : ∀ h, Measurable (ℓ h)) (w : H → ENNReal) (hw : ∑' h, w h ≤ 1) (n : ℕ) (δ : ℝ)
    (hδ : 0 ≤ δ) :
    sampleLaw D n (occamEvent ℓ D w n δ) ≤ ENNReal.ofReal δ :=
  occam_binomial h01 hmeas hw hδ

#print axioms OpenTheory.BinomialTail.occam_binomial
