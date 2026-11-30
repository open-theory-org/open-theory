import Assumptions.Near
import StatLean.StatisticalLearning.FiniteClass.UniformConvergence

/-! # The sampling bridge: two-sample distribution shift

A finite battery of bounded tests locates the training law in an IPM neighbourhood
of the deployment law. Uniform concentration gives both testing guarantees and a
risk-transfer bound for any loss in the battery. The two IID sampling laws are
hypotheses, as in the distinction drawn by `Bridge.Limits`. -/

noncomputable section

open MeasureTheory ProbabilityTheory StatLean.StatisticalLearning
open scoped ENNReal

namespace OpenTheory.Bridge.Sampling

open Assumptions (TestClass ipmDist abs_integral_sub_le_ipmDist)

variable {Z : Type*} [MeasurableSpace Z] {m : ℕ}

/-- The arithmetic mean of a test on a sample. -/
def sampleMean (t : Z → ℝ) (x : Fin m → Z) : ℝ :=
  empRisk id x t

/-- The largest absolute empirical gap across the battery, with empty maximum zero. -/
def statistic (tests : Finset (Z → ℝ)) (x : (Fin m → Z) × (Fin m → Z)) : ℝ≥0∞ :=
  tests.sup fun t => ENNReal.ofReal |sampleMean t x.1 - sampleMean t x.2|

/-- The tester accepts when the empirical gap is at most the threshold. -/
def Accepts (tests : Finset (Z → ℝ)) (τ : ℝ≥0∞) (x : (Fin m → Z) × (Fin m → Z)) : Prop :=
  statistic tests x ≤ τ

/-- The joint law of independent IID training and deployment samples. -/
def twoSampleLaw (P Q : Measure Z) (m : ℕ) : Measure ((Fin m → Z) × (Fin m → Z)) :=
  (sampleLaw P m).prod (sampleLaw Q m)

/-- The finite battery of measurable `[0, 1]`-valued tests, as a bounded measurable test class
(`Assumptions.TestClass`), so that `ipmDist` compares genuine integrals. -/
def battery (tests : Finset (Z → ℝ)) (ht : ∀ t ∈ tests, Measurable t)
    (hb : ∀ t ∈ tests, ∀ z, t z ∈ Set.Icc 0 1) : TestClass Z :=
  TestClass.ofUnitInterval ↑tests ht hb

/-- The empirical mean of a measurable test is measurable. -/
private theorem measurable_sampleMean {t : Z → ℝ} (ht : Measurable t) :
    Measurable (sampleMean (m := m) t) := by
  exact measurable_empRisk (ℓ := id) ht

/-- The acceptance event is a finite intersection of measurable comparisons. -/
private theorem measurableSet_accepts {tests : Finset (Z → ℝ)}
    (ht : ∀ t ∈ tests, Measurable t) (τ : ℝ≥0∞) :
    MeasurableSet {x : (Fin m → Z) × (Fin m → Z) | Accepts tests τ x} := by
  classical
  have heq : {x : (Fin m → Z) × (Fin m → Z) | Accepts tests τ x} =
      ⋂ t : ↥tests, {x | ENNReal.ofReal |sampleMean t.val x.1 - sampleMean t.val x.2| ≤ τ} := by
    ext x
    simp [Accepts, statistic, Finset.sup_le_iff, Subtype.forall]
  rw [heq]
  apply MeasurableSet.iInter
  intro t
  have h := measurable_sampleMean (m := m) (ht t.val t.property)
  exact measurableSet_le (continuous_abs.measurable.comp ((h.comp measurable_fst).sub
    (h.comp measurable_snd))).ennreal_ofReal
    measurable_const

variable {P Q : Measure Z} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
variable {tests : Finset (Z → ℝ)} {t : Z → ℝ} {s τ : ℝ}

/-- A union bound combines the two finite-class Hoeffding bounds. -/
private theorem bad_le (hm : 0 < m) (hs : 0 ≤ s)
    (ht : ∀ t ∈ tests, Measurable t) (hb : ∀ t ∈ tests, ∀ z, t z ∈ Set.Icc 0 1) :
    twoSampleLaw P Q m {x | ∃ t ∈ tests,
      s < |sampleMean t x.1 - ∫ z, t z ∂P| ∨ s < |sampleMean t x.2 - ∫ z, t z ∂Q|} ≤
      4 * (tests.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-2 * m * s ^ 2)) := by
  classical
  let E (R : Measure Z) : Set (Fin m → Z) :=
    {x | ∃ t ∈ tests, s < |sampleMean t x - ∫ z, t z ∂R|}
  have hE (R : Measure Z) : MeasurableSet (E R) := by
    have heq : E R = ⋃ t : ↥tests, {x | s < |sampleMean t.val x - ∫ z, t.val z ∂R|} := by
      ext x
      simp [E]
    rw [heq]
    exact MeasurableSet.iUnion fun t => measurableSet_lt measurable_const
      (continuous_abs.measurable.comp ((measurable_sampleMean (ht _ t.property)).sub_const _))
  have heq : {x | ∃ t ∈ tests,
      s < |sampleMean t x.1 - ∫ z, t z ∂P| ∨ s < |sampleMean t x.2 - ∫ z, t z ∂Q|} =
      Prod.fst ⁻¹' E P ∪ Prod.snd ⁻¹' E Q := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_preimage, E]
    constructor
    · rintro ⟨t, hmem, h | h⟩
      · exact Or.inl ⟨t, hmem, h⟩
      · exact Or.inr ⟨t, hmem, h⟩
    · rintro (⟨t, hmem, h⟩ | ⟨t, hmem, h⟩)
      · exact ⟨t, hmem, Or.inl h⟩
      · exact ⟨t, hmem, Or.inr h⟩
  have htail (R : Measure Z) [IsProbabilityMeasure R] :
      sampleLaw R m (E R) ≤
        2 * (tests.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-2 * m * s ^ 2)) := by
    rcases hs.eq_or_lt with rfl | hs
    · rcases tests.eq_empty_or_nonempty with rfl | htests
      · simp [E]
      · have hcard : (1 : ℝ≥0∞) ≤ (tests.card : ℝ≥0∞) := by
          exact_mod_cast Finset.card_pos.mpr htests
        simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, Real.exp_zero,
          ENNReal.ofReal_one, mul_one]
        exact prob_le_one.trans (by calc
          (1 : ℝ≥0∞) ≤ 2 * 1 := by norm_num
          _ ≤ 2 * (tests.card : ℝ≥0∞) := by gcongr)
    · simpa only [E, sampleMean, risk, id, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat,
        mul_assoc] using
        (finiteClass_measure_uniformDeviation_le (D := R) (ℓ := id) tests hb ht hm hs)
  rw [heq, twoSampleLaw]
  refine (measure_union_le _ _).trans ?_
  rw [measurePreserving_fst.measure_preimage (hE P).nullMeasurableSet,
    measurePreserving_snd.measure_preimage (hE Q).nullMeasurableSet]
  calc
    _ ≤ _ := add_le_add (htail P) (htail Q)
    _ = _ := by rw [← add_mul, ← add_mul]; norm_num

/-- Controlling both means bounds the change in the absolute gap by twice the tolerance. -/
private theorem gap_le {a b c d s : ℝ} (ha : |a - c| ≤ s) (hb : |b - d| ≤ s) :
    |a - b| ≤ |c - d| + 2 * s := by
  calc
    |a - b| ≤ |a - c| + |c - b| := abs_sub_le _ _ _
    _ ≤ |a - c| + (|c - d| + |d - b|) := add_le_add_right (abs_sub_le _ _ _) _
    _ ≤ |c - d| + 2 * s := by rw [abs_sub_comm d b]; linarith

/-- Soundness: accepting a population gap above the upper margin is a rare event. -/
theorem soundness (hm : 0 < m) (hs : 0 ≤ s) (hτ : 0 ≤ τ)
    (ht : ∀ t ∈ tests, Measurable t) (hb : ∀ t ∈ tests, ∀ z, t z ∈ Set.Icc 0 1) :
    twoSampleLaw P Q m {x | Accepts tests (ENNReal.ofReal τ) x ∧
      ENNReal.ofReal (τ + 2 * s) < ipmDist (battery tests ht hb) P Q} ≤
      4 * (tests.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-2 * m * s ^ 2)) := by
  refine (measure_mono ?_).trans (bad_le hm hs ht hb)
  intro x hx
  by_contra h
  simp only [Set.mem_ofPred_eq, not_exists, not_and, not_or, not_lt] at h
  apply hx.2.not_ge
  refine iSup₂_le fun t hmem => ENNReal.ofReal_le_ofReal ?_
  have he := (Finset.sup_le_iff.mp hx.1) t hmem
  have hP := (h t hmem).1
  have hQ := (h t hmem).2
  rw [abs_sub_comm] at hP hQ
  exact (gap_le hP hQ).trans (add_le_add_left ((ENNReal.ofReal_le_ofReal_iff hτ).mp he) _)

/-- Completeness: a population gap below the lower margin gives a small rejection probability. -/
theorem completeness (hm : 0 < m) (hs : 0 ≤ s) (hmargin : 2 * s ≤ τ)
    (ht : ∀ t ∈ tests, Measurable t) (hb : ∀ t ∈ tests, ∀ z, t z ∈ Set.Icc 0 1)
    (hclose : ipmDist (battery tests ht hb) P Q ≤ ENNReal.ofReal (τ - 2 * s)) :
    twoSampleLaw P Q m {x | ¬ Accepts tests (ENNReal.ofReal τ) x} ≤
      4 * (tests.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-2 * m * s ^ 2)) := by
  refine (measure_mono ?_).trans (bad_le hm hs ht hb)
  intro x hx
  by_contra h
  simp only [Set.mem_ofPred_eq, not_exists, not_and, not_or, not_lt] at h
  apply hx
  refine Finset.sup_le_iff.mpr fun t hmem => ENNReal.ofReal_le_ofReal ?_
  have hp := (abs_integral_sub_le_ipmDist hmem P Q).trans hclose
  have hpop := (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hmargin)).mp hp
  have he := gap_le (h t hmem).1 (h t hmem).2
  linarith

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
/-- The risk of a parameter whose pointwise loss is a test transfers at IPM price. -/
theorem risk_gap_le (ht : ∀ t ∈ tests, Measurable t) (hb : ∀ t ∈ tests, ∀ z, t z ∈ Set.Icc 0 1)
    {Θ : Type*} {loss : Θ → Z → ℝ} {θ : Θ} (hθ : loss θ ∈ tests) :
    ENNReal.ofReal |risk P loss θ - risk Q loss θ| ≤ ipmDist (battery tests ht hb) P Q :=
  abs_integral_sub_le_ipmDist hθ P Q

/-- With high probability, acceptance implies the risk bound simultaneously for all test losses. -/
theorem risk_transfer (hm : 0 < m) (hs : 0 ≤ s) (hτ : 0 ≤ τ)
    (ht : ∀ t ∈ tests, Measurable t) (hb : ∀ t ∈ tests, ∀ z, t z ∈ Set.Icc 0 1)
    {Θ : Type*} (loss : Θ → Z → ℝ) :
    1 - 4 * (tests.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-2 * m * s ^ 2)) ≤
      twoSampleLaw P Q m {x | Accepts tests (ENNReal.ofReal τ) x →
        ∀ θ, loss θ ∈ tests → |risk P loss θ - risk Q loss θ| ≤ τ + 2 * s} := by
  let E := {x : (Fin m → Z) × (Fin m → Z) | Accepts tests (ENNReal.ofReal τ) x ∧
    ENNReal.ofReal (τ + 2 * s) < ipmDist (battery tests ht hb) P Q}
  have hE : MeasurableSet E := by
    by_cases hfar : ENNReal.ofReal (τ + 2 * s) < ipmDist (battery tests ht hb) P Q
    · simpa [E, hfar] using measurableSet_accepts (m := m) ht (ENNReal.ofReal τ)
    · simp [E, hfar]
  have hprob : IsProbabilityMeasure (twoSampleLaw P Q m) := by
    unfold twoSampleLaw
    infer_instance
  calc
    _ ≤ 1 - twoSampleLaw P Q m E := tsub_le_tsub_left (soundness hm hs hτ ht hb) _
    _ = twoSampleLaw P Q m Eᶜ := (prob_compl_eq_one_sub hE).symm
    _ ≤ _ := measure_mono fun x hx => by
      intro ha θ hθ
      have hclose : ipmDist (battery tests ht hb) P Q ≤ ENNReal.ofReal (τ + 2 * s) :=
        le_of_not_gt fun hfar => hx ⟨ha, hfar⟩
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
        ((risk_gap_le ht hb hθ).trans hclose)

end OpenTheory.Bridge.Sampling
