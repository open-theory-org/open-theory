import Objects.Setup
import Objects.Derived
import Objects.Metrics
import Assumptions.Lattice
import Problems.BridgeContract
import Problems.Dominance
import StatLean.StatisticalLearning.FiniteClass.UniformConvergence

/-! # The Sampling Bridge: Two-Sample IPM Distribution-Shift Testing

Layer 5 (`Theorems.Bridge.Sampling`) upgrades legacy `Bridge/Sampling.lean` onto Layer 2–4 types
(`Objects.Metrics.{TestClass, ipmDist, abs_integral_sub_le_ipmDist}`, `Objects.Setup`,
`Objects.Derived.realRisk`, `Problems.BlackBoxTesterCert` at `AccessModel.twoSamples`,
`Problems.IsBlackBoxTestable`, and `Problems.TheoremFamily`):

1. A finite battery of measurable `[0, 1]`-valued tests defines `battery`, empirical `statistic`,
   and two-sample acceptance `Accepts` under `twoSampleLaw P Q m`.
2. Finite-class Hoeffding concentration yields two-sample `soundness`, `completeness`, pointwise
   `risk_gap_le`, and simultaneous high-probability `risk_transfer` (valid for ALL `m : ℕ`,
   including `m = 0`).
3. **`twoSampleTesterCert`** inhabits `Problems.BlackBoxTesterCert` at `AccessModel.twoSamples`
   over probability measure pairs `(P, Q)`, certifying **`twoSample_isBlackBoxTestable`** at
   `AccessModel.twoSamples` (and lifted to `AccessModel.whiteBox` via `Problems.testable_of_le`).
4. **`setupTwoSample_risk_transfer`** and **`twoSampleRiskTransfer_theoremFamily`** lift the
   two-sample IPM risk-gap guarantee directly onto pairs of `Objects.Setup` instances.
-/

noncomputable section

open MeasureTheory ProbabilityTheory StatLean.StatisticalLearning
open OpenTheory.Objects OpenTheory.Objects.Derived OpenTheory.Objects.Metrics
open OpenTheory.Assumptions.Lattice OpenTheory.Problems
open scoped ENNReal

namespace OpenTheory.Theorems.Bridge.Sampling

variable {Z : Type*} [MeasurableSpace Z] {m : ℕ}

/-! ## Empirical Gap Statistic, Battery, and Two-Sample Law -/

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

/-- The finite battery of measurable `[0, 1]`-valued tests as an `Objects.Metrics.TestClass`. -/
def battery (tests : Finset (Z → ℝ)) (ht : ∀ t ∈ tests, Measurable t)
    (hb : ∀ t ∈ tests, ∀ z, t z ∈ Set.Icc 0 1) : TestClass Z :=
  TestClass.ofUnitInterval ↑tests ht hb

/-- The empirical mean of a measurable test is measurable. -/
private theorem measurable_sampleMean {t : Z → ℝ} (ht : Measurable t) :
    Measurable (sampleMean (m := m) t) :=
  measurable_empRisk (ℓ := id) ht

/-- The acceptance event is a finite intersection of measurable comparisons. -/
theorem measurableSet_accepts {tests : Finset (Z → ℝ)}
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

/-! ## Uniform Concentration, Soundness, Completeness, and Risk Transfer -/

variable {P Q : Measure Z} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
variable {tests : Finset (Z → ℝ)} {s τ : ℝ}

/-- A union bound combines the two finite-class Hoeffding bounds (holding for all `m : ℕ`,
including `m = 0`). -/
private theorem bad_le_all (hs : 0 ≤ s)
    (ht : ∀ t ∈ tests, Measurable t) (hb : ∀ t ∈ tests, ∀ z, t z ∈ Set.Icc 0 1) :
    twoSampleLaw P Q m {x | ∃ t ∈ tests,
      s < |sampleMean t x.1 - ∫ z, t z ∂P| ∨ s < |sampleMean t x.2 - ∫ z, t z ∂Q|} ≤
      4 * (tests.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-2 * m * s ^ 2)) := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rcases tests.eq_empty_or_nonempty with rfl | htests
    · simp
    · have hcard : (1 : ℝ≥0∞) ≤ (tests.card : ℝ≥0∞) := by
        exact_mod_cast Finset.card_pos.mpr htests
      have hprob : IsProbabilityMeasure (twoSampleLaw P Q 0) := by
        unfold twoSampleLaw; infer_instance
      simp only [Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero, ENNReal.ofReal_one, mul_one]
      exact prob_le_one.trans (by
        calc (1 : ℝ≥0∞) ≤ 4 * 1 := by norm_num
          _ ≤ 4 * (tests.card : ℝ≥0∞) := by gcongr)
  · let E (R : Measure Z) : Set (Fin m → Z) :=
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
          exact prob_le_one.trans (by
            calc (1 : ℝ≥0∞) ≤ 2 * 1 := by norm_num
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

/-- **Soundness**: accepting a population IPM gap above `τ + 2 s` has probability at most
`4 |tests| exp (-2 m s²)` (for all `m : ℕ`). -/
theorem soundness (hs : 0 ≤ s) (hτ : 0 ≤ τ)
    (ht : ∀ t ∈ tests, Measurable t) (hb : ∀ t ∈ tests, ∀ z, t z ∈ Set.Icc 0 1) :
    twoSampleLaw P Q m {x | Accepts tests (ENNReal.ofReal τ) x ∧
      ENNReal.ofReal (τ + 2 * s) < ipmDist (battery tests ht hb) P Q} ≤
      4 * (tests.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-2 * m * s ^ 2)) := by
  refine (measure_mono ?_).trans (bad_le_all hs ht hb)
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

/-- **Completeness**: a population IPM gap at most `τ - 2 s` has rejection probability at most
`4 |tests| exp (-2 m s²)` (for all `m : ℕ`). -/
theorem completeness (hs : 0 ≤ s) (hmargin : 2 * s ≤ τ)
    (ht : ∀ t ∈ tests, Measurable t) (hb : ∀ t ∈ tests, ∀ z, t z ∈ Set.Icc 0 1)
    (hclose : ipmDist (battery tests ht hb) P Q ≤ ENNReal.ofReal (τ - 2 * s)) :
    twoSampleLaw P Q m {x | ¬ Accepts tests (ENNReal.ofReal τ) x} ≤
      4 * (tests.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-2 * m * s ^ 2)) := by
  refine (measure_mono ?_).trans (bad_le_all hs ht hb)
  intro x hx
  by_contra h
  simp only [Set.mem_ofPred_eq, not_exists, not_and, not_or, not_lt] at h
  apply hx
  refine Finset.sup_le_iff.mpr fun t hmem => ENNReal.ofReal_le_ofReal ?_
  have hp := (abs_integral_sub_le_ipmDist hmem P Q).trans hclose
  have hpop := (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hmargin)).mp hp
  have he := gap_le (h t hmem).1 (h t hmem).2
  linarith

/-- The risk of a parameter whose pointwise loss is in the battery transfers at IPM price. -/
theorem risk_gap_le (ht : ∀ t ∈ tests, Measurable t) (hb : ∀ t ∈ tests, ∀ z, t z ∈ Set.Icc 0 1)
    {Θ : Type*} {loss : Θ → Z → ℝ} {θ : Θ} (hθ : loss θ ∈ tests) :
    ENNReal.ofReal |risk P loss θ - risk Q loss θ| ≤ ipmDist (battery tests ht hb) P Q :=
  abs_integral_sub_le_ipmDist hθ P Q

/-- With high probability, acceptance implies the risk bound simultaneously for all test losses. -/
theorem risk_transfer (hs : 0 ≤ s) (hτ : 0 ≤ τ)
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
    _ ≤ 1 - twoSampleLaw P Q m E := tsub_le_tsub_left (soundness hs hτ ht hb) _
    _ = twoSampleLaw P Q m Eᶜ := (prob_compl_eq_one_sub hE).symm
    _ ≤ _ := measure_mono fun x hx => by
      intro ha θ hθ
      have hclose : ipmDist (battery tests ht hb) P Q ≤ ENNReal.ofReal (τ + 2 * s) :=
        le_of_not_gt fun hfar => hx ⟨ha, hfar⟩
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
        ((risk_gap_le ht hb hθ).trans hclose)

/-! ## Inhabiting `Problems.BlackBoxTesterCert` at `AccessModel.twoSamples` -/

/-- Pair of probability measures `(P, Q)` on `Z`, the natural carrier for two-sample testing. -/
abbrev ProbMeasurePair (Z : Type*) [MeasurableSpace Z] :=
  {p : Measure Z × Measure Z // IsProbabilityMeasure p.1 ∧ IsProbabilityMeasure p.2}

/-- Exact zero-IPM region of probability measure pairs for a finite test battery. -/
def ExactIPMPairRegion {Z : Type*} [MeasurableSpace Z]
    (tests : Finset (Z → ℝ)) (ht : ∀ t ∈ tests, Measurable t)
    (hb : ∀ t ∈ tests, ∀ z, t z ∈ Set.Icc 0 1) : Set (ProbMeasurePair Z) :=
  {p |
    haveI : IsProbabilityMeasure p.val.1 := p.property.1
    haveI : IsProbabilityMeasure p.val.2 := p.property.2
    ipmDist (battery tests ht hb) p.val.1 p.val.2 = 0}

/-- `ε`-IPM neighborhood of probability measure pairs for a finite test battery. -/
def NearIPMPairRegion {Z : Type*} [MeasurableSpace Z]
    (tests : Finset (Z → ℝ)) (ht : ∀ t ∈ tests, Measurable t)
    (hb : ∀ t ∈ tests, ∀ z, t z ∈ Set.Icc 0 1) (ε : ℝ≥0∞) : Set (ProbMeasurePair Z) :=
  {p |
    haveI : IsProbabilityMeasure p.val.1 := p.property.1
    haveI : IsProbabilityMeasure p.val.2 := p.property.2
    ipmDist (battery tests ht hb) p.val.1 p.val.2 ≤ ε}

/-- **`Problems.BlackBoxTesterCert` at `AccessModel.twoSamples`** for a fixed sample size `m₀` and
acceptance threshold `τ₀ ≥ 0`. Clamping the effective margin at `s(t) = min t (τ₀ / 2)` guarantees
BOTH soundness outside `NearIPMPairRegion (τ₀ + 2 s(t))` AND completeness on `ExactIPMPairRegion`
simultaneously for all `t ≥ 0`. -/
def twoSampleTesterCert {Z : Type*} [MeasurableSpace Z]
    (tests : Finset (Z → ℝ)) (ht : ∀ t ∈ tests, Measurable t)
    (hb : ∀ t ∈ tests, ∀ z, t z ∈ Set.Icc 0 1)
    (m₀ : ℕ) (τ₀ : ℝ) (hτ₀ : 0 ≤ τ₀) :
    BlackBoxTesterCert (ProbMeasurePair Z) ((Fin m₀ → Z) × (Fin m₀ → Z))
      (ExactIPMPairRegion tests ht hb) (NearIPMPairRegion tests ht hb) where
  access := .twoSamples
  obsLaw := fun p _ => twoSampleLaw p.val.1 p.val.2 m₀
  accepts := fun _ x => Accepts tests (ENNReal.ofReal τ₀) x
  radius := fun _ t => ENNReal.ofReal (τ₀ + 2 * min t (τ₀ / 2))
  failProb := fun _ t =>
    4 * (tests.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-2 * m₀ * (min t (τ₀ / 2)) ^ 2))
  sound := fun p _ _ t ht0 hnot => by
    have : IsProbabilityMeasure p.val.1 := p.property.1
    have : IsProbabilityMeasure p.val.2 := p.property.2
    have hfar : ENNReal.ofReal (τ₀ + 2 * min t (τ₀ / 2)) <
        ipmDist (battery tests ht hb) p.val.1 p.val.2 := lt_of_not_ge hnot
    have hs0 : 0 ≤ min t (τ₀ / 2) := le_min ht0 (by linarith)
    have hsub : {x : (Fin m₀ → Z) × (Fin m₀ → Z) | Accepts tests (ENNReal.ofReal τ₀) x} ⊆
        {x | Accepts tests (ENNReal.ofReal τ₀) x ∧
          ENNReal.ofReal (τ₀ + 2 * min t (τ₀ / 2)) <
            ipmDist (battery tests ht hb) p.val.1 p.val.2} :=
      fun _ hx => ⟨hx, hfar⟩
    exact (measure_mono hsub).trans (soundness hs0 hτ₀ ht hb)
  complete := fun p _ _ t ht0 hexact => by
    have : IsProbabilityMeasure p.val.1 := p.property.1
    have : IsProbabilityMeasure p.val.2 := p.property.2
    have hs0 : 0 ≤ min t (τ₀ / 2) := le_min ht0 (by linarith)
    have hmargin : 2 * min t (τ₀ / 2) ≤ τ₀ := by
      have : min t (τ₀ / 2) ≤ τ₀ / 2 := min_le_right _ _
      linarith
    have hclose : ipmDist (battery tests ht hb) p.val.1 p.val.2 ≤
        ENNReal.ofReal (τ₀ - 2 * min t (τ₀ / 2)) := by
      have h0 : ipmDist (battery tests ht hb) p.val.1 p.val.2 = 0 := hexact
      rw [h0]
      exact zero_le
    exact completeness hs0 hmargin ht hb hclose

/-- Two-sample finite-battery IPM discrepancy is `Problems.IsBlackBoxTestable` at
`AccessModel.twoSamples`. -/
theorem twoSample_isBlackBoxTestable {Z : Type} [MeasurableSpace Z]
    (tests : Finset (Z → ℝ)) (ht : ∀ t ∈ tests, Measurable t)
    (hb : ∀ t ∈ tests, ∀ z, t z ∈ Set.Icc 0 1)
    (m₀ : ℕ) (τ₀ : ℝ) (hτ₀ : 0 ≤ τ₀) :
    IsBlackBoxTestable .twoSamples
      (ExactIPMPairRegion tests ht hb) (NearIPMPairRegion tests ht hb) :=
  ⟨(Fin m₀ → Z) × (Fin m₀ → Z), inferInstance,
    twoSampleTesterCert tests ht hb m₀ τ₀ hτ₀, le_rfl⟩

/-- Upward access monotonicity: two-sample IPM testability lifts to `AccessModel.whiteBox`. -/
theorem twoSample_isBlackBoxTestable_whiteBox {Z : Type} [MeasurableSpace Z]
    (tests : Finset (Z → ℝ)) (ht : ∀ t ∈ tests, Measurable t)
    (hb : ∀ t ∈ tests, ∀ z, t z ∈ Set.Icc 0 1)
    (m₀ : ℕ) (τ₀ : ℝ) (hτ₀ : 0 ≤ τ₀) :
    IsBlackBoxTestable .whiteBox
      (ExactIPMPairRegion tests ht hb) (NearIPMPairRegion tests ht hb) :=
  testable_of_le (le_whiteBox .twoSamples) (twoSample_isBlackBoxTestable tests ht hb m₀ τ₀ hτ₀)

/-! ## `Objects.Setup`-Level Two-Sample Risk Transfer & `TheoremFamily` -/

/-- Two-sample IPM risk transfer lifted directly onto two `Objects.Setup` instances sharing the
same model and loss (whose pointwise real losses belong to the finite `[0, 1]` battery). -/
theorem setupTwoSample_risk_transfer
    {X Y O Θ U T D : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]
    (s₁ s₂ : Setup X Y O Θ U T D)
    [IsProbabilityMeasure s₁.world.dataLaw] [IsProbabilityMeasure s₂.world.dataLaw]
    (hm : s₂.model = s₁.model) (hl : s₂.loss = s₁.loss)
    (tests : Finset (X × Y → ℝ))
    (ht : ∀ t ∈ tests, Measurable t) (hb : ∀ t ∈ tests, ∀ z, t z ∈ Set.Icc 0 1)
    {s τ : ℝ} (hs : 0 ≤ s) (hτ : 0 ≤ τ) (m : ℕ) :
    1 - 4 * (tests.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-2 * m * s ^ 2)) ≤
      twoSampleLaw s₁.world.dataLaw s₂.world.dataLaw m
        {x | Accepts tests (ENNReal.ofReal τ) x →
          ∀ θ, pointLossReal s₁ θ ∈ tests → |realRisk s₁ θ - realRisk s₂ θ| ≤ τ + 2 * s} := by
  have hpointEq : ∀ θ, pointLossReal s₂ θ = pointLossReal s₁ θ := fun θ => by
    funext z
    simp only [pointLossReal, pointLoss, hm, hl]
  have hriskEq : ∀ θ, realRisk s₂ θ = risk s₂.world.dataLaw (pointLossReal s₁) θ := fun θ => by
    change risk s₂.world.dataLaw (pointLossReal s₂) θ = _
    unfold risk
    rw [hpointEq θ]
  have h := risk_transfer (P := s₁.world.dataLaw) (Q := s₂.world.dataLaw) (m := m)
    hs hτ ht hb (pointLossReal s₁)
  refine h.trans (measure_mono fun x hx hacc θ hθ => ?_)
  rw [hriskEq θ]
  exact hx hacc θ hθ

/-- `TheoremFamily` for two-sample IPM risk-gap transfer on pairs of `Objects.Setup` instances. -/
def twoSampleRiskTransfer_theoremFamily
    {X Y O Θ U T D : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]
    (tests : Finset (X × Y → ℝ))
    (ht : ∀ t ∈ tests, Measurable t) (hb : ∀ t ∈ tests, ∀ z, t z ∈ Set.Icc 0 1)
    (s τ : ℝ) (hs : 0 ≤ s) (hτ : 0 ≤ τ) (m : ℕ) :
    TheoremFamily (Setup X Y O Θ U T D × Setup X Y O Θ U T D) where
  region := {p |
    IsProbabilityMeasure p.1.world.dataLaw ∧ IsProbabilityMeasure p.2.world.dataLaw ∧
    p.2.model = p.1.model ∧ p.2.loss = p.1.loss}
  conclusion := fun p =>
    1 - 4 * (tests.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-2 * m * s ^ 2)) ≤
      twoSampleLaw p.1.world.dataLaw p.2.world.dataLaw m
        {x | Accepts tests (ENNReal.ofReal τ) x →
          ∀ θ, pointLossReal p.1 θ ∈ tests → |realRisk p.1 θ - realRisk p.2 θ| ≤ τ + 2 * s}
  family := .bridge
  signature :=
    { observable := .distributionDiscrepancy
      operator := .sensitivityShift
      quantifier := .highProb
      modality := .upper }
  proved := fun p hp => by
    have : IsProbabilityMeasure p.1.world.dataLaw := hp.1
    have : IsProbabilityMeasure p.2.world.dataLaw := hp.2.1
    exact setupTwoSample_risk_transfer p.1 p.2 hp.2.2.1 hp.2.2.2 tests ht hb hs hτ m

end OpenTheory.Theorems.Bridge.Sampling
