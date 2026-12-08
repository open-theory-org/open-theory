import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.Hahn
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! # Total variation distance and Le Cam's two-point minimax lower bound

Defines the standard `[0, 1]`-normalized total variation distance `OpenTheory.Probability.tvDist`
between measures as `⨆ (s : Set α) (_ : MeasurableSet s), ENNReal.ofReal |(μ s).toReal - (ν s).toReal|`,
bridges it exactly to Mathlib's `SignedMeasure.totalVariation` and `MeasureTheory.etvDist`
(`2 * tvDist μ ν = etvDist μ ν` for equal-mass finite measures), establishes metric properties,
data-processing inequalities for measurable maps and Markov kernels, and proves the sharp
total-variation Le Cam two-point minimax lower bound (`leCam_two_point_tv` and
`leCam_two_point_tv_kernel`) generalizing the indistinguishable (`TV = 0`) case.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace OpenTheory.Probability

variable {α β Ω Θ : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace Ω]

/-- Standard `[0, 1]`-normalized total variation distance between two measures:
`sup_{s measurable} |(μ s).toReal - (ν s).toReal|`, valued in `ℝ≥0∞`.
For equal-mass finite measures (in particular probability measures),
`2 * tvDist μ ν = (μ.toSignedMeasure - ν.toSignedMeasure).totalVariation Set.univ`
(`two_mul_tvDist_eq_totalVariation`). -/
def tvDist (μ ν : Measure α) : ℝ≥0∞ :=
  ⨆ (s : Set α) (_ : MeasurableSet s), ENNReal.ofReal |(μ s).toReal - (ν s).toReal|

/-- Pointwise bound on any measurable event by the total variation distance. -/
theorem abs_measure_real_sub_le_tvDist (μ ν : Measure α) {s : Set α} (hs : MeasurableSet s) :
    ENNReal.ofReal |(μ s).toReal - (ν s).toReal| ≤ tvDist μ ν :=
  le_iSup₂ (f := fun s (_ : MeasurableSet s) => ENNReal.ofReal |(μ s).toReal - (ν s).toReal|) s hs

/-- Distance of a measure to itself is zero. -/
@[simp] theorem tvDist_self (μ : Measure α) : tvDist μ μ = 0 := by
  simp [tvDist]

/-- Symmetry of total variation distance. -/
theorem tvDist_comm (μ ν : Measure α) : tvDist μ ν = tvDist ν μ := by
  simp only [tvDist, abs_sub_comm]

/-- Triangle inequality for total variation distance. -/
theorem tvDist_triangle (μ ν ξ : Measure α) : tvDist μ ξ ≤ tvDist μ ν + tvDist ν ξ := by
  refine iSup₂_le fun s hs => ?_
  calc ENNReal.ofReal |(μ s).toReal - (ξ s).toReal|
      ≤ ENNReal.ofReal (|(μ s).toReal - (ν s).toReal| + |(ν s).toReal - (ξ s).toReal|) :=
        ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)
    _ = ENNReal.ofReal |(μ s).toReal - (ν s).toReal| +
          ENNReal.ofReal |(ν s).toReal - (ξ s).toReal| :=
        ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
    _ ≤ tvDist μ ν + tvDist ν ξ :=
        add_le_add (abs_measure_real_sub_le_tvDist μ ν hs) (abs_measure_real_sub_le_tvDist ν ξ hs)

/-- Between finite measures, `tvDist` is bounded by the larger total mass. -/
theorem tvDist_le_max_univ (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    tvDist μ ν ≤ max (μ Set.univ) (ν Set.univ) := by
  refine iSup₂_le fun s _ => ?_
  have hμs : (μ s).toReal ≤ (μ Set.univ).toReal :=
    ENNReal.toReal_mono (measure_ne_top μ Set.univ) (measure_mono (Set.subset_univ s))
  have hνs : (ν s).toReal ≤ (ν Set.univ).toReal :=
    ENNReal.toReal_mono (measure_ne_top ν Set.univ) (measure_mono (Set.subset_univ s))
  have hμ0 : 0 ≤ (μ s).toReal := ENNReal.toReal_nonneg
  have hν0 : 0 ≤ (ν s).toReal := ENNReal.toReal_nonneg
  have habs : |(μ s).toReal - (ν s).toReal| ≤ max (μ Set.univ).toReal (ν Set.univ).toReal := by
    rw [abs_le]
    constructor
    · linarith [le_max_right (μ Set.univ).toReal (ν Set.univ).toReal]
    · linarith [le_max_left (μ Set.univ).toReal (ν Set.univ).toReal]
  calc ENNReal.ofReal |(μ s).toReal - (ν s).toReal|
      ≤ ENNReal.ofReal (max (μ Set.univ).toReal (ν Set.univ).toReal) :=
        ENNReal.ofReal_le_ofReal habs
    _ = max (ENNReal.ofReal (μ Set.univ).toReal) (ENNReal.ofReal (ν Set.univ).toReal) := by
        rcases le_total (μ Set.univ).toReal (ν Set.univ).toReal with h | h
        · rw [max_eq_right h, max_eq_right (ENNReal.ofReal_le_ofReal h)]
        · rw [max_eq_left h, max_eq_left (ENNReal.ofReal_le_ofReal h)]
    _ = max (μ Set.univ) (ν Set.univ) := by
        rw [ENNReal.ofReal_toReal (measure_ne_top μ Set.univ),
          ENNReal.ofReal_toReal (measure_ne_top ν Set.univ)]

/-- Between finite measures, `tvDist` is finite. -/
theorem tvDist_ne_top (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    tvDist μ ν ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (tvDist_le_max_univ μ ν)
  exact max_ne_top (measure_ne_top μ Set.univ) (measure_ne_top ν Set.univ)

/-- Between probability measures, `tvDist` is at most `1`. -/
theorem tvDist_le_one (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvDist μ ν ≤ 1 := by
  simpa [measure_univ] using tvDist_le_max_univ μ ν

/-- Real-valued pointwise bound on any measurable event for finite measures. -/
theorem abs_measure_real_sub_le_tvDist_toReal (μ ν : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {s : Set α} (hs : MeasurableSet s) :
    |(μ s).toReal - (ν s).toReal| ≤ (tvDist μ ν).toReal := by
  have hle := abs_measure_real_sub_le_tvDist μ ν hs
  have h1 := ENNReal.toReal_mono (tvDist_ne_top μ ν) hle
  rwa [ENNReal.toReal_ofReal (abs_nonneg _)] at h1

/-- Two finite measures have zero total variation distance if and only if they are equal. -/
theorem tvDist_eq_zero_iff (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    tvDist μ ν = 0 ↔ μ = ν := by
  constructor
  · intro h
    ext s hs
    have hle : ENNReal.ofReal |(μ s).toReal - (ν s).toReal| = 0 :=
      le_antisymm (h ▸ abs_measure_real_sub_le_tvDist μ ν hs) bot_le
    rw [ENNReal.ofReal_eq_zero, abs_nonpos_iff, sub_eq_zero] at hle
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ s) (measure_ne_top ν s)).mp hle
  · rintro rfl
    exact tvDist_self μ

/-- **Data processing inequality** for measurable maps: pushforward cannot increase TV distance. -/
theorem tvDist_map_le (μ ν : Measure α) {f : α → β} (hf : Measurable f) :
    tvDist (μ.map f) (ν.map f) ≤ tvDist μ ν := by
  refine iSup₂_le fun t ht => ?_
  rw [Measure.map_apply hf ht, Measure.map_apply hf ht]
  exact abs_measure_real_sub_le_tvDist μ ν (hf ht)

/-! ## Exact bridge with Mathlib's `SignedMeasure.totalVariation` and `MeasureTheory.etvDist` -/

/-- Upper bound: Mathlib's `MeasureTheory.etvDist` is at most `2 * tvDist` for any finite measures. -/
theorem etvDist_le_two_mul_tvDist (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    MeasureTheory.etvDist μ ν ≤ 2 * tvDist μ ν := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition μ ν
  rw [hs.etvDist_eq, two_mul]
  have hle_s : μ s ≤ ν s := by
    have h := hs.le_on s
    rwa [Measure.restrict_apply hs.measurableSet, Measure.restrict_apply hs.measurableSet,
      Set.inter_self] at h
  have hge_sc : ν sᶜ ≤ μ sᶜ := by
    have h := hs.ge_on_compl sᶜ
    rwa [Measure.restrict_apply hs.measurableSet.compl,
      Measure.restrict_apply hs.measurableSet.compl, Set.inter_self] at h
  have h1 : ν s - μ s ≤ tvDist μ ν := by
    rw [← ENNReal.ofReal_toReal (ENNReal.sub_ne_top (measure_ne_top ν s)),
      ENNReal.toReal_sub_of_le hle_s (measure_ne_top ν s)]
    have habs : (ν s).toReal - (μ s).toReal = |(μ s).toReal - (ν s).toReal| := by
      rw [abs_sub_comm, abs_of_nonneg]
      exact sub_nonneg.mpr (ENNReal.toReal_mono (measure_ne_top ν s) hle_s)
    rw [habs]
    exact abs_measure_real_sub_le_tvDist μ ν hs.measurableSet
  have h2 : μ sᶜ - ν sᶜ ≤ tvDist μ ν := by
    rw [← ENNReal.ofReal_toReal (ENNReal.sub_ne_top (measure_ne_top μ sᶜ)),
      ENNReal.toReal_sub_of_le hge_sc (measure_ne_top μ sᶜ)]
    have habs : (μ sᶜ).toReal - (ν sᶜ).toReal = |(μ sᶜ).toReal - (ν sᶜ).toReal| := by
      rw [abs_of_nonneg]
      exact sub_nonneg.mpr (ENNReal.toReal_mono (measure_ne_top μ sᶜ) hge_sc)
    rw [habs]
    exact abs_measure_real_sub_le_tvDist μ ν hs.measurableSet.compl
  exact add_le_add h1 h2

/-- Lower bound: for equal-mass finite measures, `2 * tvDist ≤ MeasureTheory.etvDist`. -/
theorem two_mul_tvDist_le_etvDist (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hmass : μ Set.univ = ν Set.univ) :
    2 * tvDist μ ν ≤ MeasureTheory.etvDist μ ν := by
  rw [MeasureTheory.etvDist_eq_etvDist_toSignedMeasure, VectorMeasure.etvDist,
    ← SignedMeasure.totalVariation_eq_variation]
  set σ : SignedMeasure α := μ.toSignedMeasure - ν.toSignedMeasure
  rw [tvDist, ENNReal.mul_iSup]
  refine iSup_le fun s => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hs => ?_
  have hμc : (μ s).toReal + (μ sᶜ).toReal = (μ Set.univ).toReal := by
    rw [← ENNReal.toReal_add (measure_ne_top μ s) (measure_ne_top μ sᶜ),
      measure_add_measure_compl hs]
  have hνc : (ν s).toReal + (ν sᶜ).toReal = (ν Set.univ).toReal := by
    rw [← ENNReal.toReal_add (measure_ne_top ν s) (measure_ne_top ν sᶜ),
      measure_add_measure_compl hs]
  have hcompl : |(μ sᶜ).toReal - (ν sᶜ).toReal| = |(μ s).toReal - (ν s).toReal| := by
    have hdiff : (μ sᶜ).toReal - (ν sᶜ).toReal = -((μ s).toReal - (ν s).toReal) := by
      have hm : (μ Set.univ).toReal = (ν Set.univ).toReal := congrArg ENNReal.toReal hmass
      linarith
    rw [hdiff, abs_neg]
  have hσs : ‖σ s‖ₑ = ENNReal.ofReal |(μ s).toReal - (ν s).toReal| := by
    simp only [σ, FunLike.coe_sub, Pi.sub_apply, Measure.toSignedMeasure_apply, hs, ↓reduceIte,
      Real.enorm_eq_ofReal_abs, Measure.real]
  have hσsc : ‖σ sᶜ‖ₑ = ENNReal.ofReal |(μ s).toReal - (ν s).toReal| := by
    simp only [σ, FunLike.coe_sub, Pi.sub_apply, Measure.toSignedMeasure_apply, hs.compl, ↓reduceIte,
      Real.enorm_eq_ofReal_abs, Measure.real]
    rw [hcompl]
  calc 2 * ENNReal.ofReal |(μ s).toReal - (ν s).toReal|
      = ‖σ s‖ₑ + ‖σ sᶜ‖ₑ := by rw [two_mul, hσs, hσsc]
    _ ≤ σ.totalVariation s + σ.totalVariation sᶜ :=
        add_le_add (SignedMeasure.enorm_le_totalVariation σ s)
          (SignedMeasure.enorm_le_totalVariation σ sᶜ)
    _ = σ.totalVariation Set.univ := measure_add_measure_compl hs

/-- **Exact bridge with `MeasureTheory.etvDist`**: for finite measures of equal total mass
(in particular probability measures), `2 * tvDist μ ν = MeasureTheory.etvDist μ ν`. -/
theorem two_mul_tvDist_eq_etvDist (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hmass : μ Set.univ = ν Set.univ) :
    2 * tvDist μ ν = MeasureTheory.etvDist μ ν :=
  le_antisymm (two_mul_tvDist_le_etvDist μ ν hmass) (etvDist_le_two_mul_tvDist μ ν)

/-- **Exact bridge with `SignedMeasure.totalVariation`**: for equal-mass finite measures,
`2 * tvDist μ ν = (μ.toSignedMeasure - ν.toSignedMeasure).totalVariation Set.univ`. -/
theorem two_mul_tvDist_eq_totalVariation (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hmass : μ Set.univ = ν Set.univ) :
    2 * tvDist μ ν = (μ.toSignedMeasure - ν.toSignedMeasure).totalVariation Set.univ := by
  rw [two_mul_tvDist_eq_etvDist μ ν hmass, MeasureTheory.etvDist_eq_etvDist_toSignedMeasure,
    VectorMeasure.etvDist, SignedMeasure.totalVariation_eq_variation]

/-- Real-valued bridge with Mathlib's `MeasureTheory.tvDist` for probability measures. -/
theorem two_mul_tvDist_toReal_eq_mathlib_tvDist (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    2 * (tvDist μ ν).toReal = MeasureTheory.tvDist μ ν := by
  have h := two_mul_tvDist_eq_etvDist μ ν (by simp)
  have hreal := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hreal
  exact hreal

/-- Integral difference bound for measurable `[0, 1]`-valued test functions under probability
measures. -/
theorem abs_integral_sub_le_tvDist_toReal (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : α → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ (tvDist μ ν).toReal := by
  have hint_one : ∀ (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q],
      ∫ x, f x ∂P - ∫ x, f x ∂Q ≤ (tvDist P Q).toReal := by
    intro P Q _ _
    have hintP : Integrable f P :=
      Integrable.of_bound hf.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hf0 x)]; exact hf1 x)
    have hintQ : Integrable f Q :=
      Integrable.of_bound hf.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hf0 x)]; exact hf1 x)
    obtain ⟨s, hs⟩ := exists_isHahnDecomposition P Q
    have hsplitP : ∫ x, f x ∂P = ∫ x in s, f x ∂P + ∫ x in sᶜ, f x ∂P :=
      (integral_add_compl hs.measurableSet hintP).symm
    have hsplitQ : ∫ x, f x ∂Q = ∫ x in s, f x ∂Q + ∫ x in sᶜ, f x ∂Q :=
      (integral_add_compl hs.measurableSet hintQ).symm
    have hle_on : ∫ x in s, f x ∂P ≤ ∫ x in s, f x ∂Q :=
      integral_mono_measure hs.le_on (Filter.Eventually.of_forall hf0) hintQ.integrableOn
    have hsub_compl : ∫ x in sᶜ, f x ∂P - ∫ x in sᶜ, f x ∂Q ≤ (P sᶜ).toReal - (Q sᶜ).toReal := by
      have h1_le : ∫ x in sᶜ, (1 - f x) ∂Q ≤ ∫ x in sᶜ, (1 - f x) ∂P := by
        refine integral_mono_measure hs.ge_on_compl
          (Filter.Eventually.of_forall fun x => sub_nonneg.mpr (hf1 x)) ?_
        exact (integrable_const (1 : ℝ)).sub hintP.integrableOn
      have h1P : ∫ x in sᶜ, (1 - f x) ∂P = (P sᶜ).toReal - ∫ x in sᶜ, f x ∂P := by
        rw [integral_sub (integrable_const (1 : ℝ)) hintP.integrableOn, integral_const,
          smul_eq_mul, mul_one, Measure.real, Measure.restrict_apply_univ]
      have h1Q : ∫ x in sᶜ, (1 - f x) ∂Q = (Q sᶜ).toReal - ∫ x in sᶜ, f x ∂Q := by
        rw [integral_sub (integrable_const (1 : ℝ)) hintQ.integrableOn, integral_const,
          smul_eq_mul, mul_one, Measure.real, Measure.restrict_apply_univ]
      linarith
    have hle_tv : (P sᶜ).toReal - (Q sᶜ).toReal ≤ (tvDist P Q).toReal :=
      (le_abs_self _).trans (abs_measure_real_sub_le_tvDist_toReal P Q hs.measurableSet.compl)
    linarith
  rw [abs_le]
  constructor
  · have h := hint_one ν μ
    rw [tvDist_comm] at h
    linarith
  · exact hint_one μ ν

/-- **Data processing inequality for Markov kernels**: composing with a Markov kernel cannot
increase total variation distance between probability measures. -/
theorem tvDist_comp_le (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (κ : Kernel α β) [IsMarkovKernel κ] :
    tvDist (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ tvDist μ ν := by
  refine iSup₂_le fun s hs => ?_
  have hμ : ((κ ∘ₘ μ) s).toReal = ∫ x, (κ x s).toReal ∂μ := by
    rw [Measure.bind_apply hs κ.aemeasurable]
    have hne : ∀ x, κ x s ≠ ⊤ := fun x => measure_ne_top (κ x) s
    have hint : Integrable (fun x => (κ x s).toReal) μ := by
      refine Integrable.of_bound
        ((Kernel.measurable_coe κ hs).ennreal_toReal).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := κ x))
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
      hint.aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun x => ?_
    exact (ENNReal.ofReal_toReal (hne x)).symm
  have hν : ((κ ∘ₘ ν) s).toReal = ∫ x, (κ x s).toReal ∂ν := by
    rw [Measure.bind_apply hs κ.aemeasurable]
    have hne : ∀ x, κ x s ≠ ⊤ := fun x => measure_ne_top (κ x) s
    have hint : Integrable (fun x => (κ x s).toReal) ν := by
      refine Integrable.of_bound
        ((Kernel.measurable_coe κ hs).ennreal_toReal).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := κ x))
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
      hint.aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun x => ?_
    exact (ENNReal.ofReal_toReal (hne x)).symm
  rw [hμ, hν]
  calc ENNReal.ofReal |∫ x, (κ x s).toReal ∂μ - ∫ x, (κ x s).toReal ∂ν|
      ≤ ENNReal.ofReal (tvDist μ ν).toReal :=
        ENNReal.ofReal_le_ofReal (abs_integral_sub_le_tvDist_toReal μ ν
          ((Kernel.measurable_coe κ hs).ennreal_toReal)
          (fun _ => ENNReal.toReal_nonneg)
          (fun x => ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := κ x))))
    _ = tvDist μ ν := ENNReal.ofReal_toReal (tvDist_ne_top μ ν)

/-! ## Le Cam's two-point testing and minimax lower bounds -/

/-- **Le Cam's binary testing lower bound (`ℝ≥0∞` form)**: for any measurable test event `E`,
the sum of type-I and type-II error probabilities is at least `1 - tvDist μ ν`. -/
theorem leCam_testing_tv (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {E : Set α} (hE : MeasurableSet E) :
    1 - tvDist μ ν ≤ μ E + ν Eᶜ := by
  have h1 : (1 : ℝ≥0∞) ≤ μ E + ν Eᶜ + tvDist μ ν := by
    have hreal : (1 : ℝ) ≤ (μ E).toReal + (ν Eᶜ).toReal + (tvDist μ ν).toReal := by
      have hcompl : (ν E).toReal + (ν Eᶜ).toReal = 1 := by
        rw [← ENNReal.toReal_add (measure_ne_top ν E) (measure_ne_top ν Eᶜ),
          measure_add_measure_compl hE, measure_univ, ENNReal.toReal_one]
      have habs : |(μ E).toReal - (ν E).toReal| ≤ (tvDist μ ν).toReal :=
        abs_measure_real_sub_le_tvDist_toReal μ ν hE
      linarith [(neg_abs_le ((μ E).toReal - (ν E).toReal))]
    have hof := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_one,
      ENNReal.ofReal_add (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ENNReal.toReal_nonneg,
      ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (measure_ne_top μ E),
      ENNReal.ofReal_toReal (measure_ne_top ν Eᶜ),
      ENNReal.ofReal_toReal (tvDist_ne_top μ ν)] at hof
    exact hof
  exact tsub_le_iff_right.mpr h1

/-- **Le Cam's binary testing lower bound (`ℝ` form)**: `1 - (tvDist μ ν).toReal ≤ μ.real E + ν.real Eᶜ`. -/
theorem leCam_testing_tv_real (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {E : Set α} (hE : MeasurableSet E) :
    1 - (tvDist μ ν).toReal ≤ μ.real E + ν.real Eᶜ := by
  have hcompl : ν.real E + ν.real Eᶜ = 1 := by
    simp only [Measure.real]
    rw [← ENNReal.toReal_add (measure_ne_top ν E) (measure_ne_top ν Eᶜ),
      measure_add_measure_compl hE, measure_univ, ENNReal.toReal_one]
  have habs : |μ.real E - ν.real E| ≤ (tvDist μ ν).toReal :=
    abs_measure_real_sub_le_tvDist_toReal μ ν hE
  linarith [neg_abs_le (μ.real E - ν.real E)]

/-- **Core sharp two-point expectation sum bound**: if two nonnegative observables `f₁, f₂` satisfy
`c ≤ f₁ ω + f₂ ω` everywhere, then `c * (1 - tvDist μ ν) ≤ ∫⁻ f₁ dμ + ∫⁻ f₂ dν`. -/
theorem lintegral_add_ge_of_tvDist (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f₁ f₂ : Ω → ℝ≥0∞} (hf₁ : AEMeasurable f₁ μ) (hf₂ : AEMeasurable f₂ ν)
    {c : ℝ≥0∞} (hsep : ∀ ω, c ≤ f₁ ω + f₂ ω) :
    c * (1 - tvDist μ ν) ≤ ∫⁻ ω, f₁ ω ∂μ + ∫⁻ ω, f₂ ω ∂ν := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition μ ν
  have hsplitμ : ∫⁻ ω, f₁ ω ∂μ = ∫⁻ ω in s, f₁ ω ∂μ + ∫⁻ ω in sᶜ, f₁ ω ∂μ :=
    (lintegral_add_compl f₁ hs.measurableSet).symm
  have hsplitν : ∫⁻ ω, f₂ ω ∂ν = ∫⁻ ω in s, f₂ ω ∂ν + ∫⁻ ω in sᶜ, f₂ ω ∂ν :=
    (lintegral_add_compl f₂ hs.measurableSet).symm
  have h1 : ∫⁻ ω in s, f₁ ω ∂μ + ∫⁻ ω in s, f₂ ω ∂ν ≥ c * μ s := by
    calc c * μ s = ∫⁻ _ in s, c ∂μ := by rw [setLIntegral_const]
      _ ≤ ∫⁻ ω in s, (f₁ ω + f₂ ω) ∂μ := lintegral_mono fun ω => hsep ω
      _ = ∫⁻ ω in s, f₁ ω ∂μ + ∫⁻ ω in s, f₂ ω ∂μ :=
          lintegral_add_left' hf₁.restrict _
      _ ≤ ∫⁻ ω in s, f₁ ω ∂μ + ∫⁻ ω in s, f₂ ω ∂ν :=
          add_le_add le_rfl (lintegral_mono' hs.le_on le_rfl)
  have h2 : ∫⁻ ω in sᶜ, f₁ ω ∂μ + ∫⁻ ω in sᶜ, f₂ ω ∂ν ≥ c * ν sᶜ := by
    calc c * ν sᶜ = ∫⁻ _ in sᶜ, c ∂ν := by rw [setLIntegral_const]
      _ ≤ ∫⁻ ω in sᶜ, (f₁ ω + f₂ ω) ∂ν := lintegral_mono fun ω => hsep ω
      _ = ∫⁻ ω in sᶜ, f₁ ω ∂ν + ∫⁻ ω in sᶜ, f₂ ω ∂ν :=
          lintegral_add_right' _ hf₂.restrict
      _ ≤ ∫⁻ ω in sᶜ, f₁ ω ∂μ + ∫⁻ ω in sᶜ, f₂ ω ∂ν :=
          add_le_add (lintegral_mono' hs.ge_on_compl le_rfl) le_rfl
  calc c * (1 - tvDist μ ν)
      ≤ c * (μ s + ν sᶜ) := by gcongr; exact leCam_testing_tv μ ν hs.measurableSet
    _ = c * μ s + c * ν sᶜ := mul_add c (μ s) (ν sᶜ)
    _ ≤ (∫⁻ ω in s, f₁ ω ∂μ + ∫⁻ ω in s, f₂ ω ∂ν) +
          (∫⁻ ω in sᶜ, f₁ ω ∂μ + ∫⁻ ω in sᶜ, f₂ ω ∂ν) := add_le_add h1 h2
    _ = (∫⁻ ω in s, f₁ ω ∂μ + ∫⁻ ω in sᶜ, f₁ ω ∂μ) +
          (∫⁻ ω in s, f₂ ω ∂ν + ∫⁻ ω in sᶜ, f₂ ω ∂ν) := by ring
    _ = ∫⁻ ω, f₁ ω ∂μ + ∫⁻ ω, f₂ ω ∂ν := by rw [← hsplitμ, ← hsplitν]

/-- **Sharp TV Le Cam two-point minimax lower bound** for any measurable estimator `h : Ω → Θ`:
if `Δ ≤ L₁ θ + L₂ θ` for all `θ`, then the worst-case expected loss over `(μ, L₁)` and `(ν, L₂)`
is at least `ENNReal.ofReal (Δ / 2) * (1 - tvDist μ ν)`. Strictly generalizes the TV = 0 bound. -/
theorem leCam_two_point_tv (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {L₁ L₂ : Θ → ℝ} {h : Ω → Θ}
    (hmeas₁ : Measurable (fun ω => L₁ (h ω)))
    (hmeas₂ : Measurable (fun ω => L₂ (h ω)))
    {Δ : ℝ} (hsep : ∀ θ, Δ ≤ L₁ θ + L₂ θ) :
    ENNReal.ofReal (Δ / 2) * (1 - tvDist μ ν) ≤
      max (∫⁻ ω, ENNReal.ofReal (L₁ (h ω)) ∂μ) (∫⁻ ω, ENNReal.ofReal (L₂ (h ω)) ∂ν) := by
  rcases le_or_gt Δ 0 with hΔ | hΔ
  · rw [ENNReal.ofReal_of_nonpos (by linarith), zero_mul]
    exact zero_le
  set M := max (∫⁻ ω, ENNReal.ofReal (L₁ (h ω)) ∂μ) (∫⁻ ω, ENNReal.ofReal (L₂ (h ω)) ∂ν)
  have hsum := lintegral_add_ge_of_tvDist μ ν
    (ENNReal.measurable_ofReal.comp hmeas₁).aemeasurable
    (ENNReal.measurable_ofReal.comp hmeas₂).aemeasurable
    (c := ENNReal.ofReal Δ) (fun ω => (ENNReal.ofReal_le_ofReal (hsep (h ω))).trans ENNReal.ofReal_add_le)
  have h2 : 2 * (ENNReal.ofReal (Δ / 2) * (1 - tvDist μ ν)) ≤ 2 * M := by
    calc 2 * (ENNReal.ofReal (Δ / 2) * (1 - tvDist μ ν))
        = (2 * ENNReal.ofReal (Δ / 2)) * (1 - tvDist μ ν) := (mul_assoc _ _ _).symm
      _ = ENNReal.ofReal Δ * (1 - tvDist μ ν) := by
          congr 1
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
          ring_nf
      _ ≤ ∫⁻ ω, ENNReal.ofReal (L₁ (h ω)) ∂μ + ∫⁻ ω, ENNReal.ofReal (L₂ (h ω)) ∂ν := hsum
      _ ≤ M + M := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * M := (two_mul M).symm
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).mp h2

/-- **Sharp TV Le Cam two-point minimax lower bound for randomized algorithms (Markov kernels)**:
for any Markov kernel `A : Kernel Ω Θ`, applying data processing for TV gives the exact same
sharp bound `ENNReal.ofReal (Δ / 2) * (1 - tvDist μ ν)`. -/
theorem leCam_two_point_tv_kernel [MeasurableSpace Θ] (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A : Kernel Ω Θ) [IsMarkovKernel A]
    {L₁ L₂ : Θ → ℝ} (hmeas₁ : Measurable L₁) (hmeas₂ : Measurable L₂)
    {Δ : ℝ} (hsep : ∀ θ, Δ ≤ L₁ θ + L₂ θ) :
    ENNReal.ofReal (Δ / 2) * (1 - tvDist μ ν) ≤
      max (∫⁻ θ, ENNReal.ofReal (L₁ θ) ∂(A ∘ₘ μ)) (∫⁻ θ, ENNReal.ofReal (L₂ θ) ∂(A ∘ₘ ν)) := by
  have hdpi : tvDist (A ∘ₘ μ) (A ∘ₘ ν) ≤ tvDist μ ν := tvDist_comp_le μ ν A
  have hle : 1 - tvDist μ ν ≤ 1 - tvDist (A ∘ₘ μ) (A ∘ₘ ν) := tsub_le_tsub_left hdpi 1
  calc ENNReal.ofReal (Δ / 2) * (1 - tvDist μ ν)
      ≤ ENNReal.ofReal (Δ / 2) * (1 - tvDist (A ∘ₘ μ) (A ∘ₘ ν)) := by gcongr
    _ ≤ max (∫⁻ θ, ENNReal.ofReal (L₁ θ) ∂(A ∘ₘ μ)) (∫⁻ θ, ENNReal.ofReal (L₂ θ) ∂(A ∘ₘ ν)) :=
        leCam_two_point_tv (A ∘ₘ μ) (A ∘ₘ ν) (h := id) hmeas₁ hmeas₂ hsep

end OpenTheory.Probability

/-! ## Huber mixtures, product tensorization, and bounded-integral TV bounds -/

namespace OpenTheory.Foundations.Probability

open OpenTheory.Probability Finset

section ProductAndHuberTV

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- A Huber mixture `(1 - ε) • ρ + ε • Q` of two probability measures with `ε ≤ 1` is a
probability measure. -/
theorem isProbabilityMeasure_huber_mixture (ρ Q : Measure α)
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure Q] {ε : ℝ≥0∞} (hε : ε ≤ 1) :
    IsProbabilityMeasure ((1 - ε) • ρ + ε • Q) := by
  refine ⟨?_⟩
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact tsub_add_cancel_of_le hε

/-- **Exact 1-sample Huber mixture TV identity:** for probability measures `ρ, Q` and `ε ≤ 1`,
`tvDist ρ ((1 - ε) • ρ + ε • Q) = ε * tvDist ρ Q`. -/
theorem tvDist_huber_mixture_eq (ρ Q : Measure α)
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure Q] {ε : ℝ≥0∞} (hε : ε ≤ 1) :
    Probability.tvDist ρ ((1 - ε) • ρ + ε • Q) = ε * Probability.tvDist ρ Q := by
  have hε_top : ε ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hε
  have h1ε_top : 1 - ε ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hεR : 0 ≤ ε.toReal := ENNReal.toReal_nonneg
  rw [Probability.tvDist, Probability.tvDist, ENNReal.mul_iSup]
  refine iSup_congr fun s => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun hs => ?_
  have hmix : (((1 - ε) • ρ + ε • Q) s).toReal =
      (1 - ε.toReal) * (ρ s).toReal + ε.toReal * (Q s).toReal := by
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_add (ENNReal.mul_ne_top h1ε_top (measure_ne_top ρ s))
        (ENNReal.mul_ne_top hε_top (measure_ne_top Q s)),
      ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_sub_of_le hε ENNReal.one_ne_top, ENNReal.toReal_one]
  have hdiff : (ρ s).toReal - (((1 - ε) • ρ + ε • Q) s).toReal =
      ε.toReal * ((ρ s).toReal - (Q s).toReal) := by
    rw [hmix]; ring
  rw [hdiff, abs_mul, abs_of_nonneg hεR, ENNReal.ofReal_mul hεR, ENNReal.ofReal_toReal hε_top]

/-- **1-sample Huber mixture TV bound:** for probability measures `ρ, Q` and `ε ≤ 1`,
`tvDist ρ ((1 - ε) • ρ + ε • Q) ≤ ε`. -/
theorem tvDist_huber_mixture_le (ρ Q : Measure α)
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure Q] {ε : ℝ≥0∞} (hε : ε ≤ 1) :
    Probability.tvDist ρ ((1 - ε) • ρ + ε • Q) ≤ ε := by
  rw [tvDist_huber_mixture_eq ρ Q hε]
  calc ε * Probability.tvDist ρ Q ≤ ε * 1 :=
        mul_le_mul_of_nonneg_left (tvDist_le_one ρ Q) zero_le
    _ = ε := mul_one ε

/-- Product TV bound in the first coordinate: `tvDist (μ₁.prod μ₂) (ν₁.prod μ₂) ≤ tvDist μ₁ ν₁`. -/
theorem tvDist_prod_left_le (μ₁ ν₁ : Measure α) (μ₂ : Measure β)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁] [IsProbabilityMeasure μ₂] :
    Probability.tvDist (μ₁.prod μ₂) (ν₁.prod μ₂) ≤ Probability.tvDist μ₁ ν₁ := by
  refine iSup₂_le fun s hs => ?_
  let f : α → ℝ := fun x => (μ₂ (Prod.mk x ⁻¹' s)).toReal
  have hf_meas : Measurable f := (measurable_measure_prodMk_left hs).ennreal_toReal
  have hf0 : ∀ x, 0 ≤ f x := fun _ => ENNReal.toReal_nonneg
  have hf1 : ∀ x, f x ≤ 1 := fun x =>
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := μ₂))
  have hprod_toReal : ∀ (P : Measure α) [IsProbabilityMeasure P],
      ((P.prod μ₂) s).toReal = ∫ x, f x ∂P := by
    intro P _
    rw [Measure.prod_apply hs]
    have hint : Integrable f P :=
      Integrable.of_bound hf_meas.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hf0 x)]; exact hf1 x)
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf0)
      hint.aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun x => ?_
    exact (ENNReal.ofReal_toReal (measure_ne_top μ₂ _)).symm
  rw [hprod_toReal μ₁, hprod_toReal ν₁]
  calc ENNReal.ofReal |∫ x, f x ∂μ₁ - ∫ x, f x ∂ν₁|
      ≤ ENNReal.ofReal (Probability.tvDist μ₁ ν₁).toReal :=
        ENNReal.ofReal_le_ofReal (abs_integral_sub_le_tvDist_toReal μ₁ ν₁ hf_meas hf0 hf1)
    _ = Probability.tvDist μ₁ ν₁ := ENNReal.ofReal_toReal (tvDist_ne_top μ₁ ν₁)

/-- Product TV bound in the second coordinate: `tvDist (μ₁.prod μ₂) (μ₁.prod ν₂) ≤ tvDist μ₂ ν₂`. -/
theorem tvDist_prod_right_le (μ₁ : Measure α) (μ₂ ν₂ : Measure β)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂] :
    Probability.tvDist (μ₁.prod μ₂) (μ₁.prod ν₂) ≤ Probability.tvDist μ₂ ν₂ := by
  rw [← Measure.prod_swap (μ := μ₂) (ν := μ₁), ← Measure.prod_swap (μ := ν₂) (ν := μ₁)]
  exact (tvDist_map_le (μ₂.prod μ₁) (ν₂.prod μ₁) measurable_swap).trans
    (tvDist_prod_left_le μ₂ ν₂ μ₁)

/-- **Subadditivity of TV distance for product measures:**
`tvDist (μ₁.prod μ₂) (ν₁.prod ν₂) ≤ tvDist μ₁ ν₁ + tvDist μ₂ ν₂`. -/
theorem tvDist_prod_le (μ₁ ν₁ : Measure α) (μ₂ ν₂ : Measure β)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂] :
    Probability.tvDist (μ₁.prod μ₂) (ν₁.prod ν₂) ≤
      Probability.tvDist μ₁ ν₁ + Probability.tvDist μ₂ ν₂ :=
  (Probability.tvDist_triangle (μ₁.prod μ₂) (ν₁.prod μ₂) (ν₁.prod ν₂)).trans
    (add_le_add (tvDist_prod_left_le μ₁ ν₁ μ₂) (tvDist_prod_right_le ν₁ μ₂ ν₂))

/-- **Telescoping product-measure TV inequality:** for any `n` and families of probability measures
`μ, ν : Fin n → Measure α`, `tvDist (Measure.pi μ) (Measure.pi ν) ≤ ∑ i, tvDist (μ i) (ν i)`. -/
theorem tvDist_pi_le_sum {n : ℕ} (μ ν : Fin n → Measure α)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    Probability.tvDist (Measure.pi μ) (Measure.pi ν) ≤
      ∑ i : Fin n, Probability.tvDist (μ i) (ν i) := by
  induction n with
  | zero =>
    have heq : Measure.pi μ = Measure.pi ν := by
      ext s _
      rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
      · simp
      · have huniv : s = Set.univ := Set.eq_univ_of_forall fun y => (Subsingleton.elim y x) ▸ hx
        rw [huniv, measure_univ, measure_univ]
    rw [heq, Probability.tvDist_self]
    simp
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) 0
    have hmpμ := (measurePreserving_piFinSuccAbove μ 0).symm e
    have hmpν := (measurePreserving_piFinSuccAbove ν 0).symm e
    have hmapμ : ((μ 0).prod (Measure.pi fun j : Fin n => μ j.succ)).map e.symm = Measure.pi μ := by
      simpa [e, Fin.succAbove_zero] using hmpμ.map_eq
    have hmapν : ((ν 0).prod (Measure.pi fun j : Fin n => ν j.succ)).map e.symm = Measure.pi ν := by
      simpa [e, Fin.succAbove_zero] using hmpν.map_eq
    have ih' := ih (fun j : Fin n => μ j.succ) (fun j : Fin n => ν j.succ)
    calc Probability.tvDist (Measure.pi μ) (Measure.pi ν)
        = Probability.tvDist (((μ 0).prod (Measure.pi fun j : Fin n => μ j.succ)).map e.symm)
            (((ν 0).prod (Measure.pi fun j : Fin n => ν j.succ)).map e.symm) := by
          rw [hmapμ, hmapν]
      _ ≤ Probability.tvDist ((μ 0).prod (Measure.pi fun j : Fin n => μ j.succ))
            ((ν 0).prod (Measure.pi fun j : Fin n => ν j.succ)) :=
          tvDist_map_le _ _ e.symm.measurable
      _ ≤ Probability.tvDist (μ 0) (ν 0) +
            Probability.tvDist (Measure.pi fun j : Fin n => μ j.succ)
              (Measure.pi fun j : Fin n => ν j.succ) :=
          tvDist_prod_le (μ 0) (ν 0) _ _
      _ ≤ Probability.tvDist (μ 0) (ν 0) + ∑ j : Fin n, Probability.tvDist (μ j.succ) (ν j.succ) :=
          add_le_add le_rfl ih'
      _ = ∑ i : Fin (n + 1), Probability.tvDist (μ i) (ν i) :=
          (Fin.sum_univ_succ (fun i : Fin (n + 1) => Probability.tvDist (μ i) (ν i))).symm

/-- **`n`-fold IID product TV bound:**
`tvDist (Measure.pi fun _ : Fin n => μ) (Measure.pi fun _ : Fin n => ν) ≤ n * tvDist μ ν`. -/
theorem tvDist_pi_const_le (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (n : ℕ) :
    Probability.tvDist (Measure.pi fun _ : Fin n => μ) (Measure.pi fun _ : Fin n => ν) ≤
      (n : ℝ≥0∞) * Probability.tvDist μ ν := by
  calc Probability.tvDist (Measure.pi fun _ : Fin n => μ) (Measure.pi fun _ : Fin n => ν)
      ≤ ∑ _i : Fin n, Probability.tvDist μ ν := tvDist_pi_le_sum (fun _ => μ) (fun _ => ν)
    _ = (n : ℝ≥0∞) * Probability.tvDist μ ν := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **`n`-sample Huber contamination product TV bound:**
`tvDist (Measure.pi fun _ : Fin n => ρ) (Measure.pi fun _ : Fin n => (1 - ε) • ρ + ε • Q) ≤ n * ε`. -/
theorem tvDist_pi_huber_le (ρ Q : Measure α)
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure Q] {ε : ℝ≥0∞} (hε : ε ≤ 1) (n : ℕ) :
    Probability.tvDist (Measure.pi fun _ : Fin n => ρ)
        (Measure.pi fun _ : Fin n => (1 - ε) • ρ + ε • Q) ≤
      (n : ℝ≥0∞) * ε := by
  have : IsProbabilityMeasure ((1 - ε) • ρ + ε • Q) := isProbabilityMeasure_huber_mixture ρ Q hε
  calc Probability.tvDist (Measure.pi fun _ : Fin n => ρ)
          (Measure.pi fun _ : Fin n => (1 - ε) • ρ + ε • Q)
      ≤ (n : ℝ≥0∞) * Probability.tvDist ρ ((1 - ε) • ρ + ε • Q) :=
        tvDist_pi_const_le ρ ((1 - ε) • ρ + ε • Q) n
    _ ≤ (n : ℝ≥0∞) * ε := mul_le_mul_of_nonneg_left (tvDist_huber_mixture_le ρ Q hε) zero_le

/-- Integral difference bound for measurable `[0, B]`-valued test functions under probability
measures (scaling `abs_integral_sub_le_tvDist_toReal` from `[0, 1]` to `[0, B]`). -/
theorem abs_integral_sub_le_bound_mul_tvDist (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {B : ℝ} (hB : 0 ≤ B) {f : α → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hfB : ∀ x, f x ≤ B) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ B * (Probability.tvDist μ ν).toReal := by
  rcases eq_or_lt_of_le hB with rfl | hBpos
  · have hfzero : f = fun _ => (0 : ℝ) := funext fun x => le_antisymm (hfB x) (hf0 x)
    simp [hfzero]
  · let g : α → ℝ := fun x => f x / B
    have hg_meas : Measurable g := hf.div_const B
    have hg0 : ∀ x, 0 ≤ g x := fun x => div_nonneg (hf0 x) (le_of_lt hBpos)
    have hg1 : ∀ x, g x ≤ 1 := fun x => (div_le_one hBpos).mpr (hfB x)
    have htv := abs_integral_sub_le_tvDist_toReal μ ν hg_meas hg0 hg1
    have hμ : ∫ x, g x ∂μ = (∫ x, f x ∂μ) / B := integral_div B f
    have hν : ∫ x, g x ∂ν = (∫ x, f x ∂ν) / B := integral_div B f
    rw [hμ, hν, ← sub_div, abs_div, abs_of_pos hBpos, div_le_iff₀ hBpos] at htv
    linarith

/-- Integral difference bound for measurable `[-B, B]`-valued test functions under probability
measures: `|∫ f dμ - ∫ f dν| ≤ 2 * B * (tvDist μ ν).toReal`. -/
theorem abs_integral_sub_le_two_mul_bound_mul_tvDist (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {B : ℝ} (hB : 0 ≤ B) {f : α → ℝ} (hf : Measurable f) (hfB : ∀ x, |f x| ≤ B) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ 2 * B * (Probability.tvDist μ ν).toReal := by
  have hintμ : Integrable f μ :=
    Integrable.of_bound hf.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hfB x)
  have hintν : Integrable f ν :=
    Integrable.of_bound hf.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hfB x)
  let g : α → ℝ := fun x => f x + B
  have hg_meas : Measurable g := hf.add_const B
  have hg0 : ∀ x, 0 ≤ g x := fun x => by linarith [(abs_le.mp (hfB x)).1]
  have hg2B : ∀ x, g x ≤ 2 * B := fun x => by linarith [(abs_le.mp (hfB x)).2]
  have hμ : ∫ x, g x ∂μ = (∫ x, f x ∂μ) + B := by
    simp only [g]
    rw [integral_add hintμ (integrable_const B), integral_const, smul_eq_mul, Measure.real,
      measure_univ, ENNReal.toReal_one, one_mul]
  have hν : ∫ x, g x ∂ν = (∫ x, f x ∂ν) + B := by
    simp only [g]
    rw [integral_add hintν (integrable_const B), integral_const, smul_eq_mul, Measure.real,
      measure_univ, ENNReal.toReal_one, one_mul]
  have h := abs_integral_sub_le_bound_mul_tvDist μ ν (by linarith : 0 ≤ 2 * B) hg_meas hg0 hg2B
  rw [hμ, hν] at h
  have hsub : ((∫ x, f x ∂μ) + B) - ((∫ x, f x ∂ν) + B) = ∫ x, f x ∂μ - ∫ x, f x ∂ν := by ring
  rwa [hsub] at h

end ProductAndHuberTV

end OpenTheory.Foundations.Probability
