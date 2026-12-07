import Foundations.Probability.TotalVariation
import Foundations.Probability.Pinsker
import Foundations.Probability.Wasserstein
import Objects.Protocol
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import StatLean.StatisticalLearning.Core.Defs

/-! # Unified World Metrics and Noisy Markov-Kernel Task Distance

Layer 2 (`Objects.Metrics`) unifying world, population, task, and dataset distances:
* **`[0, 1]`-normalized total variation `tvDist`** reusing `OpenTheory.Probability.tvDist`
  (NEVER raw Mathlib `MeasureTheory.etvDist` without dividing by 2!), with exact Dirac evaluation
  `tvDist_dirac_dirac` and product TV subadditivity `tvDist_prod_le`;
* **Deterministic task disagreement `taskDist` and `distToSet`**;
* **Noisy Markov-kernel task distance `kernelTaskDist P κ κ' := ∫⁻ x, tvDist (κ x) (κ' x) ∂P`**
  and `kernelDistToSet`, with:
  - exact reduction to `taskDist` on deterministic kernels (`kernelTaskDist_deterministic` and
    automatic `[MeasurableEq Y]` corollary `kernelTaskDist_deterministic_of_measurableEq`),
  - **unconditional** joint data-law TV control (`tvDist_dataLaw_le_kernelTaskDist`),
  - noisy fixed-`θ` bounded-loss risk transfer (`abs_integral_sub_le_kernelTaskDist`);
* **Integral probability metric `TestClass` / `ipmDist`** + TV upper bounds (`ipmDist_le_tvDist`,
  `ipmDist_le_two_mul_bound_mul_tvDist`);
* **Wasserstein distances `wasserstein1`, `wasserstein2Sq`, `wasserstein2`** (re-exported from
  `OpenTheory.Probability`);
* **KL divergence `klDiv`** (`InformationTheory.klDiv`) with product & IID sample-law exact
  tensorization (`klDiv_prod_eq_add`, `klDiv_sampleLaw_eq`);
* **Dataset TV `datasetTV`** with IID sample-law subadditivity (`datasetTV_sampleLaw_le`).
-/

noncomputable section

open MeasureTheory ProbabilityTheory OpenTheory.Probability
open scoped ENNReal NNReal

namespace OpenTheory.Objects.Metrics

/-! ## `[0, 1]`-Normalized Total Variation Distance -/

/-- Canonical `[0, 1]`-normalized total variation distance in `ℝ≥0∞` (reusing
`OpenTheory.Probability.tvDist`, NOT Mathlib's `[0, 2]`-normalized `MeasureTheory.etvDist`). -/
abbrev tvDist {α : Type*} [MeasurableSpace α] (μ ν : Measure α) : ℝ≥0∞ :=
  OpenTheory.Probability.tvDist μ ν

@[simp]
theorem tvDist_self {α : Type*} [MeasurableSpace α] (μ : Measure α) : tvDist μ μ = 0 :=
  OpenTheory.Probability.tvDist_self μ

theorem tvDist_comm {α : Type*} [MeasurableSpace α] (μ ν : Measure α) :
    tvDist μ ν = tvDist ν μ :=
  OpenTheory.Probability.tvDist_comm μ ν

theorem tvDist_triangle {α : Type*} [MeasurableSpace α] (μ ν ξ : Measure α) :
    tvDist μ ξ ≤ tvDist μ ν + tvDist ν ξ :=
  OpenTheory.Probability.tvDist_triangle μ ν ξ

theorem tvDist_le_one {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : tvDist μ ν ≤ 1 :=
  OpenTheory.Probability.tvDist_le_one μ ν

theorem tvDist_ne_top {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] : tvDist μ ν ≠ ⊤ :=
  OpenTheory.Probability.tvDist_ne_top μ ν

theorem tvDist_eq_zero_iff {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] : tvDist μ ν = 0 ↔ μ = ν :=
  OpenTheory.Probability.tvDist_eq_zero_iff μ ν

theorem tvDist_map_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) {f : α → β} (hf : Measurable f) :
    tvDist (μ.map f) (ν.map f) ≤ tvDist μ ν :=
  OpenTheory.Probability.tvDist_map_le μ ν hf

theorem tvDist_comp_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (κ : Kernel α β) [IsMarkovKernel κ] :
    tvDist (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ tvDist μ ν :=
  OpenTheory.Probability.tvDist_comp_le μ ν κ

/-- Exact Dirac-to-Dirac TV distance when `y₁ ≠ y₂` (zero `Decidable` assumption). -/
theorem tvDist_dirac_dirac_of_ne {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {y₁ y₂ : Y} (h : y₁ ≠ y₂) :
    tvDist (Measure.dirac y₁) (Measure.dirac y₂) = 1 := by
  refine le_antisymm (tvDist_le_one (Measure.dirac y₁) (Measure.dirac y₂)) ?_
  have hle := abs_measure_real_sub_le_tvDist (Measure.dirac y₁) (Measure.dirac y₂)
    (measurableSet_singleton y₁)
  have h1 : (Measure.dirac y₁ ({y₁} : Set Y)).toReal = 1 := by simp
  have h2 : (Measure.dirac y₂ ({y₁} : Set Y)).toReal = 0 := by
    have hne : y₂ ≠ y₁ := Ne.symm h
    simp [Measure.dirac_apply' _ (measurableSet_singleton y₁), hne]
  rw [h1, h2] at hle
  simpa using hle

open Classical in
/-- Exact Dirac-to-Dirac TV distance (requires only `[MeasurableSingletonClass Y]`):
`0` if `y₁ = y₂` and `1` if `y₁ ≠ y₂`. -/
theorem tvDist_dirac_dirac {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (y₁ y₂ : Y) :
    tvDist (Measure.dirac y₁) (Measure.dirac y₂) = if y₁ = y₂ then 0 else 1 := by
  by_cases h : y₁ = y₂
  · subst h
    simp [tvDist]
  · simp only [h, ↓reduceIte]
    exact tvDist_dirac_dirac_of_ne h

/-! ## Deterministic Task Distance -/

section TaskDist

variable {X Y : Type*} [MeasurableSpace X]

/-- Disagreement distance of two deterministic targets under the population `P`:
the mass of inputs on which they differ. -/
def taskDist (P : Measure X) (f g : X → Y) : ℝ≥0∞ :=
  P {x | f x ≠ g x}

/-- Distance from a deterministic target to a target set `T`. -/
def distToSet (P : Measure X) (f : X → Y) (T : Set (X → Y)) : ℝ≥0∞ :=
  ⨅ g ∈ T, taskDist P f g

variable {P : Measure X} {f g h : X → Y} {T T' : Set (X → Y)}

@[simp]
theorem taskDist_self (P : Measure X) (f : X → Y) : taskDist P f f = 0 := by
  simp [taskDist]

theorem taskDist_comm (P : Measure X) (f g : X → Y) : taskDist P f g = taskDist P g f := by
  simp only [taskDist, ne_comm]

theorem taskDist_triangle (P : Measure X) (f g h : X → Y) :
    taskDist P f h ≤ taskDist P f g + taskDist P g h := by
  refine (measure_mono fun x hx => ?_).trans (measure_union_le _ _)
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
  exact hx (hc.1.trans hc.2)

theorem taskDist_eq_zero_iff : taskDist P f g = 0 ↔ f =ᵐ[P] g := by
  rw [Filter.EventuallyEq, ae_iff]
  rfl

theorem taskDist_le_one [IsProbabilityMeasure P] (f g : X → Y) : taskDist P f g ≤ 1 :=
  prob_le_one

theorem distToSet_le (hg : g ∈ T) : distToSet P f T ≤ taskDist P f g :=
  biInf_le _ hg

theorem distToSet_of_mem (hf : f ∈ T) : distToSet P f T = 0 :=
  le_antisymm ((distToSet_le hf).trans_eq (taskDist_self P f)) bot_le

theorem distToSet_anti (h : T ⊆ T') : distToSet P f T' ≤ distToSet P f T :=
  le_iInf₂ fun _ hg => distToSet_le (h hg)

@[simp]
theorem distToSet_empty : distToSet P f (∅ : Set (X → Y)) = ⊤ := by
  simp [distToSet]

theorem exists_taskDist_lt_of_distToSet_lt {r : ℝ≥0∞} (h : distToSet P f T < r) :
    ∃ g ∈ T, taskDist P f g < r := by
  simpa [distToSet, iInf_lt_iff] using h

theorem distToSet_le_add (P : Measure X) (f h : X → Y) (T : Set (X → Y)) :
    distToSet P f T ≤ taskDist P f h + distToSet P h T :=
  le_trans (le_iInf₂ fun g hg => (distToSet_le hg).trans (taskDist_triangle P f h g))
    (by rw [distToSet, ENNReal.add_iInf]; exact le_iInf fun g => by
          rw [ENNReal.add_iInf]; exact le_iInf fun hg => iInf₂_le g hg)

end TaskDist

/-! ## Noisy Markov-Kernel Task Distance (`kernelTaskDist`) -/

section KernelTaskDist

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- **Noisy Markov-kernel task distance**: `∫⁻ x, tvDist (κ x) (κ' x) ∂P` in `ℝ≥0∞`. -/
def kernelTaskDist (P : Measure X) (κ κ' : Kernel X Y) : ℝ≥0∞ :=
  ∫⁻ x, tvDist (κ x) (κ' x) ∂P

/-- Distance from a Markov task kernel `κ` to a set `K` of task kernels under `P`. -/
def kernelDistToSet (P : Measure X) (κ : Kernel X Y) (K : Set (Kernel X Y)) : ℝ≥0∞ :=
  ⨅ κ' ∈ K, kernelTaskDist P κ κ'

@[simp]
theorem kernelTaskDist_self (P : Measure X) (κ : Kernel X Y) :
    kernelTaskDist P κ κ = 0 := by
  simp [kernelTaskDist]

theorem kernelTaskDist_comm (P : Measure X) (κ κ' : Kernel X Y) :
    kernelTaskDist P κ κ' = kernelTaskDist P κ' κ := by
  simp only [kernelTaskDist, OpenTheory.Probability.tvDist_comm]

/-- Between Markov kernels over a probability population `P`, `kernelTaskDist ≤ 1`. -/
theorem kernelTaskDist_le_one (P : Measure X) [IsProbabilityMeasure P]
    (κ κ' : Kernel X Y) [IsMarkovKernel κ] [IsMarkovKernel κ'] :
    kernelTaskDist P κ κ' ≤ 1 := by
  calc kernelTaskDist P κ κ'
      ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂P := lintegral_mono fun x => tvDist_le_one (κ x) (κ' x)
    _ = 1 := by rw [lintegral_const, measure_univ, mul_one]

/-- Between Markov kernels over a probability population `P`, `kernelTaskDist` is finite. -/
theorem kernelTaskDist_ne_top (P : Measure X) [IsProbabilityMeasure P]
    (κ κ' : Kernel X Y) [IsMarkovKernel κ] [IsMarkovKernel κ'] :
    kernelTaskDist P κ κ' ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (kernelTaskDist_le_one P κ κ')

/-- Triangle inequality for `kernelTaskDist` (explicit `AEMeasurable` guard avoids outer-lintegral
non-subadditivity). -/
theorem kernelTaskDist_triangle (P : Measure X) (κ₁ κ₂ κ₃ : Kernel X Y)
    (hm : AEMeasurable (fun x => tvDist (κ₁ x) (κ₂ x)) P) :
    kernelTaskDist P κ₁ κ₃ ≤ kernelTaskDist P κ₁ κ₂ + kernelTaskDist P κ₂ κ₃ := by
  unfold kernelTaskDist
  calc ∫⁻ x, tvDist (κ₁ x) (κ₃ x) ∂P
      ≤ ∫⁻ x, (tvDist (κ₁ x) (κ₂ x) + tvDist (κ₂ x) (κ₃ x)) ∂P :=
        lintegral_mono fun x => tvDist_triangle (κ₁ x) (κ₂ x) (κ₃ x)
    _ = ∫⁻ x, tvDist (κ₁ x) (κ₂ x) ∂P + ∫⁻ x, tvDist (κ₂ x) (κ₃ x) ∂P :=
        lintegral_add_left' hm _

theorem kernelDistToSet_le {P : Measure X} {κ κ' : Kernel X Y} {K : Set (Kernel X Y)}
    (hκ' : κ' ∈ K) :
    kernelDistToSet P κ K ≤ kernelTaskDist P κ κ' :=
  biInf_le _ hκ'

theorem kernelDistToSet_of_mem {P : Measure X} {κ : Kernel X Y} {K : Set (Kernel X Y)}
    (hκ : κ ∈ K) :
    kernelDistToSet P κ K = 0 :=
  le_antisymm ((kernelDistToSet_le hκ).trans_eq (kernelTaskDist_self P κ)) bot_le

theorem kernelDistToSet_anti {P : Measure X} {κ : Kernel X Y} {K K' : Set (Kernel X Y)}
    (h : K ⊆ K') :
    kernelDistToSet P κ K' ≤ kernelDistToSet P κ K :=
  le_iInf₂ fun _ hκ' => kernelDistToSet_le (h hκ')

@[simp]
theorem kernelDistToSet_empty {P : Measure X} {κ : Kernel X Y} :
    kernelDistToSet P κ (∅ : Set (Kernel X Y)) = ⊤ := by
  simp [kernelDistToSet]

theorem exists_kernelTaskDist_lt_of_kernelDistToSet_lt {P : Measure X} {κ : Kernel X Y}
    {K : Set (Kernel X Y)} {r : ℝ≥0∞} (h : kernelDistToSet P κ K < r) :
    ∃ κ' ∈ K, kernelTaskDist P κ κ' < r := by
  simpa [kernelDistToSet, iInf_lt_iff] using h

/-- **Exact reduction to `taskDist` on deterministic kernels**: uses `[0, 1]`-normalized
`tvDist_dirac_dirac` and `lintegral_indicator_one₀`. -/
theorem kernelTaskDist_deterministic [MeasurableSingletonClass Y]
    (P : Measure X) {κ κ' : Kernel X Y} {f g : X → Y}
    (hκ : ∀ x, κ x = Measure.dirac (f x)) (hκ' : ∀ x, κ' x = Measure.dirac (g x))
    (hmeas : NullMeasurableSet {x | f x ≠ g x} P) :
    kernelTaskDist P κ κ' = taskDist P f g := by
  unfold kernelTaskDist taskDist
  have hfn : (fun x => tvDist (κ x) (κ' x)) = Set.indicator {x | f x ≠ g x} 1 := by
    funext x
    rw [hκ x, hκ' x]
    by_cases hfg : f x = g x
    · rw [hfg, tvDist_self]
      simp [hfg]
    · rw [tvDist_dirac_dirac_of_ne hfg]
      simp [hfg]
  rw [hfn, lintegral_indicator_one₀ hmeas]

/-- Helper: any function `f` whose Dirac kernel is a `Kernel X Y` is automatically measurable. -/
private lemma measurable_of_kernel_eq_dirac {κ : Kernel X Y} {f : X → Y}
    (hκ : ∀ x, κ x = Measure.dirac (f x)) : Measurable f := by
  intro s hs
  have hpre : f ⁻¹' s = (fun x => κ x s) ⁻¹' ({1} : Set ℝ≥0∞) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, hκ x, Measure.dirac_apply' _ hs]
    by_cases hx : f x ∈ s <;> simp [hx]
  rw [hpre]
  exact (Kernel.measurable_coe κ hs) (measurableSet_singleton (1 : ℝ≥0∞))

/-- Automatic `[MeasurableEq Y]` corollary (covers every `StandardBorelSpace Y`, Euclidean space,
and countable discrete space with zero manual measurability obligations). -/
theorem kernelTaskDist_deterministic_of_measurableEq [MeasurableEq Y]
    (P : Measure X) {κ κ' : Kernel X Y} {f g : X → Y}
    (hκ : ∀ x, κ x = Measure.dirac (f x)) (hκ' : ∀ x, κ' x = Measure.dirac (g x)) :
    kernelTaskDist P κ κ' = taskDist P f g := by
  have hf : Measurable f := measurable_of_kernel_eq_dirac hκ
  have hg : Measurable g := measurable_of_kernel_eq_dirac hκ'
  have hneq : MeasurableSet {x | f x ≠ g x} := (measurableSet_eq_fun hf hg).compl
  exact kernelTaskDist_deterministic P hκ hκ' hneq.nullMeasurableSet

/-- **Unconditional joint data-law TV control**: holds for arbitrary Markov kernels `κ, κ'` on any
measurable spaces without requiring measurability of `x ↦ tvDist (κ x) (κ' x)`. -/
theorem tvDist_dataLaw_le_kernelTaskDist (P : Measure X) [IsProbabilityMeasure P]
    (κ κ' : Kernel X Y) [IsMarkovKernel κ] [IsMarkovKernel κ'] :
    tvDist (P ⊗ₘ κ) (P ⊗ₘ κ') ≤ kernelTaskDist P κ κ' := by
  refine iSup₂_le fun s hs => ?_
  let g : X → ℝ := fun x => (κ x (Prod.mk x ⁻¹' s)).toReal
  let g' : X → ℝ := fun x => (κ' x (Prod.mk x ⁻¹' s)).toReal
  have hg_meas : Measurable g := (Kernel.measurable_kernel_prodMk_left hs).ennreal_toReal
  have hg'_meas : Measurable g' := (Kernel.measurable_kernel_prodMk_left hs).ennreal_toReal
  have hg_int : Integrable g P := by
    refine Integrable.of_bound hg_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa using prob_le_one (μ := κ x))
  have hg'_int : Integrable g' P := by
    refine Integrable.of_bound hg'_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa using prob_le_one (μ := κ' x))
  have hPκ : ((P ⊗ₘ κ) s).toReal = ∫ x, g x ∂P := by
    rw [Measure.compProd_apply hs]
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
      hg_int.aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun x => ?_
    exact (ENNReal.ofReal_toReal (measure_ne_top (κ x) _)).symm
  have hPκ' : ((P ⊗ₘ κ') s).toReal = ∫ x, g' x ∂P := by
    rw [Measure.compProd_apply hs]
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
      hg'_int.aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun x => ?_
    exact (ENNReal.ofReal_toReal (measure_ne_top (κ' x) _)).symm
  have hdiff : |((P ⊗ₘ κ) s).toReal - ((P ⊗ₘ κ') s).toReal| ≤ ∫ x, |g x - g' x| ∂P := by
    rw [hPκ, hPκ', ← integral_sub hg_int hg'_int]
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x => g x - g' x)
  calc ENNReal.ofReal |((P ⊗ₘ κ) s).toReal - ((P ⊗ₘ κ') s).toReal|
      ≤ ENNReal.ofReal (∫ x, |g x - g' x| ∂P) := ENNReal.ofReal_le_ofReal hdiff
    _ = ∫⁻ x, ENNReal.ofReal |g x - g' x| ∂P :=
        ofReal_integral_eq_lintegral_ofReal (hg_int.sub hg'_int).abs
          (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    _ ≤ ∫⁻ x, tvDist (κ x) (κ' x) ∂P :=
        lintegral_mono fun x =>
          abs_measure_real_sub_le_tvDist (κ x) (κ' x) (hs.preimage measurable_prodMk_left)

/-- Convenience `World` version: if two worlds share the same population `P`, their data-law TV
distance is bounded by `kernelTaskDist`. -/
theorem tvDist_world_dataLaw_le_kernelTaskDist (w₁ w₂ : World X Y)
    (hpop : w₁.population = w₂.population)
    [IsProbabilityMeasure w₁.population]
    [IsMarkovKernel w₁.task] [IsMarkovKernel w₂.task] :
    tvDist w₁.dataLaw w₂.dataLaw ≤ kernelTaskDist w₁.population w₁.task w₂.task := by
  unfold World.dataLaw
  rw [← hpop]
  exact tvDist_dataLaw_le_kernelTaskDist w₁.population w₁.task w₂.task

/-- **Exact fixed-`θ` risk transfer for NOISY Markov kernels**: generalizes deterministic task
transfer to arbitrary stochastic label kernels `κ, κ'`. -/
theorem abs_integral_sub_le_kernelTaskDist (P : Measure X) [IsProbabilityMeasure P]
    (κ κ' : Kernel X Y) [IsMarkovKernel κ] [IsMarkovKernel κ']
    {f : X × Y → ℝ} {B : ℝ} (hB0 : 0 ≤ B)
    (hf_meas : Measurable f) (hf_bdd : ∀ z, 0 ≤ f z ∧ f z ≤ B) :
    |∫ z, f z ∂(P ⊗ₘ κ) - ∫ z, f z ∂(P ⊗ₘ κ')| ≤ B * (kernelTaskDist P κ κ').toReal := by
  rcases eq_or_lt_of_le hB0 with rfl | hBpos
  · have hf0 : f = 0 := funext fun z => le_antisymm (hf_bdd z).2 (hf_bdd z).1
    simp [hf0]
  · let g : X × Y → ℝ := fun z => f z / B
    have hg_meas : Measurable g := hf_meas.div_const B
    have hg0 : ∀ z, 0 ≤ g z := fun z => div_nonneg (hf_bdd z).1 hB0
    have hg1 : ∀ z, g z ≤ 1 := fun z => (div_le_one hBpos).mpr (hf_bdd z).2
    have htv := abs_integral_sub_le_tvDist_toReal (P ⊗ₘ κ) (P ⊗ₘ κ') hg_meas hg0 hg1
    have hscale : |∫ z, g z ∂(P ⊗ₘ κ) - ∫ z, g z ∂(P ⊗ₘ κ')| =
        |∫ z, f z ∂(P ⊗ₘ κ) - ∫ z, f z ∂(P ⊗ₘ κ')| / B := by
      simp only [g, integral_div]
      rw [← sub_div, abs_div, abs_of_pos hBpos]
    rw [hscale, div_le_iff₀ hBpos] at htv
    have hmono : (tvDist (P ⊗ₘ κ) (P ⊗ₘ κ')).toReal ≤ (kernelTaskDist P κ κ').toReal :=
      ENNReal.toReal_mono (kernelTaskDist_ne_top P κ κ')
        (tvDist_dataLaw_le_kernelTaskDist P κ κ')
    calc |∫ z, f z ∂(P ⊗ₘ κ) - ∫ z, f z ∂(P ⊗ₘ κ')|
        ≤ (tvDist (P ⊗ₘ κ) (P ⊗ₘ κ')).toReal * B := htv
      _ ≤ (kernelTaskDist P κ κ').toReal * B := mul_le_mul_of_nonneg_right hmono hB0
      _ = B * (kernelTaskDist P κ κ').toReal := mul_comm _ _

end KernelTaskDist

/-! ## Integral Probability Metric (`TestClass` & `ipmDist`) -/

section IPM

/-- A class of measurable test functions with a uniform bound `bound` on their absolute values. -/
structure TestClass (X : Type*) [MeasurableSpace X] where
  tests : Set (X → ℝ)
  bound : ℝ
  measurable : ∀ t ∈ tests, Measurable t
  bounded : ∀ t ∈ tests, ∀ x, |t x| ≤ bound

namespace TestClass

variable {X : Type*} [MeasurableSpace X]

/-- A class of measurable tests taking values in `[0, 1]` (uniform bound `1`). -/
def ofUnitInterval (𝒯 : Set (X → ℝ)) (hm : ∀ t ∈ 𝒯, Measurable t)
    (hb : ∀ t ∈ 𝒯, ∀ x, t x ∈ Set.Icc (0 : ℝ) 1) : TestClass X where
  tests := 𝒯
  bound := 1
  measurable := hm
  bounded t ht x := abs_le.mpr ⟨by linarith [(hb t ht x).1], (hb t ht x).2⟩

@[simp]
theorem ofUnitInterval_tests (𝒯 : Set (X → ℝ)) (hm) (hb) :
    (ofUnitInterval 𝒯 hm hb).tests = 𝒯 := rfl

@[simp]
theorem ofUnitInterval_bound (𝒯 : Set (X → ℝ)) (hm) (hb) :
    (ofUnitInterval 𝒯 hm hb).bound = 1 := rfl

/-- Every test function in `𝒯` is integrable against every finite measure. -/
theorem integrable (𝒯 : TestClass X) {t : X → ℝ} (ht : t ∈ 𝒯.tests) (P : Measure X)
    [IsFiniteMeasure P] : Integrable t P :=
  Integrable.of_bound (𝒯.measurable t ht).aestronglyMeasurable 𝒯.bound
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact 𝒯.bounded t ht x)

end TestClass

variable {X : Type*} [MeasurableSpace X]

/-- Integral probability metric `⨆ t ∈ 𝒯.tests, |∫ t dP - ∫ t dQ|` between finite measures. -/
def ipmDist (𝒯 : TestClass X) (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    ℝ≥0∞ :=
  ⨆ t ∈ 𝒯.tests, ENNReal.ofReal |∫ x, t x ∂P - ∫ x, t x ∂Q|

variable {𝒯 𝒯' : TestClass X}

@[simp]
theorem ipmDist_self (𝒯 : TestClass X) (P : Measure X) [IsFiniteMeasure P] :
    ipmDist 𝒯 P P = 0 := by
  simp [ipmDist]

theorem ipmDist_comm (𝒯 : TestClass X) (P Q : Measure X) [IsFiniteMeasure P]
    [IsFiniteMeasure Q] : ipmDist 𝒯 P Q = ipmDist 𝒯 Q P := by
  simp only [ipmDist, abs_sub_comm]

theorem ipmDist_triangle (𝒯 : TestClass X) (P Q R : Measure X) [IsFiniteMeasure P]
    [IsFiniteMeasure Q] [IsFiniteMeasure R] :
    ipmDist 𝒯 P R ≤ ipmDist 𝒯 P Q + ipmDist 𝒯 Q R := by
  refine iSup₂_le fun t ht => ?_
  calc ENNReal.ofReal |∫ x, t x ∂P - ∫ x, t x ∂R|
      ≤ ENNReal.ofReal (|∫ x, t x ∂P - ∫ x, t x ∂Q| + |∫ x, t x ∂Q - ∫ x, t x ∂R|) :=
        ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)
    _ = ENNReal.ofReal |∫ x, t x ∂P - ∫ x, t x ∂Q| +
          ENNReal.ofReal |∫ x, t x ∂Q - ∫ x, t x ∂R| :=
        ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
    _ ≤ ipmDist 𝒯 P Q + ipmDist 𝒯 Q R :=
        add_le_add (le_iSup₂ (f := fun t (_ : t ∈ 𝒯.tests) =>
            ENNReal.ofReal |∫ x, t x ∂P - ∫ x, t x ∂Q|) t ht)
          (le_iSup₂ (f := fun t (_ : t ∈ 𝒯.tests) =>
            ENNReal.ofReal |∫ x, t x ∂Q - ∫ x, t x ∂R|) t ht)

theorem ipmDist_mono (h : 𝒯.tests ⊆ 𝒯'.tests) (P Q : Measure X) [IsFiniteMeasure P]
    [IsFiniteMeasure Q] : ipmDist 𝒯 P Q ≤ ipmDist 𝒯' P Q :=
  iSup₂_le fun t ht => le_iSup₂ (f := fun t (_ : t ∈ 𝒯'.tests) =>
    ENNReal.ofReal |∫ x, t x ∂P - ∫ x, t x ∂Q|) t (h ht)

theorem abs_integral_sub_le_ipmDist {t : X → ℝ} (ht : t ∈ 𝒯.tests) (P Q : Measure X)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    ENNReal.ofReal |∫ x, t x ∂P - ∫ x, t x ∂Q| ≤ ipmDist 𝒯 P Q :=
  le_iSup₂ (f := fun t (_ : t ∈ 𝒯.tests) => ENNReal.ofReal |∫ x, t x ∂P - ∫ x, t x ∂Q|) t ht

theorem ipmDist_eq_zero_iff (𝒯 : TestClass X) (P Q : Measure X) [IsFiniteMeasure P]
    [IsFiniteMeasure Q] :
    ipmDist 𝒯 P Q = 0 ↔ ∀ t ∈ 𝒯.tests, ∫ x, t x ∂P = ∫ x, t x ∂Q := by
  simp only [ipmDist, ENNReal.iSup_eq_zero, ENNReal.ofReal_eq_zero, abs_nonpos_iff, sub_eq_zero]

theorem ipmDist_le_of_bound (𝒯 : TestClass X) {C : ℝ} (hC : ∀ t ∈ 𝒯.tests, ∀ x, |t x| ≤ C)
    (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    ipmDist 𝒯 P Q ≤ ENNReal.ofReal (C * (P.real Set.univ + Q.real Set.univ)) := by
  refine iSup₂_le fun t ht => ENNReal.ofReal_le_ofReal ?_
  have hP : |∫ x, t x ∂P| ≤ C * P.real Set.univ := by
    have h := norm_integral_le_of_norm_le_const (μ := P) (C := C)
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC t ht x)
    rwa [Real.norm_eq_abs] at h
  have hQ : |∫ x, t x ∂Q| ≤ C * Q.real Set.univ := by
    have h := norm_integral_le_of_norm_le_const (μ := Q) (C := C)
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC t ht x)
    rwa [Real.norm_eq_abs] at h
  calc |∫ x, t x ∂P - ∫ x, t x ∂Q| ≤ |∫ x, t x ∂P| + |∫ x, t x ∂Q| := abs_sub _ _
    _ ≤ C * (P.real Set.univ + Q.real Set.univ) := by linarith

theorem ipmDist_le (𝒯 : TestClass X) (P Q : Measure X) [IsFiniteMeasure P]
    [IsFiniteMeasure Q] :
    ipmDist 𝒯 P Q ≤ ENNReal.ofReal (𝒯.bound * (P.real Set.univ + Q.real Set.univ)) :=
  ipmDist_le_of_bound 𝒯 𝒯.bounded P Q

theorem ipmDist_ne_top (𝒯 : TestClass X) (P Q : Measure X) [IsFiniteMeasure P]
    [IsFiniteMeasure Q] : ipmDist 𝒯 P Q ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ipmDist_le 𝒯 P Q)

/-- For `[0, 1]`-valued test classes, `ipmDist 𝒯 P Q ≤ tvDist P Q` on probability measures. -/
theorem ipmDist_le_tvDist (𝒯 : TestClass X)
    (h01 : ∀ t ∈ 𝒯.tests, ∀ x, 0 ≤ t x ∧ t x ≤ 1)
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ipmDist 𝒯 P Q ≤ tvDist P Q := by
  refine iSup₂_le fun t ht => ?_
  have h := abs_integral_sub_le_tvDist_toReal P Q (𝒯.measurable t ht)
    (fun x => (h01 t ht x).1) (fun x => (h01 t ht x).2)
  calc ENNReal.ofReal |∫ x, t x ∂P - ∫ x, t x ∂Q|
      ≤ ENNReal.ofReal (tvDist P Q).toReal := ENNReal.ofReal_le_ofReal h
    _ = tvDist P Q := ENNReal.ofReal_toReal (tvDist_ne_top P Q)

/-- General bounded test-class comparison: `ipmDist 𝒯 P Q ≤ 2 * 𝒯.bound * tvDist P Q` on
probability measures. -/
theorem ipmDist_le_two_mul_bound_mul_tvDist (𝒯 : TestClass X) (hB : 0 ≤ 𝒯.bound)
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ipmDist 𝒯 P Q ≤ ENNReal.ofReal (2 * 𝒯.bound) * tvDist P Q := by
  refine iSup₂_le fun t ht => ?_
  rcases eq_or_lt_of_le hB with hB0 | hBpos
  · have ht0 : t = 0 := funext fun x => by
      have hx := 𝒯.bounded t ht x
      rw [← hB0, abs_nonpos_iff] at hx
      exact hx
    simp [ht0]
  · let B := 𝒯.bound
    let g : X → ℝ := fun x => (t x + B) / (2 * B)
    have h2Bpos : 0 < 2 * B := by positivity
    have hg_meas : Measurable g := ((𝒯.measurable t ht).add_const B).div_const (2 * B)
    have hg0 : ∀ x, 0 ≤ g x := fun x => by
      have hx := (abs_le.mp (𝒯.bounded t ht x)).1
      exact div_nonneg (by linarith) (le_of_lt h2Bpos)
    have hg1 : ∀ x, g x ≤ 1 := fun x => by
      have hx := (abs_le.mp (𝒯.bounded t ht x)).2
      exact (div_le_one h2Bpos).mpr (by linarith)
    have htv := abs_integral_sub_le_tvDist_toReal P Q hg_meas hg0 hg1
    have hintP : Integrable t P := 𝒯.integrable ht P
    have hintQ : Integrable t Q := 𝒯.integrable ht Q
    have hdiff : ∫ x, g x ∂P - ∫ x, g x ∂Q = (∫ x, t x ∂P - ∫ x, t x ∂Q) / (2 * B) := by
      simp only [g, integral_div]
      rw [integral_add hintP (integrable_const B), integral_add hintQ (integrable_const B),
        integral_const, integral_const, smul_eq_mul, smul_eq_mul,
        Measure.real, Measure.real, measure_univ, measure_univ, ENNReal.toReal_one]
      ring
    rw [hdiff, abs_div, abs_of_pos h2Bpos, div_le_iff₀ h2Bpos] at htv
    calc ENNReal.ofReal |∫ x, t x ∂P - ∫ x, t x ∂Q|
        ≤ ENNReal.ofReal ((tvDist P Q).toReal * (2 * B)) := ENNReal.ofReal_le_ofReal htv
      _ = ENNReal.ofReal (2 * B) * ENNReal.ofReal (tvDist P Q).toReal := by
          rw [mul_comm, ENNReal.ofReal_mul (le_of_lt h2Bpos)]
      _ = ENNReal.ofReal (2 * 𝒯.bound) * tvDist P Q := by
          rw [ENNReal.ofReal_toReal (tvDist_ne_top P Q)]

end IPM

/-! ## Wasserstein Distances & KL Divergence (Unified Re-Exports) -/

/-- `1`-Wasserstein distance `W₁` (reused from `OpenTheory.Probability.wasserstein1`). -/
abbrev wasserstein1 {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    (μ ν : Measure X) : ℝ≥0∞ :=
  OpenTheory.Probability.wasserstein1 μ ν

/-- Squared `2`-Wasserstein distance `W₂²` (reused from `OpenTheory.Probability.wasserstein2Sq`). -/
abbrev wasserstein2Sq {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    (μ ν : Measure X) : ℝ≥0∞ :=
  OpenTheory.Probability.wasserstein2Sq μ ν

/-- `2`-Wasserstein distance `W₂` (reused from `OpenTheory.Probability.wasserstein2`). -/
abbrev wasserstein2 {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    (μ ν : Measure X) : ℝ≥0∞ :=
  OpenTheory.Probability.wasserstein2 μ ν

/-- Kullback–Leibler divergence (reused directly from Mathlib `InformationTheory.klDiv`). -/
abbrev klDiv {α : Type*} [MeasurableSpace α] (μ ν : Measure α) : ℝ≥0∞ :=
  InformationTheory.klDiv μ ν

/-! ## Dataset TV Subadditivity & KL Exact Tensorization -/

section ProductAndSampleLaw

/-- Dataset-level total variation distance on a dataset carrier `D`. -/
abbrev datasetTV {D : Type*} [MeasurableSpace D] (S₁ S₂ : Measure D) : ℝ≥0∞ :=
  tvDist S₁ S₂

/-- Total variation distance between product probability measures is subadditive:
`tvDist (μ₁.prod ν₁) (μ₂.prod ν₂) ≤ tvDist μ₁ μ₂ + tvDist ν₁ ν₂`. -/
theorem tvDist_prod_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ₁ μ₂ : Measure α) (ν₁ ν₂ : Measure β)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    tvDist (μ₁.prod ν₁) (μ₂.prod ν₂) ≤ tvDist μ₁ μ₂ + tvDist ν₁ ν₂ := by
  have hright : tvDist (μ₁.prod ν₁) (μ₁.prod ν₂) ≤ tvDist ν₁ ν₂ := by
    rw [← Measure.compProd_const (μ := μ₁) (ν := ν₁),
      ← Measure.compProd_const (μ := μ₁) (ν := ν₂)]
    calc tvDist (μ₁ ⊗ₘ Kernel.const α ν₁) (μ₁ ⊗ₘ Kernel.const α ν₂)
        ≤ kernelTaskDist μ₁ (Kernel.const α ν₁) (Kernel.const α ν₂) :=
          tvDist_dataLaw_le_kernelTaskDist μ₁ (Kernel.const α ν₁) (Kernel.const α ν₂)
      _ = ∫⁻ _, tvDist ν₁ ν₂ ∂μ₁ := by simp [kernelTaskDist]
      _ = tvDist ν₁ ν₂ := by rw [lintegral_const, measure_univ, mul_one]
  have hleft : tvDist (μ₁.prod ν₂) (μ₂.prod ν₂) ≤ tvDist μ₁ μ₂ := by
    have hswap₁ : (ν₂.prod μ₁).map Prod.swap = μ₁.prod ν₂ := Measure.prod_swap
    have hswap₂ : (ν₂.prod μ₂).map Prod.swap = μ₂.prod ν₂ := Measure.prod_swap
    rw [← hswap₁, ← hswap₂]
    calc tvDist ((ν₂.prod μ₁).map Prod.swap) ((ν₂.prod μ₂).map Prod.swap)
        ≤ tvDist (ν₂.prod μ₁) (ν₂.prod μ₂) := tvDist_map_le _ _ measurable_swap
      _ ≤ tvDist μ₁ μ₂ := by
          rw [← Measure.compProd_const (μ := ν₂) (ν := μ₁),
            ← Measure.compProd_const (μ := ν₂) (ν := μ₂)]
          calc tvDist (ν₂ ⊗ₘ Kernel.const β μ₁) (ν₂ ⊗ₘ Kernel.const β μ₂)
              ≤ kernelTaskDist ν₂ (Kernel.const β μ₁) (Kernel.const β μ₂) :=
                tvDist_dataLaw_le_kernelTaskDist ν₂ (Kernel.const β μ₁) (Kernel.const β μ₂)
            _ = ∫⁻ _, tvDist μ₁ μ₂ ∂ν₂ := by simp [kernelTaskDist]
            _ = tvDist μ₁ μ₂ := by rw [lintegral_const, measure_univ, mul_one]
  calc tvDist (μ₁.prod ν₁) (μ₂.prod ν₂)
      ≤ tvDist (μ₁.prod ν₁) (μ₁.prod ν₂) + tvDist (μ₁.prod ν₂) (μ₂.prod ν₂) :=
        tvDist_triangle _ _ _
    _ ≤ tvDist ν₁ ν₂ + tvDist μ₁ μ₂ := add_le_add hright hleft
    _ = tvDist μ₁ μ₂ + tvDist ν₁ ν₂ := add_comm _ _

/-- Helper: every probability measure on `Fin 0 → Z` equals `Measure.dirac Fin.elim0`. -/
private lemma eq_dirac_fin_zero {Z : Type*} [MeasurableSpace Z]
    (S : Measure (Fin 0 → Z)) [IsProbabilityMeasure S] :
    S = Measure.dirac Fin.elim0 := by
  ext s hs
  by_cases h : (Fin.elim0 : Fin 0 → Z) ∈ s
  · have hs' : s = Set.univ := Set.eq_univ_of_forall fun x => by
      rwa [Subsingleton.elim x Fin.elim0]
    simp [hs']
  · have hs' : s = ∅ := Set.eq_empty_of_forall_notMem fun x hx => h (by
      rwa [Subsingleton.elim x Fin.elim0] at hx)
    simp [hs']

/-- Helper: inductive decomposition of `sampleLaw ρ (n + 1)` as the `snocEquiv` pushforward of
`(sampleLaw ρ n).prod ρ`. -/
private lemma sampleLaw_succ_eq_map_prod {Z : Type*} [MeasurableSpace Z]
    (ρ : Measure Z) [IsProbabilityMeasure ρ] (n : ℕ) :
    StatLean.StatisticalLearning.sampleLaw ρ (n + 1) =
      ((StatLean.StatisticalLearning.sampleLaw ρ n).prod ρ).map (snocEquiv n) := by
  unfold StatLean.StatisticalLearning.sampleLaw
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (snocEquiv n).measurable (.univ_pi hs)]
  have hpre : (snocEquiv n) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi (fun i : Fin n => s i.castSucc)) ×ˢ s (Fin.last n) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, ?_⟩
      · simpa [snocEquiv, snocPair] using h i.castSucc
      · simpa [snocEquiv, snocPair] using h (Fin.last n)
    · rintro ⟨hinit, hlast⟩ i
      induction i using Fin.lastCases with
      | last => simpa [snocEquiv, snocPair] using hlast
      | cast j => simpa [snocEquiv, snocPair] using hinit j
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Fin.prod_univ_castSucc]

/-- **IID dataset-TV subadditivity**: `datasetTV (sampleLaw ρ n) (sampleLaw ρ' n) ≤ n * tvDist ρ ρ'`. -/
theorem datasetTV_sampleLaw_le {Z : Type*} [MeasurableSpace Z]
    (ρ ρ' : Measure Z) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ'] (n : ℕ) :
    datasetTV (StatLean.StatisticalLearning.sampleLaw ρ n)
              (StatLean.StatisticalLearning.sampleLaw ρ' n) ≤
      (n : ℝ≥0∞) * tvDist ρ ρ' := by
  induction n with
  | zero =>
    have h1 := eq_dirac_fin_zero (StatLean.StatisticalLearning.sampleLaw ρ 0)
    have h2 := eq_dirac_fin_zero (StatLean.StatisticalLearning.sampleLaw ρ' 0)
    rw [datasetTV, h1, h2, tvDist_self]
    simp
  | succ n ih =>
    rw [datasetTV, sampleLaw_succ_eq_map_prod ρ n, sampleLaw_succ_eq_map_prod ρ' n]
    calc tvDist (((StatLean.StatisticalLearning.sampleLaw ρ n).prod ρ).map (snocEquiv n))
                (((StatLean.StatisticalLearning.sampleLaw ρ' n).prod ρ').map (snocEquiv n))
        ≤ tvDist ((StatLean.StatisticalLearning.sampleLaw ρ n).prod ρ)
                 ((StatLean.StatisticalLearning.sampleLaw ρ' n).prod ρ') :=
          tvDist_map_le _ _ (snocEquiv n).measurable
      _ ≤ datasetTV (StatLean.StatisticalLearning.sampleLaw ρ n)
                    (StatLean.StatisticalLearning.sampleLaw ρ' n) + tvDist ρ ρ' :=
          tvDist_prod_le _ _ _ _
      _ ≤ (n : ℝ≥0∞) * tvDist ρ ρ' + tvDist ρ ρ' := add_le_add ih le_rfl
      _ = ((n + 1 : ℕ) : ℝ≥0∞) * tvDist ρ ρ' := by
          rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]

/-- KL divergence is invariant under pushforward along a `MeasurableEquiv`. -/
theorem klDiv_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : α ≃ᵐ β) :
    InformationTheory.klDiv (μ.map e) (ν.map e) = InformationTheory.klDiv μ ν := by
  refine le_antisymm (InformationTheory.klDiv_map_le μ ν e.measurable) ?_
  have h1 : (μ.map e).map e.symm = μ := by
    rw [Measure.map_map e.symm.measurable e.measurable]
    simp
  have h2 : (ν.map e).map e.symm = ν := by
    rw [Measure.map_map e.symm.measurable e.measurable]
    simp
  calc InformationTheory.klDiv μ ν
      = InformationTheory.klDiv ((μ.map e).map e.symm) ((ν.map e).map e.symm) := by rw [h1, h2]
    _ ≤ InformationTheory.klDiv (μ.map e) (ν.map e) :=
        InformationTheory.klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable

/-- Exact KL tensorization for product probability measures:
`klDiv (μ₁.prod ν₁) (μ₂.prod ν₂) = klDiv μ₁ μ₂ + klDiv ν₁ ν₂`. -/
theorem klDiv_prod_eq_add {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ₁ μ₂ : Measure α) (ν₁ ν₂ : Measure β)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    InformationTheory.klDiv (μ₁.prod ν₁) (μ₂.prod ν₂) =
      InformationTheory.klDiv μ₁ μ₂ + InformationTheory.klDiv ν₁ ν₂ := by
  rw [← Measure.compProd_const (μ := μ₁) (ν := ν₁),
    ← Measure.compProd_const (μ := μ₂) (ν := ν₂),
    InformationTheory.klDiv_compProd_eq_add]
  congr 1
  rw [Measure.compProd_const, Measure.compProd_const]
  have hswap₁ : (ν₁.prod μ₁).map MeasurableEquiv.prodComm = μ₁.prod ν₁ := Measure.prod_swap
  have hswap₂ : (ν₂.prod μ₁).map MeasurableEquiv.prodComm = μ₁.prod ν₂ := Measure.prod_swap
  rw [← hswap₁, ← hswap₂, klDiv_map_measurableEquiv,
    ← Measure.compProd_const (μ := ν₁) (ν := μ₁),
    ← Measure.compProd_const (μ := ν₂) (ν := μ₁),
    InformationTheory.klDiv_compProd_left]

/-- **IID dataset-KL exact tensorization** (via Mathlib `InformationTheory.klDiv_compProd_eq_add`):
`klDiv (sampleLaw ρ n) (sampleLaw ρ' n) = n * klDiv ρ ρ'`. -/
theorem klDiv_sampleLaw_eq {Z : Type*} [MeasurableSpace Z]
    (ρ ρ' : Measure Z) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ'] (n : ℕ) :
    InformationTheory.klDiv (StatLean.StatisticalLearning.sampleLaw ρ n)
                            (StatLean.StatisticalLearning.sampleLaw ρ' n) =
      (n : ℝ≥0∞) * InformationTheory.klDiv ρ ρ' := by
  induction n with
  | zero =>
    have h1 := eq_dirac_fin_zero (StatLean.StatisticalLearning.sampleLaw ρ 0)
    have h2 := eq_dirac_fin_zero (StatLean.StatisticalLearning.sampleLaw ρ' 0)
    rw [h1, h2, InformationTheory.klDiv_self]
    simp
  | succ n ih =>
    rw [sampleLaw_succ_eq_map_prod ρ n, sampleLaw_succ_eq_map_prod ρ' n,
      klDiv_map_measurableEquiv, klDiv_prod_eq_add, ih,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul]

end ProductAndSampleLaw

end OpenTheory.Objects.Metrics
