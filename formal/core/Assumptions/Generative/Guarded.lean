import Assumptions.Generative.WellPosed
import Assumptions.Sampling
import Assumptions.Task
import Assumptions.Objective

/-! # Guarded non-degenerate sampling, task, and `WellPosedSetting` primitives

Fences degeneracy bugs (`MS-3`, `MS-4`, `MS-9`) in locked `Assumptions.{Basic,Sampling,Task}`
without mutating any locked file:
* `GuardedWithoutReplacement`: enforces `1 ≤ n ≤ Fintype.card X` and `[MeasurableSingletonClass X]`
  and proves `IsProbabilityMeasure S`;
* `GuardedContaminated`: enforces `ε ≤ 1` and probability components, proving
  `IsProbabilityMeasure ((1 - ε) • ρ + ε • Q)` and `IsProbabilityMeasure S`;
* `GuardedSymmetricLabelNoise`: enforces `η ≤ 1` on `[Fintype Y] [Nonempty Y]`, proving
  `IsMarkovKernel κ`;
* `GuardedSelectionBiased`: enforces `∫⁻ z, sel z ∂ρ ∉ {0, ⊤}`, proving the reweighted law and
  dataset law are non-degenerate probability measures;
* `WellPosedSetting` helpers: `isProbabilityMeasure_law`, `isProbabilityMeasure_stateLaw`,
  `isProbabilityMeasure_paramLaw`, `ennRisk_eq_ofReal_risk`, and bounded-loss finiteness.
-/

noncomputable section

open MeasureTheory ProbabilityTheory OpenTheory.Assumptions
open scoped ENNReal

namespace OpenTheory.Generative

/-! ## Guarded sampling and label-noise primitives -/

/-- Guarded without-replacement sampling (`MS-3`): requires `1 ≤ n ≤ Fintype.card X`,
`[MeasurableSingletonClass X]`, and a Markov task kernel `κ`, guaranteeing non-degeneracy. -/
structure GuardedWithoutReplacement {X Y : Type*} {n : ℕ}
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    (κ : Kernel X Y) [IsMarkovKernel κ] (S : Measure (Fin n → X × Y)) : Prop where
  withoutReplacement : Sampling.WithoutReplacement κ S
  pos_n : 1 ≤ n
  le_card : n ≤ Fintype.card X

/-- Under `GuardedWithoutReplacement`, the dataset law `S` is a genuine probability measure
(never the zero measure). -/
theorem GuardedWithoutReplacement.isProbabilityMeasure {X Y : Type*} {n : ℕ}
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    {κ : Kernel X Y} [IsMarkovKernel κ] {S : Measure (Fin n → X × Y)}
    (h : GuardedWithoutReplacement κ S) :
    IsProbabilityMeasure S := by
  rw [h.withoutReplacement]
  have hne : ({x : Fin n → X | Function.Injective x}).Nonempty :=
    injective_fin_nonempty_of_le_card h.le_card
  have hfin : ({x : Fin n → X | Function.Injective x}).Finite := Set.toFinite _
  have hprob_u : IsProbabilityMeasure (uniformOn {x : Fin n → X | Function.Injective x}) :=
    isProbabilityMeasure_uniformOn hfin hne
  have hprob_lbl : ∀ x : Fin n → X, IsProbabilityMeasure (Sampling.labelled κ x) := by
    intro x
    unfold Sampling.labelled
    have : ∀ i : Fin n, IsProbabilityMeasure ((κ (x i)).map (Prod.mk (x i))) :=
      fun i => (Measure.isProbabilityMeasure_map_iff measurable_prodMk_left.aemeasurable).mpr inferInstance
    infer_instance
  have hmeas_lbl : Measurable (Sampling.labelled (n := n) κ) := by
    intro t _
    exact (Set.toFinite _).measurableSet
  constructor
  rw [Measure.bind_apply MeasurableSet.univ hmeas_lbl.aemeasurable]
  simp_rw [measure_univ]
  rw [lintegral_const, measure_univ, mul_one]

/-- Guarded Huber contamination: requires `ε ≤ 1` and probability laws `ρ, Q`. -/
structure GuardedContaminated {X Y : Type*} {n : ℕ}
    [MeasurableSpace X] [MeasurableSpace Y]
    (ρ Q : Measure (X × Y)) (ε : ℝ≥0∞) (S : Measure (Fin n → X × Y)) : Prop where
  contaminated : Sampling.Contaminated ρ Q ε S
  prob_clean : IsProbabilityMeasure ρ
  prob_noise : IsProbabilityMeasure Q
  eps_le_one : ε ≤ 1

/-- Under `GuardedContaminated`, the Huber mixture `(1 - ε) • ρ + ε • Q` is a probability measure. -/
theorem GuardedContaminated.isProbabilityMeasure_mixture {X Y : Type*} {n : ℕ}
    [MeasurableSpace X] [MeasurableSpace Y]
    {ρ Q : Measure (X × Y)} {ε : ℝ≥0∞} {S : Measure (Fin n → X × Y)}
    (h : GuardedContaminated ρ Q ε S) :
    IsProbabilityMeasure ((1 - ε) • ρ + ε • Q) := by
  have := h.prob_clean
  have := h.prob_noise
  constructor
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
    measure_univ, measure_univ, mul_one, mul_one, tsub_add_cancel_of_le h.eps_le_one]

/-- Under `GuardedContaminated`, the contaminated dataset law `S` is a probability measure. -/
theorem GuardedContaminated.isProbabilityMeasure {X Y : Type*} {n : ℕ}
    [MeasurableSpace X] [MeasurableSpace Y]
    {ρ Q : Measure (X × Y)} {ε : ℝ≥0∞} {S : Measure (Fin n → X × Y)}
    (h : GuardedContaminated ρ Q ε S) :
    IsProbabilityMeasure S := by
  have := h.isProbabilityMeasure_mixture
  rw [h.contaminated]
  unfold StatLean.StatisticalLearning.sampleLaw
  infer_instance

/-- Guarded symmetric label noise on a nonempty finite label space: requires `η ≤ 1`. -/
structure GuardedSymmetricLabelNoise {X Y : Type*}
    [MeasurableSpace X] [Fintype Y] [Nonempty Y] [MeasurableSpace Y]
    (κ : Kernel X Y) (f : X → Y) (η : ℝ≥0∞) : Prop where
  symmetricLabelNoise : Task.SymmetricLabelNoise κ f η
  eta_le_one : η ≤ 1

/-- Each fiber of a guarded symmetric label-noise kernel is a probability measure. -/
theorem GuardedSymmetricLabelNoise.isProbabilityMeasure_apply {X Y : Type*}
    [MeasurableSpace X] [Fintype Y] [Nonempty Y] [MeasurableSpace Y]
    {κ : Kernel X Y} {f : X → Y} {η : ℝ≥0∞}
    (h : GuardedSymmetricLabelNoise κ f η) (x : X) :
    IsProbabilityMeasure (κ x) := by
  rw [h.symmetricLabelNoise x]
  constructor
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
    measure_univ, measure_univ, mul_one, mul_one, tsub_add_cancel_of_le h.eta_le_one]

/-- A guarded symmetric label-noise kernel is a Markov kernel. -/
theorem GuardedSymmetricLabelNoise.isMarkovKernel {X Y : Type*}
    [MeasurableSpace X] [Fintype Y] [Nonempty Y] [MeasurableSpace Y]
    {κ : Kernel X Y} {f : X → Y} {η : ℝ≥0∞}
    (h : GuardedSymmetricLabelNoise κ f η) :
    IsMarkovKernel κ :=
  ⟨h.isProbabilityMeasure_apply⟩

/-- Guarded selection-biased sampling: requires a strictly positive, finite selection normalizing
constant `∫⁻ z, sel z ∂ρ ∉ {0, ⊤}` so the reweighted density is a genuine probability measure. -/
structure GuardedSelectionBiased {X Y : Type*} {n : ℕ}
    [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) (sel : X × Y → ℝ≥0∞) (S : Measure (Fin n → X × Y)) : Prop where
  selectionBiased : Sampling.SelectionBiased ρ sel S
  integral_ne_zero : ∫⁻ z, sel z ∂ρ ≠ 0
  integral_ne_top : ∫⁻ z, sel z ∂ρ ≠ ⊤

/-- Under `GuardedSelectionBiased`, the reweighted measure is a probability measure. -/
theorem GuardedSelectionBiased.isProbabilityMeasure_reweighted {X Y : Type*} {n : ℕ}
    [MeasurableSpace X] [MeasurableSpace Y]
    {ρ : Measure (X × Y)} {sel : X × Y → ℝ≥0∞} {S : Measure (Fin n → X × Y)}
    (h : GuardedSelectionBiased ρ sel S) :
    IsProbabilityMeasure ((∫⁻ z, sel z ∂ρ)⁻¹ • ρ.withDensity sel) := by
  constructor
  rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ENNReal.inv_mul_cancel h.integral_ne_zero h.integral_ne_top]

/-- Under `GuardedSelectionBiased`, the dataset law `S` is a probability measure. -/
theorem GuardedSelectionBiased.isProbabilityMeasure {X Y : Type*} {n : ℕ}
    [MeasurableSpace X] [MeasurableSpace Y]
    {ρ : Measure (X × Y)} {sel : X × Y → ℝ≥0∞} {S : Measure (Fin n → X × Y)}
    (h : GuardedSelectionBiased ρ sel S) :
    IsProbabilityMeasure S := by
  have := h.isProbabilityMeasure_reweighted
  rw [h.selectionBiased]
  unfold StatLean.StatisticalLearning.sampleLaw
  infer_instance

/-! ## `WellPosedSetting` probability and risk helpers -/

section WellPosedHelpers

variable {X Y O Θ U : Type*} {n : ℕ}
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace Θ]

/-- In a `WellPosedSetting`, the one-example law `s.law = s.population ⊗ₘ s.task` is a
probability measure. -/
theorem WellPosedSetting.isProbabilityMeasure_law {s : Setting X Y O Θ U n}
    (h : WellPosedSetting s) :
    IsProbabilityMeasure s.law := by
  have := h.prob_population
  have := h.markov_task
  unfold Setting.law dataLaw
  infer_instance

/-- In a `WellPosedSetting`, the algorithm's state law after any `t` steps on dataset `d` is a
probability measure. -/
theorem WellPosedSetting.isProbabilityMeasure_stateLaw {s : Setting X Y O Θ U n}
    (h : WellPosedSetting s) (d : Fin n → X × Y) (t : ℕ) :
    IsProbabilityMeasure (s.algorithm.stateLaw d t) := by
  induction t with
  | zero =>
    exact h.prob_init
  | succ t ih =>
    have := ih
    have hprob := h.prob_step t d
    constructor
    rw [Algorithm.stateLaw, Measure.bind_apply MeasurableSet.univ (h.meas_step_fiber t d).aemeasurable]
    simp_rw [measure_univ]
    rw [lintegral_const, measure_univ, mul_one]

/-- In a `WellPosedSetting`, the dataset-indexed state law `d ↦ s.algorithm.stateLaw d t` is
measurable (enabled by joint measurability of `s.algorithm.step t` in `(d, u)`). -/
theorem WellPosedSetting.measurable_stateLaw {s : Setting X Y O Θ U n}
    (h : WellPosedSetting s) (t : ℕ) :
    Measurable (fun d : Fin n → X × Y => s.algorithm.stateLaw d t) := by
  induction t with
  | zero =>
    exact measurable_const
  | succ t ih =>
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    have hstepA : Measurable (fun p : (Fin n → X × Y) × U => s.algorithm.step t p.1 p.2 A) :=
      (Measure.measurable_coe hA).comp (h.meas_step t)
    let κ : Kernel (Fin n → X × Y) U := ⟨fun d => s.algorithm.stateLaw d t, ih⟩
    have : IsMarkovKernel κ := ⟨fun d => h.isProbabilityMeasure_stateLaw d t⟩
    have hlint : Measurable (fun d : Fin n → X × Y =>
        ∫⁻ u, s.algorithm.step t d u A ∂(κ d)) :=
      hstepA.lintegral_kernel_prod_right
    have heq : (fun d : Fin n → X × Y =>
        ∫⁻ u, s.algorithm.step t d u A ∂(κ d)) =
      (fun d : Fin n → X × Y => ((s.algorithm.stateLaw d t).bind (s.algorithm.step t d)) A) := by
      funext d
      exact (Measure.bind_apply hA (h.meas_step_fiber t d).aemeasurable).symm
    exact heq ▸ hlint

/-- In a `WellPosedSetting`, the parameter law after any `t` steps on dataset `d` is a
probability measure. -/
theorem WellPosedSetting.isProbabilityMeasure_paramLaw {s : Setting X Y O Θ U n}
    (h : WellPosedSetting s) (d : Fin n → X × Y) (t : ℕ) :
    IsProbabilityMeasure (s.algorithm.paramLaw d t) := by
  have := h.isProbabilityMeasure_stateLaw d t
  exact (Measure.isProbabilityMeasure_map_iff h.meas_params.aemeasurable).mpr inferInstance

/-- In a `WellPosedSetting`, the dataset-indexed parameter law `d ↦ s.algorithm.paramLaw d t` is
measurable in the dataset `d`. -/
theorem WellPosedSetting.measurable_paramLaw {s : Setting X Y O Θ U n}
    (h : WellPosedSetting s) (t : ℕ) :
    Measurable (fun d : Fin n → X × Y => s.algorithm.paramLaw d t) :=
  (Measure.measurable_map _ h.meas_params).comp (h.measurable_stateLaw t)

/-- In a `WellPosedSetting`, integrating the trained parameter law over the dataset sampling law
(`s.sampling.bind (fun d => s.algorithm.paramLaw d t)`) yields a genuine probability measure
(fencing Mathlib's non-`AEMeasurable` `Measure.bind` zero-junk fallback). -/
theorem WellPosedSetting.isProbabilityMeasure_learningLaw {s : Setting X Y O Θ U n}
    (h : WellPosedSetting s) (t : ℕ) :
    IsProbabilityMeasure (s.sampling.bind (fun d => s.algorithm.paramLaw d t)) := by
  have := h.prob_sampling
  constructor
  rw [Measure.bind_apply MeasurableSet.univ (h.measurable_paramLaw t).aemeasurable]
  have h1 : ∀ d : Fin n → X × Y, s.algorithm.paramLaw d t Set.univ = 1 := fun d => by
    have := h.isProbabilityMeasure_paramLaw d t
    exact measure_univ
  simp_rw [h1]
  rw [lintegral_const, measure_univ, mul_one]

/-- In a `WellPosedSetting` with `[0, 1]`-bounded loss, every parameter's point loss is
integrable against `s.law`. -/
theorem WellPosedSetting.integrable_pointLoss_of_bounded01 {s : Setting X Y O Θ U n}
    (h : WellPosedSetting s) (hb : Objective.Bounded01 s.loss) (θ : Θ) :
    Integrable (s.pointLoss θ) s.law := by
  have := h.isProbabilityMeasure_law
  refine Integrable.of_bound (h.meas_pointLoss_fiber θ).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun z => ?_)
  have h01 := hb (s.model θ z.1) z.2
  rw [Real.norm_eq_abs, Setting.pointLoss, abs_of_nonneg h01.1]
  exact h01.2

/-- Agreement of `ennRisk` with `ENNReal.ofReal (s.risk θ)` inside a `WellPosedSetting`
with nonnegative integrable point loss. -/
theorem WellPosedSetting.ennRisk_eq_ofReal_risk {s : Setting X Y O Θ U n}
    (_ : WellPosedSetting s) (hnn : Objective.Nonneg s.loss) (θ : Θ)
    (hint : Integrable (s.pointLoss θ) s.law) :
    ennRisk s θ = ENNReal.ofReal (s.risk θ) :=
  OpenTheory.Generative.ennRisk_eq_ofReal_risk s θ (fun z => hnn (s.model θ z.1) z.2) hint

/-- Agreement of `ennRisk` with `ENNReal.ofReal (s.risk θ)` inside a `WellPosedSetting`
with `[0, 1]`-bounded loss (no separate integrability hypothesis needed). -/
theorem WellPosedSetting.ennRisk_eq_ofReal_risk_of_bounded01 {s : Setting X Y O Θ U n}
    (h : WellPosedSetting s) (hb : Objective.Bounded01 s.loss) (θ : Θ) :
    ennRisk s θ = ENNReal.ofReal (s.risk θ) :=
  OpenTheory.Generative.ennRisk_eq_ofReal_risk s θ
    (fun z => (hb (s.model θ z.1) z.2).1)
    (h.integrable_pointLoss_of_bounded01 hb θ)

/-- In a `WellPosedSetting` with `[0, 1]`-bounded loss, `ennClassRisk s ≤ 1` (fenced and finite
thanks to `nonempty_params`). -/
theorem WellPosedSetting.ennClassRisk_le_one_of_bounded01 {s : Setting X Y O Θ U n}
    (h : WellPosedSetting s) (hb : Objective.Bounded01 s.loss) :
    ennClassRisk s ≤ 1 := by
  have := h.isProbabilityMeasure_law
  obtain ⟨θ₀⟩ := h.nonempty_params
  calc ennClassRisk s
      ≤ ennRisk s θ₀ := ennClassRisk_le_ennRisk s θ₀
    _ = ∫⁻ z, ENNReal.ofReal (s.pointLoss θ₀ z) ∂s.law := rfl
    _ ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂s.law := by
        refine lintegral_mono fun z => ?_
        exact ENNReal.ofReal_le_one.mpr (hb (s.model θ₀ z.1) z.2).2
    _ = 1 := by rw [lintegral_const, measure_univ, mul_one]

end WellPosedHelpers

end OpenTheory.Generative
