import Assumptions.Generative.WellPosed
import Assumptions.Logic
import Assumptions.Task
import Assumptions.Population
import Assumptions.Sampling
import Assumptions.Architecture
import Assumptions.Objective
import Theory.Regions.ZeroOne
import Theory.Regions.Statistics
import Theory.Regions.Identifiability
import Theory.Learning.PACBayes
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic

/-! # Composable Native Setting Lemmas & Information-Theory Adapters (`Theory/Generative/SettingAdapters.lean`)

General, 100% task-agnostic Layer 1 adapter lemmas connecting `Assumptions.Setting`,
`WellPosedSetting`, Mathlib `InformationTheory.klDiv` / `MeasureTheory.tvDist`,
and structural/probabilistic/order monotonicity rules for OpenTheory's Layer 2
Generative Atlas Engine (`tools/generative/Engine/`).
-/

namespace OpenTheory.Generative

open MeasureTheory ProbabilityTheory OpenTheory.Assumptions
open scoped ENNReal

/-- Setting-level objective implication: `0-1` loss on `s` implies `[0, 1]`-bounded loss on `s`. -/
theorem zeroOne_bounded01_of_setting {X Y Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] [DecidableEq Y] {n : ℕ} (s : Setting X Y Y Θ U n)
    (hloss : Objective.ZeroOne s.loss) :
    Objective.Bounded01 s.loss :=
  Objective.ZeroOne.bounded01 hloss

/-- Setting-level objective implication: `[0, 1]`-bounded loss on `s` implies nonnegative loss on `s`. -/
theorem bounded01_nonneg_of_setting {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] {n : ℕ} (s : Setting X Y O Θ U n)
    (hloss : Objective.Bounded01 s.loss) :
    Objective.Nonneg s.loss :=
  Objective.Bounded01.nonneg hloss

/-- Setting-level architecture implication: finite model class on `s` implies countable class on `s`. -/
theorem finiteClass_countableClass_of_setting {X Y O Θ U : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace U] {n : ℕ} (s : Setting X Y O Θ U n)
    (hfin : Architecture.FiniteClass s.model) :
    Architecture.CountableClass s.model :=
  Architecture.FiniteClass.countableClass hfin

/-- Setting-level population implication: uniform population on finite nonempty `X` is a probability measure. -/
theorem uniform_probability_of_setting {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] [Fintype X] [Nonempty X] [MeasurableSingletonClass X] {n : ℕ}
    (s : Setting X Y O Θ U n) (hP : Population.Uniform s.population) :
    Population.Probability s.population :=
  Population.Uniform.probability hP

/-- Setting-level task implication: deterministic task on `s` is a Markov kernel. -/
theorem deterministic_markov_of_setting {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] {n : ℕ} (s : Setting X Y O Θ U n) {f : X → Y}
    (hf : Task.Deterministic s.task f) :
    IsMarkovKernel s.task :=
  Task.Deterministic.isMarkovKernel hf

/-- Well-posed setting projection: `WellPosedSetting s` supplies `Population.Probability s.population`. -/
theorem wellPosed_probPop_of_setting {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] [MeasurableSpace Θ] {n : ℕ} (s : Setting X Y O Θ U n)
    (hwp : WellPosedSetting s) :
    Population.Probability s.population :=
  hwp.prob_population

/-- Well-posed setting projection: `WellPosedSetting s` supplies `IsMarkovKernel s.task`. -/
theorem wellPosed_markovTask_of_setting {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] [MeasurableSpace Θ] {n : ℕ} (s : Setting X Y O Θ U n)
    (hwp : WellPosedSetting s) :
    IsMarkovKernel s.task :=
  hwp.markov_task

/-- Well-posed setting projection: `WellPosedSetting s` supplies `IsProbabilityMeasure s.law`. -/
theorem wellPosed_probLaw_of_setting {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] [MeasurableSpace Θ] {n : ℕ} (s : Setting X Y O Θ U n)
    (hwp : WellPosedSetting s) :
    IsProbabilityMeasure s.law :=
  Regions.isProbabilityMeasure_law s hwp.prob_population hwp.markov_task

/-- Well-posed setting projection: `WellPosedSetting s` supplies `IsProbabilityMeasure s.sampling`. -/
theorem wellPosed_probSampling_of_setting {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] [MeasurableSpace Θ] {n : ℕ} (s : Setting X Y O Θ U n)
    (hwp : WellPosedSetting s) :
    IsProbabilityMeasure s.sampling :=
  hwp.prob_sampling

/-- IID sampling under a probability data law `s.law` produces a probability dataset law `s.sampling`. -/
theorem setting_iid_probSampling_of_law {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] {n : ℕ} (s : Setting X Y O Θ U n)
    [IsProbabilityMeasure s.law] (hS : Sampling.IID s.law s.sampling) :
    IsProbabilityMeasure s.sampling := by
  rw [hS]
  unfold StatLean.StatisticalLearning.sampleLaw
  infer_instance

/-- Composed native objective implication: `0-1` loss on a setting is nonnegative. -/
theorem zeroOne_nonneg_of_setting {X Y Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] [DecidableEq Y] {n : ℕ} (s : Setting X Y Y Θ U n)
    (hloss : Objective.ZeroOne s.loss) :
    Objective.Nonneg s.loss :=
  Objective.Bounded01.nonneg (Objective.ZeroOne.bounded01 hloss)

/-- Composed native law-probability implication: a uniform population on a nonempty finite space
with a deterministic task gives a probability measure on examples (`IsProbabilityMeasure s.law`). -/
theorem deterministic_uniform_law_prob {X Y O Θ U : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    [Fintype X] [Nonempty X] [MeasurableSingletonClass X] {n : ℕ}
    (s : Setting X Y O Θ U n) {f : X → Y}
    (hP : Population.Uniform s.population) (hf : Task.Deterministic s.task f) :
    IsProbabilityMeasure s.law :=
  Regions.isProbabilityMeasure_law s hP.probability hf.isMarkovKernel

/-- Composed finite-class uniform deviation under `0-1` loss. -/
theorem uniformDeviation_of_zeroOne_finite {X Y Θ U : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [DecidableEq Y] {n : ℕ}
    (s : Setting X Y Y Θ U n) [IsProbabilityMeasure s.law]
    (hS : Sampling.IID s.law s.sampling) (hloss : Objective.ZeroOne s.loss)
    (hfin : Architecture.FiniteClass s.model) (hmeas : ∀ θ, Measurable (s.pointLoss θ))
    (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    s.sampling {d | ∃ θ, ε < |s.empRisk d θ - s.risk θ|} ≤
      ENNReal.ofReal (2 * Nat.card Θ * Real.exp (-2 * n * ε ^ 2)) :=
  Regions.uniformDeviation_le s hS (Objective.ZeroOne.bounded01 hloss) hfin hmeas hn hε

/-- Composed Occam binomial bound on a finite architecture. -/
theorem occam_binomial_of_finite {X Y Θ U : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [DecidableEq Y] {n : ℕ}
    (s : Setting X Y Y Θ U n) [IsProbabilityMeasure s.law]
    (hS : Sampling.IID s.law s.sampling) (hloss : Objective.ZeroOne s.loss)
    (hfin : Architecture.FiniteClass s.model) (hmeas : ∀ θ, Measurable (s.pointLoss θ))
    {w : Θ → ℝ≥0∞} (hw : ∑' θ, w θ ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    s.sampling (BinomialTail.occamEvent s.pointLoss s.law w n δ) ≤ ENNReal.ofReal δ :=
  Regions.occam_binomial s hS hloss hfin.countableClass hmeas hw hδ

/-- Data processing inequality for KL divergence on `Assumptions.Setting` populations. -/
theorem setting_klDiv_map_le {X Y O Θ U : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace O] [MeasurableSpace U] {n : ℕ}
    (s₁ s₂ : Setting X Y O Θ U n)
    [IsFiniteMeasure s₁.population] [IsFiniteMeasure s₂.population]
    {g : X → O} (hg : Measurable g) :
    InformationTheory.klDiv (s₁.population.map g) (s₂.population.map g) ≤
      InformationTheory.klDiv s₁.population s₂.population :=
  InformationTheory.klDiv_map_le s₁.population s₂.population hg

/-- Markov-kernel data processing inequality for KL divergence on `Assumptions.Setting`. -/
theorem setting_klDiv_comp_right_le {X Y O Θ U : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] {n : ℕ}
    (s₁ s₂ : Setting X Y O Θ U n)
    [IsFiniteMeasure s₁.population] [IsFiniteMeasure s₂.population]
    (κ : Kernel X Y) [IsMarkovKernel κ] :
    InformationTheory.klDiv (κ ∘ₘ s₁.population) (κ ∘ₘ s₂.population) ≤
      InformationTheory.klDiv s₁.population s₂.population :=
  InformationTheory.klDiv_comp_right_le s₁.population s₂.population κ

/-- Radon-Nikodym + singular-part representation of total variation on `Assumptions.Setting`. -/
theorem setting_tvDist_eq_rnDeriv {X Y O Θ U : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] {n : ℕ}
    (s₁ s₂ : Setting X Y O Θ U n)
    [IsFiniteMeasure s₁.population] [IsFiniteMeasure s₂.population] :
    MeasureTheory.tvDist s₁.population s₂.population =
      (∫ x, |1 - (s₁.population.rnDeriv s₂.population x).toReal| ∂s₂.population) +
        (s₁.population.singularPart s₂.population).real Set.univ :=
  MeasureTheory.tvDist_eq_integral_abs_rnDeriv_add_singularPart

/-! ## Structural, Probabilistic & Order Implication Rules -/

/-- Every Lipschitz map between pseudo-metric spaces is continuous. -/
theorem lipschitz_implies_continuous {α β : Type*} [PseudoEMetricSpace α] [PseudoEMetricSpace β]
    {K : NNReal} {f : α → β} (hf : LipschitzWith K f) :
    Continuous f :=
  hf.continuous

/-- Every continuous map between Borel measurable spaces is measurable. -/
theorem continuous_implies_measurable {α β : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β]
    {f : α → β} (hf : Continuous f) :
    Measurable f :=
  hf.measurable

/-- Every measurable function is a.e. measurable with respect to any measure `μ`. -/
theorem measurable_implies_aemeasurable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} {μ : Measure α} (hf : Measurable f) :
    AEMeasurable f μ :=
  hf.aemeasurable

/-- Every integrable real-valued function is a.e. strongly measurable. -/
theorem integrable_implies_aestronglyMeasurable {α : Type*} [MeasurableSpace α]
    {f : α → ℝ} {μ : Measure α} (hf : Integrable f μ) :
    AEStronglyMeasurable f μ :=
  hf.aestronglyMeasurable

/-- Every probability measure is a finite measure. -/
theorem probMeasure_implies_finiteMeasure {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (hμ : IsProbabilityMeasure μ) :
    IsFiniteMeasure μ := by
  have : IsProbabilityMeasure μ := hμ
  infer_instance

/-- Setting-level finite population measure from `Population.Probability`. -/
theorem setting_probPop_implies_finitePop {X Y O Θ U : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace U] {n : ℕ} (s : Setting X Y O Θ U n)
    (hP : Population.Probability s.population) :
    IsFiniteMeasure s.population := by
  have : IsProbabilityMeasure s.population := hP
  infer_instance

/-- Setting-level finite sampling measure from `IsProbabilityMeasure s.sampling`. -/
theorem setting_probSampling_implies_finiteSampling {X Y O Θ U : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace U] {n : ℕ} (s : Setting X Y O Θ U n)
    (hS : IsProbabilityMeasure s.sampling) :
    IsFiniteMeasure s.sampling := by
  have : IsProbabilityMeasure s.sampling := hS
  infer_instance

/-- Monotonicity of `Assumptions.Task.Junta` under enlargement of the active coordinate set. -/
theorem junta_mono_of_subset {ι α β : Type*} {S T : Finset ι} {f : (ι → α) → β}
    (hST : S ⊆ T) (hJ : OpenTheory.Assumptions.Task.Junta S f) :
    OpenTheory.Assumptions.Task.Junta T f :=
  fun x y hxy => hJ x y (fun i hi => hxy i (hST hi))

/-- Any nonnegative finite weight function summing to `1` forms a `PACBayes.IsDist`. -/
theorem pacBayes_isDist_of_nonneg_sum_one {Θ : Type*} [Fintype Θ] {π : Θ → ℝ}
    (hnn : ∀ θ, 0 ≤ π θ) (hsum : ∑ θ, π θ = 1) :
    OpenTheory.PACBayes.IsDist π :=
  ⟨hnn, hsum⟩

/-- Every prime natural number satisfies `2 ≤ p`. -/
theorem prime_implies_ge2 {p : ℕ} (hp : Nat.Prime p) : 2 ≤ p :=
  hp.two_le

/-- Natural threshold monotonicity `5 ≤ k → 2 ≤ k`. -/
theorem ge5_implies_ge2 {k : ℕ} (hk : 5 ≤ k) : 2 ≤ k :=
  le_trans (by decide : 2 ≤ 5) hk

/-- Natural threshold monotonicity `2 ≤ k → 1 ≤ k`. -/
theorem ge2_implies_ge1 {k : ℕ} (hk : 2 ≤ k) : 1 ≤ k :=
  le_trans (by decide : 1 ≤ 2) hk

/-- Sample-size positivity from `1 ≤ n`. -/
theorem ge1_implies_pos {n : ℕ} (hn : 1 ≤ n) : 0 < n :=
  lt_of_lt_of_le (by decide : 0 < 1) hn

/-- Nonnegativity of positive real tolerances `0 < ε → 0 ≤ ε`. -/
theorem pos_real_implies_nonneg {ε : ℝ} (hε : 0 < ε) : 0 ≤ ε :=
  le_of_lt hε

end OpenTheory.Generative
