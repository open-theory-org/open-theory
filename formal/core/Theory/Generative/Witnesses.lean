import Assumptions.Generative.WellPosed
import Assumptions.Generative.Guarded
import Assumptions.Basic
import Assumptions.Sampling
import Assumptions.Population
import Assumptions.Task
import Assumptions.Objective
import Assumptions.Architecture
import Theory.Regions.Statistics
import Theory.Regions.Identifiability
import Theory.Regions.Limits
import Theory.Regions.ZeroOne

/-! # Native Lean Hereditary Non-Vacuity Witnesses (`Theory/Generative/Witnesses.lean`)

Provides native Lean non-vacuity and inconsistency judgment predicates over `Assumptions.Setting`
strictly fenced by `WellPosedSetting` (`Assumptions/Generative/WellPosed.lean`), together with
concrete non-degenerate witnesses (`Bool`, `Nontrivial`, genuine `IsProbabilityMeasure` and
`IsMarkovKernel`) for every core native assumption combination and concrete `NativeSequentNonVacuous`
wrappers around existing `Theory.Regions` theorems.

No `RawNode` ASTs, zero `sorry`, and zero non-standard axioms.
-/

noncomputable section

namespace OpenTheory.Generative

open MeasureTheory ProbabilityTheory OpenTheory.Assumptions OpenTheory.Regions
open scoped ENNReal

/-! ## 1. Native Non-Vacuity & Inconsistency Judgments -/

/-- A native Lean assumption region `R` is witnessed if there exists a well-posed setting `s ∈ R`
(with genuine probability population, Markov task, probability sampling, measurable Markov
algorithm, nonempty parameter space, and measurable point losses). -/
def NativeRegionWitnessed {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] [MeasurableSpace Θ] {n : ℕ}
    (R : Region X Y O Θ U n) : Prop :=
  ∃ s : Setting X Y O Θ U n, WellPosedSetting s ∧ s ∈ R

/-- A native Lean assumption region `R` is inconsistent over well-posed settings if no well-posed
setting belongs to `R`. -/
def NativeRegionInconsistent {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] [MeasurableSpace Θ] {n : ℕ}
    (R : Region X Y O Θ U n) : Prop :=
  ∀ s : Setting X Y O Θ U n, WellPosedSetting s → s ∉ R

/-- A native Lean sequent `R ⊢ P` is proved-nonvacuous over well-posed settings if `R` admits a
well-posed witness AND every well-posed setting in `R` satisfies `P`. -/
def NativeSequentNonVacuous {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] [MeasurableSpace Θ] {n : ℕ}
    (R : Region X Y O Θ U n) (P : Setting X Y O Θ U n → Prop) : Prop :=
  NativeRegionWitnessed R ∧ ∀ s : Setting X Y O Θ U n, WellPosedSetting s → s ∈ R → P s

/-- Upward witness propagation: witnessing a stronger region `R₁ ⊆ R₂` witnesses `R₂`. -/
theorem NativeRegionWitnessed.mono {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] [MeasurableSpace Θ] {n : ℕ}
    {R₁ R₂ : Region X Y O Θ U n} (hsub : R₁ ⊆ R₂) (hw : NativeRegionWitnessed R₁) :
    NativeRegionWitnessed R₂ := by
  obtain ⟨s, hwp, hs⟩ := hw
  exact ⟨s, hwp, hsub hs⟩

/-- Downward inconsistency propagation: inconsistency of `R₂` propagates to every subregion `R₁`. -/
theorem NativeRegionInconsistent.anti {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] [MeasurableSpace Θ] {n : ℕ}
    {R₁ R₂ : Region X Y O Θ U n} (hsub : R₁ ⊆ R₂) (hi : NativeRegionInconsistent R₂) :
    NativeRegionInconsistent R₁ :=
  fun s hwp hs => hi s hwp (hsub hs)

/-- A witnessed region cannot be inconsistent over well-posed settings. -/
theorem NativeRegionWitnessed.not_inconsistent {X Y O Θ U : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace Θ] {n : ℕ}
    {R : Region X Y O Θ U n} (hw : NativeRegionWitnessed R) :
    ¬ NativeRegionInconsistent R := by
  intro hi
  obtain ⟨s, hwp, hs⟩ := hw
  exact hi s hwp hs

/-- Any `Holds R P` theorem on a witnessed region yields a `NativeSequentNonVacuous` judgment. -/
theorem NativeSequentNonVacuous.of_holds {X Y O Θ U : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace Θ] {n : ℕ}
    {R : Region X Y O Θ U n} {P : Setting X Y O Θ U n → Prop}
    (hw : NativeRegionWitnessed R) (h : Holds R P) :
    NativeSequentNonVacuous R P :=
  ⟨hw, fun s _ hs => h s hs⟩

/-- Hereditary non-vacuity unpacking for implications (`FOUNDATIONS.md §5.2`): unpacking an
implication `A → B` on `R` yields a non-vacuous sequent on `R ∩ A` only when the unpacked branch
`R ∩ A` is itself witnessed. -/
theorem NativeSequentNonVacuous.hereditary_imp {X Y O Θ U : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace Θ] {n : ℕ}
    {R A : Region X Y O Θ U n} {B : Setting X Y O Θ U n → Prop}
    (hseq : ∀ s : Setting X Y O Θ U n, WellPosedSetting s → s ∈ R → s ∈ A → B s)
    (hw : NativeRegionWitnessed (R ∩ A)) :
    NativeSequentNonVacuous (R ∩ A) B :=
  ⟨hw, fun s hwp hs => hseq s hwp hs.1 hs.2⟩

/-- Vacuity-laundering block: if an unpacked positive branch `R ∩ A` is inconsistent, then
`(R ∩ A) ⊢ B` can never be certified `NativeSequentNonVacuous`. -/
theorem not_nonvacuous_of_inconsistent_branch {X Y O Θ U : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace Θ] {n : ℕ}
    {R A : Region X Y O Θ U n} {B : Setting X Y O Θ U n → Prop}
    (hi : NativeRegionInconsistent (R ∩ A)) :
    ¬ NativeSequentNonVacuous (R ∩ A) B :=
  fun hnv => hnv.1.not_inconsistent hi

/-! ## 2. Probability Measure Guard for `Sampling.WithoutReplacement` -/

/-- Under the cardinality guard `n ≤ Fintype.card X` on a finite space with measurable singletons,
sampling without replacement followed by independent Markov-kernel labelling produces a genuine
probability measure on datasets `Fin n → X × Y`. -/
theorem isProbabilityMeasure_withoutReplacement {X Y : Type*}
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] {n : ℕ} (hcard : n ≤ Fintype.card X)
    (κ : Kernel X Y) [IsMarkovKernel κ] :
    IsProbabilityMeasure
      ((uniformOn {x : Fin n → X | Function.Injective x}).bind (Sampling.labelled κ)) := by
  have _ : IsProbabilityMeasure (uniformOn {x : Fin n → X | Function.Injective x}) :=
    isProbabilityMeasure_uniformOn' (Set.toFinite _)
      (injective_fin_nonempty_of_le_card hcard) (Set.toFinite _).measurableSet
  refine ⟨?_⟩
  rw [Measure.bind_apply MeasurableSet.univ (measurable_of_countable _).aemeasurable]
  have h1 : ∀ x : Fin n → X, Sampling.labelled κ x Set.univ = 1 := fun x => by
    unfold Sampling.labelled
    have hcoord : ∀ i : Fin n, IsProbabilityMeasure ((κ (x i)).map (Prod.mk (x i))) := fun i =>
      ⟨by rw [Measure.map_apply measurable_prodMk_left MeasurableSet.univ, Set.preimage_univ,
        measure_univ]⟩
    exact @measure_univ _ _ _ inferInstance
  simp_rw [h1]
  simp

/-! ## 3. Concrete Non-Degenerate `Bool` Building Blocks -/

/-- Canonical well-posed deterministic algorithm on `Bool`: starts at `false`, preserves state
via Dirac transitions, and reads out parameters via `id`. -/
def stdBoolAlgorithm (n : ℕ) : Algorithm (Fin n → Bool × Bool) Bool Bool where
  init := Measure.dirac false
  step := fun _ _ u => Measure.dirac u
  params := id

/-- Nontrivial two-predictor Boolean architecture: `true ↦ id`, `false ↦ (!·)`. -/
def stdBoolModel (θ x : Bool) : Bool :=
  if θ then x else !x

/-- Standard `0-1` loss on `Bool`. -/
def stdBoolZeroOneLoss (o y : Bool) : ℝ :=
  if o = y then 0 else 1

/-- Canonical well-posed Boolean setting with uniform population, identity deterministic task,
IID sampling of size `n`, nontrivial two-predictor model, and `0-1` loss. -/
def stdUniformIIDSetting (n : ℕ) : Setting Bool Bool Bool Bool Bool n where
  population := uniformOn (Set.univ : Set Bool)
  task := Kernel.deterministic id measurable_id
  sampling := StatLean.StatisticalLearning.sampleLaw
    (dataLaw (uniformOn (Set.univ : Set Bool)) (Kernel.deterministic id measurable_id)) n
  model := stdBoolModel
  algorithm := stdBoolAlgorithm n
  loss := stdBoolZeroOneLoss

theorem stdUniformIIDSetting_wellPosed (n : ℕ) :
    WellPosedSetting (stdUniformIIDSetting n) := by
  have hlawProb : IsProbabilityMeasure
      (dataLaw (uniformOn (Set.univ : Set Bool)) (Kernel.deterministic id measurable_id)) := by
    unfold dataLaw
    infer_instance
  refine
    { prob_population := by dsimp [stdUniformIIDSetting]; infer_instance
      markov_task := by dsimp [stdUniformIIDSetting]; infer_instance
      prob_sampling := by dsimp [stdUniformIIDSetting]; infer_instance
      prob_init := by dsimp [stdUniformIIDSetting, stdBoolAlgorithm]; infer_instance
      meas_step := fun _ => Measure.measurable_dirac.comp measurable_snd
      prob_step := fun _ _ _ => by dsimp [stdUniformIIDSetting, stdBoolAlgorithm]; infer_instance
      meas_params := measurable_id
      nonempty_params := ⟨true⟩
      meas_pointLoss := measurable_of_countable _ }

theorem stdUniformIIDSetting_uniform (n : ℕ) :
    Population.Uniform (stdUniformIIDSetting n).population :=
  rfl

theorem stdUniformIIDSetting_deterministic (n : ℕ) :
    Task.Deterministic (stdUniformIIDSetting n).task id :=
  fun x => Kernel.deterministic_apply measurable_id x

theorem stdUniformIIDSetting_iid (n : ℕ) :
    Sampling.IID (stdUniformIIDSetting n).law (stdUniformIIDSetting n).sampling :=
  rfl

theorem stdUniformIIDSetting_zeroOne (n : ℕ) :
    Objective.ZeroOne (stdUniformIIDSetting n).loss :=
  rfl

theorem stdUniformIIDSetting_bounded01 (n : ℕ) :
    Objective.Bounded01 (stdUniformIIDSetting n).loss :=
  (stdUniformIIDSetting_zeroOne n).bounded01

theorem stdUniformIIDSetting_finiteClass (n : ℕ) :
    Architecture.FiniteClass (stdUniformIIDSetting n).model :=
  Finite.of_fintype Bool

/-- Canonical well-posed Boolean setting with uniform population, identity deterministic task,
and without-replacement sampling of size `n` (well-posed whenever `n ≤ 2`). -/
def stdWithoutReplacementSetting (n : ℕ) : Setting Bool Bool Bool Bool Bool n where
  population := uniformOn (Set.univ : Set Bool)
  task := Kernel.deterministic id measurable_id
  sampling := (uniformOn {x : Fin n → Bool | Function.Injective x}).bind
    (Sampling.labelled (Kernel.deterministic id measurable_id))
  model := stdBoolModel
  algorithm := stdBoolAlgorithm n
  loss := stdBoolZeroOneLoss

theorem stdWithoutReplacementSetting_wellPosed {n : ℕ} (hle : n ≤ Fintype.card Bool) :
    WellPosedSetting (stdWithoutReplacementSetting n) := by
  have hprobS : IsProbabilityMeasure (stdWithoutReplacementSetting n).sampling :=
    isProbabilityMeasure_withoutReplacement hle (Kernel.deterministic id measurable_id)
  refine
    { prob_population := by dsimp [stdWithoutReplacementSetting]; infer_instance
      markov_task := by dsimp [stdWithoutReplacementSetting]; infer_instance
      prob_sampling := hprobS
      prob_init := by dsimp [stdWithoutReplacementSetting, stdBoolAlgorithm]; infer_instance
      meas_step := fun _ => Measure.measurable_dirac.comp measurable_snd
      prob_step := fun _ _ _ => by dsimp [stdWithoutReplacementSetting, stdBoolAlgorithm]; infer_instance
      meas_params := measurable_id
      nonempty_params := ⟨true⟩
      meas_pointLoss := measurable_of_countable _ }

/-! ## 4. Core Assumption-Combination Witnesses -/

/-- Concrete nontrivial witness showing the universe of well-posed settings is nonempty. -/
theorem witness_wellPosed_setting (n : ℕ) :
    NativeRegionWitnessed (Set.univ : Region Bool Bool Bool Bool Bool n) :=
  ⟨stdUniformIIDSetting n, stdUniformIIDSetting_wellPosed n, trivial⟩

/-- Concrete non-degenerate witness for `WellPosedSetting ∧ Sampling.IID ∧ Objective.Bounded01 ∧
Architecture.FiniteClass` at any positive sample size `1 ≤ n`. -/
theorem witness_iid_bounded01_finite {n : ℕ} (hn : 1 ≤ n) :
    NativeRegionWitnessed
      ({s : Setting Bool Bool Bool Bool Bool n |
        Sampling.IID s.law s.sampling ∧
        Objective.Bounded01 s.loss ∧
        Architecture.FiniteClass s.model ∧
        1 ≤ n} : Region Bool Bool Bool Bool Bool n) :=
  ⟨stdUniformIIDSetting n, stdUniformIIDSetting_wellPosed n,
    stdUniformIIDSetting_iid n,
    stdUniformIIDSetting_bounded01 n,
    stdUniformIIDSetting_finiteClass n,
    hn⟩

/-- Concrete non-degenerate witness for `WellPosedSetting ∧ Population.Uniform ∧
Task.Deterministic ∧ Objective.ZeroOne`. -/
theorem witness_uniform_deterministic_zeroOne (n : ℕ) :
    NativeRegionWitnessed
      ({s : Setting Bool Bool Bool Bool Bool n |
        Population.Uniform s.population ∧
        Task.Deterministic s.task id ∧
        Objective.ZeroOne s.loss} : Region Bool Bool Bool Bool Bool n) :=
  ⟨stdUniformIIDSetting n, stdUniformIIDSetting_wellPosed n,
    stdUniformIIDSetting_uniform n,
    stdUniformIIDSetting_deterministic n,
    stdUniformIIDSetting_zeroOne n⟩

/-- Concrete non-degenerate witness for `WellPosedSetting ∧ Population.Uniform ∧
Task.Deterministic ∧ Sampling.WithoutReplacement` under `1 ≤ n ≤ Fintype.card Bool`. -/
theorem witness_withoutReplacement_uniform_deterministic {n : ℕ}
    (hn : 1 ≤ n) (hle : n ≤ Fintype.card Bool) :
    NativeRegionWitnessed
      ({s : Setting Bool Bool Bool Bool Bool n |
        Population.Uniform s.population ∧
        Task.Deterministic s.task id ∧
        (∃ hfk : IsFiniteKernel s.task,
          @Sampling.WithoutReplacement Bool Bool _ _ n _ s.task hfk s.sampling) ∧
        1 ≤ n} : Region Bool Bool Bool Bool Bool n) := by
  refine ⟨stdWithoutReplacementSetting n, stdWithoutReplacementSetting_wellPosed hle, ?_⟩
  refine ⟨rfl, fun x => Kernel.deterministic_apply measurable_id x,
    ⟨inferInstanceAs (IsFiniteKernel (Kernel.deterministic id measurable_id)), rfl⟩, hn⟩

/-! ## 5. Indistinguishable Pair Witness (Non-Vacuity of `Theory.Regions.Limits`) -/

/-- Shifted setting 1: uniform evaluation population, constant-`false` task, and shifted training
sampling concentrated on input `false`. -/
def indistSettingConst (n : ℕ) : Setting Bool Bool Bool Bool Bool n where
  population := uniformOn (Set.univ : Set Bool)
  task := Kernel.deterministic (fun _ : Bool => false) measurable_const
  sampling := StatLean.StatisticalLearning.sampleLaw
    (dataLaw (Measure.dirac false)
      (Kernel.deterministic (fun _ : Bool => false) measurable_const)) n
  model := stdBoolModel
  algorithm := stdBoolAlgorithm n
  loss := stdBoolZeroOneLoss

/-- Shifted setting 2: uniform evaluation population, identity task, and shifted training
sampling concentrated on input `false` (where `id false = false`). -/
def indistSettingId (n : ℕ) : Setting Bool Bool Bool Bool Bool n where
  population := uniformOn (Set.univ : Set Bool)
  task := Kernel.deterministic id measurable_id
  sampling := StatLean.StatisticalLearning.sampleLaw
    (dataLaw (Measure.dirac false) (Kernel.deterministic id measurable_id)) n
  model := stdBoolModel
  algorithm := stdBoolAlgorithm n
  loss := stdBoolZeroOneLoss

theorem indistSettingConst_wellPosed (n : ℕ) :
    WellPosedSetting (indistSettingConst n) := by
  have hprobD : IsProbabilityMeasure
      (dataLaw (Measure.dirac false)
        (Kernel.deterministic (fun _ : Bool => false) measurable_const)) := by
    unfold dataLaw
    infer_instance
  refine
    { prob_population := by dsimp [indistSettingConst]; infer_instance
      markov_task := by dsimp [indistSettingConst]; infer_instance
      prob_sampling := by dsimp [indistSettingConst]; infer_instance
      prob_init := by dsimp [indistSettingConst, stdBoolAlgorithm]; infer_instance
      meas_step := fun _ => Measure.measurable_dirac.comp measurable_snd
      prob_step := fun _ _ _ => by dsimp [indistSettingConst, stdBoolAlgorithm]; infer_instance
      meas_params := measurable_id
      nonempty_params := ⟨true⟩
      meas_pointLoss := measurable_of_countable _ }

theorem indistSettingId_wellPosed (n : ℕ) :
    WellPosedSetting (indistSettingId n) := by
  have hprobD : IsProbabilityMeasure
      (dataLaw (Measure.dirac false) (Kernel.deterministic id measurable_id)) := by
    unfold dataLaw
    infer_instance
  refine
    { prob_population := by dsimp [indistSettingId]; infer_instance
      markov_task := by dsimp [indistSettingId]; infer_instance
      prob_sampling := by dsimp [indistSettingId]; infer_instance
      prob_init := by dsimp [indistSettingId, stdBoolAlgorithm]; infer_instance
      meas_step := fun _ => Measure.measurable_dirac.comp measurable_snd
      prob_step := fun _ _ _ => by dsimp [indistSettingId, stdBoolAlgorithm]; infer_instance
      meas_params := measurable_id
      nonempty_params := ⟨true⟩
      meas_pointLoss := measurable_of_countable _ }

/-- Two well-posed settings with identical `sampling` law (both observe only `(false, false)`)
yet strictly distinct deterministic tasks (`const false` vs `id`), witnessing the non-vacuity of
the indistinguishable-experiment hypotheses in `Theory.Regions.Limits`. -/
theorem witness_indistinguishable_pair (n : ℕ) :
    ∃ s₁ s₂ : Setting Bool Bool Bool Bool Bool n,
      WellPosedSetting s₁ ∧ WellPosedSetting s₂ ∧
      s₁.sampling = s₂.sampling ∧ s₁.task ≠ s₂.task := by
  refine ⟨indistSettingConst n, indistSettingId n,
    indistSettingConst_wellPosed n, indistSettingId_wellPosed n, ?_, ?_⟩
  · have hdata :
        dataLaw (Measure.dirac false)
          (Kernel.deterministic (fun _ : Bool => false) measurable_const) =
        dataLaw (Measure.dirac false)
          (Kernel.deterministic id measurable_id) := by
      unfold dataLaw
      apply Measure.compProd_congr
      rw [Filter.EventuallyEq, ae_dirac_iff]
      · simp [Kernel.deterministic_apply]
      · exact MeasurableSet.of_discrete
    show StatLean.StatisticalLearning.sampleLaw _ n = StatLean.StatisticalLearning.sampleLaw _ n
    rw [hdata]
  · intro heq
    have htrue := congrArg (fun κ : Kernel Bool Bool => κ true {true}) heq
    simp [indistSettingConst, indistSettingId, Kernel.deterministic_apply] at htrue

/-! ## 6. Honest Formal Inconsistency Proofs -/

/-- Two distinct deterministic targets cannot simultaneously describe the same task kernel on any
space with measurable label singletons (honest inconsistency witness). -/
theorem inconsistent_deterministic_two_distinct_targets
    {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace U] [MeasurableSpace Θ] {n : ℕ}
    {f g : X → Y} (hfg : f ≠ g) :
    NativeRegionInconsistent
      ({s : Setting X Y O Θ U n |
        Task.Deterministic s.task f ∧ Task.Deterministic s.task g} : Region X Y O Θ U n) := by
  intro s _ hs
  obtain ⟨hf, hg⟩ := hs
  obtain ⟨x, hne⟩ := Function.ne_iff.mp hfg
  have hdir : Measure.dirac (f x) = Measure.dirac (g x) := (hf x).symm.trans (hg x)
  have hval := congrArg (fun μ : Measure Y => μ {f x}) hdir
  simp [Measure.dirac_apply' _ (measurableSet_singleton (f x)), Ne.symm hne] at hval

/-- On any nontrivial finite space with measurable singletons, a population cannot simultaneously
be `Population.Uniform` and `Population.Dirac x₀`. -/
theorem inconsistent_uniform_and_dirac
    {X Y O Θ U : Type*} [Fintype X] [Nontrivial X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace Θ]
    {n : ℕ} (x₀ : X) :
    NativeRegionInconsistent
      ({s : Setting X Y O Θ U n |
        Population.Uniform s.population ∧ Population.Dirac x₀ s.population} :
          Region X Y O Θ U n) := by
  intro s _ hs
  obtain ⟨hU, hD⟩ := hs
  obtain ⟨x₁, hx₁⟩ := exists_ne x₀
  have hmeas : uniformOn (Set.univ : Set X) {x₁} = Measure.dirac x₀ {x₁} := by
    rw [← hU, hD]
  have hdir : Measure.dirac x₀ {x₁} = 0 := by
    rw [Measure.dirac_apply' _ (measurableSet_singleton x₁)]
    simp [Ne.symm hx₁]
  rw [hdir, uniformOn_eq_zero_iff Set.finite_univ] at hmeas
  have hmem : x₁ ∈ (Set.univ : Set X) ∩ {x₁} := ⟨trivial, rfl⟩
  rw [hmeas] at hmem
  exact hmem

/-! ## 7. Concrete `NativeSequentNonVacuous` Wrappers for `Theory.Regions` Theorems -/

/-- Non-vacuous native sequent wrapping `Regions.uniformDeviation_le` (finite-class Hoeffding
uniform convergence) on well-posed IID bounded-`[0, 1]` finite-architecture settings. -/
theorem nonvacuous_uniformDeviation {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    NativeSequentNonVacuous
      ({s : Setting Bool Bool Bool Bool Bool n |
        Sampling.IID s.law s.sampling ∧
        Objective.Bounded01 s.loss ∧
        Architecture.FiniteClass s.model} : Region Bool Bool Bool Bool Bool n)
      (fun s =>
        s.sampling {d | ∃ θ, ε < |s.empRisk d θ - s.risk θ|} ≤
          ENNReal.ofReal (2 * Nat.card Bool * Real.exp (-2 * n * ε ^ 2))) := by
  refine ⟨?_, ?_⟩
  · exact ⟨stdUniformIIDSetting n, stdUniformIIDSetting_wellPosed n,
      stdUniformIIDSetting_iid n,
      stdUniformIIDSetting_bounded01 n,
      stdUniformIIDSetting_finiteClass n⟩
  · intro s hwp hs
    obtain ⟨hS, hloss, hfin⟩ := hs
    have hprobLaw : IsProbabilityMeasure s.law :=
      isProbabilityMeasure_law s hwp.prob_population hwp.markov_task
    exact uniformDeviation_le s hS hloss hfin hwp.meas_pointLoss_fiber hn hε

/-- Non-vacuous native sequent wrapping `Regions.task_ae_eq_of_sampling_eq`: on well-posed
IID settings with probability population and Markov task (`n ≥ 1`), identical dataset laws
identify the task kernel almost everywhere under the population. -/
theorem nonvacuous_task_ae_eq_of_sampling_eq {n : ℕ} (hn : 0 < n) :
    NativeSequentNonVacuous
      ({s : Setting Bool Bool Bool Bool Bool n |
        Sampling.IID s.law s.sampling ∧
        Population.Probability s.population ∧
        IsMarkovKernel s.task} : Region Bool Bool Bool Bool Bool n)
      (fun s =>
        ∀ s' : Setting Bool Bool Bool Bool Bool n,
          s' ∈ ({t : Setting Bool Bool Bool Bool Bool n |
            Sampling.IID t.law t.sampling ∧
            Population.Probability t.population ∧
            IsMarkovKernel t.task} : Region Bool Bool Bool Bool Bool n) →
          s.sampling = s'.sampling →
          s.task =ᵐ[s.population] s'.task) := by
  refine ⟨?_, ?_⟩
  · refine ⟨stdUniformIIDSetting n, stdUniformIIDSetting_wellPosed n, ?_⟩
    exact ⟨stdUniformIIDSetting_iid n,
      (stdUniformIIDSetting_uniform n).probability,
      (stdUniformIIDSetting_wellPosed n).markov_task⟩
  · intro s _ hs s' hs' hS
    exact task_ae_eq_of_sampling_eq hn hs hs' hS

/-- Non-vacuous native sequent wrapping `Regions.identifiable_task_of_uniform`: on well-posed
uniform-population IID settings (`n ≥ 1`), identical dataset laws identify the task kernel
everywhere. -/
theorem nonvacuous_identifiable_task_of_uniform {n : ℕ} (hn : 0 < n) :
    NativeSequentNonVacuous
      ({s : Setting Bool Bool Bool Bool Bool n |
        Sampling.IID s.law s.sampling ∧
        Population.Uniform s.population ∧
        IsMarkovKernel s.task} : Region Bool Bool Bool Bool Bool n)
      (fun s =>
        ∀ s' : Setting Bool Bool Bool Bool Bool n,
          s' ∈ ({t : Setting Bool Bool Bool Bool Bool n |
            Sampling.IID t.law t.sampling ∧
            Population.Uniform t.population ∧
            IsMarkovKernel t.task} : Region Bool Bool Bool Bool Bool n) →
          s.sampling = s'.sampling →
          s.task = s'.task) := by
  refine ⟨?_, ?_⟩
  · refine ⟨stdUniformIIDSetting n, stdUniformIIDSetting_wellPosed n, ?_⟩
    exact ⟨stdUniformIIDSetting_iid n,
      stdUniformIIDSetting_uniform n,
      (stdUniformIIDSetting_wellPosed n).markov_task⟩
  · intro s _ hs s' hs' hS
    exact identifiable_task_of_uniform hn s hs s' hs' hS

/-- Non-vacuous native sequent wrapping `Setting.bayesRisk_le_zero`: on well-posed deterministic
`0-1` settings, the Bayes risk is at most `0`. -/
theorem nonvacuous_bayesRisk_le_zero (n : ℕ) :
    NativeSequentNonVacuous
      ({s : Setting Bool Bool Bool Bool Bool n |
        Population.Uniform s.population ∧
        Task.Deterministic s.task id ∧
        Objective.ZeroOne s.loss} : Region Bool Bool Bool Bool Bool n)
      (fun s => s.bayesRisk ≤ 0) := by
  refine ⟨witness_uniform_deterministic_zeroOne n, ?_⟩
  intro s hwp hs
  have hprob : IsProbabilityMeasure s.population := hwp.prob_population
  exact s.bayesRisk_le_zero hs.2.1 hs.2.2

end OpenTheory.Generative
