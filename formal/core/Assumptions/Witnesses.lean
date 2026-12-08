import Objects.Setup
import Objects.Protocol
import Objects.Metrics
import Objects.Derived
import Assumptions.Lattice
import Assumptions.World.Population
import Assumptions.World.Task
import Assumptions.World.Sampling
import Assumptions.Learner.Architecture
import Assumptions.Learner.Objective
import Assumptions.Learner.Optimizer
import Assumptions.Joint
import Mathlib.MeasureTheory.Measure.Count

/-! # Pure Layer 3 Region Non-Vacuity Witnesses and Inconsistency Refutations

Layer 3 (`Assumptions.Witnesses`) provides canonical, non-degenerate `WellPosedWitnessed`
certificates and `Inconsistent` / `WellPosedInconsistent` refutations directly over the unified
Stage 2 spine (`Objects.Setup`, `Objects.Protocol`, `Objects.Metrics`, `Objects.Derived`,
`Assumptions.Lattice`, `Assumptions.World.*`, `Assumptions.Learner.*`, and `Assumptions.Joint`),
with **ZERO** imports from `Problems/`, `Theorems/`, legacy `Theory/`, or legacy `Assumptions.*`:

1. **Well-posed non-vacuity & inconsistency calculus**:
   `WellPosedInconsistent`, `WellPosedSequentNonVacuous`, `WellPosedSequentDisproved`, upward
   witness propagation, downward inconsistency propagation, hereditary implication unpacking, and
   vacuity-laundering block (`not_nonvacuous_of_inconsistent_branch`);
2. **Canonical `Bool` batch witnesses & countermodel carriers**:
   `stdUniformIIDSetup`, `stdWithoutReplacementSetup` (via `GuardedWithoutReplacement`),
   indistinguishable pair (`indistSetupConst`, `indistSetupId`), Dirac-population non-identifiable
   pair (`diracPopConstSetup`, `diracPopIdSetup`), fair-coin noisy setup (`fairCoinNoisySetup`),
   shifted adversarial setup (`shiftedAdversarialSetup`), unbounded-loss setup
   (`unboundedLossSetup`), and Bochner zero-junk vs. `ennRisk = ⊤` setup
   (`infiniteMeasureJunkSetup`);
3. **Core general DL setup witnesses across all regimes**:
   smooth/convex/PL/realizable linear regression (`stdSmoothLinearSetup`), fixed-design
   (`stdFixedDesignSetup`), continuous-time flow (`stdFlowSetup`), IID infinite stream
   (`stdStreamSetup`), symmetric coupled & `0`-DP (`stdCoupledSetup`), multi-distribution / DRO
   (`stdMultiDistFamily`), factored interactive (`stdInteractiveSetup`), and unconditional
   generative (`stdGenerativeSetup`);
4. **Canonical `WellPosedWitnessed` region certificates** for core general DL regions;
5. **Formal region inconsistency refutations**:
   `inconsistent_deterministic_two_distinct_targets`, `inconsistent_uniform_and_dirac`,
   `inconsistent_deterministic_and_fairCoin`, `inconsistent_bounded01_and_gt_one`, and
   `inconsistent_iid_uniform_and_dirac_sampling`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open OpenTheory.Objects OpenTheory.Objects.Derived
open OpenTheory.Assumptions.Lattice OpenTheory.Assumptions.World
open scoped ENNReal NNReal RealInnerProductSpace

namespace OpenTheory.Assumptions.Witnesses

/-! ## 1. Well-Posed Non-Vacuity, Disproof & Inconsistency Calculus -/

section Calculus

variable {X Y O Θ U T D : Type*} [Zero T]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
  [MeasurableSpace Θ] [MeasurableSpace D]

/-- A region `R` is inconsistent over well-posed setups if no `WellPosed` setup belongs to `R`. -/
def WellPosedInconsistent (R : Region X Y O Θ U T D) : Prop :=
  ∀ s : Setup X Y O Θ U T D, s.WellPosed → s ∉ R

/-- A sequent `R ⊢ P` is proved-nonvacuous over well-posed setups if `R` admits a well-posed witness
AND every well-posed setup in `R` satisfies `P`. -/
def WellPosedSequentNonVacuous (R : Region X Y O Θ U T D)
    (P : Setup X Y O Θ U T D → Prop) : Prop :=
  WellPosedWitnessed R ∧ ∀ s ∈ R, s.WellPosed → P s

/-- A sequent `R ⊢ C` is formally disproved over well-posed setups if there exists a well-posed
setup `s ∈ R` violating `C`. -/
def WellPosedSequentDisproved (R : Region X Y O Θ U T D)
    (C : Setup X Y O Θ U T D → Prop) : Prop :=
  ∃ s ∈ R, s.WellPosed ∧ ¬ C s

/-- Every unconditionally empty (`Inconsistent`) region is `WellPosedInconsistent`. -/
theorem Inconsistent.wellPosedInconsistent {R : Region X Y O Θ U T D}
    (hi : Inconsistent R) : WellPosedInconsistent R := by
  intro s _ hs
  rw [hi] at hs
  exact hs

/-- Downward inconsistency propagation: `WellPosedInconsistent R₂` passes to every `R₁ ⊆ R₂`. -/
theorem WellPosedInconsistent.anti {R₁ R₂ : Region X Y O Θ U T D}
    (hi : WellPosedInconsistent R₂) (hsub : R₁ ⊆ R₂) : WellPosedInconsistent R₁ :=
  fun s hwp hs => hi s hwp (hsub hs)

/-- A `WellPosedWitnessed` region cannot be `WellPosedInconsistent`. -/
theorem WellPosedWitnessed.not_wellPosedInconsistent {R : Region X Y O Θ U T D}
    (hw : WellPosedWitnessed R) : ¬ WellPosedInconsistent R := by
  intro hi
  obtain ⟨s, hs, hwp⟩ := hw
  exact hi s hwp hs

/-- Any `Holds R P` theorem on a `WellPosedWitnessed` region yields `WellPosedSequentNonVacuous`. -/
theorem WellPosedSequentNonVacuous.of_holds {R : Region X Y O Θ U T D}
    {P : Setup X Y O Θ U T D → Prop}
    (hw : WellPosedWitnessed R) (h : Holds R P) :
    WellPosedSequentNonVacuous R P :=
  ⟨hw, fun s hs _ => h s hs⟩

/-- Hereditary non-vacuity unpacking for implications: unpacking `A → B` on `R` yields a
non-vacuous sequent on `R ∩ A` only when the unpacked branch `R ∩ A` is itself witnessed. -/
theorem WellPosedSequentNonVacuous.hereditary_imp {R A : Region X Y O Θ U T D}
    {B : Setup X Y O Θ U T D → Prop}
    (hseq : ∀ s ∈ R, s ∈ A → s.WellPosed → B s)
    (hw : WellPosedWitnessed (R ∩ A)) :
    WellPosedSequentNonVacuous (R ∩ A) B :=
  ⟨hw, fun s hs hwp => hseq s hs.1 hs.2 hwp⟩

/-- Vacuity-laundering block: if an unpacked positive branch `R ∩ A` is `WellPosedInconsistent`,
then `(R ∩ A) ⊢ B` can never be certified `WellPosedSequentNonVacuous`. -/
theorem not_nonvacuous_of_inconsistent_branch {R A : Region X Y O Θ U T D}
    {B : Setup X Y O Θ U T D → Prop}
    (hi : WellPosedInconsistent (R ∩ A)) :
    ¬ WellPosedSequentNonVacuous (R ∩ A) B :=
  fun hnv => WellPosedWitnessed.not_wellPosedInconsistent hnv.1 hi

/-- Every formal disproof of `R ⊢ C` automatically certifies `WellPosedWitnessed R`. -/
theorem WellPosedSequentDisproved.wellPosedWitnessed {R : Region X Y O Θ U T D}
    {C : Setup X Y O Θ U T D → Prop} (hd : WellPosedSequentDisproved R C) :
    WellPosedWitnessed R := by
  obtain ⟨s, hs, hwp, _⟩ := hd
  exact ⟨s, hs, hwp⟩

/-- Upward refutation propagation: a countermodel on `R₁ ⊆ R₂` disproves `C` on `R₂`. -/
theorem WellPosedSequentDisproved.mono {R₁ R₂ : Region X Y O Θ U T D}
    {C : Setup X Y O Θ U T D → Prop} (hd : WellPosedSequentDisproved R₁ C) (hsub : R₁ ⊆ R₂) :
    WellPosedSequentDisproved R₂ C := by
  obtain ⟨s, hs, hwp, hnc⟩ := hd
  exact ⟨s, hsub hs, hwp, hnc⟩

/-- A formally disproved sequent cannot be `WellPosedSequentNonVacuous`. -/
theorem WellPosedSequentDisproved.not_nonvacuous {R : Region X Y O Θ U T D}
    {C : Setup X Y O Θ U T D → Prop} (hd : WellPosedSequentDisproved R C) :
    ¬ WellPosedSequentNonVacuous R C := by
  intro hnv
  obtain ⟨s, hs, hwp, hnc⟩ := hd
  exact hnc (hnv.2 s hs hwp)

end Calculus

/-! ## 2. Canonical `Bool` Building Blocks & Batch Setups -/

section BoolSetups

/-- Canonical well-posed deterministic discrete algorithm on `Bool`: starts at `false`, preserves
state via Dirac transitions, and reads out parameters via `id`. -/
def stdBoolDiscreteAlgorithm (D : Type*) :
    Objects.Optimizer.DiscreteAlgorithm D Bool Bool where
  init := Measure.dirac false
  step := fun _ _ u => Measure.dirac u
  params := id

/-- Unified `Algorithm ℕ D Bool Bool` obtained from `stdBoolDiscreteAlgorithm`. -/
def stdBoolAlgorithm (D : Type*) : Objects.Optimizer.Algorithm ℕ D Bool Bool :=
  (stdBoolDiscreteAlgorithm D).toAlgorithm

theorem stdBoolAlgorithm_stateLaw (D : Type*) (d : D) (t : ℕ) :
    (stdBoolAlgorithm D).stateLaw d t = Measure.dirac false := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change ((stdBoolAlgorithm D).stateLaw d t).bind (fun u => Measure.dirac u) = Measure.dirac false
    rw [ih, Measure.dirac_bind Measure.measurable_dirac]

theorem stdBoolAlgorithm_paramLaw (D : Type*) (d : D) (t : ℕ) :
    (stdBoolAlgorithm D).paramLaw d t = Measure.dirac false := by
  unfold Objects.Optimizer.Algorithm.paramLaw
  rw [stdBoolAlgorithm_stateLaw]
  change (Measure.dirac false).map id = Measure.dirac false
  exact Measure.map_id

theorem stdBoolAlgorithm_prob_stateLaw (D : Type*) (d : D) (t : ℕ) :
    IsProbabilityMeasure ((stdBoolAlgorithm D).stateLaw d t) := by
  rw [stdBoolAlgorithm_stateLaw]
  infer_instance

theorem stdBoolAlgorithm_meas_stateLaw (D : Type*) [MeasurableSpace D] (t : ℕ) :
    Measurable (fun d : D => (stdBoolAlgorithm D).stateLaw d t) := by
  have heq : (fun d : D => (stdBoolAlgorithm D).stateLaw d t) = fun _ => Measure.dirac false :=
    funext fun d => stdBoolAlgorithm_stateLaw D d t
  rw [heq]
  exact measurable_const

/-- Nontrivial two-predictor Boolean architecture: `true ↦ id`, `false ↦ (!·)`. -/
def stdBoolModel (θ x : Bool) : Bool :=
  if θ then x else !x

/-- Standard `EReal`-valued `0-1` loss on `Bool` (matching `Learner.Objective.ZeroOne`). -/
def stdBoolZeroOneLoss (o y : Bool) : EReal :=
  ((if o = y then (0 : ℝ) else 1 : ℝ) : EReal)

/-- Canonical well-posed Boolean batch setup: uniform population, identity deterministic task,
IID sampling of size `n`, nontrivial two-predictor model, and `0-1` loss. -/
def stdUniformIIDSetup (n : ℕ) : BatchSetup Bool Bool Bool Bool Bool n where
  world :=
    { population := uniformOn (Set.univ : Set Bool)
      task := Kernel.deterministic id measurable_id }
  sampling := StatLean.StatisticalLearning.sampleLaw
    ((uniformOn (Set.univ : Set Bool)) ⊗ₘ Kernel.deterministic id measurable_id) n
  model := stdBoolModel
  algorithm := stdBoolAlgorithm (Fin n → Bool × Bool)
  loss := stdBoolZeroOneLoss

theorem stdUniformIIDSetup_wellPosed (n : ℕ) : (stdUniformIIDSetup n).WellPosed := by
  have hlawProb : IsProbabilityMeasure
      ((uniformOn (Set.univ : Set Bool)) ⊗ₘ Kernel.deterministic id measurable_id) :=
    inferInstance
  refine
    { prob_population := by dsimp [stdUniformIIDSetup]; infer_instance
      markov_task := by dsimp [stdUniformIIDSetup]; infer_instance
      prob_sampling := by dsimp [stdUniformIIDSetup]; infer_instance
      prob_init := by dsimp [stdUniformIIDSetup, stdBoolAlgorithm, stdBoolDiscreteAlgorithm]; infer_instance
      prob_stateLaw := fun d t => stdBoolAlgorithm_prob_stateLaw _ d t
      meas_stateLaw := fun t => stdBoolAlgorithm_meas_stateLaw _ t
      meas_params := measurable_id
      nonempty_params := ⟨true⟩
      meas_pointLoss := measurable_of_countable _
      loss_ne_bot := fun _ _ => EReal.coe_ne_bot _ }

theorem stdUniformIIDSetup_uniform (n : ℕ) :
    Population.Uniform (stdUniformIIDSetup n).world.population := rfl

theorem stdUniformIIDSetup_deterministic (n : ℕ) :
    Task.Deterministic (stdUniformIIDSetup n).world.task id :=
  fun x => Kernel.deterministic_apply measurable_id x

theorem stdUniformIIDSetup_iid (n : ℕ) :
    Sampling.IID (stdUniformIIDSetup n).world.dataLaw (stdUniformIIDSetup n).sampling := rfl

theorem stdUniformIIDSetup_zeroOne (n : ℕ) :
    OpenTheory.Assumptions.Learner.Objective.ZeroOne (stdUniformIIDSetup n).loss := rfl

theorem stdUniformIIDSetup_bounded01 (n : ℕ) :
    OpenTheory.Assumptions.Learner.Objective.Bounded01 (stdUniformIIDSetup n).loss :=
  (stdUniformIIDSetup_zeroOne n).bounded01

theorem stdUniformIIDSetup_finiteClass (n : ℕ) :
    OpenTheory.Assumptions.Learner.Architecture.FiniteClass (stdUniformIIDSetup n).model :=
  Finite.of_fintype Bool

theorem stdUniformIIDSetup_zeroLossRealizable (n : ℕ) :
    OpenTheory.Assumptions.Joint.ZeroLossRealizable (stdUniformIIDSetup n) := by
  refine ⟨true, ?_⟩
  change ennRisk (stdUniformIIDSetup n) true = 0
  unfold ennRisk pointLossENN pointLoss dataLaw World.dataLaw
  dsimp only [stdUniformIIDSetup]
  rw [Measure.lintegral_compProd (measurable_of_countable _)]
  trans (∫⁻ _ : Bool, (0 : ℝ≥0∞) ∂(uniformOn (Set.univ : Set Bool)))
  · congr 1
    funext a
    rw [Kernel.deterministic_apply measurable_id a, lintegral_dirac' _ (measurable_of_countable _)]
    simp [stdBoolModel, stdBoolZeroOneLoss]
  · simp

theorem stdUniformIIDSetup_realizable (n : ℕ) :
    OpenTheory.Assumptions.Joint.Realizable (stdUniformIIDSetup n) :=
  (stdUniformIIDSetup_zeroLossRealizable n).realizable (fun _ => measurable_of_countable _)

/-- `stdBoolAlgorithm` is `0`-replace-one pure DP (its output law is independent of the dataset). -/
theorem stdUniformIIDSetup_replaceOnePureDP (n t : ℕ) :
    OpenTheory.Assumptions.Joint.ReplaceOnePureDP
      (fun d => (stdUniformIIDSetup n).algorithm.paramLaw d t) 0 := by
  intro d₁ d₂ _ E _
  change (stdBoolAlgorithm (Fin n → Bool × Bool)).paramLaw d₁ t E ≤
    ENNReal.ofReal (Real.exp 0) * (stdBoolAlgorithm (Fin n → Bool × Bool)).paramLaw d₂ t E
  rw [stdBoolAlgorithm_paramLaw, stdBoolAlgorithm_paramLaw, Real.exp_zero, ENNReal.ofReal_one,
    one_mul]

/-- Canonical well-posed Boolean batch setup with without-replacement sampling of size `n`
(well-posed whenever `1 ≤ n ≤ Fintype.card Bool = 2`). -/
def stdWithoutReplacementSetup (n : ℕ) : BatchSetup Bool Bool Bool Bool Bool n where
  world :=
    { population := uniformOn (Set.univ : Set Bool)
      task := Kernel.deterministic id measurable_id }
  sampling := (uniformOn {x : Fin n → Bool | Function.Injective x}).bind
    (Sampling.labelled (Kernel.deterministic id measurable_id))
  model := stdBoolModel
  algorithm := stdBoolAlgorithm (Fin n → Bool × Bool)
  loss := stdBoolZeroOneLoss

theorem stdWithoutReplacementSetup_guarded {n : ℕ} (hn : 1 ≤ n) (hle : n ≤ Fintype.card Bool) :
    Sampling.GuardedWithoutReplacement (Kernel.deterministic (id : Bool → Bool) measurable_id)
      (stdWithoutReplacementSetup n).sampling :=
  ⟨rfl, hn, hle⟩

theorem stdWithoutReplacementSetup_wellPosed {n : ℕ} (hn : 1 ≤ n) (hle : n ≤ Fintype.card Bool) :
    (stdWithoutReplacementSetup n).WellPosed := by
  have hprobS : IsProbabilityMeasure (stdWithoutReplacementSetup n).sampling :=
    (stdWithoutReplacementSetup_guarded hn hle).isProbabilityMeasure
  refine
    { prob_population := by dsimp [stdWithoutReplacementSetup]; infer_instance
      markov_task := by dsimp [stdWithoutReplacementSetup]; infer_instance
      prob_sampling := hprobS
      prob_init := by dsimp [stdWithoutReplacementSetup, stdBoolAlgorithm, stdBoolDiscreteAlgorithm]; infer_instance
      prob_stateLaw := fun d t => stdBoolAlgorithm_prob_stateLaw _ d t
      meas_stateLaw := fun t => stdBoolAlgorithm_meas_stateLaw _ t
      meas_params := measurable_id
      nonempty_params := ⟨true⟩
      meas_pointLoss := measurable_of_countable _
      loss_ne_bot := fun _ _ => EReal.coe_ne_bot _ }

/-! ### Indistinguishable, Non-Identifiable, Noisy, Shifted & Unbounded Countermodel Carriers -/

/-- Shifted setting 1: uniform evaluation population, constant-`false` task, and training sampling
concentrated on input `false`. -/
def indistSetupConst (n : ℕ) : BatchSetup Bool Bool Bool Bool Bool n where
  world :=
    { population := uniformOn (Set.univ : Set Bool)
      task := Kernel.deterministic (fun _ : Bool => false) measurable_const }
  sampling := StatLean.StatisticalLearning.sampleLaw
    ((Measure.dirac false) ⊗ₘ Kernel.deterministic (fun _ : Bool => false) measurable_const) n
  model := stdBoolModel
  algorithm := stdBoolAlgorithm (Fin n → Bool × Bool)
  loss := stdBoolZeroOneLoss

/-- Shifted setting 2: uniform evaluation population, identity task, and training sampling
concentrated on input `false` (where `id false = false`). -/
def indistSetupId (n : ℕ) : BatchSetup Bool Bool Bool Bool Bool n where
  world :=
    { population := uniformOn (Set.univ : Set Bool)
      task := Kernel.deterministic id measurable_id }
  sampling := StatLean.StatisticalLearning.sampleLaw
    ((Measure.dirac false) ⊗ₘ Kernel.deterministic id measurable_id) n
  model := stdBoolModel
  algorithm := stdBoolAlgorithm (Fin n → Bool × Bool)
  loss := stdBoolZeroOneLoss

theorem indistSetupConst_wellPosed (n : ℕ) : (indistSetupConst n).WellPosed := by
  have hprobD : IsProbabilityMeasure
      ((Measure.dirac false) ⊗ₘ Kernel.deterministic (fun _ : Bool => false) measurable_const) :=
    inferInstance
  refine
    { prob_population := by dsimp [indistSetupConst]; infer_instance
      markov_task := by dsimp [indistSetupConst]; infer_instance
      prob_sampling := by dsimp [indistSetupConst]; infer_instance
      prob_init := by dsimp [indistSetupConst, stdBoolAlgorithm, stdBoolDiscreteAlgorithm]; infer_instance
      prob_stateLaw := fun d t => stdBoolAlgorithm_prob_stateLaw _ d t
      meas_stateLaw := fun t => stdBoolAlgorithm_meas_stateLaw _ t
      meas_params := measurable_id
      nonempty_params := ⟨true⟩
      meas_pointLoss := measurable_of_countable _
      loss_ne_bot := fun _ _ => EReal.coe_ne_bot _ }

theorem indistSetupId_wellPosed (n : ℕ) : (indistSetupId n).WellPosed := by
  have hprobD : IsProbabilityMeasure
      ((Measure.dirac false) ⊗ₘ Kernel.deterministic id measurable_id) :=
    inferInstance
  refine
    { prob_population := by dsimp [indistSetupId]; infer_instance
      markov_task := by dsimp [indistSetupId]; infer_instance
      prob_sampling := by dsimp [indistSetupId]; infer_instance
      prob_init := by dsimp [indistSetupId, stdBoolAlgorithm, stdBoolDiscreteAlgorithm]; infer_instance
      prob_stateLaw := fun d t => stdBoolAlgorithm_prob_stateLaw _ d t
      meas_stateLaw := fun t => stdBoolAlgorithm_meas_stateLaw _ t
      meas_params := measurable_id
      nonempty_params := ⟨true⟩
      meas_pointLoss := measurable_of_countable _
      loss_ne_bot := fun _ _ => EReal.coe_ne_bot _ }

theorem indistSetup_sampling_eq (n : ℕ) :
    (indistSetupConst n).sampling = (indistSetupId n).sampling := by
  have hdata :
      ((Measure.dirac false) ⊗ₘ Kernel.deterministic (fun _ : Bool => false) measurable_const) =
      ((Measure.dirac false) ⊗ₘ Kernel.deterministic id measurable_id) := by
    apply Measure.compProd_congr
    rw [Filter.EventuallyEq, ae_dirac_iff]
    · simp [Kernel.deterministic_apply]
    · exact MeasurableSet.of_discrete
  show StatLean.StatisticalLearning.sampleLaw _ n = StatLean.StatisticalLearning.sampleLaw _ n
  rw [hdata]

theorem indistSetup_task_ne (n : ℕ) :
    (indistSetupConst n).world.task ≠ (indistSetupId n).world.task := by
  intro heq
  have htrue := congrArg (fun κ : Kernel Bool Bool => κ true {true}) heq
  simp [indistSetupConst, indistSetupId, Kernel.deterministic_apply] at htrue

/-- Well-posed IID setup with Dirac population on `false` and constant-`false` task. -/
def diracPopConstSetup (n : ℕ) : BatchSetup Bool Bool Bool Bool Bool n where
  world :=
    { population := Measure.dirac false
      task := Kernel.deterministic (fun _ : Bool => false) measurable_const }
  sampling := StatLean.StatisticalLearning.sampleLaw
    ((Measure.dirac false) ⊗ₘ Kernel.deterministic (fun _ : Bool => false) measurable_const) n
  model := stdBoolModel
  algorithm := stdBoolAlgorithm (Fin n → Bool × Bool)
  loss := stdBoolZeroOneLoss

/-- Well-posed IID setup with Dirac population on `false` and identity task (`sampling` coincides
with `diracPopConstSetup n`, while `world.task` differs at `true`). -/
def diracPopIdSetup (n : ℕ) : BatchSetup Bool Bool Bool Bool Bool n where
  world :=
    { population := Measure.dirac false
      task := Kernel.deterministic id measurable_id }
  sampling := StatLean.StatisticalLearning.sampleLaw
    ((Measure.dirac false) ⊗ₘ Kernel.deterministic id measurable_id) n
  model := stdBoolModel
  algorithm := stdBoolAlgorithm (Fin n → Bool × Bool)
  loss := stdBoolZeroOneLoss

theorem diracPopConstSetup_wellPosed (n : ℕ) : (diracPopConstSetup n).WellPosed := by
  have hprobD : IsProbabilityMeasure
      ((Measure.dirac false) ⊗ₘ Kernel.deterministic (fun _ : Bool => false) measurable_const) :=
    inferInstance
  refine
    { prob_population := by dsimp [diracPopConstSetup]; infer_instance
      markov_task := by dsimp [diracPopConstSetup]; infer_instance
      prob_sampling := by dsimp [diracPopConstSetup]; infer_instance
      prob_init := by dsimp [diracPopConstSetup, stdBoolAlgorithm, stdBoolDiscreteAlgorithm]; infer_instance
      prob_stateLaw := fun d t => stdBoolAlgorithm_prob_stateLaw _ d t
      meas_stateLaw := fun t => stdBoolAlgorithm_meas_stateLaw _ t
      meas_params := measurable_id
      nonempty_params := ⟨true⟩
      meas_pointLoss := measurable_of_countable _
      loss_ne_bot := fun _ _ => EReal.coe_ne_bot _ }

theorem diracPopIdSetup_wellPosed (n : ℕ) : (diracPopIdSetup n).WellPosed := by
  have hprobD : IsProbabilityMeasure
      ((Measure.dirac false) ⊗ₘ Kernel.deterministic id measurable_id) :=
    inferInstance
  refine
    { prob_population := by dsimp [diracPopIdSetup]; infer_instance
      markov_task := by dsimp [diracPopIdSetup]; infer_instance
      prob_sampling := by dsimp [diracPopIdSetup]; infer_instance
      prob_init := by dsimp [diracPopIdSetup, stdBoolAlgorithm, stdBoolDiscreteAlgorithm]; infer_instance
      prob_stateLaw := fun d t => stdBoolAlgorithm_prob_stateLaw _ d t
      meas_stateLaw := fun t => stdBoolAlgorithm_meas_stateLaw _ t
      meas_params := measurable_id
      nonempty_params := ⟨true⟩
      meas_pointLoss := measurable_of_countable _
      loss_ne_bot := fun _ _ => EReal.coe_ne_bot _ }

theorem diracPopSetup_sampling_eq (n : ℕ) :
    (diracPopConstSetup n).sampling = (diracPopIdSetup n).sampling :=
  indistSetup_sampling_eq n

theorem diracPopSetup_task_ne (n : ℕ) :
    (diracPopConstSetup n).world.task ≠ (diracPopIdSetup n).world.task :=
  indistSetup_task_ne n

/-- Well-posed uniform `Bool` IID `0-1` setup with pure fair-coin label noise. -/
def fairCoinNoisySetup (n : ℕ) : BatchSetup Bool Bool Bool Bool Bool n where
  world :=
    { population := uniformOn (Set.univ : Set Bool)
      task := Kernel.const Bool (uniformOn (Set.univ : Set Bool)) }
  sampling := StatLean.StatisticalLearning.sampleLaw
    ((uniformOn (Set.univ : Set Bool)) ⊗ₘ
      Kernel.const Bool (uniformOn (Set.univ : Set Bool))) n
  model := stdBoolModel
  algorithm := stdBoolAlgorithm (Fin n → Bool × Bool)
  loss := stdBoolZeroOneLoss

theorem fairCoinNoisySetup_wellPosed (n : ℕ) : (fairCoinNoisySetup n).WellPosed := by
  have hprobD : IsProbabilityMeasure
      ((uniformOn (Set.univ : Set Bool)) ⊗ₘ
        Kernel.const Bool (uniformOn (Set.univ : Set Bool))) :=
    inferInstance
  refine
    { prob_population := by dsimp [fairCoinNoisySetup]; infer_instance
      markov_task := by dsimp [fairCoinNoisySetup]; infer_instance
      prob_sampling := by dsimp [fairCoinNoisySetup]; infer_instance
      prob_init := by dsimp [fairCoinNoisySetup, stdBoolAlgorithm, stdBoolDiscreteAlgorithm]; infer_instance
      prob_stateLaw := fun d t => stdBoolAlgorithm_prob_stateLaw _ d t
      meas_stateLaw := fun t => stdBoolAlgorithm_meas_stateLaw _ t
      meas_params := measurable_id
      nonempty_params := ⟨true⟩
      meas_pointLoss := measurable_of_countable _
      loss_ne_bot := fun _ _ => EReal.coe_ne_bot _ }

/-- Well-posed bounded-`0-1` finite-class setup with adversarial/shifted sampling. -/
def shiftedAdversarialSetup (n : ℕ) : BatchSetup Bool Bool Bool Bool Bool n where
  world :=
    { population := Measure.dirac true
      task := Kernel.deterministic (fun _ : Bool => true) measurable_const }
  sampling := Measure.dirac (fun _ : Fin n => (false, false))
  model := fun _ _ => false
  algorithm := stdBoolAlgorithm (Fin n → Bool × Bool)
  loss := stdBoolZeroOneLoss

theorem shiftedAdversarialSetup_wellPosed (n : ℕ) : (shiftedAdversarialSetup n).WellPosed :=
  { prob_population := by dsimp [shiftedAdversarialSetup]; infer_instance
    markov_task := by dsimp [shiftedAdversarialSetup]; infer_instance
    prob_sampling := by dsimp [shiftedAdversarialSetup]; infer_instance
    prob_init := by dsimp [shiftedAdversarialSetup, stdBoolAlgorithm, stdBoolDiscreteAlgorithm]; infer_instance
    prob_stateLaw := fun d t => stdBoolAlgorithm_prob_stateLaw _ d t
    meas_stateLaw := fun t => stdBoolAlgorithm_meas_stateLaw _ t
    meas_params := measurable_id
    nonempty_params := ⟨true⟩
    meas_pointLoss := measurable_of_countable _
    loss_ne_bot := fun _ _ => EReal.coe_ne_bot _ }

/-- Well-posed IID finite-class setup with an unbounded (`[0, 10]`) loss. -/
def unboundedLossSetup : BatchSetup Bool Bool Bool Bool Bool 1 where
  world :=
    { population := uniformOn (Set.univ : Set Bool)
      task := Kernel.deterministic id measurable_id }
  sampling := StatLean.StatisticalLearning.sampleLaw
    ((uniformOn (Set.univ : Set Bool)) ⊗ₘ Kernel.deterministic id measurable_id) 1
  model := stdBoolModel
  algorithm := stdBoolAlgorithm (Fin 1 → Bool × Bool)
  loss := fun _ y => ((if y then (10 : ℝ) else 0 : ℝ) : EReal)

theorem unboundedLossSetup_wellPosed : unboundedLossSetup.WellPosed := by
  have hprobD : IsProbabilityMeasure
      ((uniformOn (Set.univ : Set Bool)) ⊗ₘ Kernel.deterministic id measurable_id) :=
    inferInstance
  refine
    { prob_population := by dsimp [unboundedLossSetup]; infer_instance
      markov_task := by dsimp [unboundedLossSetup]; infer_instance
      prob_sampling := by dsimp [unboundedLossSetup]; infer_instance
      prob_init := by dsimp [unboundedLossSetup, stdBoolAlgorithm, stdBoolDiscreteAlgorithm]; infer_instance
      prob_stateLaw := fun d t => stdBoolAlgorithm_prob_stateLaw _ d t
      meas_stateLaw := fun t => stdBoolAlgorithm_meas_stateLaw _ t
      meas_params := measurable_id
      nonempty_params := ⟨true⟩
      meas_pointLoss := measurable_of_countable _
      loss_ne_bot := fun _ _ => EReal.coe_ne_bot _ }

/-- Unfenced infinite-measure setup (`Measure.count` on `ℕ`, constant-`1` loss) contrasting
Mathlib's Bochner zero-junk `realRisk = 0` against honest `ennRisk = ⊤`. -/
def infiniteMeasureJunkSetup : BatchSetup ℕ Bool Bool Unit Unit 0 where
  world :=
    { population := Measure.count
      task := Kernel.deterministic (fun _ : ℕ => false) measurable_const }
  sampling := Measure.dirac (fun i : Fin 0 => i.elim0)
  model := fun _ _ => false
  algorithm :=
    { init := Measure.dirac ()
      stateLaw := fun _ _ => Measure.dirac ()
      stateLaw_zero := fun _ => rfl
      params := id }
  loss := fun _ _ => (1 : EReal)

/-- Under `Measure.count` on `ℕ` with identically-`1` `Bounded01` loss, Bochner `realRisk` returns
junk `0` (non-integrability), whereas `ennRisk` honestly evaluates to `⊤`. -/
theorem bochner_zero_junk_vs_ennRisk_top :
    OpenTheory.Assumptions.Learner.Objective.Bounded01 infiniteMeasureJunkSetup.loss ∧
    realRisk infiniteMeasureJunkSetup () = 0 ∧
    ennRisk infiniteMeasureJunkSetup () = ⊤ := by
  have hlaw_univ : (dataLaw infiniteMeasureJunkSetup) Set.univ = ⊤ := by
    unfold dataLaw World.dataLaw infiniteMeasureJunkSetup
    rw [Measure.compProd_apply MeasurableSet.univ]
    have hsec : ∀ x : ℕ,
        Kernel.deterministic (fun _ : ℕ => false) measurable_const x
          (Prod.mk x ⁻¹' (Set.univ : Set (ℕ × Bool))) = 1 := fun x => by
      rw [Set.preimage_univ, Kernel.deterministic_apply measurable_const x,
        Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_of_mem (Set.mem_univ _)]
      rfl
    simp_rw [hsec]
    rw [lintegral_const, one_mul]
    exact Measure.count_apply_infinite Set.infinite_univ
  refine ⟨fun _ _ => by dsimp [infiniteMeasureJunkSetup]; exact ⟨zero_le_one, le_rfl⟩, ?_, ?_⟩
  · unfold realRisk StatLean.StatisticalLearning.risk pointLossReal pointLoss
    change ∫ _ : ℕ × Bool, (1 : ℝ) ∂(dataLaw infiniteMeasureJunkSetup) = 0
    rw [integral_const, Measure.real, hlaw_univ, ENNReal.toReal_top, zero_smul]
  · unfold ennRisk pointLossENN pointLoss
    have hpt : (fun z : ℕ × Bool =>
        (infiniteMeasureJunkSetup.loss (infiniteMeasureJunkSetup.model () z.1) z.2).toENNReal) =
        fun _ => (1 : ℝ≥0∞) := by
      funext z
      dsimp only [infiniteMeasureJunkSetup]
      rw [← EReal.coe_ennreal_one]
      exact EReal.toENNReal_coe
    rw [hpt, lintegral_const, one_mul, hlaw_univ]

end BoolSetups

/-! ## 3. Core General DL Setup Witnesses (Smooth/PL, Fixed-Design, Flow, Stream, Coupled, DRO, Interactive, Generative) -/

section CoreDLSetups

/-- Canonical well-posed 1D linear regression setup on `ℝ` (`x = 1`, `y = x`, `f_θ(x) = θ * x`,
squared loss) with nontrivial quadratic population risk `realRisk θ = (θ - 1)²`. -/
def stdSmoothLinearSetup (n : ℕ) : BatchSetup ℝ ℝ ℝ ℝ ℝ n where
  world :=
    { population := Measure.dirac (1 : ℝ)
      task := Kernel.deterministic id measurable_id }
  sampling := StatLean.StatisticalLearning.sampleLaw
    ((Measure.dirac (1 : ℝ)) ⊗ₘ Kernel.deterministic id measurable_id) n
  model := fun θ x => θ * x
  algorithm :=
    { init := Measure.dirac (0 : ℝ)
      stateLaw := fun _ _ => Measure.dirac (0 : ℝ)
      stateLaw_zero := fun _ => rfl
      params := id }
  loss := fun o y => (((o - y) ^ 2 : ℝ) : EReal)

theorem stdSmoothLinearSetup_wellPosed (n : ℕ) : (stdSmoothLinearSetup n).WellPosed := by
  have hprobD : IsProbabilityMeasure
      ((Measure.dirac (1 : ℝ)) ⊗ₘ Kernel.deterministic id measurable_id) :=
    inferInstance
  refine
    { prob_population := by dsimp [stdSmoothLinearSetup]; infer_instance
      markov_task := by dsimp [stdSmoothLinearSetup]; infer_instance
      prob_sampling := by dsimp [stdSmoothLinearSetup]; infer_instance
      prob_init := by dsimp [stdSmoothLinearSetup]; infer_instance
      prob_stateLaw := fun _ _ => by dsimp [stdSmoothLinearSetup]; infer_instance
      meas_stateLaw := fun _ => measurable_const
      meas_params := measurable_id
      nonempty_params := ⟨0⟩
      meas_pointLoss := by
        dsimp [stdSmoothLinearSetup]
        refine continuous_coe_real_ereal.measurable.comp ?_
        have h1 : Measurable (fun p : ℝ × (ℝ × ℝ) => p.1 * p.2.1 - p.2.2) :=
          (measurable_fst.mul (measurable_fst.comp measurable_snd)).sub
            (measurable_snd.comp measurable_snd)
        exact h1.pow_const 2
      loss_ne_bot := fun o y => EReal.coe_ne_bot ((o - y) ^ 2) }

/-- Exact quadratic population risk of `stdSmoothLinearSetup n`: `realRisk θ = (θ - 1)²`. -/
theorem stdSmoothLinearSetup_realRisk (n : ℕ) (θ : ℝ) :
    realRisk (stdSmoothLinearSetup n) θ = (θ - 1) ^ 2 := by
  unfold realRisk StatLean.StatisticalLearning.risk pointLossReal pointLoss dataLaw
    World.dataLaw stdSmoothLinearSetup
  have hlaw : ((Measure.dirac (1 : ℝ)) ⊗ₘ Kernel.deterministic id measurable_id) =
      Measure.dirac ((1 : ℝ), (1 : ℝ)) := by
    ext s hs
    rw [Measure.compProd_apply hs, lintegral_dirac' _ (Kernel.measurable_kernel_prodMk_left hs),
      Kernel.deterministic_apply measurable_id 1,
      Measure.dirac_apply' _ (hs.preimage measurable_prodMk_left),
      Measure.dirac_apply' _ hs]
    rfl
  rw [hlaw, integral_dirac]
  simp only [mul_one, EReal.toReal_coe]

theorem stdSmoothLinearSetup_popLossConvex (n : ℕ) :
    OpenTheory.Assumptions.Joint.PopLossConvex (stdSmoothLinearSetup n) := by
  have hfn : realRisk (stdSmoothLinearSetup n) = fun θ : ℝ => (θ - 1) ^ 2 :=
    funext (stdSmoothLinearSetup_realRisk n)
  unfold OpenTheory.Assumptions.Joint.PopLossConvex
  rw [hfn]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have hnonneg : (0 : ℝ) ≤ a * b * (x - y) ^ 2 := by positivity
  have hid : (a + b) * (a * (x - 1) ^ 2 + b * (y - 1) ^ 2) - (a * x + b * y - (a + b)) ^ 2 =
      a * b * (x - y) ^ 2 := by ring
  rw [hab, one_mul] at hid
  simp only [smul_eq_mul]
  linarith

theorem stdSmoothLinearSetup_popLossSmooth (n : ℕ) :
    OpenTheory.Assumptions.Joint.PopLossSmooth 2 (stdSmoothLinearSetup n) := by
  have hfn : OpenTheory.Assumptions.Learner.Objective.objReal
      (OpenTheory.Assumptions.Joint.popObj (stdSmoothLinearSetup n)) =
      fun θ : ℝ => (θ - 1) ^ 2 := by
    funext θ
    rw [OpenTheory.Assumptions.Joint.objReal_popObj, stdSmoothLinearSetup_realRisk]
  have hderiv : ∀ θ : ℝ, HasDerivAt (fun x : ℝ => (x - 1) ^ 2) (2 * (θ - 1)) θ := fun θ => by
    have hcomp := (hasDerivAt_pow 2 (θ - 1)).comp θ ((hasDerivAt_id θ).sub_const 1)
    simpa [Function.comp_def] using hcomp
  have hgrad : gradient (fun x : ℝ => (x - 1) ^ 2) = fun θ : ℝ => 2 * (θ - 1) := by
    funext θ
    have hd := (hderiv θ).hasGradientAt
    exact hd.gradient
  refine ⟨fun θ => ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩, ?_, ?_⟩
  · rw [hfn]
    exact fun θ => (hderiv θ).differentiableAt
  · rw [hfn, hgrad]
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, Real.dist_eq]
    have hsub : 2 * (x - 1) - 2 * (y - 1) = 2 * (x - y) := by ring
    rw [hsub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num

theorem stdSmoothLinearSetup_popLossPL (n : ℕ) :
    OpenTheory.Assumptions.Joint.PopLossPL 2 (stdSmoothLinearSetup n) := by
  have hfn : OpenTheory.Assumptions.Learner.Objective.objReal
      (OpenTheory.Assumptions.Joint.popObj (stdSmoothLinearSetup n)) =
      fun θ : ℝ => (θ - 1) ^ 2 := by
    funext θ
    rw [OpenTheory.Assumptions.Joint.objReal_popObj, stdSmoothLinearSetup_realRisk]
  have hderiv : ∀ θ : ℝ, HasDerivAt (fun x : ℝ => (x - 1) ^ 2) (2 * (θ - 1)) θ := fun θ => by
    have hcomp := (hasDerivAt_pow 2 (θ - 1)).comp θ ((hasDerivAt_id θ).sub_const 1)
    simpa [Function.comp_def] using hcomp
  have hgrad : gradient (fun x : ℝ => (x - 1) ^ 2) = fun θ : ℝ => 2 * (θ - 1) := by
    funext θ
    exact (hderiv θ).hasGradientAt.gradient
  have hbdd : BddBelow (Set.range (fun θ : ℝ => (θ - 1) ^ 2)) :=
    ⟨0, by rintro _ ⟨θ, rfl⟩; positivity⟩
  have hinf : sInf (Set.range (fun θ : ℝ => (θ - 1) ^ 2)) = 0 := by
    refine le_antisymm ?_ (le_csInf ⟨0, ⟨1, by norm_num⟩⟩ (by rintro _ ⟨θ, rfl⟩; positivity))
    exact csInf_le hbdd ⟨1, by norm_num⟩
  refine ⟨fun θ => ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩, ?_, ?_, ?_⟩
  · rw [hfn]
    exact fun θ => (hderiv θ).differentiableAt
  · rw [hfn]
    exact hbdd
  · intro θ
    rw [hfn, hgrad, hinf, sub_zero, Real.norm_eq_abs, sq_abs]
    linarith

theorem stdSmoothLinearSetup_zeroLossRealizable (n : ℕ) :
    OpenTheory.Assumptions.Joint.ZeroLossRealizable (stdSmoothLinearSetup n) := by
  refine ⟨1, ?_⟩
  change ennRisk (stdSmoothLinearSetup n) 1 = 0
  have hnn : ∀ z : ℝ × ℝ, 0 ≤ pointLoss (stdSmoothLinearSetup n) 1 z := fun z => by
    dsimp [pointLoss, stdSmoothLinearSetup]
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
    positivity
  have hfin : ∀ z : ℝ × ℝ, pointLoss (stdSmoothLinearSetup n) 1 z ≠ ⊤ := fun z =>
    EReal.coe_ne_top _
  have hint : Integrable (pointLossReal (stdSmoothLinearSetup n) 1)
      (dataLaw (stdSmoothLinearSetup n)) := by
    have hlaw : dataLaw (stdSmoothLinearSetup n) = Measure.dirac ((1 : ℝ), (1 : ℝ)) := by
      unfold dataLaw World.dataLaw stdSmoothLinearSetup
      ext s hs
      rw [Measure.compProd_apply hs, lintegral_dirac' _ (Kernel.measurable_kernel_prodMk_left hs),
        Kernel.deterministic_apply measurable_id 1,
        Measure.dirac_apply' _ (hs.preimage measurable_prodMk_left),
        Measure.dirac_apply' _ hs]
      rfl
    rw [hlaw]
    exact integrable_dirac (by simp)
  rw [ennRisk_eq_ofReal_realRisk _ 1 hnn hfin hint, stdSmoothLinearSetup_realRisk]
  norm_num

/-- Canonical well-posed fixed-design Boolean setup for any design vector `x : Fin n → Bool`. -/
def stdFixedDesignSetup (n : ℕ) (x : Fin n → Bool) : BatchSetup Bool Bool Bool Bool Bool n where
  world :=
    { population := uniformOn (Set.univ : Set Bool)
      task := Kernel.deterministic id measurable_id }
  sampling := Sampling.labelled (Kernel.deterministic id measurable_id) x
  model := stdBoolModel
  algorithm := stdBoolAlgorithm (Fin n → Bool × Bool)
  loss := stdBoolZeroOneLoss

theorem stdFixedDesignSetup_wellPosed (n : ℕ) (x : Fin n → Bool) :
    (stdFixedDesignSetup n x).WellPosed := by
  have hprobS : IsProbabilityMeasure (Sampling.labelled (Kernel.deterministic id measurable_id) x) := by
    unfold Sampling.labelled
    have : ∀ i : Fin n, IsProbabilityMeasure
        ((Kernel.deterministic id measurable_id (x i)).map (Prod.mk (x i))) := fun i =>
      (Measure.isProbabilityMeasure_map_iff measurable_prodMk_left.aemeasurable).mpr inferInstance
    infer_instance
  refine
    { prob_population := by dsimp [stdFixedDesignSetup]; infer_instance
      markov_task := by dsimp [stdFixedDesignSetup]; infer_instance
      prob_sampling := hprobS
      prob_init := by dsimp [stdFixedDesignSetup, stdBoolAlgorithm, stdBoolDiscreteAlgorithm]; infer_instance
      prob_stateLaw := fun d t => stdBoolAlgorithm_prob_stateLaw _ d t
      meas_stateLaw := fun t => stdBoolAlgorithm_meas_stateLaw _ t
      meas_params := measurable_id
      nonempty_params := ⟨true⟩
      meas_pointLoss := measurable_of_countable _
      loss_ne_bot := fun _ _ => EReal.coe_ne_bot _ }

/-- Canonical well-posed continuous-time exponential-decay flow algorithm on `ℝ`. -/
def stdExpDecayFlow (D : Type*) : Objects.Optimizer.FlowAlgorithm D ℝ ℝ where
  init := Measure.dirac (0 : ℝ)
  traj := fun _ t u => Real.exp (-(t : ℝ)) * (u - 1) + 1
  traj_zero := fun _ u => by simp
  params := id

/-- Canonical well-posed continuous-time `FlowSetup` on `ℝ`. -/
def stdFlowSetup (n : ℕ) : FlowSetup ℝ ℝ ℝ ℝ ℝ n where
  world := (stdSmoothLinearSetup n).world
  sampling := (stdSmoothLinearSetup n).sampling
  model := (stdSmoothLinearSetup n).model
  algorithm := (stdExpDecayFlow (Fin n → ℝ × ℝ)).toAlgorithm
  loss := (stdSmoothLinearSetup n).loss

theorem stdFlowSetup_wellPosed (n : ℕ) : (stdFlowSetup n).WellPosed := by
  have hwp := stdSmoothLinearSetup_wellPosed n
  refine
    { prob_population := hwp.prob_population
      markov_task := hwp.markov_task
      prob_sampling := hwp.prob_sampling
      prob_init := by dsimp [stdFlowSetup, stdExpDecayFlow]; infer_instance
      prob_stateLaw := fun d t => by
        have hmeas : Measurable ((stdExpDecayFlow (Fin n → ℝ × ℝ)).traj d t) := by
          dsimp [stdExpDecayFlow]
          fun_prop
        have : IsProbabilityMeasure (stdExpDecayFlow (Fin n → ℝ × ℝ)).init := by
          dsimp [stdExpDecayFlow]; infer_instance
        exact (stdExpDecayFlow (Fin n → ℝ × ℝ)).isProbabilityMeasure_stateLaw d t hmeas
      meas_stateLaw := fun t => by
        have heq : (fun d : Fin n → ℝ × ℝ => (stdFlowSetup n).algorithm.stateLaw d t) =
            fun _ => (Measure.dirac (0 : ℝ)).map (fun u : ℝ => Real.exp (-(t : ℝ)) * (u - 1) + 1) :=
          rfl
        rw [heq]
        exact measurable_const
      meas_params := measurable_id
      nonempty_params := ⟨0⟩
      meas_pointLoss := hwp.meas_pointLoss
      loss_ne_bot := hwp.loss_ne_bot }

theorem stdFlowSetup_isContinuousTime (n : ℕ) :
    OpenTheory.Assumptions.Learner.Optimizer.IsContinuousTime (stdFlowSetup n).algorithm :=
  OpenTheory.Assumptions.Learner.Optimizer.IsContinuousTime.of_flow
    (stdExpDecayFlow (Fin n → ℝ × ℝ))

/-- Canonical well-posed infinite IID `StreamSetup` on `Bool`. -/
def stdStreamSetup : StreamSetup Bool Bool Bool Bool Bool where
  world :=
    { population := uniformOn (Set.univ : Set Bool)
      task := Kernel.deterministic id measurable_id }
  sampling := Objects.Stream.iid
    ((uniformOn (Set.univ : Set Bool)) ⊗ₘ Kernel.deterministic id measurable_id)
  model := stdBoolModel
  algorithm := stdBoolAlgorithm (ℕ → Bool × Bool)
  loss := stdBoolZeroOneLoss

theorem stdStreamSetup_wellPosed : stdStreamSetup.WellPosed := by
  have hprobD : IsProbabilityMeasure
      ((uniformOn (Set.univ : Set Bool)) ⊗ₘ Kernel.deterministic id measurable_id) :=
    inferInstance
  refine
    { prob_population := by dsimp [stdStreamSetup]; infer_instance
      markov_task := by dsimp [stdStreamSetup]; infer_instance
      prob_sampling := by dsimp [stdStreamSetup]; infer_instance
      prob_init := by dsimp [stdStreamSetup, stdBoolAlgorithm, stdBoolDiscreteAlgorithm]; infer_instance
      prob_stateLaw := fun d t => stdBoolAlgorithm_prob_stateLaw _ d t
      meas_stateLaw := fun t => stdBoolAlgorithm_meas_stateLaw _ t
      meas_params := measurable_id
      nonempty_params := ⟨true⟩
      meas_pointLoss := measurable_of_countable _
      loss_ne_bot := fun _ _ => EReal.coe_ne_bot _ }

instance : IsProbabilityMeasure stdStreamSetup.world.dataLaw :=
  stdStreamSetup_wellPosed.isProbabilityMeasure_dataLaw

theorem stdStreamSetup_streamIID :
    Sampling.StreamIID stdStreamSetup.world.dataLaw stdStreamSetup.sampling := rfl

/-- Canonical well-posed symmetric `CoupledSetup` on `Bool` with replace-one neighbor relation
and `0`-uniformly-stable constant learner. -/
def stdCoupledSetup (n : ℕ) :
    CoupledSetup Bool Bool Bool Bool Bool ℕ (Fin n → Bool × Bool) Unit where
  base := stdUniformIIDSetup n
  coupledData := (stdUniformIIDSetup n).sampling.map (fun d => (d, d))
  left_marginal := by
    have hdiag : Measurable (fun d : Fin n → Bool × Bool => (d, d)) :=
      measurable_id.prodMk measurable_id
    rw [Measure.map_map measurable_fst hdiag]
    exact Measure.map_id
  neighbor := OpenTheory.Assumptions.Joint.ReplaceOneNeighbor
  noiseLaw := Measure.dirac ()
  train := fun _ _ => true

theorem stdCoupledSetup_isSymmetric (n : ℕ) : (stdCoupledSetup n).IsSymmetric := by
  refine ⟨?_, fun _ _ => ⟨OpenTheory.Assumptions.Joint.replaceOneNeighbor_symm,
    OpenTheory.Assumptions.Joint.replaceOneNeighbor_symm⟩⟩
  dsimp [stdCoupledSetup]
  have hdiag : Measurable (fun d : Fin n → Bool × Bool => (d, d)) :=
    measurable_id.prodMk measurable_id
  rw [Measure.map_map measurable_swap hdiag]
  rfl

theorem stdCoupledSetup_uniformLossStable (n : ℕ) :
    OpenTheory.Assumptions.Joint.CoupledUniformLossStable (stdCoupledSetup n) 0 := by
  intro _ _ _ _ z
  simp [stdCoupledSetup]

/-- Canonical well-posed multi-distribution / group-DRO `FamilySetup` along `Filter.top`. -/
def stdMultiDistFamily (G : Type*) (n : ℕ) : FamilySetup G :=
  FamilySetup.const (⊤ : Filter G) (stdUniformIIDSetup n)

/-- Canonical well-posed factored `InteractiveSetup` on `Bool`. -/
def stdInteractiveSetup : InteractiveSetup Bool Bool Bool where
  protocol :=
    { initMem := Measure.dirac false
      policy := fun _ => Kernel.const Bool (uniformOn (Set.univ : Set Bool))
      env := fun _ => Kernel.const Bool (uniformOn (Set.univ : Set Bool))
      memUpdate := fun _ => Kernel.const _ (Measure.dirac false) }
  reward := fun a o => if a = o then 1 else 0
  benchmarkActions := Set.univ

theorem stdInteractiveSetup_trajLaw_prob (T : ℕ) :
    IsProbabilityMeasure (stdInteractiveSetup.protocol.trajLaw T) := by
  have : IsProbabilityMeasure stdInteractiveSetup.protocol.initMem := by
    dsimp [stdInteractiveSetup]; infer_instance
  have : ∀ t, IsMarkovKernel (stdInteractiveSetup.protocol.policy t) := fun _ => by
    dsimp [stdInteractiveSetup]; infer_instance
  have : ∀ t, IsMarkovKernel (stdInteractiveSetup.protocol.env t) := fun _ => by
    dsimp [stdInteractiveSetup]; infer_instance
  have : ∀ t, IsMarkovKernel (stdInteractiveSetup.protocol.memUpdate t) := fun _ => by
    dsimp [stdInteractiveSetup]; infer_instance
  infer_instance

/-- Canonical well-posed unconditional `GenerativeSetup` on `Bool` (`X = Unit`, `World.ofLaw`). -/
def stdGenerativeSetup (n : ℕ) :
    GenerativeSetup Bool Bool Bool ℕ (Fin n → Unit × Bool) where
  world := World.ofLaw (uniformOn (Set.univ : Set Bool))
  sampling := StatLean.StatisticalLearning.sampleLaw
    (World.ofLaw (uniformOn (Set.univ : Set Bool))).dataLaw n
  model := fun _ _ => uniformOn (Set.univ : Set Bool)
  algorithm := stdBoolAlgorithm (Fin n → Unit × Bool)
  loss := fun μ y => ((Objects.Metrics.tvDist μ (Measure.dirac y)).toReal : EReal)

theorem stdGenerativeSetup_wellPosed (n : ℕ) : (stdGenerativeSetup n).WellPosed := by
  have hprobW : IsProbabilityMeasure (World.ofLaw (uniformOn (Set.univ : Set Bool))).dataLaw := by
    unfold World.ofLaw
    infer_instance
  refine
    { prob_population := by dsimp [stdGenerativeSetup, World.ofLaw]; infer_instance
      markov_task := by dsimp [stdGenerativeSetup, World.ofLaw]; infer_instance
      prob_sampling := by dsimp [stdGenerativeSetup]; infer_instance
      prob_init := by dsimp [stdGenerativeSetup, stdBoolAlgorithm, stdBoolDiscreteAlgorithm]; infer_instance
      prob_stateLaw := fun d t => stdBoolAlgorithm_prob_stateLaw _ d t
      meas_stateLaw := fun t => stdBoolAlgorithm_meas_stateLaw _ t
      meas_params := measurable_id
      nonempty_params := ⟨true⟩
      meas_pointLoss := measurable_of_countable _
      loss_ne_bot := fun _ _ => EReal.coe_ne_bot _ }

end CoreDLSetups

/-! ## 4. Canonical `WellPosedWitnessed` Region Certificates -/

section RegionWitnesses

theorem witness_wellPosed_univ (n : ℕ) :
    WellPosedWitnessed (Set.univ : BatchRegion Bool Bool Bool Bool Bool n) :=
  ⟨stdUniformIIDSetup n, trivial, stdUniformIIDSetup_wellPosed n⟩

theorem witness_iid_bounded01_finiteClass (n : ℕ) :
    WellPosedWitnessed
      ({s : BatchSetup Bool Bool Bool Bool Bool n |
        Sampling.IID s.world.dataLaw s.sampling ∧
        OpenTheory.Assumptions.Learner.Objective.Bounded01 s.loss ∧
        OpenTheory.Assumptions.Learner.Architecture.FiniteClass s.model} :
          BatchRegion Bool Bool Bool Bool Bool n) :=
  ⟨stdUniformIIDSetup n,
    ⟨stdUniformIIDSetup_iid n, stdUniformIIDSetup_bounded01 n, stdUniformIIDSetup_finiteClass n⟩,
    stdUniformIIDSetup_wellPosed n⟩

theorem witness_uniform_deterministic_zeroOne (n : ℕ) :
    WellPosedWitnessed
      ({s : BatchSetup Bool Bool Bool Bool Bool n |
        Population.Uniform s.world.population ∧
        Task.Deterministic s.world.task id ∧
        OpenTheory.Assumptions.Learner.Objective.ZeroOne s.loss} :
          BatchRegion Bool Bool Bool Bool Bool n) :=
  ⟨stdUniformIIDSetup n,
    ⟨stdUniformIIDSetup_uniform n, stdUniformIIDSetup_deterministic n,
      stdUniformIIDSetup_zeroOne n⟩,
    stdUniformIIDSetup_wellPosed n⟩

theorem witness_withoutReplacement_uniform_deterministic {n : ℕ}
    (hn : 1 ≤ n) (hle : n ≤ Fintype.card Bool) :
    WellPosedWitnessed
      ({s : BatchSetup Bool Bool Bool Bool Bool n |
        Population.Uniform s.world.population ∧
        Task.Deterministic s.world.task id ∧
        (∃ hmk : IsMarkovKernel s.world.task,
          @Sampling.GuardedWithoutReplacement Bool Bool _ _ n _ _ s.world.task hmk s.sampling)} :
          BatchRegion Bool Bool Bool Bool Bool n) :=
  ⟨stdWithoutReplacementSetup n,
    ⟨rfl, fun x => Kernel.deterministic_apply measurable_id x,
      ⟨inferInstanceAs (IsMarkovKernel (Kernel.deterministic id measurable_id)),
        stdWithoutReplacementSetup_guarded hn hle⟩⟩,
    stdWithoutReplacementSetup_wellPosed hn hle⟩

theorem witness_fixedDesign_deterministic_zeroOne (n : ℕ) (x : Fin n → Bool) :
    WellPosedWitnessed
      ({s : BatchSetup Bool Bool Bool Bool Bool n |
        Task.Deterministic s.world.task id ∧
        (∃ hfk : IsFiniteKernel s.world.task,
          @Sampling.FixedDesign Bool Bool _ _ n s.world.task hfk x s.sampling) ∧
        OpenTheory.Assumptions.Learner.Objective.ZeroOne s.loss} :
          BatchRegion Bool Bool Bool Bool Bool n) :=
  ⟨stdFixedDesignSetup n x,
    ⟨fun b => Kernel.deterministic_apply measurable_id b,
      ⟨inferInstanceAs (IsFiniteKernel (Kernel.deterministic id measurable_id)), rfl⟩, rfl⟩,
    stdFixedDesignSetup_wellPosed n x⟩

theorem witness_smooth_convex_pl_realizable (n : ℕ) :
    WellPosedWitnessed
      (OpenTheory.Assumptions.Joint.popLossSmoothRegion 2 ∩
       OpenTheory.Assumptions.Joint.popLossConvexRegion ∩
       OpenTheory.Assumptions.Joint.popLossPLRegion 2 ∩
       OpenTheory.Assumptions.Joint.zeroLossRealizableRegion ∩
       Region.ofLoss OpenTheory.Assumptions.Learner.Objective.Squared :
        BatchRegion ℝ ℝ ℝ ℝ ℝ n) :=
  ⟨stdSmoothLinearSetup n,
    ⟨⟨⟨⟨stdSmoothLinearSetup_popLossSmooth n, stdSmoothLinearSetup_popLossConvex n⟩,
      stdSmoothLinearSetup_popLossPL n⟩, stdSmoothLinearSetup_zeroLossRealizable n⟩, rfl⟩,
    stdSmoothLinearSetup_wellPosed n⟩

theorem witness_pureDP_and_uniformStable (n t : ℕ) :
    WellPosedWitnessed
      (OpenTheory.Assumptions.Joint.replaceOnePureDPRegion t 0 ∩
       OpenTheory.Assumptions.Joint.uniformReplaceOneStableRegion t 0 :
        BatchRegion Bool Bool Bool Bool Bool n) := by
  refine ⟨stdUniformIIDSetup n, ⟨stdUniformIIDSetup_replaceOnePureDP n t, ?_⟩,
    stdUniformIIDSetup_wellPosed n⟩
  intro d i z' z
  change |(∫ θ, pointLossReal (stdUniformIIDSetup n) θ z ∂((stdBoolAlgorithm _).paramLaw d t)) -
    (∫ θ, pointLossReal (stdUniformIIDSetup n) θ z
      ∂((stdBoolAlgorithm _).paramLaw (Function.update d i z') t))| ≤ 0
  rw [stdBoolAlgorithm_paramLaw, stdBoolAlgorithm_paramLaw, sub_self, abs_zero]

theorem witness_stream_iid :
    WellPosedWitnessed
      ({s : StreamSetup Bool Bool Bool Bool Bool |
        ∃ hprob : IsProbabilityMeasure s.world.dataLaw,
          @Sampling.StreamIID Bool Bool _ _ s.world.dataLaw hprob s.sampling} :
        Region Bool Bool Bool Bool Bool ℕ (ℕ → Bool × Bool)) :=
  ⟨stdStreamSetup, ⟨stdStreamSetup_wellPosed.isProbabilityMeasure_dataLaw, rfl⟩,
    stdStreamSetup_wellPosed⟩

theorem witness_flow_continuous (n : ℕ) :
    WellPosedWitnessed
      (Region.ofAlgorithm OpenTheory.Assumptions.Learner.Optimizer.IsContinuousTime :
        Region ℝ ℝ ℝ ℝ ℝ ℝ≥0 (Fin n → ℝ × ℝ)) :=
  ⟨stdFlowSetup n, stdFlowSetup_isContinuousTime n, stdFlowSetup_wellPosed n⟩

theorem witness_generative_ofLaw (n : ℕ) :
    WellPosedWitnessed
      ({s : GenerativeSetup Bool Bool Bool ℕ (Fin n → Unit × Bool) |
        s.world = World.ofLaw (uniformOn (Set.univ : Set Bool))} :
        Region Unit Bool (Measure Bool) Bool Bool ℕ (Fin n → Unit × Bool)) :=
  ⟨stdGenerativeSetup n, rfl, stdGenerativeSetup_wellPosed n⟩

end RegionWitnesses

/-! ## 5. Formal Region Inconsistency Refutations -/

section Inconsistencies

/-- Two distinct deterministic targets cannot simultaneously describe the same task kernel on any
label space with measurable singletons. -/
theorem inconsistent_deterministic_two_distinct_targets
    {X Y O Θ U T D : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace U] [MeasurableSpace D]
    {f g : X → Y} (hfg : f ≠ g) :
    Inconsistent
      ({s : Setup X Y O Θ U T D |
        Task.Deterministic s.world.task f ∧ Task.Deterministic s.world.task g} :
          Region X Y O Θ U T D) := by
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hf, hg⟩
  obtain ⟨x, hne⟩ := Function.ne_iff.mp hfg
  have hdir : Measure.dirac (f x) = Measure.dirac (g x) := (hf x).symm.trans (hg x)
  have hval := congrArg (fun μ : Measure Y => μ {f x}) hdir
  simp [Measure.dirac_apply' _ (measurableSet_singleton (f x)), Ne.symm hne] at hval

/-- On any nontrivial finite space with measurable singletons, a population cannot simultaneously
be `Population.Uniform` and `Population.Dirac x₀`. -/
theorem inconsistent_uniform_and_dirac
    {X Y O Θ U T D : Type*} [Zero T]
    [Fintype X] [Nontrivial X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D] (x₀ : X) :
    Inconsistent
      ({s : Setup X Y O Θ U T D |
        Population.Uniform s.world.population ∧ Population.Dirac x₀ s.world.population} :
          Region X Y O Θ U T D) := by
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hU, hD⟩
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

/-- On a nonempty input space and nontrivial finite label space with measurable singletons,
no task kernel can be simultaneously deterministic and uniform fair-coin noise. -/
theorem inconsistent_deterministic_and_fairCoin
    {X Y O Θ U T D : Type*} [Zero T]
    [Nonempty X] [Fintype Y] [Nontrivial Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace U] [MeasurableSpace D] (f : X → Y) :
    Inconsistent
      ({s : Setup X Y O Θ U T D |
        Task.Deterministic s.world.task f ∧
        s.world.task = Kernel.const X (uniformOn (Set.univ : Set Y))} :
          Region X Y O Θ U T D) := by
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hdet, hconst⟩
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y₁, hy₁⟩ := exists_ne (f x)
  have heq : Measure.dirac (f x) {y₁} = uniformOn (Set.univ : Set Y) {y₁} := by
    rw [← hdet x, hconst, Kernel.const_apply]
  have hdir : Measure.dirac (f x) {y₁} = 0 := by
    rw [Measure.dirac_apply' _ (measurableSet_singleton y₁)]
    simp [Ne.symm hy₁]
  rw [hdir] at heq
  have hzero : uniformOn (Set.univ : Set Y) {y₁} = 0 := heq.symm
  rw [uniformOn_eq_zero_iff Set.finite_univ] at hzero
  have hmem : y₁ ∈ (Set.univ : Set Y) ∩ {y₁} := ⟨trivial, rfl⟩
  rw [hzero] at hmem
  exact hmem

/-- No setup can simultaneously satisfy `Objective.Bounded01` and attain a loss strictly exceeding `1`. -/
theorem inconsistent_bounded01_and_gt_one
    {X Y O Θ U T D : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D] :
    Inconsistent
      ({s : Setup X Y O Θ U T D |
        OpenTheory.Assumptions.Learner.Objective.Bounded01 s.loss ∧
        ∃ o y, (1 : EReal) < s.loss o y} :
          Region X Y O Θ U T D) := by
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hb, o, y, hgt⟩
  exact not_lt_of_ge (hb o y).2 hgt

/-- For `n ≥ 1` on a nontrivial finite input space with measurable singletons, an IID batch
sampling law from a uniform population cannot simultaneously be a Dirac point mass on one dataset. -/
theorem inconsistent_iid_uniform_and_dirac_sampling
    {X Y O Θ U : Type*} [Fintype X] [Nontrivial X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSpace U]
    {n : ℕ} (hn : 1 ≤ n) (d₀ : Fin n → X × Y) :
    Inconsistent
      ({s : BatchSetup X Y O Θ U n |
        Population.Uniform s.world.population ∧
        IsMarkovKernel s.world.task ∧
        Sampling.IID s.world.dataLaw s.sampling ∧
        s.sampling = Measure.dirac d₀} :
          BatchRegion X Y O Θ U n) := by
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hU, hmk, hIID, hDir⟩
  let i₀ : Fin n := ⟨0, hn⟩
  obtain ⟨x₁, hx₁⟩ := exists_ne (d₀ i₀).1
  let A : Set (Fin n → X × Y) := {d | (d i₀).1 = x₁}
  have hA : MeasurableSet A :=
    (measurableSet_singleton x₁).preimage (measurable_fst.comp (measurable_pi_apply i₀))
  have hdir0 : s.sampling A = 0 := by
    rw [hDir, Measure.dirac_apply' _ hA]
    have hnot : d₀ ∉ A := fun h => hx₁ h.symm
    simp [hnot]
  have hprobPop : IsProbabilityMeasure s.world.population := by
    rw [hU]; exact isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hprobLaw : IsProbabilityMeasure s.world.dataLaw := by
    unfold World.dataLaw; infer_instance
  have hcoord : s.sampling A = s.world.dataLaw ({x₁} ×ˢ Set.univ) := by
    rw [hIID]
    have hAeq : A = Set.univ.pi (fun i : Fin n => if i = i₀ then ({x₁} ×ˢ Set.univ) else Set.univ) := by
      ext d
      simp only [A, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
      constructor
      · intro h i
        split_ifs with hi
        · subst hi; exact ⟨h, trivial⟩
        · trivial
      · intro h
        have h0 := h i₀
        simp only [↓reduceIte] at h0
        exact h0.1
    rw [hAeq]
    unfold StatLean.StatisticalLearning.sampleLaw
    rw [Measure.pi_pi]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hrest : ∏ i ∈ Finset.univ.erase i₀,
        s.world.dataLaw (if i = i₀ then ({x₁} ×ˢ Set.univ) else Set.univ) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
      simp [hne]
    simp [hrest]
  have hpopMass : s.world.dataLaw ({x₁} ×ˢ Set.univ) = s.world.population {x₁} := by
    unfold World.dataLaw
    rw [Measure.compProd_apply ((measurableSet_singleton x₁).prod MeasurableSet.univ)]
    have hsec : ∀ x : X,
        s.world.task x (Prod.mk x ⁻¹' ({x₁} ×ˢ (Set.univ : Set Y))) =
          Set.indicator ({x₁} : Set X) (fun _ => (1 : ℝ≥0∞)) x := by
      intro x
      by_cases hx : x = x₁
      · subst hx
        have hpre : Prod.mk x ⁻¹' ({x} ×ˢ (Set.univ : Set Y)) = Set.univ := by ext y; simp
        rw [hpre, measure_univ, Set.indicator_of_mem (Set.mem_singleton x)]
      · have hpre : Prod.mk x ⁻¹' ({x₁} ×ˢ (Set.univ : Set Y)) = ∅ := by ext y; simp [hx]
        rw [hpre, measure_empty, Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hx)]
    simp_rw [hsec]
    rw [lintegral_indicator_const (measurableSet_singleton x₁), one_mul]
  rw [hcoord, hpopMass, hU] at hdir0
  rw [uniformOn_eq_zero_iff Set.finite_univ] at hdir0
  have hmem : x₁ ∈ (Set.univ : Set X) ∩ {x₁} := ⟨trivial, rfl⟩
  rw [hdir0] at hmem
  exact hmem

end Inconsistencies

end OpenTheory.Assumptions.Witnesses
