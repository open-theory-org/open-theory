import Objects.Optimizer.Algorithm
import Objects.Protocol
import Mathlib.Data.EReal.Operations
import Mathlib.Order.Filter.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! # The Single Unified Learning Setup and Universal Combinators

Layer 2 (`Objects.Setup`) formalizes the unified learning-system point `Setup X Y O Θ U T D`
polymorphic across time domain `T` (`ℕ` or `ℝ≥0`) and data carrier `D` (`Fin n → X × Y`,
`ℕ → X × Y`, `Sigma fun n : ℕ => Fin n → X × Y`, etc.), with `EReal`-valued loss to prevent
`Real.log 0 = 0` and `sInf ∅ = 0` junk:
* Reducible specializations: `BatchSetup`, `StreamSetup`, `RandomSizeSetup`, `FlowSetup`,
  `GenerativeSetup`;
* `Setup.WellPosed`, `Setup.withAlgorithm`, `Setup.withTask`;
* Universal combinators: `CoupledSetup`, `PairedSetup`, index-dependent `FamilySetup`
  (`inSpace`/`labelSpace`/`outSpace : ι → Type v`, `ofFixedSpaces`, `NestedEventually`,
  `LogInvWindow`, `LogInvWindowNN` — sealing `S2-GAP-1`), `AdaptSetup`, `AdvOnlineSetup`,
  `InteractiveSetup`, and `MetaICL`→`BatchSetup`/`CoupledSetup` bridges (`S2-GAP-6`).

Bidirectional compatibility adapters to legacy `Assumptions.Setting` live in Layer 3
(`Assumptions/`) so `Objects/` stays strictly below `Assumptions/` in the layer DAG.
-/

noncomputable section

universe u v w

open MeasureTheory ProbabilityTheory Filter OpenTheory.Objects.Optimizer
open scoped ENNReal NNReal

namespace OpenTheory.Objects

/-! ## The Single Unified Learning Setup -/

/-- **The Single Unified Learning Setup** across all 6 axes, polymorphic in time domain `T`
(`ℕ` or `ℝ≥0`) and data carrier `D` (`Fin n → X × Y`, `ℕ → X × Y`,
`Sigma fun n : ℕ => Fin n → X × Y`, etc.). Loss is `EReal`-valued (zero `log 0 = 0` or
`sInf ∅ = 0` junk; finite/nonneg losses bridge cleanly via `LossAtom`). -/
structure Setup (X Y O Θ U T D : Type*) [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D] where
  world : World X Y
  sampling : Measure D
  model : Θ → X → O
  algorithm : Algorithm T D U Θ
  loss : O → Y → EReal

/-- Fixed-size discrete batch setup (`T = ℕ`, `D = Fin n → X × Y`). -/
abbrev BatchSetup (X Y O Θ U : Type*) [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] (n : ℕ) :=
  Setup X Y O Θ U ℕ (Fin n → X × Y)

/-- Infinite stochastic streaming setup (`T = ℕ`, `D = ℕ → X × Y`). -/
abbrev StreamSetup (X Y O Θ U : Type*) [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] :=
  Setup X Y O Θ U ℕ (ℕ → X × Y)

/-- Random sample-size setup (`T = ℕ`, `D = Sigma fun n : ℕ => Fin n → X × Y`). -/
abbrev RandomSizeSetup (X Y O Θ U : Type*) [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] :=
  Setup X Y O Θ U ℕ (Sigma fun n : ℕ => Fin n → X × Y)

/-- Continuous-time flow setup on fixed-size batch data (`T = ℝ≥0`, `D = Fin n → X × Y`). -/
abbrev FlowSetup (X Y O Θ U : Type*) [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] (n : ℕ) :=
  Setup X Y O Θ U ℝ≥0 (Fin n → X × Y)

/-- Unconditional generative modeling setup (`X = Unit`, `O = Measure X`). -/
abbrev GenerativeSetup (X Θ U T D : Type*) [Zero T]
    [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace D] :=
  Setup Unit X (Measure X) Θ U T D

namespace Setup

/-- Explicit well-posedness predicate fencing Mathlib junk values (`WellPosedSetting` upgraded
to unified time-domain `Setup`). -/
structure WellPosed {X Y O Θ U T D : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    [MeasurableSpace Θ] [MeasurableSpace D]
    (s : Setup X Y O Θ U T D) : Prop where
  prob_population : IsProbabilityMeasure s.world.population
  markov_task : IsMarkovKernel s.world.task
  prob_sampling : IsProbabilityMeasure s.sampling
  prob_init : IsProbabilityMeasure s.algorithm.init
  prob_stateLaw : ∀ d t, IsProbabilityMeasure (s.algorithm.stateLaw d t)
  meas_stateLaw : ∀ t, Measurable (fun d => s.algorithm.stateLaw d t)
  meas_params : Measurable s.algorithm.params
  nonempty_params : Nonempty Θ
  meas_pointLoss : Measurable (fun p : Θ × (X × Y) => s.loss (s.model p.1 p.2.1) p.2.2)
  loss_ne_bot : ∀ o y, s.loss o y ≠ ⊥

theorem WellPosed.isProbabilityMeasure_dataLaw {X Y O Θ U T D : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    [MeasurableSpace Θ] [MeasurableSpace D]
    {s : Setup X Y O Θ U T D} (h : s.WellPosed) :
    IsProbabilityMeasure s.world.dataLaw := by
  have := h.prob_population
  have := h.markov_task
  infer_instance

theorem WellPosed.isProbabilityMeasure_paramLaw {X Y O Θ U T D : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    [MeasurableSpace Θ] [MeasurableSpace D]
    {s : Setup X Y O Θ U T D} (h : s.WellPosed) (d : D) (t : T) :
    IsProbabilityMeasure (s.algorithm.paramLaw d t) := by
  have := h.prob_stateLaw d t
  exact s.algorithm.isProbabilityMeasure_paramLaw d t h.meas_params

theorem WellPosed.meas_pointLoss_fiber {X Y O Θ U T D : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    [MeasurableSpace Θ] [MeasurableSpace D]
    {s : Setup X Y O Θ U T D} (h : s.WellPosed) (θ : Θ) :
    Measurable (fun z : X × Y => s.loss (s.model θ z.1) z.2) :=
  h.meas_pointLoss.comp (measurable_const.prodMk measurable_id)

/-- Swap algorithm on the same world, sampling, model, and loss. -/
def withAlgorithm {X Y O Θ U T D : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]
    (s : Setup X Y O Θ U T D) (A : Algorithm T D U Θ) : Setup X Y O Θ U T D :=
  { s with algorithm := A }

/-- Retask setup to another Markov kernel `κ'` (generalizes deterministic `retask` to noisy
kernels). -/
def withTask {X Y O Θ U T D : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]
    (s : Setup X Y O Θ U T D) (κ' : Kernel X Y) : Setup X Y O Θ U T D :=
  { s with world := { s.world with task := κ' } }

@[simp]
theorem withAlgorithm_world {X Y O Θ U T D : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]
    (s : Setup X Y O Θ U T D) (A : Algorithm T D U Θ) :
    (s.withAlgorithm A).world = s.world := rfl

@[simp]
theorem withTask_population {X Y O Θ U T D : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]
    (s : Setup X Y O Θ U T D) (κ' : Kernel X Y) :
    (s.withTask κ').world.population = s.world.population := rfl

@[simp]
theorem withTask_task {X Y O Θ U T D : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]
    (s : Setup X Y O Θ U T D) (κ' : Kernel X Y) :
    (s.withTask κ').world.task = κ' := rfl

end Setup

/-! ## Universal Setup Combinators -/

/-- 1. **CoupledSetup**: couples two dataset draws sharing algorithmic randomness `Ω` with an
explicit neighbor relation (algorithmic stability, differential privacy, coupled trajectories). -/
structure CoupledSetup (X Y O Θ U T D Ω : Type*) [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    [MeasurableSpace D] [MeasurableSpace Ω] where
  base : Setup X Y O Θ U T D
  coupledData : Measure (D × D)
  left_marginal : coupledData.map Prod.fst = base.sampling
  neighbor : D → D → Prop
  noiseLaw : Measure Ω
  train : Ω → D → Θ

namespace CoupledSetup

variable {X Y O Θ U T D Ω : Type*} [Zero T]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
  [MeasurableSpace D] [MeasurableSpace Ω]

/-- Symmetry predicate: the coupled dataset law and neighbor relation are invariant under swapping
the two dataset coordinates. -/
def IsSymmetric (c : CoupledSetup X Y O Θ U T D Ω) : Prop :=
  c.coupledData.map Prod.swap = c.coupledData ∧ ∀ d₁ d₂, c.neighbor d₁ d₂ ↔ c.neighbor d₂ d₁

/-- For a symmetric `CoupledSetup`, the right marginal also equals `base.sampling`. -/
theorem right_marginal_of_isSymmetric (c : CoupledSetup X Y O Θ U T D Ω)
    (hsym : c.IsSymmetric) :
    c.coupledData.map Prod.snd = c.base.sampling := by
  rw [← hsym.1, Measure.map_map measurable_snd measurable_swap]
  exact c.left_marginal

/-- Swap the two coupled dataset coordinates when the right marginal equals `base.sampling`. -/
def swap (c : CoupledSetup X Y O Θ U T D Ω)
    (hright : c.coupledData.map Prod.snd = c.base.sampling) :
    CoupledSetup X Y O Θ U T D Ω where
  base := c.base
  coupledData := c.coupledData.map Prod.swap
  left_marginal := by
    rw [Measure.map_map measurable_fst measurable_swap]
    exact hright
  neighbor := fun d₁ d₂ => c.neighbor d₂ d₁
  noiseLaw := c.noiseLaw
  train := c.train

/-- If `base.sampling` is a probability measure, `coupledData` is also a probability measure. -/
theorem isProbabilityMeasure_coupledData (c : CoupledSetup X Y O Θ U T D Ω)
    [IsProbabilityMeasure c.base.sampling] :
    IsProbabilityMeasure c.coupledData := by
  constructor
  have h : c.coupledData (Prod.fst ⁻¹' Set.univ) = (c.coupledData.map Prod.fst) Set.univ :=
    (Measure.map_apply measurable_fst MeasurableSet.univ).symm
  rw [Set.preimage_univ, c.left_marginal] at h
  exact h.trans measure_univ

end CoupledSetup

/-- 2. **PairedSetup**: compares two systems with possibly distinct `(Θ₁, U₁, T₁, D₁)` vs.
`(Θ₂, U₂, T₂, D₂)` on the SAME `World` (generalizes `Setup.withAlgorithm`). -/
structure PairedSetup (X Y O Θ₁ U₁ T₁ D₁ Θ₂ U₂ T₂ D₂ : Type*) [Zero T₁] [Zero T₂]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U₁] [MeasurableSpace U₂]
    [MeasurableSpace D₁] [MeasurableSpace D₂] where
  left : Setup X Y O Θ₁ U₁ T₁ D₁
  right : Setup X Y O Θ₂ U₂ T₂ D₂
  same_world : left.world = right.world

namespace PairedSetup

/-- Both halves of a `PairedSetup` induce the exact same one-example data law. -/
theorem same_dataLaw {X Y O Θ₁ U₁ T₁ D₁ Θ₂ U₂ T₂ D₂ : Type*} [Zero T₁] [Zero T₂]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U₁] [MeasurableSpace U₂]
    [MeasurableSpace D₁] [MeasurableSpace D₂]
    (p : PairedSetup X Y O Θ₁ U₁ T₁ D₁ Θ₂ U₂ T₂ D₂) :
    p.left.world.dataLaw = p.right.world.dataLaw := by
  rw [p.same_world]

/-- Embed a single `Setup` paired with a second algorithm `A₂`. -/
def ofWithAlgorithm {X Y O Θ U T D : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]
    (s : Setup X Y O Θ U T D) (A₂ : Algorithm T D U Θ) :
    PairedSetup X Y O Θ U T D Θ U T D where
  left := s
  right := s.withAlgorithm A₂
  same_world := rfl

/-- Swap left and right systems in a `PairedSetup`. -/
def swap {X Y O Θ₁ U₁ T₁ D₁ Θ₂ U₂ T₂ D₂ : Type*} [Zero T₁] [Zero T₂]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U₁] [MeasurableSpace U₂]
    [MeasurableSpace D₁] [MeasurableSpace D₂]
    (p : PairedSetup X Y O Θ₁ U₁ T₁ D₁ Θ₂ U₂ T₂ D₂) :
    PairedSetup X Y O Θ₂ U₂ T₂ D₂ Θ₁ U₁ T₁ D₁ where
  left := p.right
  right := p.left
  same_world := p.same_world.symm

end PairedSetup

/-- 3. **FamilySetup** (`S2-GAP-1`, unifying multi-distribution / group-DRO and scaling-law
families): an `ι`-indexed family of `Setup`s with **index-dependent `(inSpace, labelSpace,
outSpace)`** along an explicit Mathlib `Filter ι` (`Filter.top` for group-DRO, `Filter.atTop` /
`𝓝[>] 0` for scaling laws and small-init limits). -/
structure FamilySetup (ι : Type u) where
  indexFilter : Filter ι
  inSpace : ι → Type v
  labelSpace : ι → Type v
  outSpace : ι → Type v
  paramSpace : ι → Type w
  stateSpace : ι → Type w
  timeDomain : ι → Type w
  dataSpace : ι → Type w
  instMeasIn : ∀ i, MeasurableSpace (inSpace i)
  instMeasLabel : ∀ i, MeasurableSpace (labelSpace i)
  instZeroTime : ∀ i, Zero (timeDomain i)
  instMeasState : ∀ i, MeasurableSpace (stateSpace i)
  instMeasData : ∀ i, MeasurableSpace (dataSpace i)
  setupAt : ∀ i, @Setup (inSpace i) (labelSpace i) (outSpace i)
    (paramSpace i) (stateSpace i) (timeDomain i) (dataSpace i)
    (instZeroTime i) (instMeasIn i) (instMeasLabel i) (instMeasState i) (instMeasData i)

namespace FamilySetup

/-- Convenience constructor when `(X, Y, O)` is constant across the index `ι` (e.g. group-DRO). -/
def ofFixedSpaces {ι : Type u} {X Y O : Type v} [MeasurableSpace X] [MeasurableSpace Y]
    (F : Filter ι) (Θ U T D : ι → Type w) [∀ i, Zero (T i)] [∀ i, MeasurableSpace (U i)]
    [∀ i, MeasurableSpace (D i)]
    (setupAt : ∀ i, Setup X Y O (Θ i) (U i) (T i) (D i)) : FamilySetup ι where
  indexFilter := F
  inSpace := fun _ => X
  labelSpace := fun _ => Y
  outSpace := fun _ => O
  paramSpace := Θ
  stateSpace := U
  timeDomain := T
  dataSpace := D
  instMeasIn := fun _ => inferInstance
  instMeasLabel := fun _ => inferInstance
  instZeroTime := fun _ => inferInstance
  instMeasState := fun _ => inferInstance
  instMeasData := fun _ => inferInstance
  setupAt := setupAt

/-- Constant family repeating a single `Setup` along any filter `F`. -/
def const {ι : Type u} {X Y O : Type v} {Θ U T D : Type w} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]
    (F : Filter ι) (s : Setup X Y O Θ U T D) : FamilySetup ι :=
  ofFixedSpaces F (fun _ => Θ) (fun _ => U) (fun _ => T) (fun _ => D) (fun _ => s)

end FamilySetup

/-- Iterated / nested filter eventual truth (`S2-GAP-1`), e.g. `(n → ∞)` outside `(ε → 0⁺)` for
plateau-flow asymptotics. -/
def NestedEventually {α β : Type*} (F : Filter α) (G : Filter β) (P : α → β → Prop) : Prop :=
  ∀ᶠ a in F, ∀ᶠ b in G, P a b

theorem NestedEventually.mono {α β : Type*} {F : Filter α} {G : Filter β}
    {P Q : α → β → Prop} (h : NestedEventually F G P) (himp : ∀ a b, P a b → Q a b) :
    NestedEventually F G Q := by
  filter_upwards [h] with a ha
  filter_upwards [ha] with b hb
  exact himp a b hb

theorem NestedEventually.and {α β : Type*} {F : Filter α} {G : Filter β}
    {P Q : α → β → Prop} (hP : NestedEventually F G P) (hQ : NestedEventually F G Q) :
    NestedEventually F G (fun a b => P a b ∧ Q a b) := by
  filter_upwards [hP, hQ] with a haP haQ
  filter_upwards [haP, haQ] with b hbP hbQ
  exact ⟨hbP, hbQ⟩

theorem NestedEventually.of_forall {α β : Type*} (F : Filter α) (G : Filter β)
    {P : α → β → Prop} (h : ∀ a b, P a b) :
    NestedEventually F G P :=
  Filter.Eventually.of_forall fun a => Filter.Eventually.of_forall fun b => h a b

/-- Logarithmic small-initialization time window `[c₁ log(1/ε), c₂ log(1/ε)]` (`S2-GAP-1`). -/
def LogInvWindow (c₁ c₂ ε : ℝ) : Set ℝ :=
  Set.Icc (c₁ * Real.log (1 / ε)) (c₂ * Real.log (1 / ε))

/-- Nonnegative (`ℝ≥0`) version of `LogInvWindow`. -/
def LogInvWindowNN (c₁ c₂ : ℝ≥0) (ε : ℝ) : Set ℝ≥0 :=
  {t : ℝ≥0 | (t : ℝ) ∈ LogInvWindow (c₁ : ℝ) (c₂ : ℝ) ε}

theorem mem_logInvWindow_iff {c₁ c₂ ε t : ℝ} :
    t ∈ LogInvWindow c₁ c₂ ε ↔
      c₁ * Real.log (1 / ε) ≤ t ∧ t ≤ c₂ * Real.log (1 / ε) :=
  Iff.rfl

theorem mem_logInvWindowNN_iff {c₁ c₂ : ℝ≥0} {ε : ℝ} {t : ℝ≥0} :
    t ∈ LogInvWindowNN c₁ c₂ ε ↔
      (c₁ : ℝ) * Real.log (1 / ε) ≤ (t : ℝ) ∧ (t : ℝ) ≤ (c₂ : ℝ) * Real.log (1 / ε) :=
  Iff.rfl

theorem logInvWindow_nonempty {c₁ c₂ ε : ℝ} (hc : c₁ ≤ c₂) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (LogInvWindow c₁ c₂ ε).Nonempty := by
  have hlog : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε0).mpr hε1)
  exact Set.nonempty_Icc.mpr (mul_le_mul_of_nonneg_right hc hlog)

/-- 4. **AdaptSetup**: two-stage pretrain + constrained parameter delta (fine-tuning, prefix
tuning, LoRA). -/
structure AdaptSetup (X Y O Θ ΔΘ U T D : Type*) [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D] where
  pretrain : Setup X Y O Θ U T D
  downstreamWorld : World X Y
  combine : Θ → ΔΘ → Θ
  zeroDelta : ΔΘ
  combine_zero : ∀ θ, combine θ zeroDelta = θ
  budget : Set ΔΘ
  pretrainParam : Θ

namespace AdaptSetup

/-- Predictor obtained by applying adaptation delta `δ` to the pretrained parameter. -/
def adaptedModel {X Y O Θ ΔΘ U T D : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]
    (a : AdaptSetup X Y O Θ ΔΘ U T D) (δ : ΔΘ) : X → O :=
  a.pretrain.model (a.combine a.pretrainParam δ)

/-- Applying the zero adaptation delta recovers the exact pretrained model. -/
theorem zeroDelta_eq_pretrain {X Y O Θ ΔΘ U T D : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]
    (a : AdaptSetup X Y O Θ ΔΘ U T D) :
    a.adaptedModel a.zeroDelta = a.pretrain.model a.pretrainParam := by
  unfold adaptedModel
  rw [a.combine_zero]

end AdaptSetup

/-- Distribution-free adversarial online setup (no stochastic data sampling). -/
structure AdvOnlineSetup (X Y O Θ : Type*) where
  model : Θ → X → O
  loss : O → Y → EReal
  admissibleSeqs : (T : ℕ) → Set (Fin T → X × Y)
  comparatorClass : Set Θ

/-- Factored interactive setup for active learning, contextual bandits, and RL. -/
structure InteractiveSetup (Mem Action Obs : Type*)
    [MeasurableSpace Mem] [MeasurableSpace Action] [MeasurableSpace Obs] where
  protocol : InteractiveProtocol Mem Action Obs
  reward : Action → Obs → ℝ
  benchmarkActions : Set Action

namespace InteractiveSetup

variable {Mem Action Obs : Type*}
  [MeasurableSpace Mem] [MeasurableSpace Action] [MeasurableSpace Obs]

/-- Expected reward of taking action `a` at round `t`. -/
def expectedReward (s : InteractiveSetup Mem Action Obs) (t : ℕ) (a : Action) : ℝ :=
  ∫ o, s.reward a o ∂(s.protocol.env t a)

/-- Best expected reward achievable among benchmark actions at round `t` (valued in `EReal`). -/
def bestBenchmarkReward (s : InteractiveSetup Mem Action Obs) (t : ℕ) : EReal :=
  ⨆ a ∈ s.benchmarkActions, (s.expectedReward t a : EReal)

end InteractiveSetup

/-! ## `MetaICL` → `BatchSetup` & `CoupledSetup` Bridge (`S2-GAP-6`) -/

/-- Lift a `World.MetaICL` prompt distribution and prediction target kernel directly into a
`BatchSetup` on prompts of length `L`. -/
def World.MetaICL.toBatchSetup {TaskParam V Y O Θ U : Type*}
    [MeasurableSpace TaskParam] [MeasurableSpace V] [MeasurableSpace Y] [MeasurableSpace U]
    {L H n : ℕ}
    (m : World.MetaICL TaskParam V L H)
    (target : Kernel (Fin L → V) Y)
    (sampling : BatchSampling (Fin L → V) Y n)
    (model : Θ → (Fin L → V) → O)
    (algorithm : Algorithm ℕ (Fin n → (Fin L → V) × Y) U Θ)
    (loss : O → Y → EReal) :
    BatchSetup (Fin L → V) Y O Θ U n where
  world := m.toWorld target
  sampling := sampling
  model := model
  algorithm := algorithm
  loss := loss

/-- Lift a `World.MetaICL` world into a `CoupledSetup` for replace-one meta-task stability
analysis (`S2-GAP-6`). -/
def World.MetaICL.toCoupledSetup {TaskParam V Y O Θ U T D Ω : Type*} [Zero T]
    [MeasurableSpace TaskParam] [MeasurableSpace V] [MeasurableSpace Y] [MeasurableSpace U]
    [MeasurableSpace D] [MeasurableSpace Ω]
    {L H : ℕ}
    (m : World.MetaICL TaskParam V L H)
    (target : Kernel (Fin L → V) Y)
    (sampling : Measure D)
    (model : Θ → (Fin L → V) → O)
    (algorithm : Algorithm T D U Θ)
    (loss : O → Y → EReal)
    (coupledData : Measure (D × D))
    (hleft : coupledData.map Prod.fst = sampling)
    (neighbor : D → D → Prop)
    (noiseLaw : Measure Ω)
    (train : Ω → D → Θ) :
    CoupledSetup (Fin L → V) Y O Θ U T D Ω where
  base :=
    { world := m.toWorld target
      sampling := sampling
      model := model
      algorithm := algorithm
      loss := loss }
  coupledData := coupledData
  left_marginal := hleft
  neighbor := neighbor
  noiseLaw := noiseLaw
  train := train

end OpenTheory.Objects
