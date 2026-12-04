import Assumptions.Basic
import Assumptions.Extensions
import Assumptions.Generative.WellPosed
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.EReal.Operations
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-! # Sibling L3 learning-system context families and orthogonal structural mixins

Extends OpenTheory's L3 layer additively alongside locked `Assumptions.Basic.Setting` without
mutating any locked declaration. Closes all seven COLT literature misfits (`online-stream`,
`adaptive-data`, `minimax-objective`, `multi-distribution`, `computation`, `learning-curve`,
`relative-claim`) and reconciles all eleven facets of `atlas/programme/`:

## Sibling base context families
* `CoupledContext`: coupled dataset pairs `(S, S')` sharing algorithmic randomness (stability / DP);
* `StreamContext`: wraps `StreamSampling` with an online learner and cumulative regret comparator;
* `AdvOnlineContext`: adversarial online protocol and worst-case / minimax regret;
* `RandomSizeContext`: wraps `StreamSampling` + `WithTop ℕ` a.s.-finite stopping time;
* `AdaptiveFactoredContext`: factored `(Mem, Action, Obs)` learner/environment separating internal
  learner memory from environment responses (fixing monolith coupling in `AdaptiveProtocol`);
* `SeqContext` & `ICLContext`: autoregressive token sequences (teacher-forcing vs closed-loop)
  and two-level meta-task in-context learning;
* Split generative contexts respecting the structural extension DAG:
  `GenMeasContext` → `GenMetricContext` → `GenDiffContext`, plus `GenLatentContext`;
* `MultiDistContext`: group-indexed deployment laws `{P_g}` and worst-group DRO risk;
* `AdaptContext`: two-stage pretrain + constrained delta adaptation (fine-tuning / LoRA);
* `SaddleContext`: two-player minimax / maximin saddle problem in `EReal` with weak duality;
* `PairedContext`: two learning systems with distinct `(U₁, Θ₁, n₁)` vs `(U₂, Θ₂, n₂)` sharing
  `(X, Y, O, population, task, loss)` (strictly generalizing `Setting.withAlgorithm`);
* `ScaleContext`: Mathlib `Filter`-indexed multi-parameter scaling families and power-law limits.

## Orthogonal structural mixins
`ParamMixin`, `InitMixin`, `EvalMixin`, `FlowMixin`, `SingularMixin`, `RepMixin`,
`CostVector` / `CostMixin`, and `OracleMixin`.
-/

noncomputable section

universe u v w

open MeasureTheory ProbabilityTheory Filter OpenTheory.Assumptions
open scoped ENNReal Topology

namespace OpenTheory.Generative

/-! ## 1. Coupled context (algorithmic stability & differential privacy) -/

/-- Coupled dataset-pair context sharing algorithmic randomness `Ω`, used for algorithmic
stability, differential privacy, and trajectory generalization. -/
structure CoupledContext (X Y O Θ U Ω : Type*) [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] [MeasurableSpace Ω] (n : ℕ) where
  setting : Setting X Y O Θ U n
  coupledDatasets : Measure ((Fin n → X × Y) × (Fin n → X × Y))
  neighbor : (Fin n → X × Y) → (Fin n → X × Y) → Prop
  noiseLaw : Measure Ω
  train : Ω → (Fin n → X × Y) → Θ

namespace CoupledContext

variable {X Y O Θ U Ω : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace U] [MeasurableSpace Ω] {n : ℕ}

/-- Swap the two coupled dataset coordinates and flip the neighbor relation. -/
def swap (ctx : CoupledContext X Y O Θ U Ω n) : CoupledContext X Y O Θ U Ω n where
  setting := ctx.setting
  coupledDatasets := ctx.coupledDatasets.map Prod.swap
  neighbor := fun d₁ d₂ => ctx.neighbor d₂ d₁
  noiseLaw := ctx.noiseLaw
  train := ctx.train

/-- Symmetry predicate: the coupled dataset law is invariant under swapping `(S, S')`. -/
def IsSymmetric (ctx : CoupledContext X Y O Θ U Ω n) : Prop :=
  ctx.coupledDatasets.map Prod.swap = ctx.coupledDatasets ∧
    ∀ d₁ d₂, ctx.neighbor d₁ d₂ ↔ ctx.neighbor d₂ d₁

/-- Swapping a coupled context twice recovers the original context identically. -/
theorem swap_symm (ctx : CoupledContext X Y O Θ U Ω n) :
    ctx.swap.swap = ctx := by
  cases ctx with
  | mk s c nb nl tr =>
    simp only [swap]
    congr 1
    rw [Measure.map_map measurable_swap measurable_swap]
    have hid : (Prod.swap ∘ Prod.swap :
        ((Fin n → X × Y) × (Fin n → X × Y)) → ((Fin n → X × Y) × (Fin n → X × Y))) = id := by
      funext p
      cases p
      rfl
    rw [hid, Measure.map_id]

/-- Swapping preserves the probability-measure property of the coupled dataset law. -/
theorem isProbabilityMeasure_swap (ctx : CoupledContext X Y O Θ U Ω n)
    [IsProbabilityMeasure ctx.coupledDatasets] :
    IsProbabilityMeasure ctx.swap.coupledDatasets := by
  unfold swap
  exact (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).mpr inferInstance

end CoupledContext

/-! ## 2. Stochastic streaming context (`online-stream`) -/

/-- Stochastic online streaming context wrapping `Assumptions.StreamSampling` with a causal
online learner and comparator class for cumulative regret. -/
structure StreamContext (X Y O Θ : Type*) [MeasurableSpace X] [MeasurableSpace Y] where
  stream : StreamSampling X Y
  model : Θ → X → O
  loss : O → Y → ℝ
  learner : (t : ℕ) → (Fin t → X × Y) → Θ
  comparatorClass : Set Θ

namespace StreamContext

variable {X Y O Θ : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The `k`-example prefix dataset law extracted from the stream. -/
def prefixSampling (ctx : StreamContext X Y O Θ) (k : ℕ) : Measure (Fin k → X × Y) :=
  Stream.firstK k ctx.stream

/-- Cumulative loss of the online learner over the first `T` rounds of a stream realization `ω`. -/
def cumLoss (ctx : StreamContext X Y O Θ) (ω : ℕ → X × Y) (T : ℕ) : ℝ :=
  ∑ t : Fin T,
    ctx.loss (ctx.model (ctx.learner t.val (fun i : Fin t.val => ω i.val)) (ω t.val).1) (ω t.val).2

/-- Cumulative loss of a fixed comparator parameter `θ` over the first `T` rounds. -/
def comparatorLoss (ctx : StreamContext X Y O Θ) (ω : ℕ → X × Y) (T : ℕ) (θ : Θ) : ℝ :=
  ∑ t : Fin T, ctx.loss (ctx.model θ (ω t.val).1) (ω t.val).2

/-- Realized `T`-round regret against comparator `θ`. -/
def regret (ctx : StreamContext X Y O Θ) (ω : ℕ → X × Y) (T : ℕ) (θ : Θ) : ℝ :=
  ctx.cumLoss ω T - ctx.comparatorLoss ω T θ

/-- Any finite prefix of a probability stream is a probability measure on `Fin k → X × Y`. -/
theorem prefix_isProbabilityMeasure (ctx : StreamContext X Y O Θ)
    [IsProbabilityMeasure ctx.stream] (k : ℕ) :
    IsProbabilityMeasure (ctx.prefixSampling k) := by
  unfold prefixSampling Stream.firstK
  have hmeas : Measurable (fun (ω : ℕ → X × Y) (i : Fin k) => ω i.val) :=
    Measurable.of_eval fun i => measurable_pi_apply i.val
  exact (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance

/-- A learner that constantly plays `θ₀` suffers zero regret against `θ₀` on every realization. -/
theorem regret_const_learner_self (ctx : StreamContext X Y O Θ) (θ₀ : Θ)
    (hconst : ∀ t h, ctx.learner t h = θ₀) (ω : ℕ → X × Y) (T : ℕ) :
    ctx.regret ω T θ₀ = 0 := by
  unfold regret cumLoss comparatorLoss
  simp [hconst]

end StreamContext

/-! ## 3. Adversarial online learning context (`online-stream`) -/

/-- Adversarial online learning protocol with admissible finite sequences and comparator class,
supporting worst-case and minimax regret without any stochastic data distribution. -/
structure AdvOnlineContext (X Y O Θ : Type*) where
  model : Θ → X → O
  loss : O → Y → ℝ
  admissibleSeqs : (T : ℕ) → Set (Fin T → X × Y)
  comparatorClass : Set Θ

namespace AdvOnlineContext

variable {X Y O Θ : Type*}

/-- Realized `T`-round regret of a causal online learner on a finite adversarial sequence `seq`
against comparator `θ`. -/
def seqRegret (ctx : AdvOnlineContext X Y O Θ)
    (learner : (t : ℕ) → (Fin t → X × Y) → Θ) (T : ℕ) (seq : Fin T → X × Y) (θ : Θ) : ℝ :=
  (∑ t : Fin T,
      ctx.loss
        (ctx.model (learner t.val (fun i : Fin t.val => seq ⟨i.val, lt_trans i.isLt t.isLt⟩))
          (seq t).1)
        (seq t).2) -
    ∑ t : Fin T, ctx.loss (ctx.model θ (seq t).1) (seq t).2

/-- Worst-case positive regret of a learner over all admissible sequences and comparators. -/
def worstCaseRegret (ctx : AdvOnlineContext X Y O Θ)
    (learner : (t : ℕ) → (Fin t → X × Y) → Θ) (T : ℕ) : ℝ≥0∞ :=
  ⨆ (seq ∈ ctx.admissibleSeqs T) (θ ∈ ctx.comparatorClass),
    ENNReal.ofReal (ctx.seqRegret learner T seq θ)

/-- Minimax regret over a class `𝒜` of online learners at horizon `T`. -/
def minimaxRegret (ctx : AdvOnlineContext X Y O Θ)
    (𝒜 : Set ((t : ℕ) → (Fin t → X × Y) → Θ)) (T : ℕ) : ℝ≥0∞ :=
  ⨅ A ∈ 𝒜, ctx.worstCaseRegret A T

/-- Enlarging the class of online learners can only decrease minimax regret. -/
theorem minimaxRegret_anti_learners (ctx : AdvOnlineContext X Y O Θ)
    {𝒜₁ 𝒜₂ : Set ((t : ℕ) → (Fin t → X × Y) → Θ)} (hsub : 𝒜₁ ⊆ 𝒜₂) (T : ℕ) :
    ctx.minimaxRegret 𝒜₂ T ≤ ctx.minimaxRegret 𝒜₁ T :=
  le_iInf₂ fun A hA => iInf₂_le A (hsub hA)

end AdvOnlineContext

/-! ## 4. Random sample-size / stopping-time context -/

/-- Random-size sequential context pairing a stream with an adapted `WithTop ℕ`-valued stopping
time that is almost surely finite. -/
structure RandomSizeContext (X Y O Θ : Type*) [MeasurableSpace X] [MeasurableSpace Y] where
  population : Measure X
  task : Kernel X Y
  stream : StreamSampling X Y
  stoppingTime : (ℕ → X × Y) → WithTop ℕ
  isStoppingTime :
    MeasureTheory.IsStoppingTime (RandomSize.prefixFiltration (X := X) (Y := Y)) stoppingTime
  ae_finite : ∀ᵐ ω ∂stream, stoppingTime ω ≠ ⊤
  model : Θ → X → O
  loss : O → Y → ℝ

namespace RandomSizeContext

variable {X Y O Θ : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- `ℕ`-valued truncation of the almost-surely finite stopping time (defaults to `0` on the
null event `stoppingTime ω = ⊤`). -/
def finiteTime (ctx : RandomSizeContext X Y O Θ) (ω : ℕ → X × Y) : ℕ :=
  (ctx.stoppingTime ω).untopD 0

/-- Induced random-size dataset law on `Σ n : ℕ, Fin n → X × Y`. -/
def sampling (ctx : RandomSizeContext X Y O Θ) : RandomSizeSampling X Y :=
  RandomSize.ofRandomIndex ctx.finiteTime ctx.stream

/-- Almost surely, the `WithTop ℕ` stopping time coincides with its `ℕ`-valued coercion
`finiteTime`. -/
theorem stoppingTime_eq_coe_ae (ctx : RandomSizeContext X Y O Θ) :
    ∀ᵐ ω ∂ctx.stream, ctx.stoppingTime ω = (ctx.finiteTime ω : WithTop ℕ) := by
  filter_upwards [ctx.ae_finite] with ω hω
  unfold finiteTime
  cases h : ctx.stoppingTime ω with
  | top => exact absurd h hω
  | coe n => rfl

end RandomSizeContext

/-! ## 5. Factored adaptive context (`adaptive-data`, fixing monolith coupling) -/

/-- Factored adaptive interaction context separating the learner's internal memory `Mem` and
chosen `Action` from the environment's observation kernel `env : ℕ → Kernel Action Obs`
(which depends only on `Action`, never on internal learner memory), plus reward and benchmark
actions. -/
structure AdaptiveFactoredContext (Mem Action Obs : Type*)
    [MeasurableSpace Mem] [MeasurableSpace Action] [MeasurableSpace Obs] where
  initMem : Measure Mem
  policy : (t : ℕ) → Kernel Mem Action
  memUpdate : (t : ℕ) → Kernel (Mem × Action × Obs) Mem
  env : (t : ℕ) → Kernel Action Obs
  reward : Action → Obs → ℝ
  benchmarkActions : Set Action

namespace AdaptiveFactoredContext

variable {Mem Action Obs : Type*}
  [MeasurableSpace Mem] [MeasurableSpace Action] [MeasurableSpace Obs]

/-- Expected reward of taking action `a` at round `t`. -/
def expectedReward (ctx : AdaptiveFactoredContext Mem Action Obs) (t : ℕ) (a : Action) : ℝ :=
  ∫ o, ctx.reward a o ∂(ctx.env t a)

/-- Best expected reward achievable among benchmark actions at round `t` (valued in `EReal`). -/
def bestBenchmarkReward (ctx : AdaptiveFactoredContext Mem Action Obs) (t : ℕ) : EReal :=
  ⨆ a ∈ ctx.benchmarkActions, (ctx.expectedReward t a : EReal)

end AdaptiveFactoredContext

/-! ## 6. Autoregressive sequence and in-context learning contexts -/

/-- Decoding regime for autoregressive sequence models: teacher-forcing (conditioning on ground-
truth prefixes) vs. closed-loop (conditioning on the model's own generated rollout). -/
inductive DecodeMode
  | teacherForcing
  | closedLoop
  deriving DecidableEq, Repr

/-- Autoregressive sequence learning context over token alphabet `V`, prompt length `contextLen`,
and rollout horizon `horizon`. -/
structure SeqContext (V Θ : Type*) [MeasurableSpace V] where
  contextLen : ℕ
  horizon : ℕ
  promptLaw : Measure (Fin contextLen → V)
  nextTokenKernel : (t : ℕ) → Kernel (Fin (contextLen + t) → V) V
  modelKernel : Θ → (t : ℕ) → Kernel (Fin (contextLen + t) → V) V
  tokenLoss : V → V → ℝ
  decodeMode : DecodeMode

/-- Two-level in-context learning (ICL) context enriching `SeqContext` with a meta-distribution
over latent tasks and task-conditioned prompt and next-token kernels. -/
structure ICLContext (TaskParam V Θ : Type*) [MeasurableSpace TaskParam] [MeasurableSpace V] where
  seq : SeqContext V Θ
  metaTaskLaw : Measure TaskParam
  taskPromptKernel : Kernel TaskParam (Fin seq.contextLen → V)
  taskNextToken : TaskParam → (t : ℕ) → Kernel (Fin (seq.contextLen + t) → V) V

/-! ## 7. Split generative modeling contexts (respecting the structural extension DAG) -/

/-- Purely measurable generative modeling context (`Δ_meas` / `Δ_prob` only — zero metric or
differentiability assumptions; unlocks TV and `InformationTheory.klDiv`). -/
structure GenMeasContext (X Θ : Type*) [MeasurableSpace X] where
  dataLaw : Measure X
  genLaw : Θ → Measure X

/-- Metric + Borel generative modeling context (`Δ_metric ∨_Borel Δ_prob`; unlocks Wasserstein
`W₁` and `W₂`). -/
structure GenMetricContext (X Θ : Type*)
    [PseudoEMetricSpace X] [MeasurableSpace X] [BorelSpace X] where
  toMeas : GenMeasContext X Θ

/-- Score-based / diffusion generative modeling context on an inner-product space, adding a
forward noising semigroup, parameterized score network, ground-truth score, and time weights. -/
structure GenDiffContext (E Θ : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] where
  toMetric : GenMetricContext E Θ
  forwardSemigroup : ℝ → Kernel E E
  scoreNet : Θ → ℝ → E → E
  trueScore : ℝ → E → E
  timeWeight : ℝ → ℝ≥0∞
  horizon : ℝ

/-- Latent-variable generative context (VAEs, normalizing flows, latent diffusion) with latent
prior `p(z)`, decoder kernel `p_θ(x | z)`, and amortized encoder kernel `q_φ(z | x)`. -/
structure GenLatentContext (X Z Θ Φ : Type*) [MeasurableSpace X] [MeasurableSpace Z] where
  dataLaw : Measure X
  latentPrior : Measure Z
  decoder : Θ → Kernel Z X
  encoder : Φ → Kernel X Z

namespace GenLatentContext

variable {X Z Θ Φ : Type*} [MeasurableSpace X] [MeasurableSpace Z]

/-- Marginal generated data distribution `p_θ(x) = ∫ p_θ(x | z) dp(z)`. -/
def marginalGen (ctx : GenLatentContext X Z Θ Φ) (θ : Θ) : Measure X :=
  ctx.decoder θ ∘ₘ ctx.latentPrior

/-- Forget latent structure to obtain the induced measurable generative context. -/
def toGenMeas (ctx : GenLatentContext X Z Θ Φ) : GenMeasContext X Θ where
  dataLaw := ctx.dataLaw
  genLaw := ctx.marginalGen

/-- If the latent prior is a probability measure and the decoder is a Markov kernel, the marginal
generated law is a probability measure. -/
theorem isProbabilityMeasure_marginalGen (ctx : GenLatentContext X Z Θ Φ) (θ : Θ)
    [IsProbabilityMeasure ctx.latentPrior] [IsMarkovKernel (ctx.decoder θ)] :
    IsProbabilityMeasure (ctx.marginalGen θ) := by
  unfold marginalGen
  infer_instance

end GenLatentContext

/-! ## 8. Multi-distribution / group-DRO context (`multi-distribution`) -/

/-- Multi-distribution learning context with group-indexed populations and tasks `{P_g, K_g}`
and worst-group DRO risk. -/
structure MultiDistContext (G X Y O Θ : Type*) [MeasurableSpace X] [MeasurableSpace Y] (n : ℕ) where
  populations : G → Measure X
  tasks : G → Kernel X Y
  samplings : G → Measure (Fin n → X × Y)
  model : Θ → X → O
  loss : O → Y → ℝ

namespace MultiDistContext

variable {G X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ}

/-- One-example law for group `g`. -/
def groupLaw (ctx : MultiDistContext G X Y O Θ n) (g : G) : Measure (X × Y) :=
  dataLaw (ctx.populations g) (ctx.tasks g)

/-- `ℝ≥0∞`-valued Lebesgue risk of parameter `θ` on group `g`. -/
def groupEnnRisk (ctx : MultiDistContext G X Y O Θ n) (g : G) (θ : Θ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (ctx.loss (ctx.model θ z.1) z.2) ∂(ctx.groupLaw g)

/-- Worst-group (DRO) `ℝ≥0∞`-valued risk across all groups `g : G`. -/
def worstGroupEnnRisk (ctx : MultiDistContext G X Y O Θ n) (θ : Θ) : ℝ≥0∞ :=
  ⨆ g : G, ctx.groupEnnRisk g θ

/-- Every individual group risk is bounded above by the worst-group risk. -/
theorem groupEnnRisk_le_worstGroupEnnRisk (ctx : MultiDistContext G X Y O Θ n) (g : G) (θ : Θ) :
    ctx.groupEnnRisk g θ ≤ ctx.worstGroupEnnRisk θ :=
  le_iSup (fun g' => ctx.groupEnnRisk g' θ) g

/-- Embed any fixed-population `Setting` as a single-group (`G = Unit`) `MultiDistContext`. -/
def ofSetting [MeasurableSpace U] (s : Setting X Y O Θ U n) :
    MultiDistContext Unit X Y O Θ n where
  populations := fun _ => s.population
  tasks := fun _ => s.task
  samplings := fun _ => s.sampling
  model := s.model
  loss := s.loss

/-- For a single-group embedding of a `Setting`, worst-group DRO risk coincides exactly with
`ennRisk s θ`. -/
theorem singleGroup_eq_setting [MeasurableSpace U] (s : Setting X Y O Θ U n) (θ : Θ) :
    (ofSetting s).worstGroupEnnRisk θ = ennRisk s θ := by
  unfold worstGroupEnnRisk groupEnnRisk groupLaw ofSetting ennRisk Setting.law Setting.pointLoss
  exact le_antisymm (iSup_le fun _ => le_rfl) (le_iSup (fun _ : Unit => _) ())

end MultiDistContext

/-! ## 9. Two-stage pretrain / LoRA adaptation context -/

/-- Two-stage pretraining and constrained parameter adaptation context (covering fine-tuning,
prefix tuning, and low-rank LoRA updates `θ_pre ⊕ Δθ`). -/
structure AdaptContext (X Y O Θ ΔΘ U : Type*) [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] (n : ℕ) where
  pretrainSetting : Setting X Y O Θ U n
  combine : Θ → ΔΘ → Θ
  zeroDelta : ΔΘ
  combine_zero : ∀ θ : Θ, combine θ zeroDelta = θ
  adaptBudget : Set ΔΘ
  pretrainParam : Θ
  adaptLaw : Measure (X × Y)

namespace AdaptContext

variable {X Y O Θ ΔΘ U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace U] {n : ℕ}

/-- Predictor obtained by applying adaptation delta `δ` to the pretrained parameter. -/
def adaptedModel (ctx : AdaptContext X Y O Θ ΔΘ U n) (δ : ΔΘ) : X → O :=
  ctx.pretrainSetting.model (ctx.combine ctx.pretrainParam δ)

/-- Downstream `ℝ≥0∞`-valued Lebesgue risk after applying adaptation delta `δ`. -/
def adaptEnnRisk (ctx : AdaptContext X Y O Θ ΔΘ U n) (δ : ΔΘ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (ctx.pretrainSetting.loss (ctx.adaptedModel δ z.1) z.2) ∂ctx.adaptLaw

/-- Applying the zero adaptation delta recovers the exact pretrained model. -/
theorem zeroDelta_eq_pretrain (ctx : AdaptContext X Y O Θ ΔΘ U n) :
    ctx.adaptedModel ctx.zeroDelta = ctx.pretrainSetting.model ctx.pretrainParam := by
  unfold adaptedModel
  rw [ctx.combine_zero]

/-- Under no distribution shift (`adaptLaw = pretrainSetting.law`), the zero adaptation delta
has the exact same `ennRisk` as the pretrained parameter. -/
theorem zeroDelta_ennRisk_eq_pretrain (ctx : AdaptContext X Y O Θ ΔΘ U n)
    (hlaw : ctx.adaptLaw = ctx.pretrainSetting.law) :
    ctx.adaptEnnRisk ctx.zeroDelta = ennRisk ctx.pretrainSetting ctx.pretrainParam := by
  unfold adaptEnnRisk ennRisk Setting.pointLoss
  rw [ctx.zeroDelta_eq_pretrain, hlaw]

end AdaptContext

/-! ## 10. Two-player saddle / minimax context (`minimax-objective`) -/

/-- Two-player minimax / maximin saddle problem (adversarial training, GANs, distributionally
robust optimization) with explicit domains and `EReal`-valued equilibrium values. -/
structure SaddleContext (Θ₁ Θ₂ : Type*) where
  domain₁ : Set Θ₁
  domain₂ : Set Θ₂
  payoff : Θ₁ → Θ₂ → ℝ

namespace SaddleContext

variable {Θ₁ Θ₂ : Type*}

/-- Upper saddle value `inf_{θ₁ ∈ D₁} sup_{θ₂ ∈ D₂} payoff(θ₁, θ₂)` in `EReal`. -/
def minimaxVal (ctx : SaddleContext Θ₁ Θ₂) : EReal :=
  ⨅ θ₁ ∈ ctx.domain₁, ⨆ θ₂ ∈ ctx.domain₂, (ctx.payoff θ₁ θ₂ : EReal)

/-- Lower saddle value `sup_{θ₂ ∈ D₂} inf_{θ₁ ∈ D₁} payoff(θ₁, θ₂)` in `EReal`. -/
def maximinVal (ctx : SaddleContext Θ₁ Θ₂) : EReal :=
  ⨆ θ₂ ∈ ctx.domain₂, ⨅ θ₁ ∈ ctx.domain₁, (ctx.payoff θ₁ θ₂ : EReal)

/-- Nash / saddle duality gap at a strategy pair `(θ₁, θ₂)`. -/
def dualityGap (ctx : SaddleContext Θ₁ Θ₂) (θ₁ : Θ₁) (θ₂ : Θ₂) : EReal :=
  (⨆ ψ₂ ∈ ctx.domain₂, (ctx.payoff θ₁ ψ₂ : EReal)) -
    (⨅ ψ₁ ∈ ctx.domain₁, (ctx.payoff ψ₁ θ₂ : EReal))

/-- **Weak minimax duality**: `maximinVal ≤ minimaxVal` unconditionally in `EReal`. -/
theorem maximin_le_minimax (ctx : SaddleContext Θ₁ Θ₂) :
    ctx.maximinVal ≤ ctx.minimaxVal := by
  unfold maximinVal minimaxVal
  refine iSup₂_le fun θ₂ hθ₂ => le_iInf₂ fun θ₁ hθ₁ => ?_
  calc (⨅ ψ₁ ∈ ctx.domain₁, (ctx.payoff ψ₁ θ₂ : EReal))
      ≤ (ctx.payoff θ₁ θ₂ : EReal) := iInf₂_le θ₁ hθ₁
    _ ≤ ⨆ ψ₂ ∈ ctx.domain₂, (ctx.payoff θ₁ ψ₂ : EReal) :=
        le_iSup₂ (f := fun ψ₂ (_ : ψ₂ ∈ ctx.domain₂) => (ctx.payoff θ₁ ψ₂ : EReal)) θ₂ hθ₂

end SaddleContext

/-! ## 11. Paired comparison context (`relative-claim`) -/

/-- Paired learning context comparing two systems with possibly distinct parameter spaces,
optimizer state spaces, and sample sizes `(Θ₁, U₁, n₁)` vs `(Θ₂, U₂, n₂)` on the same world
`(X, Y, O, population, task, loss)`. Strictly generalizes fixed-`(U, Θ)` `Setting.withAlgorithm`. -/
structure PairedContext (X Y O Θ₁ U₁ Θ₂ U₂ : Type*)
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U₁] [MeasurableSpace U₂]
    (n₁ n₂ : ℕ) where
  population : Measure X
  task : Kernel X Y
  loss : O → Y → ℝ
  sampling₁ : Measure (Fin n₁ → X × Y)
  model₁ : Θ₁ → X → O
  algorithm₁ : Algorithm (Fin n₁ → X × Y) U₁ Θ₁
  sampling₂ : Measure (Fin n₂ → X × Y)
  model₂ : Θ₂ → X → O
  algorithm₂ : Algorithm (Fin n₂ → X × Y) U₂ Θ₂

namespace PairedContext

variable {X Y O Θ₁ U₁ Θ₂ U₂ Θ U : Type*}
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U₁] [MeasurableSpace U₂]
  [MeasurableSpace U] {n₁ n₂ n : ℕ}

/-- First learning system extracted as an `Assumptions.Setting`. -/
def left (ctx : PairedContext X Y O Θ₁ U₁ Θ₂ U₂ n₁ n₂) : Setting X Y O Θ₁ U₁ n₁ where
  population := ctx.population
  task := ctx.task
  sampling := ctx.sampling₁
  model := ctx.model₁
  algorithm := ctx.algorithm₁
  loss := ctx.loss

/-- Second learning system extracted as an `Assumptions.Setting`. -/
def right (ctx : PairedContext X Y O Θ₁ U₁ Θ₂ U₂ n₁ n₂) : Setting X Y O Θ₂ U₂ n₂ where
  population := ctx.population
  task := ctx.task
  sampling := ctx.sampling₂
  model := ctx.model₂
  algorithm := ctx.algorithm₂
  loss := ctx.loss

/-- Both halves of a `PairedContext` share the exact same one-example data law. -/
theorem shared_law (ctx : PairedContext X Y O Θ₁ U₁ Θ₂ U₂ n₁ n₂) :
    ctx.left.law = ctx.right.law :=
  rfl

/-- Embed a single `Setting` paired with a second algorithm `A₂` (showing `PairedContext`
strictly generalizes `Setting.withAlgorithm`). -/
def ofSettingWithAlgorithm (s : Setting X Y O Θ U n)
    (A₂ : Algorithm (Fin n → X × Y) U Θ) :
    PairedContext X Y O Θ U Θ U n n where
  population := s.population
  task := s.task
  loss := s.loss
  sampling₁ := s.sampling
  model₁ := s.model
  algorithm₁ := s.algorithm
  sampling₂ := s.sampling
  model₂ := s.model
  algorithm₂ := A₂

/-- The left projection of `ofSettingWithAlgorithm s A₂` is `s`. -/
theorem ofSettingWithAlgorithm_left (s : Setting X Y O Θ U n)
    (A₂ : Algorithm (Fin n → X × Y) U Θ) :
    (ofSettingWithAlgorithm s A₂).left = s := by
  cases s
  rfl

/-- The right projection of `ofSettingWithAlgorithm s A₂` is `s.withAlgorithm A₂`. -/
theorem ofSettingWithAlgorithm_right (s : Setting X Y O Θ U n)
    (A₂ : Algorithm (Fin n → X × Y) U Θ) :
    (ofSettingWithAlgorithm s A₂).right = s.withAlgorithm A₂ := by
  cases s
  rfl

end PairedContext

/-! ## 12. `Filter`-indexed scaling family context (`learning-curve`) -/

/-- Multi-parameter scaling family indexed by an arbitrary Mathlib `Filter ι` (supporting `atTop`,
product filters, proportional `n/d → γ` regimes, and iterated limits) with index-dependent
parameter spaces, state spaces, and sample sizes. -/
structure ScaleContext (ι : Type u) (X Y O : Type v)
    [MeasurableSpace X] [MeasurableSpace Y] where
  limitFilter : Filter ι
  paramSpace : ι → Type w
  stateSpace : ι → Type w
  instMeasState : ∀ i, MeasurableSpace (stateSpace i)
  sampleSize : ι → ℕ
  setting : ∀ i, @Setting X Y O (paramSpace i) (stateSpace i) _ _ (instMeasState i) (sampleSize i)

namespace ScaleContext

variable {ι : Type u} {X Y O : Type v} [MeasurableSpace X] [MeasurableSpace Y]

/-- Best-in-class `ℝ≥0∞` risk curve along the scaling family. -/
def classRiskCurve (ctx : ScaleContext ι X Y O) (i : ι) : ℝ≥0∞ :=
  letI := ctx.instMeasState i
  ennClassRisk (ctx.setting i)

/-- Scaling-law asymptotic predicate: observable `obs i` decays as `c * (scale i) ^ (-α)` along
`ctx.limitFilter`. -/
def HasPowerLaw (ctx : ScaleContext ι X Y O) (obs scale : ι → ℝ) (α c : ℝ) : Prop :=
  Tendsto (fun i => obs i / (scale i) ^ (-α)) ctx.limitFilter (𝓝 c)

/-- Constant scaling family repeating a single setting along any filter `F`. -/
def const {Θ U : Type w} [MeasurableSpace U] {n : ℕ}
    (F : Filter ι) (s : Setting X Y O Θ U n) : ScaleContext ι X Y O where
  limitFilter := F
  paramSpace := fun _ => Θ
  stateSpace := fun _ => U
  instMeasState := fun _ => inferInstance
  sampleSize := fun _ => n
  setting := fun _ => s

/-- A constant scaling family has constant `classRiskCurve`, tending to `ennClassRisk s` along
its filter. -/
theorem const_tendsto_classRisk {Θ U : Type w} [MeasurableSpace U] {n : ℕ}
    (F : Filter ι) (s : Setting X Y O Θ U n) :
    Tendsto (const F s).classRiskCurve F (𝓝 (ennClassRisk s)) :=
  tendsto_const_nhds

end ScaleContext

/-! ## Orthogonal structural mixins (`Δ_param` .. `Δ_oracle`) -/

/-- `Δ_param`: Explicit parameterization / scaling map decoding raw parameters `Θ` to predictors
`X → O` with an explicit scaling factor (separating NTK, μP, mean-field, and residual scaling). -/
structure ParamMixin (Θ X O : Type*) where
  decode : Θ → X → O
  scaleFactor : ℝ

/-- `Δ_init`: Explicit initialization law and signal-propagation invariant (separate from the
optimizer update rule). -/
structure InitMixin (U : Type*) [MeasurableSpace U] where
  initLaw : Measure U
  prob_init : IsProbabilityMeasure initLaw
  varianceScale : ℝ
  invariant : U → Prop

/-- `Δ_eval`: Decoupled training surrogate loss vs. nonnegative deployment evaluation metric. -/
structure EvalMixin (O Y : Type*) where
  trainLoss : O → Y → ℝ
  evalMetric : O → Y → ℝ
  nonneg_eval : ∀ o y, 0 ≤ evalMetric o y

/-- `Δ_flow`: Continuous-time trajectory, drift/vector field, and stopping horizon (gradient flow,
Clarke inclusions, RRR plateau stopping). -/
structure FlowMixin (Θ : Type*) where
  traj : ℝ → Θ
  drift : ℝ → Θ → Θ
  stopTime : WithTop ℝ

/-- `Δ_singular`: Singular learning theory data — prior, potential `K(θ)`, inverse temperature
`β`, positive real log canonical threshold `λ`, and positive multiplicity `m`. -/
structure SingularMixin (Θ : Type*) [MeasurableSpace Θ] where
  prior : Measure Θ
  potential : Θ → ℝ
  beta : ℝ
  rlct : ℝ
  mult : ℕ
  rlct_pos : 0 < rlct
  mult_pos : 0 < mult

/-- `Δ_rep`: White-box factored intermediate representation `X → H → O` supporting localized
mechanistic interventions on the hidden space `H`. -/
structure RepMixin (Θ X H O : Type*) where
  featureMap : Θ → X → H
  head : Θ → H → O

namespace RepMixin

variable {Θ X H O : Type*}

/-- Output of the factored model under a hidden-state intervention `interv : H → H`. -/
def intervene (rep : RepMixin Θ X H O) (interv : H → H) (θ : Θ) (x : X) : O :=
  rep.head θ (interv (rep.featureMap θ x))

/-- The identity intervention leaves the factored model output unchanged. -/
theorem intervene_id (rep : RepMixin Θ X H O) (θ : Θ) (x : X) :
    rep.intervene id θ x = rep.head θ (rep.featureMap θ x) :=
  rfl

end RepMixin

/-- Multi-resource computational cost vector (`computation` misfit). -/
structure CostVector where
  params : ℝ≥0∞
  flops : ℝ≥0∞
  memory : ℝ≥0∞
  latency : ℝ≥0∞
  queries : ℝ≥0∞

instance : Add CostVector where
  add c₁ c₂ :=
    { params := c₁.params + c₂.params
      flops := c₁.flops + c₂.flops
      memory := c₁.memory + c₂.memory
      latency := c₁.latency + c₂.latency
      queries := c₁.queries + c₂.queries }

instance : LE CostVector where
  le c₁ c₂ :=
    c₁.params ≤ c₂.params ∧
      c₁.flops ≤ c₂.flops ∧
      c₁.memory ≤ c₂.memory ∧
      c₁.latency ≤ c₂.latency ∧
      c₁.queries ≤ c₂.queries

/-- `Δ_cost`: Multi-resource computational cost model attached to parameter / model objects. -/
structure CostMixin (Θ : Type*) where
  cost : Θ → CostVector

/-- `Δ_oracle`: Explicit query / statistical-query / memory-bounded oracle access model. -/
structure OracleMixin (X Y Query Answer : Type*) [MeasurableSpace X] [MeasurableSpace Y] where
  query : Query → Measure (X × Y) → Answer
  queryBudget : ℕ

end OpenTheory.Generative
