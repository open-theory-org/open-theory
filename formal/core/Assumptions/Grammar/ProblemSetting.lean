import Assumptions.Basic
import Assumptions.Extensions
import Assumptions.Grammar.Optimizer
import Assumptions.Grammar.Objective
import Foundations.Generative.ClaimGrammar
import Foundations.Generative.AtlasMeta

/-! # Unified Compositional Problem Descriptor (`Assumptions/Grammar/ProblemSetting.lean`)

Unifies the 6+1 assumption axes with the protocol extensions of `Assumptions/Extensions.lean`
(`StreamSampling`, `RandomSizeSampling`, `AdaptiveProtocol`), explicit `ScalingRegime`s,
the compositional `OptimizerSpec` (TorchLean optimizers), and the compositional `ObjectiveExpr`
(TorchLean losses + combinators), and bridges directly onto `Foundations.Generative.SettingKind`.

Also proves exact protocol-embedding bridges reusing `Assumptions.Stream.prefix_iid`,
`Assumptions.RandomSize.sizeLaw_ofFixed`, and `Assumptions.AdaptiveProtocol.exampleStream_eq_iid`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory OpenTheory.Assumptions OpenTheory.Generative

namespace OpenTheory.Assumptions.Grammar

/-- Complete data/interaction protocol axis unifying `Assumptions.Setting` with `Assumptions.Extensions`. -/
inductive ProtocolKind where
  | fixedSample (n : ℕ)
  | designBased (poolSize sampleSize : ℕ)
  | twoLawShift (n : ℕ)
  | multiDist (numGroups n : ℕ)
  | stream
  | randomSize
  | adaptive
  deriving DecidableEq, Repr

/-- Explicit scaling / order-of-limits regime over sample size, width, depth, steps, and horizon. -/
inductive ScalingRegime where
  | finite
  | widthLimit
  | sampleLimit
  | horizonLimit
  | jointComputeOptimal
  deriving DecidableEq, Repr

/-- Map any `(ProtocolKind, ObjectiveExpr)` pair canonically onto `SettingKind` in `ClaimGrammar`. -/
def canonicalSettingKind (p : ProtocolKind) (obj : ObjectiveExpr) : SettingKind :=
  if obj.isMinimax then
    match p with
    | .multiDist _ _ => .multiDistribution
    | _ => .minimaxGame
  else
    match p with
    | .fixedSample _ => .fixedSample
    | .designBased _ _ => .fixedSample
    | .twoLawShift _ => .twoLawShift
    | .multiDist _ _ => .multiDistribution
    | .stream => .stream
    | .randomSize => .stream
    | .adaptive => .adaptive

/-- Unified compositional problem descriptor tying Protocol, ScalingRegime, Optimizer, and Objective. -/
structure ProblemDescriptor where
  protocol : ProtocolKind
  regime : ScalingRegime := .finite
  optimizer : OptimizerSpec
  objective : ObjectiveExpr

namespace ProblemDescriptor

/-- Canonical `SettingKind` of a `ProblemDescriptor`. -/
def settingKind (pd : ProblemDescriptor) : SettingKind :=
  canonicalSettingKind pd.protocol pd.objective

/-- A fixed-sample descriptor with a non-minimax objective maps to `SettingKind.fixedSample`. -/
theorem settingKind_fixedSample_of_not_minimax (n : ℕ) (reg : ScalingRegime)
    (opt : OptimizerSpec) (obj : ObjectiveExpr) (h : obj.isMinimax = false) :
    (ProblemDescriptor.mk (.fixedSample n) reg opt obj).settingKind = .fixedSample := by
  simp [settingKind, canonicalSettingKind, h]

/-- A saddle objective always maps to `SettingKind.minimaxGame` outside `multiDist`. -/
theorem settingKind_saddle_fixedSample (n : ℕ) (reg : ScalingRegime)
    (opt : OptimizerSpec) (inner : ObjectiveExpr) :
    (ProblemDescriptor.mk (.fixedSample n) reg opt (.saddle inner)).settingKind = .minimaxGame := by
  simp [settingKind, canonicalSettingKind, ObjectiveExpr.isMinimax]

/-- A worst-group DRO objective on a `multiDist` protocol maps to `SettingKind.multiDistribution`. -/
theorem settingKind_worstGroup_multiDist (k n : ℕ) (reg : ScalingRegime)
    (opt : OptimizerSpec) (inner : ObjectiveExpr) :
    (ProblemDescriptor.mk (.multiDist k n) reg opt (.worstGroup k inner)).settingKind =
      .multiDistribution := by
  simp [settingKind, canonicalSettingKind, ObjectiveExpr.isMinimax]

/-- An adaptive protocol with a non-minimax objective maps to `SettingKind.adaptive`. -/
theorem settingKind_adaptive_of_not_minimax (reg : ScalingRegime)
    (opt : OptimizerSpec) (obj : ObjectiveExpr) (h : obj.isMinimax = false) :
    (ProblemDescriptor.mk .adaptive reg opt obj).settingKind = .adaptive := by
  simp [settingKind, canonicalSettingKind, h]

end ProblemDescriptor

/-! ## Protocol Embedding Theorems (Connecting `Setting` ↔ `Extensions`) -/

/-- An IID stream projected to its first `n` coordinates satisfies the fixed-`n` `Sampling.IID`
predicate of `Assumptions.Sampling` (via `Assumptions.Stream.prefix_iid`). -/
theorem stream_prefix_recovers_fixed_iid {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] (n : ℕ) :
    Sampling.IID ρ (Stream.firstK n (Stream.iid ρ)) :=
  Stream.prefix_iid ρ n

/-- Embedding a fixed-`n` sampling law into `RandomSizeSampling` concentrates the size marginal
at `Measure.dirac n` (via `Assumptions.RandomSize.sizeLaw_ofFixed`). -/
theorem randomSize_ofFixed_preserves_size {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (n : ℕ) (S : Measure (Fin n → X × Y)) [IsProbabilityMeasure S] :
    RandomSize.sizeLaw (RandomSize.ofFixed n S) = Measure.dirac n :=
  RandomSize.sizeLaw_ofFixed n S

/-- An adaptive protocol whose example kernels are constantly `ρ` (ignoring both history
and learner state) reduces exactly to an IID stream
(via `Assumptions.AdaptiveProtocol.exampleStream_eq_iid`). -/
theorem adaptive_constant_reduces_to_iid {X Y U : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    (P : AdaptiveProtocol X Y U)
    [IsProbabilityMeasure P.initState]
    [IsMarkovKernel P.initData]
    [∀ t, IsMarkovKernel (P.stateStep t)]
    [∀ t, IsMarkovKernel (P.dataStep t)]
    {ρ : Measure (X × Y)} [IsProbabilityMeasure ρ]
    (hinit : ∀ u, P.initData u = ρ)
    (hstep : ∀ t h u, P.dataStep t (h, u) = ρ) :
    P.exampleStream = Stream.iid ρ :=
  P.exampleStream_eq_iid hinit hstep

/-- Pure-Lean `AtlasModuleManifest` registering the compositional `Assumptions.Grammar.*`
modules with the Layer 2 Atlas Engine (zero edits to `tools/generative/`). -/
def assumptionsGrammarManifest : AtlasModuleManifest :=
  { manifestId := "manifest_assumptions_grammar"
    scope := .coreGeneral
    coveredModules := [
      "Assumptions.Grammar.Optimizer",
      "Assumptions.Grammar.Objective",
      "Assumptions.Grammar.ProblemSetting"
    ]
    recipes := [
      { id := "recipe_optimizer_weight_decay_det"
        contextId := "ctx_training_dynamics"
        compositionAxis := "algorithm-optimizer"
        combinatorExpr := "reparam(withWeightDecay, OptimizerSpec)"
        combinators := ["reparam"]
        inputAtoms := ["InitSpec", "BatchSpec", "UpdateAtom(TorchLean Optim.*)", "ParamModifier"]
        composedOutput := "OptimizerSpec -> Assumptions.Algorithm"
        preservedProperty := "isDeterministic preserved & AdamW(wd=0) reduces to Adam"
        leanDecls := [
          "OpenTheory.Assumptions.Grammar.OptimizerSpec.withWeightDecay_preserves_isDeterministic",
          "OpenTheory.Assumptions.Grammar.torchAdamW_zero_wd_reduces_to_adam"
        ]
        notes := "Compositional TorchLean optimizer modifiers preserve determinism and reduce AdamW(wd=0) to Adam." },
      { id := "recipe_objective_regularized_nonneg"
        contextId := "ctx_setting_wellposed"
        compositionAxis := "objective-loss"
        combinatorExpr := "comp(addReg, LossAtom)"
        combinators := ["comp"]
        inputAtoms := ["LossAtom(TorchLean NN.Spec.Layers.Loss)", "RegAtom"]
        composedOutput := "ObjectiveExpr -> Assumptions.Objective"
        preservedProperty := "Nonneg & Bounded01 preserved across loss atoms and nonnegative regularizers"
        leanDecls := [
          "OpenTheory.Assumptions.Grammar.ObjectiveExpr.regularized_loss_nonneg",
          "OpenTheory.Assumptions.Grammar.LossAtom.evalScalar_mse_is_squared",
          "OpenTheory.Assumptions.Grammar.LossAtom.evalScalar_zeroOne_bounded01"
        ]
        notes := "Compositional TorchLean loss atoms + regularization combinator preserve nonnegativity and connect directly to Assumptions.Objective." },
      { id := "recipe_protocol_extensions_embedding"
        contextId := "ctx_expanded_assumptions"
        compositionAxis := "sampling-protocol"
        combinatorExpr := "scan(ProtocolKind, Setting <-> Extensions)"
        combinators := ["scan"]
        inputAtoms := ["Setting", "StreamSampling", "RandomSizeSampling", "AdaptiveProtocol"]
        composedOutput := "ProblemDescriptor -> SettingKind"
        preservedProperty := "Exact IID prefix, Dirac fixed-size marginal, and constant-kernel reduction"
        leanDecls := [
          "OpenTheory.Assumptions.Grammar.stream_prefix_recovers_fixed_iid",
          "OpenTheory.Assumptions.Grammar.randomSize_ofFixed_preserves_size",
          "OpenTheory.Assumptions.Grammar.adaptive_constant_reduces_to_iid"
        ]
        notes := "Unifies fixed-sample Setting with StreamSampling, RandomSizeSampling, and AdaptiveProtocol via exact reduction theorems." }
    ] }

end OpenTheory.Assumptions.Grammar
