import Assumptions.Basic
import Assumptions.Algorithm
import Assumptions.Generative.Optimizers
import NN.Runtime.Optim.Optimizers

/-! # Compositional Deep-Learning Optimizer Grammar (`Assumptions/Grammar/Optimizer.lean`)

Mirroring `Models.Grammar.Arch` for the Architecture axis, this module provides a closed,
compositional grammar for the **Algorithm (neural-network optimizer)** axis directly over
TorchLean's verified neural-network optimizer updates (`Optim.GD`, `Optim.SGD`, `Optim.MomentumSGD`,
`Optim.Adam`, `Optim.AdamW`, `Optim.RMSProp`, `Optim.AdaGrad`, `Optim.Adadelta`, `Optim.Muon`,
`Optim.GaLore`, plus continuous-time `GradientFlow`).

An `OptimizerSpec` decomposes a deep-learning training recipe into 6 orthogonal slots:
1. `init : InitSpec` — parameter initialization (`Gaussian`, `FanScaled`, `Xavier`, `Orthogonal`,
   `MuP`, `SmallInit`, `Pretrained`, `Deterministic`, `Zero`)
2. `batch : BatchSpec` — gradient batching (`FullBatch`, `IIDMiniBatch`, `WOREpoch`, `Stream`,
   `DPNoisy`)
3. `update : UpdateAtom` — TorchLean optimizer update atom (`11` atoms)
4. `schedule : ScheduleSpec` — learning-rate schedule
5. `modifier : ParamModifier` — decoupled weight decay, gradient clipping, LoRA adapter, EMA,
   or projection
6. `horizon : HorizonSpec` — fixed steps `T`, continuous flow time, or data-dependent stopping rule

Every composed `OptimizerSpec` carries decidable structural predicates (`isDeterministic`,
`usesMomentum`, `usesAdaptivePrecond`, `usesWeightDecay`, `usesLowRankAdapter`,
`isContinuousTime`) and bridges directly to `Assumptions.Algorithm` and
`Assumptions.Generative.Optimizers`.
-/

noncomputable section

open MeasureTheory TorchLean Spec OpenTheory.Assumptions OpenTheory.Generative

namespace OpenTheory.Assumptions.Grammar

/-- Weight initialization primitives for neural-network parameter packs. -/
inductive InitSpec where
  | zero
  | deterministic
  | gaussian
  | fanScaled
  | xavier
  | orthogonal
  | mup
  | smallInit
  | pretrained
  deriving DecidableEq, Repr

/-- Mini-batch and gradient-noise estimation primitives. -/
inductive BatchSpec where
  | fullBatch
  | iidMiniBatch (batchSize : ℕ)
  | worEpoch (batchSize : ℕ)
  | stream
  | dpNoisy (batchSize : ℕ)
  deriving DecidableEq, Repr

/-- Closed set of deep-learning optimizer update atoms, aligned 1-to-1 with TorchLean `Optim.*`
plus continuous-time `gradientFlow`. -/
inductive UpdateAtom where
  | gd
  | sgd
  | momentumSgd
  | adam
  | adamW
  | rmsProp
  | adaGrad
  | adadelta
  | muon
  | gaLore
  | gradientFlow
  deriving DecidableEq, Repr

/-- Learning-rate schedule primitives. -/
inductive ScheduleSpec where
  | constant
  | cosine
  | warmupDecay
  | stepDecay
  | adaptive
  deriving DecidableEq, Repr

/-- Parameter and gradient transformation modifiers composed onto an optimizer update. -/
inductive ParamModifier where
  | none
  | weightDecay
  | gradClip
  | lora (rank : ℕ)
  | ema
  | projection
  deriving DecidableEq, Repr

/-- Training horizon / stopping-rule primitives. -/
inductive HorizonSpec where
  | fixedSteps (steps : ℕ)
  | continuousTime
  | stoppingRule
  deriving DecidableEq, Repr

/-- Complete list of all 11 deep-learning optimizer update atoms. -/
def allUpdateAtoms : List UpdateAtom :=
  [ .gd, .sgd, .momentumSgd, .adam, .adamW, .rmsProp,
    .adaGrad, .adadelta, .muon, .gaLore, .gradientFlow ]

/-- Exact cardinality of the closed `UpdateAtom` set. -/
theorem allUpdateAtoms_length : allUpdateAtoms.length = 11 := rfl

/-- Whether an `UpdateAtom` is backed by a discrete TorchLean `Optim.*` update map. -/
def UpdateAtom.isTorchDiscrete : UpdateAtom → Bool
  | .gradientFlow => false
  | _ => true

/-- Whether an `UpdateAtom` maintains first-order momentum state. -/
def UpdateAtom.usesMomentum : UpdateAtom → Bool
  | .momentumSgd => true
  | .adam => true
  | .adamW => true
  | .muon => true
  | .gaLore => true
  | _ => false

/-- Whether an `UpdateAtom` applies adaptive diagonal/matrix preconditioning. -/
def UpdateAtom.usesAdaptivePrecond : UpdateAtom → Bool
  | .adam => true
  | .adamW => true
  | .rmsProp => true
  | .adaGrad => true
  | .adadelta => true
  | .muon => true
  | .gaLore => true
  | _ => false

/-- Compositional neural-network optimizer specification. -/
structure OptimizerSpec where
  init : InitSpec
  batch : BatchSpec
  update : UpdateAtom
  schedule : ScheduleSpec := .constant
  modifier : ParamModifier := .none
  horizon : HorizonSpec := .fixedSteps 1
  deriving DecidableEq, Repr

namespace OptimizerSpec

/-- Canonical full-batch deterministic GD recipe. -/
def fullBatchGD (steps : ℕ) (init : InitSpec := .deterministic) : OptimizerSpec :=
  { init := init, batch := .fullBatch, update := .gd, horizon := .fixedSteps steps }

/-- Canonical mini-batch SGD recipe. -/
def miniBatchSGD (batchSize steps : ℕ) (init : InitSpec := .gaussian) : OptimizerSpec :=
  { init := init, batch := .iidMiniBatch batchSize, update := .sgd, horizon := .fixedSteps steps }

/-- Canonical AdamW recipe with decoupled weight decay. -/
def adamW (batchSize steps : ℕ) (init : InitSpec := .fanScaled) : OptimizerSpec :=
  { init := init, batch := .iidMiniBatch batchSize, update := .adamW,
    modifier := .weightDecay, horizon := .fixedSteps steps }

/-- Canonical Muon recipe for matrix-valued layers. -/
def muon (batchSize steps : ℕ) (init : InitSpec := .orthogonal) : OptimizerSpec :=
  { init := init, batch := .iidMiniBatch batchSize, update := .muon,
    horizon := .fixedSteps steps }

/-- Canonical continuous-time gradient flow recipe (for plateau / NTK / μP dynamics). -/
def gradientFlow (init : InitSpec := .smallInit) : OptimizerSpec :=
  { init := init, batch := .fullBatch, update := .gradientFlow, horizon := .continuousTime }

/-- Attach decoupled weight decay to any `OptimizerSpec`. -/
def withWeightDecay (o : OptimizerSpec) : OptimizerSpec :=
  { o with modifier := .weightDecay }

/-- Attach a low-rank LoRA adapter of rank `r` to any `OptimizerSpec`. -/
def withLoRA (o : OptimizerSpec) (r : ℕ) : OptimizerSpec :=
  { o with init := .pretrained, modifier := .lora r }

/-- Attach a data-dependent stopping rule to any `OptimizerSpec`. -/
def withStoppingRule (o : OptimizerSpec) : OptimizerSpec :=
  { o with horizon := .stoppingRule }

/-- Structural predicate: deterministic transition kernel (no mini-batch or DP noise). -/
def isDeterministic (o : OptimizerSpec) : Bool :=
  match o.batch with
  | .fullBatch => true
  | _ => false

/-- Structural predicate: uses first-order momentum. -/
def usesMomentum (o : OptimizerSpec) : Bool :=
  o.update.usesMomentum

/-- Structural predicate: uses adaptive gradient preconditioning. -/
def usesAdaptivePrecond (o : OptimizerSpec) : Bool :=
  o.update.usesAdaptivePrecond

/-- Structural predicate: uses decoupled weight decay. -/
def usesWeightDecay (o : OptimizerSpec) : Bool :=
  o.update == .adamW || o.modifier == .weightDecay

/-- Structural predicate: trains via a low-rank adapter (`LoRA`). -/
def usesLowRankAdapter (o : OptimizerSpec) : Bool :=
  match o.modifier with
  | .lora _ => true
  | _ => false

/-- Structural predicate: continuous-time ODE / gradient-flow idealization. -/
def isContinuousTime (o : OptimizerSpec) : Bool :=
  o.update == .gradientFlow || o.horizon == .continuousTime

/-- Structural predicate: uses maximal-update (`μP`) initialization scaling. -/
def usesMuPInit (o : OptimizerSpec) : Bool :=
  o.init == .mup

/-- Attaching weight decay preserves transition determinism. -/
theorem withWeightDecay_preserves_isDeterministic (o : OptimizerSpec) :
    o.withWeightDecay.isDeterministic = o.isDeterministic := rfl

/-- Attaching weight decay always sets `usesWeightDecay = true`. -/
theorem withWeightDecay_usesWeightDecay (o : OptimizerSpec) :
    o.withWeightDecay.usesWeightDecay = true := by
  simp [withWeightDecay, usesWeightDecay]

/-- Attaching a LoRA adapter preserves transition determinism and sets `usesLowRankAdapter = true`. -/
theorem withLoRA_properties (o : OptimizerSpec) (r : ℕ) :
    (o.withLoRA r).isDeterministic = o.isDeterministic ∧
      (o.withLoRA r).usesLowRankAdapter = true ∧
      (o.withLoRA r).init = .pretrained :=
  ⟨rfl, rfl, rfl⟩

/-- `adamW` carries momentum, adaptive preconditioning, and decoupled weight decay. -/
theorem adamW_structural_properties (batchSize steps : ℕ) (init : InitSpec) :
    (adamW batchSize steps init).usesMomentum = true ∧
      (adamW batchSize steps init).usesAdaptivePrecond = true ∧
      (adamW batchSize steps init).usesWeightDecay = true :=
  ⟨rfl, rfl, rfl⟩

/-- `fullBatchGD` is deterministic and discrete TorchLean-backed. -/
theorem fullBatchGD_properties (steps : ℕ) (init : InitSpec) :
    (fullBatchGD steps init).isDeterministic = true ∧
      (fullBatchGD steps init).update.isTorchDiscrete = true :=
  ⟨rfl, rfl⟩

end OptimizerSpec

/-! ## Semantic Bridges into `Assumptions.Algorithm` & TorchLean `Optim.*` -/

/-- The canonical TorchLean `sgdAlgorithm` realizes deterministic full-batch dynamics with
exact agreement with Hilbert-space `Optim.GD.step` and Dirac `stateLaw` after `t` steps. -/
theorem torchSGD_realizes_deterministic_gd {D : Type*} {s : Shape}
    [MeasurableSpace (SGDState s)]
    (lr : ℝ) (p₀ : Tensor ℝ s) (grad : ℕ → D → Tensor ℝ s → Tensor ℝ s)
    (hmeas : ∀ t d, Measurable ((sgdAlgorithm lr p₀ grad).step t d))
    (d : D) (t : ℕ) :
    (sgdAlgorithm lr p₀ grad).stateLaw d t =
        Measure.dirac (iterStep (sgdStep grad) ⟨Optim.SGD.init lr p₀, p₀⟩ d t) ∧
      ∀ u, (sgdStep grad t d u).parameters =
        Optim.GD.step u.optimizerState.learningRate (fun _ => grad t d u.parameters) u.parameters :=
  ⟨deterministic_stateLaw_eq_dirac
      (sgdAlgorithm_deterministicInit lr p₀ grad)
      (sgdAlgorithm_step_deterministic lr p₀ grad)
      hmeas d t,
   fun u => sgdAlgorithm_step_eq_gd grad t d u⟩

/-- Zero weight-decay reduction: TorchLean `AdamW` parameters at `weightDecay = 0` coincide
exactly with TorchLean `Adam` parameters and maintain exact `k`-step bias-correction counts. -/
theorem torchAdamW_zero_wd_reduces_to_adam {D : Type*} {s : Shape}
    (lr b₁ b₂ ε : ℝ) (p₀ : Tensor ℝ s)
    (grad : ℕ → D → Tensor ℝ s → Tensor ℝ s) (d : D) (k : ℕ) :
    (iterStep (adamWStep grad) ⟨Optim.AdamW.init lr 0 b₁ b₂ ε p₀, p₀⟩ d k).optimizerState.stepCount =
        (iterStep (adamStep grad) ⟨Optim.Adam.init lr b₁ b₂ ε p₀, p₀⟩ d k).optimizerState.stepCount ∧
      ∀ t (u : AdamWState s), u.optimizerState.weightDecay = 0 →
        (adamWStep grad t d u).parameters =
          (adamStep grad t d
            ⟨{ learningRate := u.optimizerState.learningRate
               beta1 := u.optimizerState.beta1
               beta2 := u.optimizerState.beta2
               epsilon := u.optimizerState.epsilon
               firstMoment := u.optimizerState.firstMoment
               secondMoment := u.optimizerState.secondMoment
               stepCount := u.optimizerState.stepCount }, u.parameters⟩).parameters := by
  refine ⟨?_, fun t u hwd => adamWAlgorithm_zero_wd_eq_adam_params grad t d u hwd⟩
  rw [adamWAlgorithm_iter_stepCount, adamAlgorithm_iter_stepCount]

end OpenTheory.Assumptions.Grammar

