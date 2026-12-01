import Assumptions.Task
import Models.Basic
import Models.Torch
import Models.Grammar.Features
import Models.Grammar.Graph
import Models.Grammar.StateSpace
import Models.Grammar.Zoo2
import Models.Grammar.Properties
import Models.Grammar.Components
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Probability.ConditionalProbability

/-! # Architecture axis: the parameterization `θ ↦ f_θ`

Primitives on `model : Θ → X → O`. Concrete families reuse the existing model layer: TorchLean
MLPs (`Models.Torch`) and the two-layer network (`Models.Basic`).

| Primitive | Meaning |
| --- | --- |
| `Realizes` | some parameter computes the target exactly |
| `FiniteClass`, `CountableClass` | finitely (countably) many parameters: a finite (countable) hypothesis class (Mathlib `Finite`, `Countable`) |
| `EquivariantModel` | every `f_θ` is equivariant (built-in symmetry) |
| `LipschitzInParams` | each output is Lipschitz in the parameters |
| `InputLipschitz` | each network is Lipschitz in its input |
| `TorchMLP` | `f_θ` is a two-layer TorchLean ReLU MLP |
| `TwoLayer` | `f_θ` is a `TwoLayerNet` with a fixed activation |

**Grammar.** An architecture is a term of the model grammar `Grammar.Arch`
(`Models/Grammar/Syntax.lean`), built from a closed set of atoms, each one named TorchLean
operation (`Models/Grammar/Atom.lean`). The zoo covers the core neural families, each term
proved equal to TorchLean's specification: two-layer MLP, residual MLP, autoencoder, two-block
CNN, Transformer encoder layer and stack, Transformer decoder and encoder–decoder, Elman RNN,
GRU, LSTM, two-layer GCN, diagonal S4, gated and selective Mamba, RNN sequence-to-sequence, VAE
(`Models/Grammar/{Feedforward,Transformer,Recurrent,Graph,StateSpace,Zoo2}.lean`). TorchLean
models outside this list (GAN, VQ-VAE, Hopfield, diffusion, and the classical models: GMM, HMM,
trees, k-NN, SVM, PCA, naive Bayes, linear and logistic regression) are not terms yet.

**Inclusion versus parameterization.** `ArchitectureIs t model` says that every `f_θ` is the term
`t` at some parameters (`model` maps *into* the family of `t`); it holds for `Θ = Empty` and for a
constant model. `ArchitectureExactly t model` adds that every parameter of `t` is reached, so
`θ ↦ f_θ` *is* the family of `t`. Statements that quantify over the whole family of predictors
(approximation, T2; lower bounds, T5) use `ArchitectureExactly`; upper bounds that hold for every
network of the family may use `ArchitectureIs`. A surjective decoding preserves the family of
predictors but not the geometry of the parameter space: it can change smoothness, gradients and
the effect of an optimizer update in `Θ`. So a training statement (T3) proved in the grammar's
parameters transfers to `Θ` only under conditions on the decoding (for example a smooth
bijection) and on the update rule; `ArchitectureExactly` alone does not give it. The named
families below are exact.

**Features are properties of the given term.** `DepthLE k t`, `WidthLE w t`, `HasResidual t`,
`UsesAttention t`, `WeightTied t` and `Recurrent t` say that the architecture is the term `t`
*and* `t` has the feature (read at live subterms, `Arch.Live`; weight tying among parameter
slots needed by live outputs, `Arch.TiedAt`). They never ask whether some term has the feature,
which would be vacuous. Depth is computed per wire (`Arch.depthOut`), so it does not depend on
where parameters are loaded; the cell of a zero-step scan never runs and counts for nothing.

| Primitive | Meaning |
| --- | --- |
| `ArchitectureIs t` | every `f_θ` is the term `t` at parameters decoded from `θ` |
| `ArchitectureExactly t` | the same, with the decoding onto the parameters of `t` |
| `ArchitectureIsPack t`, `ArchitectureExactlyPack t` | the same for multi-wire terms (recurrent models) |
| `DepthLE k t`, `WidthLE w t` (and `…Pack`) | the architecture is `t`, of depth `≤ k` (width `≤ w`) |
| `HasResidual t`, `UsesAttention t`, `WeightTied t` (and `…Pack`), `Recurrent t` | the architecture is `t` and `t` has the feature |
| `GrammarMLP`, `ResidualMLP`, `Autoencoder`, `CNN`, `TransformerEncoder`, `GCN`, `RNN`, `GRU`, `LSTM`, `S4`, `Mamba`, `TransformerEncoderDecoder`, `Seq2Seq`, `MlpVAE`, `SelectiveMamba` | the architecture is exactly the named term of the zoo |
| `ModelIsHom F` | every `f_θ` is a morphism of the Mathlib type `F` (the task generator `IsHom` applied to `f_θ`) |
| `ModelRespects s` | every `f_θ` is invariant under the relation `s` (generator `Respects`) |
| `PositivelyHomogeneous` | every `f_θ` is positively homogeneous of degree one in the input |
| `PiecewiseAffine` | every `f_θ` is continuous and agrees pointwise with one of finitely many affine maps | -/

noncomputable section
open TorchLean Spec

namespace OpenTheory.Assumptions.Architecture

variable {X O Θ : Type*}

/-- The architecture can represent `f` exactly. -/
def Realizes (model : Θ → X → O) (f : X → O) : Prop := ∃ θ, model θ = f

/-- Finitely many parameters: the architecture is a finite hypothesis class indexed by `Θ`
(Mathlib `Finite`; the bounds of finite-class learning theory count `Nat.card Θ`). -/
def FiniteClass (_model : Θ → X → O) : Prop := Finite Θ

/-- Countably many parameters: a countable hypothesis class (Mathlib `Countable`), the setting
of Occam bounds with prior weights. -/
def CountableClass (_model : Θ → X → O) : Prop := Countable Θ

/-- A finite class is countable. -/
theorem FiniteClass.countableClass {model : Θ → X → O} (h : FiniteClass model) :
    CountableClass model :=
  @Finite.to_countable Θ h

/-- Every network of the architecture is equivariant under the given actions. -/
def EquivariantModel {G : Type*} (act : G → X → X) (actO : G → O → O)
    (model : Θ → X → O) : Prop :=
  ∀ θ, Task.Equivariant act actO (model θ)

/-- Each output of the network is `L`-Lipschitz in the parameters. -/
def LipschitzInParams [PseudoEMetricSpace Θ] [PseudoEMetricSpace O] (L : NNReal)
    (model : Θ → X → O) : Prop :=
  ∀ x, LipschitzWith L (fun θ => model θ x)

/-- Each network of the architecture is Lipschitz in its input. -/
def InputLipschitz [PseudoEMetricSpace X] [PseudoEMetricSpace O] (model : Θ → X → O) : Prop :=
  ∀ θ, ∃ L, LipschitzWith L (model θ)

/-- Every network of the architecture is a two-layer TorchLean ReLU MLP, read from the parameters
by `decode` (inclusion: `decode` need not reach every MLP; see `GrammarMLP` for the exact
family). -/
def TorchMLP {d m o : ℕ} (model : Θ → Tensor ℝ [d] → Tensor ℝ [o]) : Prop :=
  ∃ decode : Θ → Torch.MLP d m o, ∀ θ, model θ = (decode θ).forward

/-- Every network of the architecture is a two-layer network with input dimension `d`, width `m`
and a fixed activation (inclusion: `decode` need not reach every such network). -/
def TwoLayer {d m : ℕ} (model : Θ → (Fin d → ℝ) → ℝ) : Prop :=
  ∃ decode : Θ → TwoLayerNet d m, (∀ θ θ', (decode θ).act = (decode θ').act) ∧
    ∀ θ, model θ = (decode θ).forward

/-- A TorchLean MLP architecture is Lipschitz in its input, for each parameter. -/
theorem TorchMLP.inputLipschitz {d m o : ℕ} {model : Θ → Tensor ℝ [d] → Tensor ℝ [o]}
    (h : TorchMLP (m := m) model) : InputLipschitz model := by
  obtain ⟨decode, hd⟩ := h
  exact fun θ => ⟨_, hd θ ▸ (decode θ).lipschitz⟩

/-! ## Architectures as grammar terms -/

section Grammar

open Grammar

/-- Every network of the architecture is the grammar term `t`: `f_θ` is `t` evaluated at the
parameters `decode θ`, over `ℝ` (inclusion of `θ ↦ f_θ` in the family of `t`). -/
def ArchitectureIs {ps : List Shape} {σ τ : Shape} (t : Arch ps [σ] [τ])
    (model : Θ → Tensor ℝ σ → Tensor ℝ τ) : Prop :=
  ∃ decode : Θ → TensorPack ℝ ps, ∀ θ, model θ = t.apply (decode θ)

/-- The architecture is exactly the family of the grammar term `t`: every parameter of `t` is
reached, and `f_θ` is `t` at the parameters `decode θ`. -/
def ArchitectureExactly {ps : List Shape} {σ τ : Shape} (t : Arch ps [σ] [τ])
    (model : Θ → Tensor ℝ σ → Tensor ℝ τ) : Prop :=
  ∃ decode : Θ → TensorPack ℝ ps, Function.Surjective decode ∧ ∀ θ, model θ = t.apply (decode θ)

/-- Every network of the architecture is the multi-wire grammar term `t` (for example a
recurrent model whose input is the initial state and the sequence). -/
def ArchitectureIsPack {ps ins outs : List Shape} (t : Arch ps ins outs)
    (model : Θ → TensorPack ℝ ins → TensorPack ℝ outs) : Prop :=
  ∃ decode : Θ → TensorPack ℝ ps, ∀ θ, model θ = t.eval (decode θ)

/-- The architecture is exactly the family of the multi-wire grammar term `t`. -/
def ArchitectureExactlyPack {ps ins outs : List Shape} (t : Arch ps ins outs)
    (model : Θ → TensorPack ℝ ins → TensorPack ℝ outs) : Prop :=
  ∃ decode : Θ → TensorPack ℝ ps, Function.Surjective decode ∧ ∀ θ, model θ = t.eval (decode θ)

variable {ps : List Shape} {σ τ : Shape}

/-- An exact parameterization is in particular an inclusion. -/
theorem ArchitectureExactly.architectureIs {t : Arch ps [σ] [τ]}
    {model : Θ → Tensor ℝ σ → Tensor ℝ τ} (h : ArchitectureExactly t model) :
    ArchitectureIs t model :=
  let ⟨decode, _, hd⟩ := h; ⟨decode, hd⟩

/-- An exact multi-wire parameterization is in particular an inclusion. -/
theorem ArchitectureExactlyPack.architectureIsPack {ins outs : List Shape} {t : Arch ps ins outs}
    {model : Θ → TensorPack ℝ ins → TensorPack ℝ outs} (h : ArchitectureExactlyPack t model) :
    ArchitectureIsPack t model :=
  let ⟨decode, _, hd⟩ := h; ⟨decode, hd⟩

/-- A term, read with its own parameters, is exactly its family. -/
theorem architectureExactly_self (t : Arch ps [σ] [τ]) :
    ArchitectureExactly t (fun p : TensorPack ℝ ps => t.apply p) :=
  ⟨fun p => p, Function.surjective_id, fun _ => rfl⟩

/-- A term, read with its own parameters, is exactly its multi-wire family. -/
theorem architectureExactlyPack_self {ins outs : List Shape} (t : Arch ps ins outs) :
    ArchitectureExactlyPack t (fun p : TensorPack ℝ ps => t.eval p) :=
  ⟨fun p => p, Function.surjective_id, fun _ => rfl⟩

/-! ### Features of the given term -/

/-- The architecture is `t`, whose depth (the largest number of parametrized operations on a path
from an input wire to an output wire, computed per wire by `Arch.depth`) is at most `k`. A
property of the given term `t`. -/
def DepthLE (k : ℕ) (t : Arch ps [σ] [τ]) (model : Θ → Tensor ℝ σ → Tensor ℝ τ) : Prop :=
  ArchitectureIs t model ∧ t.depth ≤ k

/-- The architecture is `t`, no stage of which carries more than `w` scalars. -/
def WidthLE (w : ℕ) (t : Arch ps [σ] [τ]) (model : Θ → Tensor ℝ σ → Tensor ℝ τ) : Prop :=
  ArchitectureIs t model ∧ t.width ≤ w

/-- The architecture is `t`, which has a live residual connection. -/
def HasResidual (t : Arch ps [σ] [τ]) (model : Θ → Tensor ℝ σ → Tensor ℝ τ) : Prop :=
  ArchitectureIs t model ∧ t.HasResidual

/-- The architecture is `t`, which has a live self- or cross-attention atom. -/
def UsesAttention (t : Arch ps [σ] [τ]) (model : Θ → Tensor ℝ σ → Tensor ℝ τ) : Prop :=
  ArchitectureIs t model ∧ t.UsesAttention

/-- The architecture is `t`, which reads one parameter tensor in two slots that live outputs both
need. -/
def WeightTied (t : Arch ps [σ] [τ]) (model : Θ → Tensor ℝ σ → Tensor ℝ τ) : Prop :=
  ArchitectureIs t model ∧ t.WeightTied

section Pack

variable {ins outs : List Shape}

/-- `DepthLE` for a multi-wire term. -/
def DepthLEPack (k : ℕ) (t : Arch ps ins outs)
    (model : Θ → TensorPack ℝ ins → TensorPack ℝ outs) : Prop :=
  ArchitectureIsPack t model ∧ t.depth ≤ k

/-- `WidthLE` for a multi-wire term. -/
def WidthLEPack (w : ℕ) (t : Arch ps ins outs)
    (model : Θ → TensorPack ℝ ins → TensorPack ℝ outs) : Prop :=
  ArchitectureIsPack t model ∧ t.width ≤ w

/-- `HasResidual` for a multi-wire term. -/
def HasResidualPack (t : Arch ps ins outs)
    (model : Θ → TensorPack ℝ ins → TensorPack ℝ outs) : Prop :=
  ArchitectureIsPack t model ∧ t.HasResidual

/-- `UsesAttention` for a multi-wire term. -/
def UsesAttentionPack (t : Arch ps ins outs)
    (model : Θ → TensorPack ℝ ins → TensorPack ℝ outs) : Prop :=
  ArchitectureIsPack t model ∧ t.UsesAttention

/-- `WeightTied` for a multi-wire term. -/
def WeightTiedPack (t : Arch ps ins outs)
    (model : Θ → TensorPack ℝ ins → TensorPack ℝ outs) : Prop :=
  ArchitectureIsPack t model ∧ t.WeightTied

/-- The architecture is the multi-wire term `t`, which has a live recurrence (a scan over
`T > 0` steps with a nonempty state). -/
def Recurrent (t : Arch ps ins outs)
    (model : Θ → TensorPack ℝ ins → TensorPack ℝ outs) : Prop :=
  ArchitectureIsPack t model ∧ t.IsRecurrent

end Pack

/-! ### The named architectures of the zoo (exact families) -/

/-- The two-layer ReLU MLP term. -/
def GrammarMLP (d m o : ℕ) (model : Θ → Tensor ℝ [d] → Tensor ℝ [o]) : Prop :=
  ArchitectureExactly (Zoo.mlp d m o) model

/-- The residual MLP block `x ↦ x + MLP(x)`. -/
def ResidualMLP (d m : ℕ) (model : Θ → Tensor ℝ [d] → Tensor ℝ [d]) : Prop :=
  ArchitectureExactly (Zoo.residualMlp d m) model

/-- The one-hidden-layer autoencoder with activation `k`. -/
def Autoencoder (d h : ℕ) (k : Activation.Kind) (model : Θ → Tensor ℝ [d] → Tensor ℝ [d]) :
    Prop :=
  ArchitectureExactly (Zoo.autoencoder d h k) model

/-- TorchLean's two-block convolutional network. -/
def CNN {d : ℕ} (config : Models.TwoBlockCnn.Config d) (inC : ℕ) (spatial : Tensor Nat [d])
    (hCfg : config.WF) (model : Θ → Tensor ℝ (Shape.ofList (inC :: Tensor.to spatial (List Nat))) →
      Tensor ℝ [config.outputSize]) : Prop :=
  ArchitectureExactly (Zoo.cnn config inC spatial hCfg) model

/-- A stack of `L` post-norm Transformer encoder layers (mask `mask`, stabilizer `ε`). -/
def TransformerEncoder (L n H d f : ℕ) (h₁ : n > 0) (h₂ : d > 0)
    (mask : Option (Tensor Bool [n, n])) (ε : ScalarConst)
    (model : Θ → Tensor ℝ [n, d] → Tensor ℝ [n, d]) : Prop :=
  ArchitectureExactly (Zoo.encoder L n H d f h₁ h₂ mask ε) model

/-- The two-layer graph convolutional network with mean readout. -/
def GCN (n i hd o : ℕ) (hn : n > 0) (model : Θ → Tensor ℝ [n, i] → Tensor ℝ [o]) : Prop :=
  ArchitectureExactly (Zoo.gcn2 n i hd o hn) model

/-- The Elman RNN unrolled over `T` steps (input: initial state and sequence). -/
def RNN (T d h : ℕ) (model : Θ → TensorPack ℝ [[h], [T, d]] → TensorPack ℝ [[T, h]]) : Prop :=
  ArchitectureExactlyPack (Zoo.rnn T d h) model

/-- The GRU unrolled over `T` steps. -/
def GRU (T d h : ℕ) (model : Θ → TensorPack ℝ [[h], [T, d]] → TensorPack ℝ [[T, h]]) : Prop :=
  ArchitectureExactlyPack (Zoo.gru T d h) model

/-- The LSTM unrolled over `T` steps. -/
def LSTM (T d h : ℕ)
    (model : Θ → TensorPack ℝ [[h], [h], [T, d]] → TensorPack ℝ [[h], [h], [T, h]]) : Prop :=
  ArchitectureExactlyPack (Zoo.lstm T d h) model

/-- The diagonal S4 layer over `T` steps. -/
def S4 (T i s o : ℕ) (model : Θ → TensorPack ℝ [[s], [T, i]] → TensorPack ℝ [[s], [T, o]]) :
    Prop :=
  ArchitectureExactlyPack (Zoo.s4 T i s o) model

/-- TorchLean's gated Mamba block over `T` steps. -/
def Mamba (T i s o : ℕ) (model : Θ → TensorPack ℝ [[s], [T, i]] → TensorPack ℝ [[s], [T, o]]) :
    Prop :=
  ArchitectureExactlyPack (Zoo.mamba T i s o) model

/-- The architecture is an `L`-layer encoder–decoder Transformer (`Zoo.transformer`, equal to
TorchLean's `Spec.Transformer` by `transformer_spec_eq`). -/
def TransformerEncoderDecoder (L n H d f : ℕ) (h₁ : n > 0) (h₂ : d > 0)
    (targetMask memoryMask : Option (Tensor Bool [n, n])) (ε : ScalarConst)
    (model : Θ → TensorPack ℝ [[n, d], [n, d]] → TensorPack ℝ [[n, d]]) : Prop :=
  ArchitectureExactlyPack (Zoo.transformer L n H d f h₁ h₂ targetMask memoryMask ε) model

/-- The architecture is an RNN encoder–decoder (`Zoo.seq2seq`, equal to TorchLean's
teacher-forced `Seq2SeqSpec.forwardTrainingOneHot` by `seq2seq_spec_eq`). -/
def Seq2Seq (srcLen tgtLen srcV tgtV d h : ℕ) (hTgt : tgtLen ≠ 0) (attnHeads : Option ℕ)
    (model : Θ → TensorPack ℝ [[srcLen, srcV], [tgtLen, tgtV]] → TensorPack ℝ [[tgtLen, tgtV]]) :
    Prop :=
  ArchitectureExactlyPack (Zoo.seq2seq srcLen tgtLen srcV tgtV d h hTgt attnHeads) model

/-- The architecture is a VAE with two-layer MLP encoder heads and decoder, the noise being an
input (`Zoo.mlpVae`, equal to TorchLean's `Generative.VAE.forward` by `mlpVae_spec_eq`). -/
def MlpVAE (d m z : ℕ) (model : Θ → TensorPack ℝ [[d], [z]] → TensorPack ℝ [[d]]) : Prop :=
  ArchitectureExactlyPack (Zoo.mlpVae d m z) model

/-- The architecture is a selective Mamba block (input-dependent discretization and causal
depthwise convolution; `Zoo.selectiveMamba`, equal to TorchLean's
`SelectiveMambaBlockSpec.runArray` by `selectiveMamba_spec_eq`). -/
def SelectiveMamba (T i d s o w : ℕ)
    (model : Θ → TensorPack ℝ [[d, s], [T, i]] → TensorPack ℝ [[d, s], [T, o]]) : Prop :=
  ArchitectureExactlyPack (Zoo.selectiveMamba T i d s o w) model

/-! ### Relations -/

/-- Read a TorchLean MLP from the grammar MLP's parameter pack. -/
def mlpOfPack {d m o : ℕ} : TensorPack ℝ (NN.GraphSpec.Models.mlpParams d m o) → Torch.MLP d m o
  | .cons w₁ (.cons b₁ (.cons w₂ (.cons b₂ .nil))) => ⟨⟨w₁, b₁⟩, ⟨w₂, b₂⟩⟩

theorem torchMlpParams_mlpOfPack {d m o : ℕ} (p : TensorPack ℝ (NN.GraphSpec.Models.mlpParams d m o)) :
    Zoo.torchMlpParams (mlpOfPack p) = p := by
  match p with
  | .cons w₁ (.cons b₁ (.cons w₂ (.cons b₂ .nil))) => rfl

/-- `TorchMLP` (every network is a two-layer TorchLean MLP) is inclusion in the grammar's MLP. -/
theorem torchMLP_iff_architectureIs_mlp {d m o : ℕ} (model : Θ → Tensor ℝ [d] → Tensor ℝ [o]) :
    TorchMLP (m := m) model ↔ ArchitectureIs (Zoo.mlp d m o) model := by
  constructor
  · rintro ⟨decode, hd⟩
    refine ⟨fun θ => Zoo.torchMlpParams (decode θ), fun θ => ?_⟩
    funext x
    rw [hd θ]
    exact (Zoo.mlp_torch_eq (decode θ) x).symm
  · rintro ⟨decode, hd⟩
    refine ⟨fun θ => mlpOfPack (decode θ), fun θ => ?_⟩
    funext x
    rw [hd θ, ← Zoo.mlp_torch_eq, torchMlpParams_mlpOfPack]

/-- The exact grammar MLP family is in particular a family of two-layer TorchLean MLPs. -/
theorem GrammarMLP.torchMLP {d m o : ℕ} {model : Θ → Tensor ℝ [d] → Tensor ℝ [o]}
    (h : GrammarMLP d m o model) : TorchMLP (m := m) model :=
  (torchMLP_iff_architectureIs_mlp model).2 h.architectureIs

/-- The grammar's MLP is Lipschitz in its input. -/
theorem GrammarMLP.inputLipschitz {d m o : ℕ} {model : Θ → Tensor ℝ [d] → Tensor ℝ [o]}
    (h : GrammarMLP d m o model) : InputLipschitz model :=
  h.torchMLP.inputLipschitz

/-- A residual MLP has a residual connection. -/
theorem ResidualMLP.hasResidual {d m : ℕ} {model : Θ → Tensor ℝ [d] → Tensor ℝ [d]}
    (h : ResidualMLP d m model) : HasResidual (Zoo.residualMlp d m) model :=
  ⟨h.architectureIs, Zoo.residualMlp_hasResidual d m⟩

/-- A Transformer encoder layer uses attention. -/
theorem usesAttention_encoderLayer {n H d f : ℕ} (h₁ : n > 0) (h₂ : d > 0)
    (mask : Option (Tensor Bool [n, n])) (ε : ScalarConst)
    {model : Θ → Tensor ℝ [n, d] → Tensor ℝ [n, d]}
    (h : ArchitectureIs (Zoo.encoderLayer n H d f h₁ h₂ mask ε) model) :
    UsesAttention (Zoo.encoderLayer n H d f h₁ h₂ mask ε) model :=
  ⟨h, Zoo.encoderLayer_usesAttention n H d f h₁ h₂ mask ε⟩

/-- The grammar's MLP does not use attention. -/
theorem GrammarMLP.not_usesAttention {d m o : ℕ} {model : Θ → Tensor ℝ [d] → Tensor ℝ [o]} :
    ¬ UsesAttention (Zoo.mlp d m o) model :=
  fun h => Zoo.mlp_not_usesAttention d m o h.2

/-- The grammar's MLP has depth at most two. -/
theorem GrammarMLP.depthLE {d m o : ℕ} {model : Θ → Tensor ℝ [d] → Tensor ℝ [o]}
    (h : GrammarMLP d m o model) : DepthLE 2 (Zoo.mlp d m o) model :=
  ⟨h.architectureIs, (Zoo.mlp_depth d m o).le⟩

/-- The grammar's MLP has width `max d (max m o)`. -/
theorem GrammarMLP.widthLE {d m o : ℕ} {model : Θ → Tensor ℝ [d] → Tensor ℝ [o]}
    (h : GrammarMLP d m o model) : WidthLE (max d (max m o)) (Zoo.mlp d m o) model :=
  ⟨h.architectureIs, (Zoo.mlp_width d m o).le⟩

/-- The RNN over `T > 0` steps with a positive hidden size is recurrent (both guards are needed:
a zero-step scan runs no cell, and a zero-size state carries nothing). -/
theorem RNN.recurrent {T d h : ℕ} (hT : 0 < T) (hh : 0 < h)
    {model : Θ → TensorPack ℝ [[h], [T, d]] → TensorPack ℝ [[T, h]]} (hm : RNN T d h model) :
    Recurrent (Zoo.rnn T d h) model :=
  ⟨hm.architectureIsPack, Zoo.rnn_isRecurrent hT hh⟩

end Grammar

/-! ## Task generators applied to `θ ↦ f_θ` -/

/-- Every network is a morphism of the Mathlib map type `F` (linear, additive, monotone,
continuous, equivariant, …): the task generator `IsHom` applied to each `f_θ`. -/
def ModelIsHom (F : Type*) [FunLike F X O] (model : Θ → X → O) : Prop :=
  ∀ θ, Task.IsHom F (model θ)

/-- Every network is constant on the classes of `s` (invariance): the generator `Respects`
applied to each `f_θ`. -/
def ModelRespects (s : Setoid X) (model : Θ → X → O) : Prop :=
  ∀ θ, Task.Respects s (model θ)

/-- Every network is positively homogeneous of degree one in its input:
`f_θ (c • x) = c • f_θ x` for `c > 0` (bias-free ReLU networks). -/
def PositivelyHomogeneous [SMul ℝ X] [SMul ℝ O] (model : Θ → X → O) : Prop :=
  ∀ θ (c : ℝ) x, 0 < c → model θ (c • x) = c • model θ x

/-- Every network is continuous and piecewise affine with finitely many pieces: at every input
it agrees with one of finitely many affine maps. ReLU networks satisfy it
(`Grammar.Properties.grammarMlp_piecewiseAffine` and its variants). -/
def PiecewiseAffine [TopologicalSpace X] [TopologicalSpace O] [AddCommGroup X] [Module ℝ X]
    [AddCommGroup O] [Module ℝ O] (model : Θ → X → O) : Prop :=
  ∀ θ, Continuous (model θ) ∧ ∃ s : Finset (X →ᵃ[ℝ] O), ∀ x, ∃ a ∈ s, model θ x = a x

/-- The grammar's MLP family is piecewise affine. -/
theorem GrammarMLP.piecewiseAffine {d m o : ℕ} {model : Θ → Tensor ℝ [d] → Tensor ℝ [o]}
    (h : GrammarMLP d m o model) : PiecewiseAffine model :=
  Grammar.Properties.grammarMlp_piecewiseAffine h.architectureIs

/-- The grammar's residual MLP family is piecewise affine. -/
theorem ResidualMLP.piecewiseAffine {d m : ℕ} {model : Θ → Tensor ℝ [d] → Tensor ℝ [d]}
    (h : ResidualMLP d m model) : PiecewiseAffine model :=
  Grammar.Properties.residualMlp_piecewiseAffine h.architectureIs

/-- An equivariant architecture is a morphism family for Mathlib's equivariant maps. -/
theorem equivariantModel_iff_modelIsHom {M : Type*} [SMul M X] [SMul M O] (model : Θ → X → O) :
    EquivariantModel (fun (g : M) (x : X) => g • x) (fun (g : M) (y : O) => g • y) model ↔
      ModelIsHom (X →[M] O) model := by
  simp only [EquivariantModel, ModelIsHom]
  exact forall_congr' fun θ => Task.equivariant_iff_isEquivariantHom (model θ)

/-- Invariance under a group action is respecting its orbit relation, network by network. -/
theorem modelRespects_orbitRel {G : Type*} [Group G] [MulAction G X] (model : Θ → X → O) :
    ModelRespects (MulAction.orbitRel G X) model ↔ ∀ θ, Task.Invariant (fun (g : G) x => g • x)
      (model θ) :=
  forall_congr' fun θ => (Task.invariant_iff_respects (model θ)).symm

/-- A linear architecture (every `f_θ` is `ℝ`-linear) is positively homogeneous. -/
theorem ModelIsHom.positivelyHomogeneous [AddCommMonoid X] [Module ℝ X] [AddCommMonoid O]
    [Module ℝ O] {model : Θ → X → O} (h : ModelIsHom (X →ₗ[ℝ] O) model) :
    PositivelyHomogeneous model := by
  intro θ c x _
  obtain ⟨φ, hφ⟩ := h θ
  rw [← hφ, φ.map_smul]

end OpenTheory.Assumptions.Architecture

/-! ## Components of the term: attention heads, masks, activations, MLP shapes

Properties of the given grammar term read at its live atoms (`Models/Grammar/Components.lean`),
paired with the model as the features above are, and two more exact families of the zoo.

| Primitive | Meaning |
| --- | --- |
| `HeadsLE H t` | the architecture is `t`, whose live attention atoms have at most `H` heads |
| `HeadsEq H t`, `SingleHead t` | the architecture is `t`, which uses attention, every live attention atom with exactly `H` heads (one) |
| `CausalAttention t` | the architecture is `t`, which uses attention, every live self-attention atom causally masked |
| `UsesActivation k t` | the architecture is `t`, which has a live activation atom `k` |
| `ActivationsAre k t` | the architecture is `t`, which uses `k` and no other activation (a ReLU network, a GELU network) |
| `ActivationsIn ks t` | the architecture is `t`, whose activations are all in `ks` (a GRU or an LSTM: sigmoid and tanh) |
| `…Pack` | each of the above for a multi-wire term (recurrent models, the encoder–decoder) |
| `DeepMLP k d hs o` | exactly the MLP with hidden widths `hs` and activation `k` |
| `GatedMLP k d h o` | exactly the gated feed-forward block (GLU, ReGLU, GeGLU, SwiGLU) |

The zoo is placed on them: a Transformer encoder stack has exactly `H` heads and is a ReLU network,
and with TorchLean's causal mask it is causal (a decoder-only language model); the encoder–decoder
has exactly `H` heads; the MLPs use exactly their activation; the Elman RNN is a tanh network; the
GRU and the LSTM use only sigmoid and tanh. -/

namespace OpenTheory.Assumptions.Architecture

open Grammar

variable {X O Θ : Type*} {ps : List Shape} {σ τ : Shape}

/-- The architecture is `t`, whose live attention atoms have at most `H` heads each. -/
def HeadsLE (H : ℕ) (t : Arch ps [σ] [τ]) (model : Θ → Tensor ℝ σ → Tensor ℝ τ) : Prop :=
  ArchitectureIs t model ∧ t.HeadsLE H

/-- The architecture is `t`, which uses attention, and every live attention atom of `t` has
exactly `H` heads. -/
def HeadsEq (H : ℕ) (t : Arch ps [σ] [τ]) (model : Θ → Tensor ℝ σ → Tensor ℝ τ) : Prop :=
  ArchitectureIs t model ∧ t.HeadsEq H

/-- The architecture is `t`, whose attention is single-head: `HeadsEq 1`. -/
def SingleHead (t : Arch ps [σ] [τ]) (model : Θ → Tensor ℝ σ → Tensor ℝ τ) : Prop :=
  HeadsEq 1 t model

/-- The architecture is `t`, which uses attention, and every live self-attention atom of `t`
carries TorchLean's causal mask. -/
def CausalAttention (t : Arch ps [σ] [τ]) (model : Θ → Tensor ℝ σ → Tensor ℝ τ) : Prop :=
  ArchitectureIs t model ∧ t.CausalAttention

/-- The architecture is `t`, which has a live activation atom of kind `k`. -/
def UsesActivation (k : Activation.Kind) (t : Arch ps [σ] [τ])
    (model : Θ → Tensor ℝ σ → Tensor ℝ τ) : Prop :=
  ArchitectureIs t model ∧ t.UsesActivation k

/-- The architecture is `t`, which uses the activation `k` and no other. -/
def ActivationsAre (k : Activation.Kind) (t : Arch ps [σ] [τ])
    (model : Θ → Tensor ℝ σ → Tensor ℝ τ) : Prop :=
  ArchitectureIs t model ∧ t.ActivationsAre k

/-- Exactly the MLP with hidden widths `hs` and activation `k` (`Zoo.deepMlp`). -/
def DeepMLP (k : Activation.Kind) (d : ℕ) (hs : List ℕ) (o : ℕ)
    (model : Θ → Tensor ℝ [d] → Tensor ℝ [o]) : Prop :=
  ArchitectureExactly (Zoo.deepMlp k d hs o) model

/-- Exactly the gated feed-forward block `x ↦ W₂ (k(W₁ x + b₁) ⊙ (V x + c)) + b₂`
(`Zoo.gatedMlp`). -/
def GatedMLP (k : Activation.Kind) (d h o : ℕ) (model : Θ → Tensor ℝ [d] → Tensor ℝ [o]) :
    Prop :=
  ArchitectureExactly (Zoo.gatedMlp k d h o) model

theorem HeadsEq.headsLE {H : ℕ} {t : Arch ps [σ] [τ]} {model : Θ → Tensor ℝ σ → Tensor ℝ τ}
    (h : HeadsEq H t model) : HeadsLE H t model :=
  ⟨h.1, h.2.headsLE⟩

theorem HeadsEq.usesAttention {H : ℕ} {t : Arch ps [σ] [τ]}
    {model : Θ → Tensor ℝ σ → Tensor ℝ τ} (h : HeadsEq H t model) : UsesAttention t model :=
  ⟨h.1, h.2.usesAttention⟩

theorem SingleHead.headsEq {t : Arch ps [σ] [τ]} {model : Θ → Tensor ℝ σ → Tensor ℝ τ}
    (h : SingleHead t model) : HeadsEq 1 t model := h

theorem CausalAttention.usesAttention {t : Arch ps [σ] [τ]}
    {model : Θ → Tensor ℝ σ → Tensor ℝ τ} (h : CausalAttention t model) :
    UsesAttention t model :=
  ⟨h.1, h.2.usesAttention⟩

theorem ActivationsAre.usesActivation {k : Activation.Kind} {t : Arch ps [σ] [τ]}
    {model : Θ → Tensor ℝ σ → Tensor ℝ τ} (h : ActivationsAre k t model) :
    UsesActivation k t model :=
  ⟨h.1, h.2.usesActivation⟩

/-- The two-layer ReLU MLP is the deep MLP with ReLU and one hidden layer. -/
theorem GrammarMLP.deepMLP {d m o : ℕ} {model : Θ → Tensor ℝ [d] → Tensor ℝ [o]}
    (h : GrammarMLP d m o model) : DeepMLP .relu d [m] o model := by
  rw [DeepMLP, Zoo.deepMlp_relu_single]
  exact h


/-- The architecture is `t`, whose live activation atoms are all of a kind in `ks`. -/
def ActivationsIn (ks : List Activation.Kind) (t : Arch ps [σ] [τ])
    (model : Θ → Tensor ℝ σ → Tensor ℝ τ) : Prop :=
  ArchitectureIs t model ∧ t.ActivationsIn ks

theorem ActivationsAre.activationsIn {k : Activation.Kind} {t : Arch ps [σ] [τ]}
    {model : Θ → Tensor ℝ σ → Tensor ℝ τ} (h : ActivationsAre k t model) :
    ActivationsIn [k] t model :=
  ⟨h.1, h.2.activationsIn⟩

section ComponentsPack

variable {ins outs : List Shape}

/-- `HeadsLE` for a multi-wire term. -/
def HeadsLEPack (H : ℕ) (t : Arch ps ins outs)
    (model : Θ → TensorPack ℝ ins → TensorPack ℝ outs) : Prop :=
  ArchitectureIsPack t model ∧ t.HeadsLE H

/-- `HeadsEq` for a multi-wire term. -/
def HeadsEqPack (H : ℕ) (t : Arch ps ins outs)
    (model : Θ → TensorPack ℝ ins → TensorPack ℝ outs) : Prop :=
  ArchitectureIsPack t model ∧ t.HeadsEq H

/-- `SingleHead` for a multi-wire term. -/
def SingleHeadPack (t : Arch ps ins outs)
    (model : Θ → TensorPack ℝ ins → TensorPack ℝ outs) : Prop :=
  HeadsEqPack 1 t model

/-- `CausalAttention` for a multi-wire term. -/
def CausalAttentionPack (t : Arch ps ins outs)
    (model : Θ → TensorPack ℝ ins → TensorPack ℝ outs) : Prop :=
  ArchitectureIsPack t model ∧ t.CausalAttention

/-- `UsesActivation` for a multi-wire term. -/
def UsesActivationPack (k : Activation.Kind) (t : Arch ps ins outs)
    (model : Θ → TensorPack ℝ ins → TensorPack ℝ outs) : Prop :=
  ArchitectureIsPack t model ∧ t.UsesActivation k

/-- `ActivationsAre` for a multi-wire term. -/
def ActivationsArePack (k : Activation.Kind) (t : Arch ps ins outs)
    (model : Θ → TensorPack ℝ ins → TensorPack ℝ outs) : Prop :=
  ArchitectureIsPack t model ∧ t.ActivationsAre k

/-- `ActivationsIn` for a multi-wire term. -/
def ActivationsInPack (ks : List Activation.Kind) (t : Arch ps ins outs)
    (model : Θ → TensorPack ℝ ins → TensorPack ℝ outs) : Prop :=
  ArchitectureIsPack t model ∧ t.ActivationsIn ks

variable {t : Arch ps ins outs} {model : Θ → TensorPack ℝ ins → TensorPack ℝ outs}

theorem HeadsEqPack.headsLEPack {H : ℕ} (h : HeadsEqPack H t model) : HeadsLEPack H t model :=
  ⟨h.1, h.2.headsLE⟩

theorem HeadsEqPack.usesAttentionPack {H : ℕ} (h : HeadsEqPack H t model) :
    UsesAttentionPack t model :=
  ⟨h.1, h.2.usesAttention⟩

theorem SingleHeadPack.headsEqPack (h : SingleHeadPack t model) : HeadsEqPack 1 t model := h

theorem CausalAttentionPack.usesAttentionPack (h : CausalAttentionPack t model) :
    UsesAttentionPack t model :=
  ⟨h.1, h.2.usesAttention⟩

theorem ActivationsArePack.usesActivationPack {k : Activation.Kind}
    (h : ActivationsArePack k t model) : UsesActivationPack k t model :=
  ⟨h.1, h.2.usesActivation⟩

theorem ActivationsArePack.activationsInPack {k : Activation.Kind}
    (h : ActivationsArePack k t model) : ActivationsInPack [k] t model :=
  ⟨h.1, h.2.activationsIn⟩

end ComponentsPack

/-! ### The zoo on these components -/

/-- A Transformer encoder stack of `L > 0` layers has exactly `H` heads. -/
theorem TransformerEncoder.headsEq {L n H d f : ℕ} {h₁ : n > 0} {h₂ : d > 0}
    {mask : Option (Tensor Bool [n, n])} {ε : ScalarConst}
    {model : Θ → Tensor ℝ [n, d] → Tensor ℝ [n, d]} (hL : 0 < L)
    (h : TransformerEncoder L n H d f h₁ h₂ mask ε model) :
    HeadsEq H (Zoo.encoder L n H d f h₁ h₂ mask ε) model :=
  ⟨h.architectureIs, Zoo.encoder_headsEq h₁ h₂ ε hL mask⟩

/-- A Transformer encoder stack of `L > 0` layers is a ReLU network. -/
theorem TransformerEncoder.activationsAre {L n H d f : ℕ} {h₁ : n > 0} {h₂ : d > 0}
    {mask : Option (Tensor Bool [n, n])} {ε : ScalarConst}
    {model : Θ → Tensor ℝ [n, d] → Tensor ℝ [n, d]} (hL : 0 < L)
    (h : TransformerEncoder L n H d f h₁ h₂ mask ε model) :
    ActivationsAre .relu (Zoo.encoder L n H d f h₁ h₂ mask ε) model :=
  ⟨h.architectureIs, Zoo.encoder_activationsAre_relu h₁ h₂ ε hL mask⟩

/-- With TorchLean's causal mask, a Transformer encoder stack of `L > 0` layers is causal: the
decoder-only Transformer of language models. -/
theorem TransformerEncoder.causalAttention {L n H d f : ℕ} {h₁ : n > 0} {h₂ : d > 0}
    {ε : ScalarConst} {model : Θ → Tensor ℝ [n, d] → Tensor ℝ [n, d]} (hL : 0 < L)
    (h : TransformerEncoder L n H d f h₁ h₂ (some (causalMask n)) ε model) :
    CausalAttention (Zoo.encoder L n H d f h₁ h₂ (some (causalMask n)) ε) model :=
  ⟨h.architectureIs, Zoo.encoder_causalAttention h₁ h₂ ε hL⟩

/-- The Transformer encoder–decoder over `L > 0` layers has exactly `H` heads in every attention
(encoder and decoder self-attention, cross-attention). -/
theorem TransformerEncoderDecoder.headsEqPack {L n H d f : ℕ} {h₁ : n > 0} {h₂ : d > 0}
    {tm mm : Option (Tensor Bool [n, n])} {ε : ScalarConst}
    {model : Θ → TensorPack ℝ [[n, d], [n, d]] → TensorPack ℝ [[n, d]]} (hL : 0 < L)
    (h : TransformerEncoderDecoder L n H d f h₁ h₂ tm mm ε model) :
    HeadsEqPack H (Zoo.transformer L n H d f h₁ h₂ tm mm ε) model :=
  ⟨h.architectureIsPack, Zoo.transformer_headsEq h₁ h₂ ε hL tm mm⟩

/-- The two-layer MLP of the zoo is a ReLU network. -/
theorem GrammarMLP.activationsAre {d m o : ℕ} {model : Θ → Tensor ℝ [d] → Tensor ℝ [o]}
    (h : GrammarMLP d m o model) : ActivationsAre .relu (Zoo.mlp d m o) model :=
  ⟨h.architectureIs, Zoo.mlp_activationsAre_relu d m o⟩

/-- A deep MLP with at least one hidden layer uses its activation and no other. -/
theorem DeepMLP.activationsAre {k : Activation.Kind} {d o : ℕ} {hs : List ℕ}
    {model : Θ → Tensor ℝ [d] → Tensor ℝ [o]} (hne : hs ≠ []) (h : DeepMLP k d hs o model) :
    ActivationsAre k (Zoo.deepMlp k d hs o) model :=
  ⟨h.architectureIs, Zoo.deepMlp_activationsAre k d hne o⟩

/-- The gated feed-forward block uses its activation and no other. -/
theorem GatedMLP.activationsAre {k : Activation.Kind} {d h o : ℕ}
    {model : Θ → Tensor ℝ [d] → Tensor ℝ [o]} (hg : GatedMLP k d h o model) :
    ActivationsAre k (Zoo.gatedMlp k d h o) model :=
  ⟨hg.architectureIs, Zoo.gatedMlp_activationsAre k d h o⟩

/-- The Elman RNN over `T > 0` steps is a tanh network. -/
theorem RNN.activationsArePack {T d h : ℕ}
    {model : Θ → TensorPack ℝ [[h], [T, d]] → TensorPack ℝ [[T, h]]} (hT : 0 < T)
    (hr : RNN T d h model) : ActivationsArePack .tanh (Zoo.rnn T d h) model :=
  ⟨hr.architectureIsPack, Zoo.rnn_activationsAre_tanh hT d h⟩

/-- The GRU uses only sigmoid and tanh. -/
theorem GRU.activationsInPack {T d h : ℕ}
    {model : Θ → TensorPack ℝ [[h], [T, d]] → TensorPack ℝ [[T, h]]} (hg : GRU T d h model) :
    ActivationsInPack [.sigmoid, .tanh] (Zoo.gru T d h) model :=
  ⟨hg.architectureIsPack, Zoo.gru_activationsIn T d h⟩

/-- The LSTM uses only sigmoid and tanh. -/
theorem LSTM.activationsInPack {T d h : ℕ}
    {model : Θ → TensorPack ℝ [[h], [h], [T, d]] → TensorPack ℝ [[h], [h], [T, h]]}
    (hl : LSTM T d h model) : ActivationsInPack [.sigmoid, .tanh] (Zoo.lstm T d h) model :=
  ⟨hl.architectureIsPack, Zoo.lstm_activationsIn T d h⟩

/-! ## Decoding: from the network's logits to a sampled output

A language model's network computes logits `ℓ : V → ℝ` over a finite vocabulary `V`; a decoder
turns them into the law of the emitted token, and the model's output is that law (`O = Measure V`,
`DecodedBy`). Each decoder is a primitive on `dec : (V → ℝ) → Measure V`, built from Mathlib:
`softmax (ℓ / T)` is the counting measure exponentially tilted by `ℓ / T` (`Measure.tilted`), a
truncation keeps a set of tokens and renormalizes (conditioning `μ[|s]`), and greedy decoding is a
Dirac mass at a maximizer. Ties are left to the decoder (any maximizer, any top set).

| Primitive | Decoder |
| --- | --- |
| `DecodedBy dec logits` | the model's output law is `dec` applied to its logits |
| `Temperature T` | sample from `softmax (ℓ / T)` (`T = 1`: plain sampling) |
| `Greedy` | emit a token of largest logit |
| `TopK k T` | sample from `softmax (ℓ / T)` restricted to `k` tokens of largest logit |
| `TopP p T` | nucleus: restricted to a smallest top set of mass at least `p` |
| `MinP p T` | restricted to the tokens of probability at least `p` times the largest |
| `EpsilonSampling ε T` | restricted to the tokens of probability at least `ε` |
| `Autoregressive dec L logits` | `L` tokens, each drawn by `dec` from the logits of the prefix |
| `BeamSearch B L dec` | the sequence decoder keeps the `B` best prefixes for `L` steps and outputs a best one |
-/

section Decoding

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {V : Type*} [MeasurableSpace V]

/-- The law of a token drawn from `softmax (ℓ / T)`: the counting measure tilted by `ℓ / T`
(Mathlib `Measure.tilted`). -/
noncomputable def softmaxLaw (T : ℝ) (ℓ : V → ℝ) : Measure V :=
  Measure.count.tilted fun v => ℓ v / T

/-- Every token outside `s` has a logit at most that of every token in `s`. -/
def IsTopSet (ℓ : V → ℝ) (s : Set V) : Prop := ∀ v ∈ s, ∀ w ∉ s, ℓ w ≤ ℓ v

/-- The model's output law is the decoder `dec` applied to the network's logits. -/
def DecodedBy (dec : (V → ℝ) → Measure V) (logits : Θ → X → V → ℝ)
    (model : Θ → X → Measure V) : Prop :=
  ∀ θ x, model θ x = dec (logits θ x)

/-- Temperature sampling: the token is drawn from `softmax (ℓ / T)`. -/
def Temperature (T : ℝ) (dec : (V → ℝ) → Measure V) : Prop :=
  ∀ ℓ, dec ℓ = softmaxLaw T ℓ

/-- Greedy decoding: the token is a maximizer of the logits. -/
def Greedy (dec : (V → ℝ) → Measure V) : Prop :=
  ∀ ℓ, ∃ v, (∀ w, ℓ w ≤ ℓ v) ∧ dec ℓ = Measure.dirac v

/-- Top-`k` sampling: `softmax (ℓ / T)` restricted to `k` tokens of largest logit (all tokens
when `k ≥ |V|`). -/
def TopK [Fintype V] (k : ℕ) (T : ℝ) (dec : (V → ℝ) → Measure V) : Prop :=
  ∀ ℓ, ∃ s : Finset V, s.card = min k (Fintype.card V) ∧ IsTopSet ℓ s ∧
    dec ℓ = (softmaxLaw T ℓ)[|(s : Set V)]

/-- Nucleus (top-`p`) sampling: `softmax (ℓ / T)` restricted to a smallest set of tokens of
largest logit whose probability is at least `p`. -/
def TopP [Fintype V] (p : ℝ≥0∞) (T : ℝ) (dec : (V → ℝ) → Measure V) : Prop :=
  ∀ ℓ, ∃ s : Finset V, IsTopSet ℓ s ∧ p ≤ softmaxLaw T ℓ s ∧
    (∀ s' : Finset V, IsTopSet ℓ s' → p ≤ softmaxLaw T ℓ s' → s.card ≤ s'.card) ∧
    dec ℓ = (softmaxLaw T ℓ)[|(s : Set V)]

/-- Min-`p` sampling: `softmax (ℓ / T)` restricted to the tokens whose probability is at least
`p` times the largest. -/
def MinP (p : ℝ≥0∞) (T : ℝ) (dec : (V → ℝ) → Measure V) : Prop :=
  ∀ ℓ, dec ℓ =
    (softmaxLaw T ℓ)[|{v | ∀ w, p * softmaxLaw T ℓ {w} ≤ softmaxLaw T ℓ {v}}]

/-- `ε`-sampling: `softmax (ℓ / T)` restricted to the tokens of probability at least `ε`. -/
def EpsilonSampling (ε : ℝ≥0∞) (T : ℝ) (dec : (V → ℝ) → Measure V) : Prop :=
  ∀ ℓ, dec ℓ = (softmaxLaw T ℓ)[|{v | ε ≤ softmaxLaw T ℓ {v}}]

/-- The law of `L` tokens generated one at a time: token `k` is drawn from `next k` given the
first `k` tokens. -/
noncomputable def rollout (next : (k : ℕ) → (Fin k → V) → Measure V) :
    (L : ℕ) → Measure (Fin L → V)
  | 0 => Measure.dirac (fun i => i.elim0)
  | L + 1 => (rollout next L).bind fun pre => (next L pre).map (Fin.snoc (α := fun _ => V) pre)

/-- Autoregressive generation: the model outputs `L` tokens, each drawn by the decoder `dec` from
the network's logits given the input and the tokens so far. -/
def Autoregressive (dec : (V → ℝ) → Measure V) (L : ℕ)
    (logits : Θ → X → (k : ℕ) → (Fin k → V) → V → ℝ)
    (model : Θ → X → Measure (Fin L → V)) : Prop :=
  ∀ θ x, model θ x = rollout (fun k pre => dec (logits θ x k pre)) L

/-- `s` holds `min B |c|` elements of `c` of highest score. -/
def IsBest {α : Type*} (B : ℕ) (score : α → ℝ) (c s : Finset α) : Prop :=
  s ⊆ c ∧ s.card = min B c.card ∧ ∀ a ∈ s, ∀ b ∈ c, b ∉ s → score b ≤ score a

/-- Every one-token extension of the prefixes in `s`. -/
def extendAll [Fintype V] [DecidableEq V] (s : Finset (List V)) : Finset (List V) :=
  s.biUnion fun y => Finset.univ.image fun v => y ++ [v]

/-- `y` is an output of beam search of width `B` over `L` steps for the prefix score `score`:
some run that keeps `B` best extensions at each step (any tie-breaking) ends with `y` best in its
final beam. -/
def BeamOutput [Fintype V] [DecidableEq V] (B L : ℕ) (score : List V → ℝ) (y : List V) : Prop :=
  ∃ beams : ℕ → Finset (List V), beams 0 = {[]} ∧
    (∀ t < L, IsBest B score (extendAll (beams t)) (beams (t + 1))) ∧
    y ∈ beams L ∧ ∀ y' ∈ beams L, score y' ≤ score y

/-- Beam search of width `B` over `L` steps: given the model's score of every prefix (its
log-likelihood), the sequence decoder outputs a beam-search sequence. Width one is greedy decoding
of sequences. -/
def BeamSearch [Fintype V] [DecidableEq V] (B L : ℕ) (dec : (List V → ℝ) → List V) : Prop :=
  ∀ score, BeamOutput B L score (dec score)

section Facts

variable [MeasurableSingletonClass V] [Fintype V] [Nonempty V]

/-- On a finite nonempty vocabulary, `softmax (ℓ / T)` is a probability law. -/
theorem isProbabilityMeasure_softmaxLaw (T : ℝ) (ℓ : V → ℝ) :
    IsProbabilityMeasure (softmaxLaw T ℓ) :=
  isProbabilityMeasure_tilted Integrable.of_finite

/-- Every token has positive probability under `softmax (ℓ / T)`. -/
theorem softmaxLaw_singleton_ne_zero (T : ℝ) (ℓ : V → ℝ) (v : V) : softmaxLaw T ℓ {v} ≠ 0 := by
  have hZ : 0 < ∫ x, Real.exp (ℓ x / T) ∂(Measure.count : Measure V) :=
    integral_exp_pos Integrable.of_finite
  rw [softmaxLaw, tilted_apply' _ _ (measurableSet_singleton v), lintegral_singleton,
    Measure.count_singleton, mul_one]
  exact (ENNReal.ofReal_pos.2 (div_pos (Real.exp_pos _) hZ)).ne'

/-- Restricting `softmax (ℓ / T)` to one token gives that token. -/
theorem softmaxLaw_cond_singleton (T : ℝ) (ℓ : V → ℝ) (v : V) :
    (softmaxLaw T ℓ)[|{v}] = Measure.dirac v := by
  have := isProbabilityMeasure_softmaxLaw T ℓ
  rw [ProbabilityTheory.cond, Measure.restrict_singleton, smul_smul,
    ENNReal.inv_mul_cancel (softmaxLaw_singleton_ne_zero T ℓ v) (measure_ne_top _ _), one_smul]

variable {T : ℝ} {dec : (V → ℝ) → Measure V}

/-- Temperature sampling is top-`k` sampling with `k = |V|`. -/
theorem Temperature.topK (h : Temperature T dec) : TopK (Fintype.card V) T dec := fun ℓ => by
  have := isProbabilityMeasure_softmaxLaw T ℓ
  refine ⟨Finset.univ, by simp, fun v _ w hw => absurd (Finset.mem_coe.2 (Finset.mem_univ w)) hw,
    ?_⟩
  rw [h ℓ, Finset.coe_univ, cond_univ]

/-- Temperature sampling is min-`p` sampling with `p = 0`. -/
theorem Temperature.minP (h : Temperature T dec) : MinP 0 T dec := fun ℓ => by
  have := isProbabilityMeasure_softmaxLaw T ℓ
  rw [h ℓ, show {v | ∀ w, (0 : ℝ≥0∞) * softmaxLaw T ℓ {w} ≤ softmaxLaw T ℓ {v}} = Set.univ by
    ext; simp, cond_univ]

/-- Temperature sampling is `ε`-sampling with `ε = 0`. -/
theorem Temperature.epsilonSampling (h : Temperature T dec) : EpsilonSampling 0 T dec := fun ℓ => by
  have := isProbabilityMeasure_softmaxLaw T ℓ
  rw [h ℓ, show {v | (0 : ℝ≥0∞) ≤ softmaxLaw T ℓ {v}} = Set.univ by ext; simp, cond_univ]

/-- Greedy decoding is top-`1` sampling, at any temperature. -/
theorem Greedy.topK (h : Greedy dec) (T : ℝ) : TopK 1 T dec := fun ℓ => by
  obtain ⟨v, hv, hd⟩ := h ℓ
  refine ⟨{v}, by simp [Nat.one_le_iff_ne_zero, Fintype.card_ne_zero], fun a ha w _ => ?_, ?_⟩
  · simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha
    exact ha ▸ hv w
  · rw [hd, Finset.coe_singleton, softmaxLaw_cond_singleton]

end Facts

end Decoding

end OpenTheory.Assumptions.Architecture
