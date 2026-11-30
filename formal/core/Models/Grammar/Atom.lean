import NN.GraphSpec.Chain.Primitives
import NN.GraphSpec.Primitives.Spatial
import NN.GraphSpec.DAG.Primitives.Core
import NN.GraphSpec.DAG.Primitives.Shape
import NN.GraphSpec.DAG.Primitives.Nonlinear
import NN.Spec.Models.Transformer
import NN.Spec.Layers.Gnn
import NN.Spec.Models.Mamba
import NN.Spec.Core.Sequence

/-! # The closed set of atoms of the model grammar

An atom is one named operation, and its meaning is exactly one TorchLean function:

* **GraphSpec primitives** (`linear`, `conv`, `maxPool`, `flatten`): the `specFwd` of the
  GraphSpec sequential primitive of the same name;
* **GraphSpec DAG primitives** (`add`, `sub`, `mul`, `one`, `zero`, `broadcastRows`): the
  `specFwd` of `DAG.PrimOp.add`, `sub`, `mul`, `one`, `zero`, `broadcast`;
* **TorchLean `Spec` operations** (`act`, `exp`, `scale`, `concatVec`, `matMul`, `vecMat`,
  `meanRows`, `layerNorm`, `selfAttention`, `crossAttention`, `selectiveState`,
  `selectiveReadout`, `causalConv`): the TorchLean function named in each docstring;
* **wiring** (`param`, `shiftHistory`): `param s` puts a parameter tensor on a wire;
  `shiftHistory` pushes a token into a fixed-width history buffer (data movement only).

The set is closed (an inductive type), so a term cannot hide an arbitrary function in one atom:
every function a term computes is a composition of these operations. The layer-level atoms
(`layerNorm`, `selfAttention`, `crossAttention`, `selectiveState`, `selectiveReadout`,
`causalConv`) are single TorchLean layers; depth and width count each as one operation. -/

open Spec TorchLean TorchLean.Tensor NN.GraphSpec

namespace OpenTheory.Grammar

/-- The scalar interface every grammar term is evaluated in: TorchLean storage and context and a
decidable order. `ℝ` is the instance used by the atlas. -/
class Scalar (α : Type) extends TorchLean.Storage α, Context α where
  /-- Decidable strict order, used by masked attention and max pooling. -/
  decGt : DecidableRel ((· > ·) : α → α → Prop)

attribute [instance_reducible, instance] Scalar.decGt

instance (α : Type) [TorchLean.Storage α] [Context α] [DecidableRel ((· > ·) : α → α → Prop)] :
    Scalar α where
  decGt := inferInstance

/-- A scalar constant available in every backend (a stabilizer `ε`, a factor `1/2`). -/
abbrev ScalarConst := ∀ {α : Type} [Scalar α], α

/-- Broadcast evidence for adding a bias vector to every row of an `n × o` matrix. -/
theorem rowsBroadcast (n o : ℕ) :
    Shape.CanBroadcastTo (.dim o .scalar) (.dim n (.dim o .scalar)) := by
  apply Shape.CanBroadcastTo.expand_dims
  apply Shape.CanBroadcastTo.dim_eq
  exact Shape.CanBroadcastTo.scalar

/-- Push a token into a newest-first fixed-width history buffer `[w, d]` (tap `0` is the new
token; the oldest tap is dropped). The fixed-width encoding of TorchLean's
`(#[x] ++ history).take w` in `SelectiveMambaBlockSpec.stepWithConvolutionHistory`. -/
def shiftHistoryTensor {α : Type} [TorchLean.Storage α] {w d : ℕ}
    (hist : Tensor α [w, d]) (x : Tensor α [d]) : Tensor α [w, d] :=
  Tensor.dim fun tap : Fin w =>
    match tap with
    | ⟨0, _⟩ => x
    | ⟨k + 1, hk⟩ => get hist ⟨k, Nat.lt_of_succ_lt hk⟩

/-- A selective Mamba block whose only nonzero parameters are the given ones (the other fields
are zero and unused by the function the atom applies). -/
def selectiveBlock {α : Type} [Scalar α] {d s w : ℕ} (convKernel : Tensor α [w, d])
    (convBias : Tensor α [d]) (dtProj : Tensor α [d, d]) (dtBias : Tensor α [d])
    (A bProj cProj : Tensor α [d, s]) (dSkip : Tensor α [d]) :
    Models.SelectiveMambaBlockSpec α 0 d s 0 w :=
  ⟨Tensor.full _ 0, Tensor.full _ 0, convKernel, convBias, dtProj, dtBias, A, bProj, cProj, dSkip,
    Tensor.full _ 0⟩

/-- The atoms of the model grammar: parameters `ps`, input wires `ins`, output wires `outs`. -/
inductive Atom : List Shape → List Shape → List Shape → Type 1 where
  /-- GraphSpec `Primitive.linear`: `x ↦ W x + b`. -/
  | linear (i o : ℕ) : Atom [[o, i], [o]] [[i]] [[o]]
  /-- GraphSpec `Primitive.conv`: arbitrary-rank convolution. -/
  | conv {d : ℕ} (inC outC : ℕ) (kernel stride padding spatial : Tensor Nat [d]) :
      Atom [Shape.ofList (outC :: inC :: (Tensor.to kernel (List Nat))), [outC]]
        [Shape.ofList (inC :: (Tensor.to spatial (List Nat)))]
        [Shape.ofList (outC :: (Tensor.to (convOutSpatial spatial kernel stride padding)
          (List Nat)))]
  /-- GraphSpec `Primitive.maxPool`: arbitrary-rank max pooling. -/
  | maxPool {d : ℕ} (channels : ℕ) (kernel stride padding spatial : Tensor Nat [d])
      (hKernel : ∀ i : Fin d, kernel.getScalar i ≠ 0)
      (hStride : ∀ i : Fin d, stride.getScalar i ≠ 0) :
      Atom [] [Shape.ofList (channels :: (Tensor.to spatial (List Nat)))]
        [Shape.ofList (channels ::
          (Tensor.to (poolOutSpatialPad spatial kernel stride padding) (List Nat)))]
  /-- GraphSpec `Primitive.flatten`. -/
  | flatten (s : Shape) : Atom [] [s] [[Shape.size s]]
  /-- GraphSpec `DAG.PrimOp.add`. -/
  | add (s : Shape) : Atom [] [s, s] [s]
  /-- GraphSpec `DAG.PrimOp.sub`. -/
  | sub (s : Shape) : Atom [] [s, s] [s]
  /-- GraphSpec `DAG.PrimOp.mul` (coordinatewise product). -/
  | mul (s : Shape) : Atom [] [s, s] [s]
  /-- GraphSpec `DAG.PrimOp.one`: the all-one tensor. -/
  | one (s : Shape) : Atom [] [] [s]
  /-- GraphSpec `DAG.PrimOp.zero`: the all-zero tensor. -/
  | zero (s : Shape) : Atom [] [] [s]
  /-- GraphSpec `DAG.PrimOp.broadcast` of a vector to every row of an `n × o` matrix. -/
  | broadcastRows (n o : ℕ) : Atom [] [[o]] [[n, o]]
  /-- A parameter tensor put on a wire. -/
  | param (s : Shape) : Atom [s] [] [s]
  /-- TorchLean `Activation.Kind.applySpec`: ReLU, GELU, SiLU, tanh or sigmoid. -/
  | act (k : Activation.Kind) (s : Shape) : Atom [] [s] [s]
  /-- TorchLean `Tensor.expSpec`. -/
  | exp (s : Shape) : Atom [] [s] [s]
  /-- TorchLean `Tensor.scaleSpec` by a constant. -/
  | scale (s : Shape) (c : ScalarConst) : Atom [] [s] [s]
  /-- TorchLean `concatAxisSpec .scalar`: `[x; h]`. -/
  | concatVec (d h : ℕ) : Atom [] [[d], [h]] [[d + h]]
  /-- TorchLean `matMulSpec`: `(X, W) ↦ X W`. -/
  | matMul (n i o : ℕ) : Atom [] [[n, i], [i, o]] [[n, o]]
  /-- TorchLean `vecMatMulSpec`: `(x, W) ↦ x W`. -/
  | vecMat (i o : ℕ) : Atom [] [[i], [i, o]] [[o]]
  /-- TorchLean `reduceMean 0`: mean over the rows of an `n × d` matrix. -/
  | meanRows (n d : ℕ) (hn : n > 0) : Atom [] [[n, d]] [[d]]
  /-- TorchLean `Spec.layerNorm` with scale, shift and stabilizer `ε`. -/
  | layerNorm (n d : ℕ) (h₁ : n > 0) (h₂ : d > 0) (ε : ScalarConst) :
      Atom [[d], [d]] [[n, d]] [[n, d]]
  /-- TorchLean `MultiHeadAttention.forward` (self-attention, optional mask). -/
  | selfAttention (n : ℕ) (hn : n ≠ 0) (H d hd : ℕ) (mask : Option (Tensor Bool [n, n])) :
      Atom [[d, H * hd], [d, H * hd], [d, H * hd], [H * hd, d]] [[n, d]] [[n, d]]
  /-- TorchLean `multiHeadCrossAttention` (queries from the first wire, keys and values from the
  second). -/
  | crossAttention (nQ nK : ℕ) (hQ : nQ ≠ 0) (hK : nK ≠ 0) (H d : ℕ)
      (mask : Option (Tensor Bool [nQ, nK])) :
      Atom [[d, H * (d / H)], [d, H * (d / H)], [d, H * (d / H)], [H * (d / H), d]]
        [[nQ, d], [nK, d]] [[nQ, d]]
  /-- Data movement: push a token into a `[w, d]` history buffer (`shiftHistoryTensor`). -/
  | shiftHistory (w d : ℕ) : Atom [] [[w, d], [d]] [[w, d]]
  /-- TorchLean `SelectiveMambaBlockSpec.causalDepthwiseConv` on the buffer's taps. -/
  | causalConv (w d : ℕ) : Atom [[w, d], [d]] [[w, d]] [[d]]
  /-- TorchLean `SelectiveMambaBlockSpec.selectiveStateStep`; parameters
  `[dtProj, dtBias, A, bProj]`, inputs `[h, u]`. -/
  | selectiveState (d s : ℕ) : Atom [[d, d], [d], [d, s], [d, s]] [[d, s], [d]] [[d, s]]
  /-- TorchLean `SelectiveMambaBlockSpec.stateReadout`; parameters `[cProj, dSkip]`, inputs
  `[h, u]`. -/
  | selectiveReadout (d s : ℕ) : Atom [[d, s], [d]] [[d, s], [d]] [[d]]

/-- The kind of an atom, forgetting its shape arguments. -/
inductive AtomTag where
  | linear | conv | maxPool | flatten | add | sub | mul | one | zero | broadcastRows | param
  | act | exp | scale | concatVec | matMul | vecMat | meanRows | layerNorm | selfAttention
  | crossAttention | shiftHistory | causalConv | selectiveState | selectiveReadout
  deriving DecidableEq, Repr

namespace Atom

/-- The kind of an atom. -/
def tag {ps ins outs : List Shape} : Atom ps ins outs → AtomTag
  | .linear .. => .linear | .conv .. => .conv | .maxPool .. => .maxPool
  | .flatten .. => .flatten | .add .. => .add | .sub .. => .sub | .mul .. => .mul
  | .one .. => .one | .zero .. => .zero | .broadcastRows .. => .broadcastRows
  | .param .. => .param | .act .. => .act | .exp .. => .exp | .scale .. => .scale
  | .concatVec .. => .concatVec | .matMul .. => .matMul | .vecMat .. => .vecMat
  | .meanRows .. => .meanRows | .layerNorm .. => .layerNorm
  | .selfAttention .. => .selfAttention | .crossAttention .. => .crossAttention
  | .shiftHistory .. => .shiftHistory | .causalConv .. => .causalConv
  | .selectiveState .. => .selectiveState | .selectiveReadout .. => .selectiveReadout

variable {α : Type} [Scalar α]

/-- The meaning of an atom: the TorchLean function it names. -/
def eval : {ps ins outs : List Shape} → Atom ps ins outs →
    TensorPack α ps → TensorPack α ins → TensorPack α outs
  | _, _, _, .linear i o, p, x => .cons ((Primitive.linear i o).specFwd p x.head) .nil
  | _, _, _, .conv inC outC kernel stride padding spatial, p, x =>
      .cons ((Primitive.conv inC outC kernel stride padding spatial).specFwd p x.head) .nil
  | _, _, _, .maxPool channels kernel stride padding spatial hK hS, p, x =>
      .cons ((Primitive.maxPool channels kernel stride padding spatial (hKernel := hK)
        (hStride := hS)).specFwd p x.head) .nil
  | _, _, _, .flatten s, p, x => .cons ((Primitive.flatten s).specFwd p x.head) .nil
  | _, _, _, .add s, _, x => .cons ((DAG.PrimOp.add s).specFwd x) .nil
  | _, _, _, .sub s, _, x => .cons ((DAG.PrimOp.sub s).specFwd x) .nil
  | _, _, _, .mul s, _, x => .cons ((DAG.PrimOp.mul s).specFwd x) .nil
  | _, _, _, .one s, _, x => .cons ((DAG.PrimOp.one s).specFwd x) .nil
  | _, _, _, .zero s, _, x => .cons ((DAG.PrimOp.zero s).specFwd x) .nil
  | _, _, _, .broadcastRows n o, _, x =>
      .cons ((DAG.PrimOp.broadcast (rowsBroadcast n o)).specFwd x) .nil
  | _, _, _, .param _, p, _ => p
  | _, _, _, .act k _, _, x => .cons (k.applySpec x.head) .nil
  | _, _, _, .exp _, _, x => .cons (Tensor.expSpec x.head) .nil
  | _, _, _, .scale _ c, _, x => .cons (Tensor.scaleSpec x.head c) .nil
  | _, _, _, .concatVec _ _, _, x => .cons (concatAxisSpec .scalar x.head x.tail.head) .nil
  | _, _, _, .matMul _ _ _, _, x => .cons (matMulSpec x.head x.tail.head) .nil
  | _, _, _, .vecMat _ _, _, x => .cons (vecMatMulSpec x.head x.tail.head) .nil
  | _, _, _, .meanRows n d hn, _, x =>
      have hAxis : Shape.HasNonemptyAxis 0 (Shape.dim n (Shape.dim d Shape.scalar)) :=
        Shape.hasNonemptyAxisZeroOfNe (Nat.ne_of_gt hn)
      .cons (reduceMean 0 x.head hAxis.proof) .nil
  | _, _, _, .layerNorm _ _ h₁ h₂ ε, p, x =>
      .cons (Spec.layerNorm x.head p.head p.tail.head h₁ h₂ ε) .nil
  | _, _, _, .selfAttention n hn _ _ _ mask, p, x =>
      .cons (MultiHeadAttention.forward n hn
        ⟨p.head, p.tail.head, p.tail.tail.head, p.tail.tail.tail.head⟩ x.head mask) .nil
  | _, _, _, .crossAttention nQ nK hQ hK _ _ mask, p, x =>
      .cons (multiHeadCrossAttention (nQ := nQ) (nK := nK) hQ hK
        ⟨p.head, p.tail.head, p.tail.tail.head, p.tail.tail.tail.head⟩
        x.head x.tail.head mask) .nil
  | _, _, _, .shiftHistory _ _, _, x => .cons (shiftHistoryTensor x.head x.tail.head) .nil
  | _, _, _, .causalConv w _, p, x =>
      .cons ((selectiveBlock (s := 0) p.head p.tail.head (Tensor.full _ 0) (Tensor.full _ 0)
        (Tensor.full _ 0) (Tensor.full _ 0) (Tensor.full _ 0) (Tensor.full _ 0)).causalDepthwiseConv
        (Array.ofFn fun tap : Fin w => get x.head tap)) .nil
  | _, _, _, .selectiveState _ _, p, x =>
      .cons ((selectiveBlock (w := 0) (Tensor.full _ 0) (Tensor.full _ 0) p.head p.tail.head
        p.tail.tail.head p.tail.tail.tail.head (Tensor.full _ 0)
        (Tensor.full _ 0)).selectiveStateStep x.head x.tail.head) .nil
  | _, _, _, .selectiveReadout _ _, p, x =>
      .cons ((selectiveBlock (w := 0) (Tensor.full _ 0) (Tensor.full _ 0) (Tensor.full _ 0)
        (Tensor.full _ 0) (Tensor.full _ 0) (Tensor.full _ 0) p.head p.tail.head).stateReadout
        x.head x.tail.head) .nil

/-- On ReLU, sigmoid and tanh, the activation atom is GraphSpec's DAG primitive. -/
theorem act_eq_dag (s : Shape) (x : Tensor α s) :
    Activation.Kind.relu.applySpec x = (DAG.PrimOp.relu s).specFwd (.cons x .nil) ∧
    Activation.Kind.sigmoid.applySpec x = (DAG.PrimOp.sigmoid s).specFwd (.cons x .nil) ∧
    Activation.Kind.tanh.applySpec x = (DAG.PrimOp.tanh s).specFwd (.cons x .nil) :=
  ⟨rfl, rfl, rfl⟩

end Atom

end OpenTheory.Grammar
