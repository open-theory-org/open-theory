import Models.Grammar.Ops
import NN.Spec.Models.Gnn

/-! # Graph convolutional network as a grammar term

The two-layer GCN with mean readout is `gcn ; ReLU ; gcn ; mean over nodes`. The adjacency
`A` is a parameter tensor of each layer, as in TorchLean's `GCNLayerSpec` (a fixed normalized
graph is the special case of a frozen parameter, `Arch.reparam`). `gcn2_spec_eq` proves the
term computes TorchLean's `Models.GCN2Spec.forward`. -/

open Spec TorchLean TorchLean.Tensor NN.GraphSpec

namespace OpenTheory.Grammar.Zoo

open Arch Ops

/-- Parameter ABI of the two-layer GCN: adjacency, weight and bias of each layer. -/
abbrev gcn2Params (n i hd o : ℕ) : List Shape := [[n, n], [i, hd], [hd], [n, n], [hd, o], [o]]

/-- The two-layer GCN `X ↦ mean_rows (A₂ ReLU(A₁ X W₁ + b₁) W₂ + b₂)` on `n` nodes. -/
def gcn2 (n i hd o : ℕ) (hn : n > 0) : Arch (gcn2Params n i hd o) [[n, i]] [[o]] :=
  seq (gcnLayer n i hd) (seq (act .relu [n, hd]) (seq (gcnLayer n hd o) (meanRows n o hn)))

/-- The parameter pack of a TorchLean two-layer GCN. -/
def gcn2Pack {α : Type} [TorchLean.Storage α] {n i hd o : ℕ} (m : Models.GCN2Spec n i hd o α) :
    TensorPack α (gcn2Params n i hd o) :=
  .cons m.inputLayer.A (.cons m.inputLayer.W (.cons m.inputLayer.b
    (.cons m.outputLayer.A (.cons m.outputLayer.W (.cons m.outputLayer.b .nil)))))

/-- The GCN term computes TorchLean's `GCN2Spec.forward`, for every scalar backend. -/
theorem gcn2_spec_eq {α : Type} [Scalar α] {n i hd o : ℕ} (hn : n > 0)
    (m : Models.GCN2Spec n i hd o α) (x : Tensor α [n, i]) :
    (gcn2 n i hd o hn).apply (gcn2Pack m) x = m.forward x hn :=
  rfl

end OpenTheory.Grammar.Zoo
