import Objects.Architecture.Ops
import NN.Spec.Models.Gnn
import NN.Spec.Core.Context.Real
import NN.Proofs.Tensor.Basic.Folds
import NN.Proofs.Tensor.Euclidean

/-! # Graph convolutional and message-passing networks as grammar terms

The two-layer GCN with mean readout is `gcn ; ReLU ; gcn ; mean over nodes`. The `mpnn` atom
generalizes graph convolution with an explicit self-update matrix `X ↦ A X W_msg + X W_self + b`,
subsuming both `gcnLayerSpec` (at `W_self = 0`) and Cayley-graph message-passing layers. -/

open Spec TorchLean TorchLean.Tensor NN.GraphSpec

namespace OpenTheory.Objects.Architecture.Zoo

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

/-- Parameter ABI of a two-layer message-passing GNN with mean readout. -/
abbrev mpnn2Params (n i hd o : ℕ) : List Shape :=
  [[n, n], [i, hd], [i, hd], [hd], [n, n], [hd, o], [hd, o], [o]]

/-- Two-layer message-passing GNN `X ↦ mean_rows (MPNN₂ (ReLU (MPNN₁ X)))` on `n` nodes. -/
def mpnn2 (n i hd o : ℕ) (hn : n > 0) : Arch (mpnn2Params n i hd o) [[n, i]] [[o]] :=
  seq (Ops.mpnn n i hd) (seq (act .relu [n, hd]) (seq (Ops.mpnn n hd o) (meanRows n o hn)))

/-- Over `ℝ`, setting the self-update matrix `W_self = 0` in `Ops.mpnn` recovers TorchLean's
`Spec.gcnLayerSpec`. -/
theorem mpnn_zero_self_eq_gcnLayerSpec {n i o : ℕ}
    (layer : Spec.GCNLayerSpec n i o ℝ) (x : Tensor ℝ [n, i]) :
    (Ops.mpnn n i o).apply
      (.cons layer.A (.cons layer.W (.cons (0 : Tensor ℝ [i, o]) (.cons layer.b .nil)))) x =
      Spec.gcnLayerSpec layer x := by
  change addSpec
    (addSpec (matMulSpec (matMulSpec layer.A x) layer.W)
      (matMulSpec x (0 : Tensor ℝ [i, o])))
    (broadcastTo (rowsBroadcast n o) layer.b) =
    addSpec (matMulSpec (matMulSpec layer.A x) layer.W)
      (broadcastTo (rowsBroadcast n o) layer.b)
  have hzero : matMulSpec x (0 : Tensor ℝ [i, o]) = 0 := by
    apply Tensor.Internal.Rep.ext
    rintro ⟨r, c, ⟨⟩⟩
    rw [← get2_eq_apply, get2_mat_mul_spec]
    have h0 : ∀ k : Fin i, get2 (0 : Tensor ℝ [i, o]) k c = 0 := by
      intro k
      rw [get2_eq_apply, ← TorchLean.Tensor.toEuclidean_apply, map_zero]
      rfl
    have h0r : (0 : Tensor ℝ [n, o]) (r, c, PUnit.unit) = 0 := by
      rw [← TorchLean.Tensor.toEuclidean_apply, map_zero]
      rfl
    simp [h0, h0r]
  simp only [hzero, Tensor.addSpec_eq_add, add_zero]

end OpenTheory.Objects.Architecture.Zoo
