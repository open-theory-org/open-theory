import Models.Grammar.Ops
import Models.Transformer
import Models.Grammar.ScanArray

/-! # The Transformer encoder layer as a grammar term

A post-norm encoder layer is

`residual (self-attention) ; layer norm ; residual (row-affine ; ReLU ; row-affine) ; layer norm`.

Every feature is one subterm: the mask (bidirectional or causal) is an argument of the attention
atom, the activation of the feed-forward block is `act k`, and pre-norm or a different
normalization is a reordering of the `seq`. `encoderLayer_spec_eq` proves that the term computes
TorchLean's `TransformerEncoderLayer.forward`, and `encoderLayer_eq_forward` that it computes the
masked layer `OpenTheory.Transformer.forward` of `Models.Transformer` (this repository's,
over `ℝ`; not TorchLean's encoder–decoder `Spec.Transformer.forward`). The encoder stack is
`stack` of the layer (one parameter pack per layer); `encoder_spec_eq` proves it computes TorchLean's
`TransformerEncoder.forward`. -/

open Spec TorchLean TorchLean.Tensor NN.GraphSpec

namespace OpenTheory.Grammar.Zoo

open Arch Ops

/-- The position-wise feed-forward block `X ↦ ReLU(X W₁ + b₁) W₂ + b₂`. -/
def feedForward (n d f : ℕ) : Arch [[d, f], [f], [f, d], [d]] [[n, d]] [[n, d]] :=
  seq (rowAffine n d f) (seq (act .relu [n, f]) (rowAffine n f d))

/-- Parameter ABI of an encoder layer: attention, first norm, feed-forward, second norm. -/
abbrev encoderLayerParams (H d f : ℕ) : List Shape :=
  mhaParams H d (d / H) ++ ([[d], [d]] ++ ([[d, f], [f], [f, d], [d]] ++ [[d], [d]]))

/-- A post-norm Transformer encoder layer with `H` heads, model width `d`, hidden width `f`,
attention mask `mask` and normalization stabilizer `ε`. -/
def encoderLayer (n H d f : ℕ) (h₁ : n > 0) (h₂ : d > 0) (mask : Option (Tensor Bool [n, n]))
    (ε : ∀ {α : Type} [Scalar α], α) : Arch (encoderLayerParams H d f) [[n, d]] [[n, d]] :=
  seq (residual (Ops.selfAttention n (Nat.ne_of_gt h₁) H d (d / H) mask))
    (seq (Ops.layerNorm n d h₁ h₂ ε)
      (seq (residual (feedForward n d f)) (Ops.layerNorm n d h₁ h₂ ε)))

/-- The parameter pack of a TorchLean encoder layer. -/
def encoderLayerPack {α : Type} [TorchLean.Storage α] {H d f : ℕ}
    (layer : TransformerEncoderLayer H d f α) : TensorPack α (encoderLayerParams H d f) :=
  .cons layer.mha.queryWeight (.cons layer.mha.keyWeight (.cons layer.mha.valueWeight
    (.cons layer.mha.outputWeight (.cons layer.norm1Scale (.cons layer.norm1Bias
    (.cons layer.ffn.inputWeight (.cons layer.ffn.inputBias (.cons layer.ffn.outputWeight
    (.cons layer.ffn.outputBias (.cons layer.norm2Scale (.cons layer.norm2Bias .nil)))))))))))

/-- The encoder-layer term without mask and with TorchLean's default stabilizer computes
TorchLean's `TransformerEncoderLayer.forward`, for every scalar backend. -/
theorem encoderLayer_spec_eq {α : Type} [Scalar α] {n H d f : ℕ} (h₁ : n > 0) (h₂ : d > 0)
    (layer : TransformerEncoderLayer H d f α) (x : Tensor α [n, d]) :
    (encoderLayer n H d f h₁ h₂ none (fun {β} [Scalar β] => TorchLean.normalizationEpsilon)).apply
      (encoderLayerPack layer) x = layer.forward x h₁ h₂ := by
  simp only [encoderLayer, apply, eval_seq]
  rfl

/-- With any mask and stabilizer, the term computes the masked encoder layer
`OpenTheory.Transformer.forward` of `Models.Transformer` (over `ℝ`). -/
theorem encoderLayer_eq_forward {n H d f : ℕ} (cfg : Transformer.Config n H d f)
    (ε : ∀ {α : Type} [Scalar α], α) (hε : ε (α := ℝ) = cfg.epsilon)
    (layer : TransformerEncoderLayer H d f ℝ) (x : Tensor ℝ [n, d])
    (mask : Option (Tensor Bool [n, n])) :
    (encoderLayer n H d f cfg.seq_pos cfg.dim_pos mask ε).apply (encoderLayerPack layer) x =
      Transformer.forward cfg layer x mask := by
  simp only [encoderLayer, apply, eval_seq, Transformer.forward, ← hε]
  rfl

/-- The causal encoder layer is the same term with the causal mask. -/
theorem encoderLayer_causal_eq {n H d f : ℕ} (cfg : Transformer.Config n H d f)
    (ε : ∀ {α : Type} [Scalar α], α) (hε : ε (α := ℝ) = cfg.epsilon)
    (layer : TransformerEncoderLayer H d f ℝ) (x : Tensor ℝ [n, d]) :
    (encoderLayer n H d f cfg.seq_pos cfg.dim_pos (some (causalMask n)) ε).apply
      (encoderLayerPack layer) x = Transformer.causalForward cfg layer x :=
  encoderLayer_eq_forward cfg ε hε layer x _

/-- A stack of `L` post-norm encoder layers, each with its own parameters. -/
def encoder (L n H d f : ℕ) (h₁ : n > 0) (h₂ : d > 0) (mask : Option (Tensor Bool [n, n]))
    (ε : ∀ {α : Type} [Scalar α], α) :
    Arch (repPs (encoderLayerParams H d f) L) [[n, d]] [[n, d]] :=
  stack (encoderLayer n H d f h₁ h₂ mask ε) L

/-- The encoder term without mask and with the default stabilizer computes TorchLean's
`TransformerEncoder.forward`, the left fold of the layers. -/
theorem encoder_spec_eq {α : Type} [Scalar α] {L n H d f : ℕ} (h₁ : n > 0) (h₂ : d > 0)
    (enc : TransformerEncoder L H d f α) (x : Tensor α [n, d]) :
    (encoder L n H d f h₁ h₂ none (fun {β} [Scalar β] => TorchLean.normalizationEpsilon)).apply
      (stackPack fun i => encoderLayerPack (enc.layers.getScalar i)) x = enc.forward x h₁ h₂ := by
  have hmap : (List.ofFn fun i => encoderLayerPack (enc.layers.getScalar i)) =
      (List.ofFn fun i => enc.layers.getScalar i).map encoderLayerPack := by
    rw [List.map_ofFn]
    rfl
  rw [TransformerEncoder.forward, tensor_foldl_vec, apply, encoder, eval_stack, hmap,
    foldl_apply _ encoderLayerPack (fun l y => l.forward y h₁ h₂)
      (fun l y => encoderLayer_spec_eq h₁ h₂ l y)]
  rfl

end OpenTheory.Grammar.Zoo
