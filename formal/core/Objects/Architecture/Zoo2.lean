import Objects.Architecture.Transformer
import Objects.Architecture.Recurrent
import Objects.Architecture.StateSpace
import Objects.Architecture.Feedforward
import NN.Spec.Models.Seq2seq
import NN.Spec.Models.Vae

/-! # Architecture grammar zoo (part 2): encoder-decoder, seq2seq, VAE, selective Mamba, and SOTA blocks

This file closes the remaining TorchLean specification models in `Objects.Architecture.Arch` and
adds the derived SOTA combinators (`GLU`, `ReGLU`, `GeGLU`, `SwiGLU`, row-wise `SwiGLU`, RoPE
self-attention, circular 1D conv blocks, and sparse residual top-`k` MoE blocks). Note that `GLU`
and `SwiGLU` require zero new atoms beyond TorchLean's `Atom.act .silu` / `.sigmoid` and
`Atom.mul`. -/

open Spec TorchLean TorchLean.Tensor NN.GraphSpec

namespace OpenTheory.Objects.Architecture.Zoo

open Arch Ops

/-! ## Wiring helpers and additional `Spec` atoms -/

/-- Run `f` on the left wires and leave the right wires untouched, without adding `[]` to the
parameter ABI. -/
def parIdRight {ps a b c : List Shape} (f : Arch ps a b) : Arch ps (a ++ c) (b ++ c) :=
  reparam (appendNil ps) (par f (id c))

/-- Evaluation of `parIdRight` on concatenated input wires. -/
@[simp]
theorem eval_parIdRight {α : Type} [Scalar α] {ps a b c : List Shape} (f : Arch ps a b)
    (p : TensorPack α ps) (x : TensorPack α a) (y : TensorPack α c) :
    (parIdRight f).eval p (x.append y) = (f.eval p x).append y := by
  simp [parIdRight, appendNil]

/-- Pointwise `x ↦ exp(x / 2)`, converting log-variance to standard deviation in a diagonal
Gaussian VAE: TorchLean `scaleSpec` by `1/2`, then `expSpec`. -/
def expHalf (s : Shape) : Arch [] [s] [s] :=
  seq (atom (.scale s (fun {β} [Scalar β] => (1 / 2 : β)))) (atom (.exp s))

/-! ## Gated MLPs: GLU, ReGLU, GeGLU, and SwiGLU (zero new atoms) -/

/-- Parameter shapes of `gatedMlp`: `W₁, b₁` (gate), `V, c` (value), `W₂, b₂` (output). -/
abbrev gatedMlpParams (d h o : ℕ) : List Shape :=
  [[h, d], [h], [h, d], [h], [o, h], [o]]

/-- The gated feed-forward block `x ↦ W₂ (k(W₁ x + b₁) ⊙ (V x + c)) + b₂`: GLU for sigmoid,
ReGLU for ReLU, GeGLU for GELU, and SwiGLU for SiLU. Uses only existing `act` and `mul` atoms. -/
def gatedMlp (k : Activation.Kind) (d h o : ℕ) : Arch (gatedMlpParams d h o) [[d]] [[o]] :=
  seq (seq (copy [[d]]) (par (seq (linear d h) (act k [h])) (linear d h)))
    (seq (mul [h]) (linear h o))

/-- Gated Linear Unit (`GLU`): `x ↦ W₂ (σ(W₁ x + b₁) ⊙ (V x + c)) + b₂`. -/
def glu (d h o : ℕ) : Arch (gatedMlpParams d h o) [[d]] [[o]] :=
  gatedMlp .sigmoid d h o

/-- ReGLU block: `x ↦ W₂ (ReLU(W₁ x + b₁) ⊙ (V x + c)) + b₂`. -/
def reglu (d h o : ℕ) : Arch (gatedMlpParams d h o) [[d]] [[o]] :=
  gatedMlp .relu d h o

/-- GeGLU block: `x ↦ W₂ (GELU(W₁ x + b₁) ⊙ (V x + c)) + b₂`. -/
def geglu (d h o : ℕ) : Arch (gatedMlpParams d h o) [[d]] [[o]] :=
  gatedMlp .gelu d h o

/-- SwiGLU block: `x ↦ W₂ (SiLU(W₁ x + b₁) ⊙ (V x + c)) + b₂`, built purely from TorchLean's
`Atom.act .silu` (`Activation.swishSpec`) and `Atom.mul`. -/
def swiglu (d h o : ℕ) : Arch (gatedMlpParams d h o) [[d]] [[o]] :=
  gatedMlp .silu d h o

/-- Exact evaluation theorem verifying `swiglu` computes `W₂ (SiLU(W₁ x + b₁) ⊙ (V x + c)) + b₂`. -/
theorem swiglu_eval_eq {α : Type} [Scalar α] {d h o : ℕ}
    (gateLin valLin : LinearSpec α d h) (outLin : LinearSpec α h o) (x : Tensor α [d]) :
    (swiglu d h o).apply
      (.cons gateLin.weights (.cons gateLin.bias
        (.cons valLin.weights (.cons valLin.bias
          (.cons outLin.weights (.cons outLin.bias .nil)))))) x =
      linearSpec outLin
        (mulSpec (Activation.swishSpec (linearSpec gateLin x)) (linearSpec valLin x)) :=
  rfl

/-- Parameter shapes of row-wise gated Transformer FFN `rowGatedMlp`:
`W₁, b₁` (gate), `V, c` (value), `W₂, b₂` (output). -/
abbrev rowGatedMlpParams (d f : ℕ) : List Shape :=
  [[d, f], [f], [d, f], [f], [f, d], [d]]

/-- Position-wise gated feed-forward block on sequence matrices `[n, d]`:
`X ↦ (k(X W₁ + b₁) ⊙ (X V + c)) W₂ + b₂`. -/
def rowGatedMlp (k : Activation.Kind) (n d f : ℕ) :
    Arch (rowGatedMlpParams d f) [[n, d]] [[n, d]] :=
  seq (seq (copy [[n, d]]) (par (seq (rowAffine n d f) (act k [n, f])) (rowAffine n d f)))
    (seq (mul [n, f]) (rowAffine n f d))

/-- Position-wise SwiGLU feed-forward block for modern Transformers. -/
def rowSwiGLU (n d f : ℕ) : Arch (rowGatedMlpParams d f) [[n, d]] [[n, d]] :=
  rowGatedMlp .silu n d f

/-! ## Derived SOTA blocks using the 4 new closed atoms -/

/-- Self-attention block preceded by rotary positional embeddings (`Spec.ropeApplySpec`). -/
def ropeSelfAttention (n : ℕ) (hn : n ≠ 0) (H d hd : ℕ)
    (mask : Option (Tensor Bool [n, n])) (startPos : ℕ := 0) :
    Arch (mhaParams H d hd) [[n, d]] [[n, d]] :=
  seq (ps₁ := []) (Ops.rope n d startPos) (Ops.selfAttention n hn H d hd mask)

/-- Circular 1D convolution followed by pointwise activation `k`. -/
def circularConvBlock (k : Activation.Kind) (inC outC len kernelSize : ℕ) (hlen : 0 < len) :
    Arch [[outC, inC, kernelSize], [outC]] [[inC, len]] [[outC, len]] :=
  post (Ops.circularConv1d inC outC len kernelSize hlen) (act k [outC, len])

/-- Residual sparse top-`kActive` Mixture-of-Experts block `x ↦ x + TopKMoE(x)`. -/
def residualTopKMoE (E kActive d dHidden : ℕ) :
    Arch [[E, d], [E, dHidden, d], [E, d, dHidden]] [[d]] [[d]] :=
  residual (Ops.topKMoE E kActive d dHidden d)

/-! ## Transformer decoder layer, decoder stack, and full encoder-decoder Transformer -/

/-- Parameter ABI of a Transformer decoder layer: self-attention, norm 1, cross-attention, norm 2,
feed-forward block, norm 3. -/
abbrev decoderLayerParams (H d f : ℕ) : List Shape :=
  (mhaParams H d (d / H) ++ [[d], [d]]) ++
    (mhaParams H d (d / H) ++ ([[d], [d]] ++ ([[d, f], [f], [f, d], [d]] ++ [[d], [d]])))

/-- Self-attention + Add & Norm stage of a Transformer decoder layer, passing encoder memory
through untouched on the second wire. -/
def decoderSelfStage (n H d : ℕ) (h₁ : n > 0) (h₂ : d > 0)
    (targetMask : Option (Tensor Bool [n, n])) (ε : ∀ {α : Type} [Scalar α], α) :
    Arch (mhaParams H d (d / H) ++ [[d], [d]]) [[n, d], [n, d]] [[n, d], [n, d]] :=
  parIdRight (c := [[n, d]])
    (seq (residual (Ops.selfAttention n (Nat.ne_of_gt h₁) H d (d / H) targetMask))
      (Ops.layerNorm n d h₁ h₂ ε))

/-- Cross-attention with residual addition `(y, mem) ↦ y + CrossAttn(y, mem)`. -/
def decoderCrossRes (n H d : ℕ) (h₁ : n > 0) (memoryMask : Option (Tensor Bool [n, n])) :
    Arch (mhaParams H d (d / H)) [[n, d], [n, d]] [[n, d]] :=
  residualCtx (crossAttention n n (Nat.ne_of_gt h₁) (Nat.ne_of_gt h₁) H d memoryMask)

/-- A post-norm Transformer decoder layer: masked self-attention + Add & Norm, cross-attention to
the encoder output + Add & Norm, position-wise feed-forward + Add & Norm. Inputs: `[target, mem]`. -/
def decoderLayer (n H d f : ℕ) (h₁ : n > 0) (h₂ : d > 0)
    (targetMask : Option (Tensor Bool [n, n]))
    (memoryMask : Option (Tensor Bool [n, n]))
    (ε : ∀ {α : Type} [Scalar α], α) :
    Arch (decoderLayerParams H d f) [[n, d], [n, d]] [[n, d]] :=
  seq (decoderSelfStage n H d h₁ h₂ targetMask ε)
    (seq (decoderCrossRes n H d h₁ memoryMask)
      (seq (Ops.layerNorm n d h₁ h₂ ε)
        (seq (residual (feedForward n d f)) (Ops.layerNorm n d h₁ h₂ ε))))

/-- The parameter pack of a TorchLean `TransformerDecoderLayer`. -/
def decoderLayerPack {α : Type} [TorchLean.Storage α] {H d f : ℕ}
    (layer : TransformerDecoderLayer H d f α) : TensorPack α (decoderLayerParams H d f) :=
  .cons layer.selfAttn.queryWeight (.cons layer.selfAttn.keyWeight (.cons layer.selfAttn.valueWeight
    (.cons layer.selfAttn.outputWeight (.cons layer.norm1Scale (.cons layer.norm1Bias
    (.cons layer.crossAttn.queryWeight (.cons layer.crossAttn.keyWeight
    (.cons layer.crossAttn.valueWeight (.cons layer.crossAttn.outputWeight
    (.cons layer.norm2Scale (.cons layer.norm2Bias
    (.cons layer.ffn.inputWeight (.cons layer.ffn.inputBias (.cons layer.ffn.outputWeight
    (.cons layer.ffn.outputBias (.cons layer.norm3Scale (.cons layer.norm3Bias .nil)))))))))))))))))

/-- The decoder-layer term with TorchLean's default stabilizer computes
`Spec.TransformerDecoderLayer.forward`, for every scalar backend and any target and memory masks. -/
theorem decoderLayer_spec_eq {α : Type} [Scalar α] {n H d f : ℕ} (h₁ : n > 0) (h₂ : d > 0)
    (targetMask memoryMask : Option (Tensor Bool [n, n]))
    (layer : TransformerDecoderLayer H d f α) (x mem : Tensor α [n, d]) :
    (decoderLayer n H d f h₁ h₂ targetMask memoryMask
        (fun {β} [Scalar β] => TorchLean.normalizationEpsilon)).eval
      (decoderLayerPack layer) (.cons x (.cons mem .nil)) =
      .cons (layer.forward x mem h₁ h₂ targetMask memoryMask) .nil := by
  let ε : ∀ {β : Type} [Scalar β], β := fun {β} [Scalar β] => TorchLean.normalizationEpsilon
  let pSelf : TensorPack α (mhaParams H d (d / H) ++ [[d], [d]]) :=
    .cons layer.selfAttn.queryWeight (.cons layer.selfAttn.keyWeight
      (.cons layer.selfAttn.valueWeight (.cons layer.selfAttn.outputWeight
      (.cons layer.norm1Scale (.cons layer.norm1Bias .nil)))))
  let pCross : TensorPack α (mhaParams H d (d / H)) :=
    .cons layer.crossAttn.queryWeight (.cons layer.crossAttn.keyWeight
      (.cons layer.crossAttn.valueWeight (.cons layer.crossAttn.outputWeight .nil)))
  let pNorm2 : TensorPack α [[d], [d]] := .cons layer.norm2Scale (.cons layer.norm2Bias .nil)
  let pFfn : TensorPack α [[d, f], [f], [f, d], [d]] :=
    .cons layer.ffn.inputWeight (.cons layer.ffn.inputBias
      (.cons layer.ffn.outputWeight (.cons layer.ffn.outputBias .nil)))
  let pNorm3 : TensorPack α [[d], [d]] := .cons layer.norm3Scale (.cons layer.norm3Bias .nil)
  have hp : decoderLayerPack layer =
      pSelf.append (pCross.append (pNorm2.append (pFfn.append pNorm3))) := rfl
  have hSelf : (decoderSelfStage n H d h₁ h₂ targetMask ε).eval pSelf (.cons x (.cons mem .nil)) =
      .cons (Spec.layerNorm
        (addSpec x (MultiHeadAttention.forward n (Nat.ne_of_gt h₁) layer.selfAttn x targetMask))
        layer.norm1Scale layer.norm1Bias h₁ h₂) (.cons mem .nil) := by
    have hIn : (TensorPack.cons x (.cons mem .nil) : TensorPack α [[n, d], [n, d]]) =
        (TensorPack.cons x .nil).append (.cons mem .nil) := rfl
    rw [decoderSelfStage, hIn, eval_parIdRight]
    have hpS : pSelf =
        (TensorPack.cons layer.selfAttn.queryWeight (.cons layer.selfAttn.keyWeight
          (.cons layer.selfAttn.valueWeight (.cons layer.selfAttn.outputWeight .nil)))).append
        (.cons layer.norm1Scale (.cons layer.norm1Bias .nil)) := rfl
    rw [hpS, eval_seq_append, eval_single, eval_residual]
    rfl
  have hCross : ∀ (y : Tensor α [n, d]),
      (decoderCrossRes n H d h₁ memoryMask).eval pCross (.cons y (.cons mem .nil)) =
        .cons (addSpec y (multiHeadCrossAttention (nQ := n) (nK := n)
          (Nat.ne_of_gt h₁) (Nat.ne_of_gt h₁) layer.crossAttn y mem memoryMask)) .nil := by
    intro y
    rw [decoderCrossRes, eval_residualCtx]
    rfl
  have hFfn : ∀ (z : Tensor α [n, d]),
      (residual (feedForward n d f)).eval pFfn (.cons z .nil) =
        .cons (addSpec z (FeedForward.forward layer.ffn z)) .nil := by
    intro z
    rw [eval_single, eval_residual]
    rfl
  rw [decoderLayer, hp, eval_seq_append, hSelf, eval_seq_append, hCross,
    eval_seq_append, eval_seq_append]
  change (Ops.layerNorm n d h₁ h₂ ε).eval pNorm3
    ((residual (feedForward n d f)).eval pFfn (.cons _ .nil)) = _
  rw [hFfn]
  rfl

/-- A decoder layer lifted to carry the encoder memory unchanged on the second wire, so `L` layers
can be composed with `Arch.stack`. -/
def decoderLayerCarry (n H d f : ℕ) (h₁ : n > 0) (h₂ : d > 0)
    (targetMask memoryMask : Option (Tensor Bool [n, n]))
    (ε : ∀ {α : Type} [Scalar α], α) :
    Arch (decoderLayerParams H d f) [[n, d], [n, d]] [[n, d], [n, d]] :=
  seq (ps₁ := []) (par (id [[n, d]]) (copy [[n, d]]))
    (parIdRight (c := [[n, d]]) (decoderLayer n H d f h₁ h₂ targetMask memoryMask ε))

/-- A stack of `L` post-norm Transformer decoder layers taking `[target, encoderOutput]`. -/
def decoder (L n H d f : ℕ) (h₁ : n > 0) (h₂ : d > 0)
    (targetMask memoryMask : Option (Tensor Bool [n, n]))
    (ε : ∀ {α : Type} [Scalar α], α) :
    Arch (repPs (decoderLayerParams H d f) L) [[n, d], [n, d]] [[n, d]] :=
  post (stack (decoderLayerCarry n H d f h₁ h₂ targetMask memoryMask ε) L)
    (par (id [[n, d]]) (drop [[n, d]]))

/-- Parameter pack of a TorchLean `TransformerDecoder`. -/
def decoderPack {α : Type} [Scalar α] {L H d f : ℕ}
    (dec : TransformerDecoder L H d f α) : TensorPack α (repPs (decoderLayerParams H d f) L) :=
  stackPack fun i => decoderLayerPack (dec.layers.getScalar i)

/-- Folding a memory-carrying two-wire block over encoded parameters folds its first-wire map. -/
private theorem foldl_carry {α β : Type} [Scalar α] {ps : List Shape} {σ τ : Shape}
    (f : Arch ps [σ, τ] [σ, τ]) (enc : β → TensorPack α ps)
    (F : β → Tensor α σ → Tensor α τ → Tensor α σ)
    (hF : ∀ b x m, f.eval (enc b) (.cons x (.cons m .nil)) = .cons (F b x m) (.cons m .nil))
    (l : List β) (x : Tensor α σ) (m : Tensor α τ) :
    List.foldl (fun y p => f.eval p y) (.cons x (.cons m .nil)) (l.map enc) =
      .cons (List.foldl (fun y b => F b y m) x l) (.cons m .nil) := by
  induction l generalizing x with
  | nil => rfl
  | cons b l ih =>
    rw [List.map_cons, List.foldl_cons, hF, ih, List.foldl_cons]

/-- The decoder-stack term computes TorchLean's `Spec.TransformerDecoder.forward`. -/
theorem decoder_spec_eq {α : Type} [Scalar α] {L n H d f : ℕ} (h₁ : n > 0) (h₂ : d > 0)
    (targetMask memoryMask : Option (Tensor Bool [n, n]))
    (dec : TransformerDecoder L H d f α) (x mem : Tensor α [n, d]) :
    (decoder L n H d f h₁ h₂ targetMask memoryMask
        (fun {β} [Scalar β] => TorchLean.normalizationEpsilon)).eval
      (decoderPack dec) (.cons x (.cons mem .nil)) =
      .cons (dec.forward x mem h₁ h₂ targetMask memoryMask) .nil := by
  have hmap : (List.ofFn fun i => decoderLayerPack (dec.layers.getScalar i)) =
      (List.ofFn fun i => dec.layers.getScalar i).map decoderLayerPack := by
    rw [List.map_ofFn]
    rfl
  have hstep : ∀ (layer : TransformerDecoderLayer H d f α) (y m : Tensor α [n, d]),
      (decoderLayerCarry n H d f h₁ h₂ targetMask memoryMask
          (fun {β} [Scalar β] => TorchLean.normalizationEpsilon)).eval
        (decoderLayerPack layer) (.cons y (.cons m .nil)) =
        .cons (layer.forward y m h₁ h₂ targetMask memoryMask) (.cons m .nil) := by
    intro layer y m
    rw [decoderLayerCarry]
    change (parIdRight (c := [[n, d]]) (decoderLayer n H d f h₁ h₂ targetMask memoryMask
        (fun {β} [Scalar β] => TorchLean.normalizationEpsilon))).eval
      (decoderLayerPack layer) ((TensorPack.cons y (.cons m .nil)).append (.cons m .nil)) = _
    rw [eval_parIdRight, decoderLayer_spec_eq]
    rfl
  rw [decoder, eval_post, decoderPack, eval_stack, hmap,
    foldl_carry _ decoderLayerPack (fun l y m => l.forward y m h₁ h₂ targetMask memoryMask)
      hstep,
    TransformerDecoder.forward, tensor_foldl_vec]
  rfl

/-- Parameter ABI of the full encoder-decoder Transformer: input embedding, encoder stack,
target embedding, decoder stack, and output projection. -/
abbrev transformerParams (L H d f : ℕ) : List Shape :=
  (([[d, d]] ++ repPs (encoderLayerParams H d f) L) ++ [[d, d]]) ++
    (repPs (decoderLayerParams H d f) L ++ [[d, d]])

/-- Full encoder-decoder Transformer taking `[source, target]` of shape `[n, d]`. -/
def transformer (L n H d f : ℕ) (h₁ : n > 0) (h₂ : d > 0)
    (targetMask memoryMask : Option (Tensor Bool [n, n]))
    (ε : ∀ {α : Type} [Scalar α], α) :
    Arch (transformerParams L H d f) [[n, d], [n, d]] [[n, d]] :=
  seq
    (par (seq (matMulRight n d d) (encoder L n H d f h₁ h₂ none ε))
         (matMulRight n d d))
    (seq (ps₁ := []) (swap [[n, d]] [[n, d]])
      (seq (decoder L n H d f h₁ h₂ targetMask memoryMask ε)
           (matMulRight n d d)))

/-- Parameter pack of a TorchLean `Spec.Transformer`. -/
def transformerPack {α : Type} [Scalar α] {L H d f : ℕ}
    (t : Spec.Transformer L H d f α) : TensorPack α (transformerParams L H d f) :=
  ((TensorPack.cons t.inputEmbedding .nil).append
    (stackPack fun i => encoderLayerPack (t.encoder.layers.getScalar i))).append
    (.cons t.outputEmbedding .nil) |>.append
    ((decoderPack t.decoder).append (.cons t.outputProjection .nil))

/-- The full Transformer term computes TorchLean's `Spec.Transformer.forward`. -/
theorem transformer_spec_eq {α : Type} [Scalar α] {L n H d f : ℕ} (h₁ : n > 0) (h₂ : d > 0)
    (targetMask memoryMask : Option (Tensor Bool [n, n]))
    (t : Spec.Transformer L H d f α) (input target : Tensor α [n, d]) :
    (transformer L n H d f h₁ h₂ targetMask memoryMask
        (fun {β} [Scalar β] => TorchLean.normalizationEpsilon)).eval
      (transformerPack t) (.cons input (.cons target .nil)) =
      .cons (t.forward input target h₁ h₂ targetMask memoryMask) .nil := by
  let ε : ∀ {β : Type} [Scalar β], β := fun {β} [Scalar β] => TorchLean.normalizationEpsilon
  have hEnc : (encoder L n H d f h₁ h₂ none ε).eval
      (stackPack fun i => encoderLayerPack (t.encoder.layers.getScalar i))
      (.cons (matMulSpec input t.inputEmbedding) .nil) =
      .cons (t.encoder.forward (matMulSpec input t.inputEmbedding) h₁ h₂) .nil := by
    rw [eval_single, encoder_spec_eq]
  have hDec : (decoder L n H d f h₁ h₂ targetMask memoryMask ε).eval (decoderPack t.decoder)
      (.cons (matMulSpec target t.outputEmbedding)
        (.cons (t.encoder.forward (matMulSpec input t.inputEmbedding) h₁ h₂) .nil)) =
      .cons (t.decoder.forward (matMulSpec target t.outputEmbedding)
        (t.encoder.forward (matMulSpec input t.inputEmbedding) h₁ h₂)
        h₁ h₂ targetMask memoryMask) .nil :=
    decoder_spec_eq h₁ h₂ targetMask memoryMask t.decoder _ _
  have hIn : (TensorPack.cons input (.cons target .nil) : TensorPack α [[n, d], [n, d]]) =
      (TensorPack.cons input .nil).append (.cons target .nil) := rfl
  rw [transformer, transformerPack, eval_seq_append, hIn, eval_par_append, eval_seq_append]
  change (seq (ps₁ := []) (swap [[n, d]] [[n, d]])
    (seq (decoder L n H d f h₁ h₂ targetMask memoryMask ε) (matMulRight n d d))).eval
    ((decoderPack t.decoder).append (.cons t.outputProjection .nil))
    (((encoder L n H d f h₁ h₂ none ε).eval _ (.cons (matMulSpec input t.inputEmbedding) .nil)).append
      (.cons (matMulSpec target t.outputEmbedding) .nil)) = _
  rw [hEnc]
  change (seq (decoder L n H d f h₁ h₂ targetMask memoryMask ε) (matMulRight n d d)).eval
    ((decoderPack t.decoder).append (.cons t.outputProjection .nil))
    (.cons (matMulSpec target t.outputEmbedding)
      (.cons (t.encoder.forward (matMulSpec input t.inputEmbedding) h₁ h₂) .nil)) = _
  rw [eval_seq_append, hDec]
  rfl

/-! ## Seq2Seq (RNN encoder-decoder with optional causal decoder self-attention) -/

/-- Auxiliary lemma: a stateless `mapAccumLoop` builds the array of `g 0, ..., g (n-1)`. -/
private theorem mapAccumLoop_stateless {S R : Type} (n : ℕ) (s : S) (g : Fin n → R) :
    ∀ (k i : ℕ) (hi : i ≤ n) (acc : Array R) (hacc : acc.size = i), n - i = k →
      (∀ (j : ℕ) (hj : j < i), acc[j]'(by omega) = g ⟨j, by omega⟩) →
      ∀ (j : Fin n),
        ((Sequence.Internal.mapAccumLoop n (fun idx _ => (s, g idx)) i hi s acc hacc).2.val)[j.val]'
          (by rw [(Sequence.Internal.mapAccumLoop n (fun idx _ => (s, g idx)) i hi s acc hacc).2.property]; exact j.isLt) =
        g j := by
  intro k
  induction k with
  | zero =>
    intro i hi acc hacc hk hinv j
    have hni : ¬ i < n := by omega
    have hji : j.val < i := by omega
    rw [Sequence.Internal.mapAccumLoop]
    simp only [hni, dite_false]
    exact hinv j.val hji
  | succ k ih =>
    intro i hi acc hacc hk hinv j
    have hni : i < n := by omega
    rw [Sequence.Internal.mapAccumLoop]
    simp only [hni, dite_true]
    refine ih (i + 1) hni (acc.push (g ⟨i, hni⟩)) (by simp [hacc]) (by omega) ?_ j
    intro m hm
    by_cases hmi : m < i
    · rw [Array.getElem_push_lt (by omega)]
      exact hinv m hmi
    · have hmeq : m = i := by omega
      subst hmeq
      simpa [hacc] using (Array.getElem_push_eq (xs := acc) (x := g ⟨m, hni⟩))

/-- A stateless `Sequence.mapAccum` simply tabulates `g`. -/
private theorem mapAccum_stateless_getScalar {S R : Type} [TorchLean.Storage R]
    (n : ℕ) (s : S) (g : Fin n → R) :
    (Sequence.mapAccum n s fun i _ => (s, g i)).2.getScalar = g := by
  funext j
  unfold Sequence.mapAccum
  rw [Tensor.getScalar_ofFn]
  exact mapAccumLoop_stateless n s g n 0 (Nat.zero_le n) #[] rfl (by omega)
    (fun m hm => absurd hm (Nat.not_lt_zero m)) j

/-- A stateless `scan` maps a single-wire block `f` across every row of a sequence tensor. -/
theorem eval_scan_stateless {α : Type} [Scalar α] {ps : List Shape} {x y : Shape} (T : ℕ)
    (f : Arch ps [x] [y]) (p : TensorPack α ps) (xs : Tensor α (.dim T x)) :
    (scan (S := []) (x := x) (y := y) T f).eval p (.cons xs .nil) =
      .cons (Tensor.dim fun i : Fin T => f.apply p (get xs i)) .nil := by
  have hstep : scanStep (f.eval p) xs = fun i (_ : TensorPack α []) =>
      (.nil, f.apply p (get xs i)) := by
    funext i s
    cases s
    rfl
  change (scan (S := []) (x := x) (y := y) T f).eval p (TensorPack.nil.append (.cons xs .nil)) = _
  rw [eval_scan, hstep, scanOut, mapAccum_stateless_getScalar]
  generalize (Sequence.mapAccum T (TensorPack.nil : TensorPack α [])
    fun i _ => (TensorPack.nil, f.apply p (get xs i))).1 = s
  cases s
  rfl

/-- Seq2Seq RNN encoder taking an explicit initial hidden state `[h₀, xs]` and returning
`[outputs, finalHidden]`. -/
def seq2seqEncoderWithInit (T d h : ℕ) : Arch (rnnParams d h) [[h], [T, d]] [[T, h], [h]] :=
  post (scan (S := [[h]]) (x := [d]) (y := [h]) T (emitState (rnnCell d h)))
    (swap [[h]] [[T, h]])

/-- Seq2Seq RNN encoder starting from the zero initial hidden state (via GraphSpec's
`DAG.PrimOp.zero`), taking `[xs]` and returning `[outputs, finalHidden]`. -/
def seq2seqEncoder (T d h : ℕ) : Arch (rnnParams d h) [[T, d]] [[T, h], [h]] :=
  seq (ps₁ := []) (par (Ops.zero [h]) (id [[T, d]]))
    (seq2seqEncoderWithInit T d h)

/-- Parameter pack of a `Seq2SeqRNNEncoderSpec`. -/
def seq2seqEncoderPack {α : Type} [TorchLean.Storage α] {d h : ℕ}
    (enc : Seq2SeqRNNEncoderSpec α d h) : TensorPack α (rnnParams d h) :=
  .cons enc.rnn.weights (.cons enc.rnn.bias .nil)

/-- The `seq2seqEncoderWithInit` term computes `Spec.Seq2SeqRNNEncoderSpec.forward` with `some h₀`. -/
theorem seq2seqEncoderWithInit_spec_eq {α : Type} [Scalar α] {T d h : ℕ}
    (enc : Seq2SeqRNNEncoderSpec α d h) (h₀ : Tensor α [h]) (xs : Tensor α [T, d]) :
    (seq2seqEncoderWithInit T d h).eval (seq2seqEncoderPack enc) (.cons h₀ (.cons xs .nil)) =
      .cons (enc.forward xs (some h₀)).1 (.cons (enc.forward xs (some h₀)).2 .nil) := by
  have hmap := mapAccum_map T (fun s : Tensor α [h] => TensorPack.cons s .nil) h₀
    (fun i prev => let next := rnnCellSpec enc.rnn (get xs i) prev; (next, next))
    (scanStep ((emitState (rnnCell d h)).eval (seq2seqEncoderPack enc)) xs)
    (by intro i s; rfl)
  change (swap [[h]] [[T, h]]).eval .nil
      ((scan (S := [[h]]) (x := [d]) (y := [h]) T (emitState (rnnCell d h))).eval
        (seq2seqEncoderPack enc) ((TensorPack.cons h₀ .nil).append (.cons xs .nil))) = _
  rw [eval_scan, hmap]
  rfl

/-- The `seq2seqEncoder` term computes `Spec.Seq2SeqRNNEncoderSpec.forward` with zero initial state
(`h0 = none`). -/
theorem seq2seqEncoder_spec_eq {α : Type} [Scalar α] {T d h : ℕ}
    (enc : Seq2SeqRNNEncoderSpec α d h) (xs : Tensor α [T, d]) :
    (seq2seqEncoder T d h).eval (seq2seqEncoderPack enc) (.cons xs .nil) =
      .cons (enc.forward xs none).1 (.cons (enc.forward xs none).2 .nil) := by
  have heq := seq2seqEncoderWithInit_spec_eq enc (Tensor.full [h] 0) xs
  change (seq2seqEncoderWithInit T d h).eval (seq2seqEncoderPack enc)
      (.cons (Tensor.full [h] 0) (.cons xs .nil)) = _
  exact heq

/-- Parameter ABI of the optional causal self-attention preprocessing in `Seq2SeqDecoderSpec`. -/
abbrev seq2seqAttendParams (d : ℕ) : Option ℕ → List Shape
  | none => []
  | some H => mhaParams H d (d / H)

/-- Optional causal self-attention over decoder embeddings (`id` when `none`, causal MHA when
`some H`). -/
def seq2seqAttend (T d : ℕ) (hT : T ≠ 0) :
    (attnHeads : Option ℕ) → Arch (seq2seqAttendParams d attnHeads) [[T, d]] [[T, d]]
  | none => id [[T, d]]
  | some H => Ops.selfAttention T hT H d (d / H) (some (causalMask T))

/-- Parameter ABI of the Seq2Seq decoder: optional causal self-attention, decoder RNN, and
time-distributed linear projection. -/
abbrev seq2seqDecoderParams (d h v : ℕ) (attnHeads : Option ℕ) : List Shape :=
  seq2seqAttendParams d attnHeads ++ (rnnParams d h ++ [[v, h], [v]])

/-- Seq2Seq decoder (teacher forcing) taking `[h₀, targetEmbeddings]` and emitting vocabulary
logits of shape `[T, v]`. -/
def seq2seqDecoder (T d h v : ℕ) (hT : T ≠ 0) (attnHeads : Option ℕ) :
    Arch (seq2seqDecoderParams d h v attnHeads) [[h], [T, d]] [[T, v]] :=
  seq (par (id [[h]]) (seq2seqAttend T d hT attnHeads))
    (seq (rnn T d h)
      (scan (S := []) (x := [h]) (y := [v]) T (linear h v)))

/-- Parameter pack of the optional decoder self-attention. -/
def seq2seqAttendPack {α : Type} [TorchLean.Storage α] {d : ℕ} :
    (attn : Option (Sigma fun H : ℕ => MultiHeadAttention α H d (d / H))) →
      TensorPack α (seq2seqAttendParams d (attn.map Sigma.fst))
  | none => .nil
  | some ⟨_, m⟩ =>
      .cons m.queryWeight (.cons m.keyWeight (.cons m.valueWeight (.cons m.outputWeight .nil)))

/-- Parameter pack of a TorchLean `Seq2SeqDecoderSpec`. -/
def seq2seqDecoderPack {α : Type} [TorchLean.Storage α] {d h v : ℕ}
    (dec : Seq2SeqDecoderSpec α d h v) :
    TensorPack α (seq2seqDecoderParams d h v (dec.attention.map Sigma.fst)) :=
  (seq2seqAttendPack dec.attention).append
    ((TensorPack.cons dec.rnn.weights (.cons dec.rnn.bias .nil)).append
      (.cons dec.outputProjection.weights (.cons dec.outputProjection.bias .nil)))

/-- The `seq2seqDecoder` term computes `Spec.Seq2SeqDecoderSpec.forwardTeacherForcing`, both with
and without causal self-attention. -/
theorem seq2seqDecoder_spec_eq {α : Type} [Scalar α] {T d h v : ℕ} (hT : T ≠ 0)
    (dec : Seq2SeqDecoderSpec α d h v) (h₀ : Tensor α [h]) (tgtEmb : Tensor α [T, d]) :
    (seq2seqDecoder T d h v hT (dec.attention.map Sigma.fst)).eval (seq2seqDecoderPack dec)
      (.cons h₀ (.cons tgtEmb .nil)) =
      .cons (dec.forwardTeacherForcing tgtEmb h₀ hT) .nil := by
  rcases dec with ⟨rnnSpec, attn, outProj⟩
  have hAttend : (seq2seqAttend T d hT (attn.map Sigma.fst)).eval
      (seq2seqAttendPack attn) (.cons tgtEmb .nil) =
      .cons (Seq2SeqDecoderSpec.attendInputs ⟨rnnSpec, attn, outProj⟩ tgtEmb hT) .nil := by
    cases attn with
    | none => rfl
    | some pair =>
      rcases pair with ⟨H, m⟩
      cases m
      simp only [Option.map_some, seq2seqAttend, seq2seqAttendPack,
        Seq2SeqDecoderSpec.attendInputs, Ops.selfAttention, eval_atom]
      apply congrArg (fun t => TensorPack.cons t .nil)
      exact congrArg
        (fun dec => @MultiHeadAttention.forward α _ _ dec H d (d / H) T hT _ tgtEmb
          (some (causalMask T)))
        (funext fun a => funext fun b => Subsingleton.elim _ _)
  have hPar : (par (id [[h]]) (seq2seqAttend T d hT (attn.map Sigma.fst))).eval
      (seq2seqAttendPack attn) (.cons h₀ (.cons tgtEmb .nil)) =
      .cons h₀ (.cons (Seq2SeqDecoderSpec.attendInputs ⟨rnnSpec, attn, outProj⟩ tgtEmb hT) .nil) := by
    change (par (id [[h]]) (seq2seqAttend T d hT (attn.map Sigma.fst))).eval
        (TensorPack.nil.append (seq2seqAttendPack attn))
        ((TensorPack.cons h₀ .nil).append (.cons tgtEmb .nil)) = _
    rw [eval_par_append, eval_id, hAttend]
    rfl
  rw [seq2seqDecoder.eq_def, seq2seqDecoderPack, eval_seq_append, hPar, eval_seq_append,
    rnn_spec_eq, eval_scan_stateless]
  rfl

/-- Parameter ABI of the full Seq2Seq model (one-hot training path). -/
abbrev seq2seqParams (srcV tgtV d h : ℕ) (attnHeads : Option ℕ) : List Shape :=
  (([[srcV, d]] ++ rnnParams d h) ++ [[tgtV, d]]) ++ seq2seqDecoderParams d h tgtV attnHeads

/-- Complete Seq2Seq model (one-hot teacher-forcing path): source embedding → RNN encoder (keeping
the final hidden state) in parallel with target embedding, followed by the Seq2Seq decoder. -/
def seq2seq (srcLen tgtLen srcV tgtV d h : ℕ) (hTgt : tgtLen ≠ 0) (attnHeads : Option ℕ) :
    Arch (seq2seqParams srcV tgtV d h attnHeads)
      [[srcLen, srcV], [tgtLen, tgtV]] [[tgtLen, tgtV]] :=
  let srcBranch : Arch ([[srcV, d]] ++ rnnParams d h) [[srcLen, srcV]] [[h]] :=
    post (seq (matMulRight srcLen srcV d) (seq2seqEncoder srcLen d h))
      (par (drop [[srcLen, h]]) (id [[h]]))
  seq (par srcBranch (matMulRight tgtLen tgtV d))
    (seq2seqDecoder tgtLen d h tgtV hTgt attnHeads)

/-- Parameter pack of a TorchLean `Seq2SeqSpec`. -/
def seq2seqPack {α : Type} [TorchLean.Storage α] {srcV tgtV d h : ℕ}
    (m : Seq2SeqSpec α srcV tgtV d h) :
    TensorPack α (seq2seqParams srcV tgtV d h (m.decoder.attention.map Sigma.fst)) :=
  (((TensorPack.cons m.sourceEmbedding.embedding .nil).append (seq2seqEncoderPack m.encoder)).append
    (.cons m.targetEmbedding.embedding .nil)).append
    (seq2seqDecoderPack m.decoder)

/-- The `seq2seq` term computes TorchLean's `Spec.Seq2SeqSpec.forwardTrainingOneHot`, both with
and without causal decoder self-attention. -/
theorem seq2seq_spec_eq {α : Type} [Scalar α] {srcLen tgtLen srcV tgtV d h : ℕ}
    (hTgt : tgtLen ≠ 0) (m : Seq2SeqSpec α srcV tgtV d h)
    (srcOneHot : Tensor α [srcLen, srcV]) (tgtOneHot : Tensor α [tgtLen, tgtV]) :
    (seq2seq srcLen tgtLen srcV tgtV d h hTgt (m.decoder.attention.map Sigma.fst)).eval
      (seq2seqPack m) (.cons srcOneHot (.cons tgtOneHot .nil)) =
      .cons (m.forwardTrainingOneHot srcOneHot tgtOneHot hTgt) .nil := by
  have hIn : (TensorPack.cons srcOneHot (.cons tgtOneHot .nil) :
      TensorPack α [[srcLen, srcV], [tgtLen, tgtV]]) =
      (TensorPack.cons srcOneHot .nil).append (.cons tgtOneHot .nil) := rfl
  unfold seq2seq
  rw [seq2seqPack, eval_seq_append, hIn, eval_par_append]
  have hSrc : (post (seq (matMulRight srcLen srcV d) (seq2seqEncoder srcLen d h))
      (par (drop [[srcLen, h]]) (id [[h]]))).eval
      ((TensorPack.cons m.sourceEmbedding.embedding .nil).append (seq2seqEncoderPack m.encoder))
      (.cons srcOneHot .nil) =
      .cons (m.encoder.forward (m.sourceEmbedding.forwardOneHot srcOneHot) none).2 .nil := by
    rw [eval_post, eval_seq_append]
    change (par (drop [[srcLen, h]]) (id [[h]])).eval .nil
      ((seq2seqEncoder srcLen d h).eval (seq2seqEncoderPack m.encoder)
        (.cons (m.sourceEmbedding.forwardOneHot srcOneHot) .nil)) = _
    rw [seq2seqEncoder_spec_eq]
    rfl
  rw [hSrc]
  change (seq2seqDecoder tgtLen d h tgtV hTgt (m.decoder.attention.map Sigma.fst)).eval
    (seq2seqDecoderPack m.decoder)
    (.cons (m.encoder.forward (m.sourceEmbedding.forwardOneHot srcOneHot) none).2
      (.cons (m.targetEmbedding.forwardOneHot tgtOneHot) .nil)) = _
  rw [seq2seqDecoder_spec_eq]
  rfl

/-! ## Variational autoencoder (VAE) -/

/-- Diagonal-Gaussian reparameterization `(μ, logσ², ε) ↦ μ + exp(logσ² / 2) ⊙ ε`, wired from
`expHalf` and GraphSpec's `mul` and `add` primitives. -/
def reparameterize (latent : Shape) : Arch [] [latent, latent, latent] [latent] :=
  seq (par (id [latent]) (par (expHalf latent) (id [latent])))
    (seq (par (id [latent]) (Ops.mul latent))
      (Ops.add latent))

/-- `reparameterize` computes TorchLean's `Generative.Latent.reparameterizeDiag`. -/
theorem reparameterize_spec_eq {α : Type} [Scalar α] {latent : Shape}
    (mu logvar eps : Tensor α latent) :
    (reparameterize latent).eval .nil (.cons mu (.cons logvar (.cons eps .nil))) =
      .cons (Generative.Latent.reparameterizeDiag mu logvar eps) .nil := by
  simp only [reparameterize, eval_seq, eval_par, eval_id, eval_atom, expHalf,
    Generative.Latent.reparameterizeDiag]
  rfl

/-- Backbone-independent VAE forward pass with explicit reparameterization noise `ε`:
`[x, ε] ↦ dec(reparameterize(encMean(x), encLogvar(x), ε))`. -/
def vae {pμ pσ pd : List Shape} {obs latent : Shape}
    (encMean : Arch pμ [obs] [latent])
    (encLogvar : Arch pσ [obs] [latent])
    (dec : Arch pd [latent] [obs]) :
    Arch ((pμ ++ pσ) ++ pd) [obs, latent] [obs] :=
  seq (post (parIdRight (c := [latent]) (fork encMean encLogvar)) (reparameterize latent)) dec

/-- Any VAE whose encoder mean, encoder log-variance and decoder are given by grammar terms
computes TorchLean's `Generative.VAE.forward`. -/
theorem vae_spec_eq {α : Type} [Scalar α] {pμ pσ pd : List Shape} {obs latent : Shape}
    (encMean : Arch pμ [obs] [latent]) (encLogvar : Arch pσ [obs] [latent])
    (dec : Arch pd [latent] [obs])
    (θμ : TensorPack α pμ) (θσ : TensorPack α pσ) (θd : TensorPack α pd)
    (x : Tensor α obs) (eps : Tensor α latent) :
    (vae encMean encLogvar dec).eval ((θμ.append θσ).append θd) (.cons x (.cons eps .nil)) =
      .cons (Generative.VAE.forward
        (⟨⟨encMean.apply θμ, encLogvar.apply θσ⟩, ⟨dec.apply θd⟩⟩ :
          Generative.VAE.Model α obs latent) x eps) .nil := by
  have hIn : (TensorPack.cons x (.cons eps .nil) : TensorPack α [obs, latent]) =
      (TensorPack.cons x .nil).append (.cons eps .nil) := rfl
  rw [vae, eval_seq_append, eval_post, hIn, eval_parIdRight, eval_fork]
  simp only [TensorPack.split_append, eval_single, TensorPack.append]
  rw [reparameterize_spec_eq, eval_single]
  rfl

/-- A concrete two-layer ReLU MLP VAE with observation dimension `d`, hidden width `m` and latent
dimension `z`. -/
def mlpVae (d m z : ℕ) :
    Arch ((Models.mlpParams d m z ++ Models.mlpParams d m z) ++ Models.mlpParams z m d)
      [[d], [z]] [[d]] :=
  vae (mlp d m z) (mlp d m z) (mlp z m d)

/-- The MLP VAE term computes `Generative.VAE.forward` for two-layer ReLU MLP backbones over `ℝ`. -/
theorem mlpVae_spec_eq {d m z : ℕ}
    (encMean encLogvar : Torch.MLP d m z) (dec : Torch.MLP z m d)
    (x : Tensor ℝ [d]) (eps : Tensor ℝ [z]) :
    (mlpVae d m z).eval
      (((torchMlpParams encMean).append (torchMlpParams encLogvar)).append (torchMlpParams dec))
      (.cons x (.cons eps .nil)) =
      .cons (Generative.VAE.forward
        (⟨⟨encMean.forward, encLogvar.forward⟩, ⟨dec.forward⟩⟩ :
          Generative.VAE.Model ℝ [d] [z]) x eps) .nil := by
  have h := vae_spec_eq (mlp d m z) (mlp d m z) (mlp z m d)
    (torchMlpParams encMean) (torchMlpParams encLogvar) (torchMlpParams dec) x eps
  have h1 : (mlp d m z).apply (torchMlpParams encMean) = encMean.forward :=
    funext (mlp_torch_eq encMean)
  have h2 : (mlp d m z).apply (torchMlpParams encLogvar) = encLogvar.forward :=
    funext (mlp_torch_eq encLogvar)
  have h3 : (mlp z m d).apply (torchMlpParams dec) = dec.forward :=
    funext (mlp_torch_eq dec)
  simpa [mlpVae, h1, h2, h3] using h

/-! ## Selective Mamba block (`Models.SelectiveMambaBlockSpec`) -/

/-- Congruence for `List.foldl` when the step functions agree on all list elements. -/
private theorem foldl_congr {α β : Type} {f g : α → β → α} {l : List β}
    (h : ∀ a b, b ∈ l → f a b = g a b) (init : α) :
    l.foldl f init = l.foldl g init := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [h init x (by simp)]
    exact ih (fun a b hb => h a b (by simp [hb])) _

/-- Pad a newest-first array of projected tokens with zeros to a fixed-width tensor `[w, d]`. -/
def padHistory {α : Type} [TorchLean.Storage α] [Zero α] {w d : ℕ}
    (hist : Array (Tensor α [d])) : Tensor α [w, d] :=
  Tensor.dim fun tap : Fin w =>
    match hist[tap.val]? with
    | some tok => tok
    | none => Tensor.full [d] 0

/-- An empty history array pads to the all-zero tensor. -/
theorem padHistory_empty {α : Type} [TorchLean.Storage α] [Zero α] {w d : ℕ} :
    padHistory (α := α) (w := w) (d := d) #[] = Tensor.full [w, d] 0 := by
  apply Tensor.Internal.Rep.ext
  rintro ⟨tap, c, ⟨⟩⟩
  rw [← get2_eq_apply, ← get2_eq_apply, padHistory, get2_eq_getScalar_get, get_dim]
  simp

/-- Prepending a token and truncating to `w` commutes with zero-padded buffer encoding. -/
theorem padHistory_push {α : Type} [TorchLean.Storage α] [Zero α] {w d : ℕ}
    (x : Tensor α [d]) (hist : Array (Tensor α [d])) :
    padHistory (w := w) ((#[x] ++ hist).take w) = shiftHistoryTensor (padHistory hist) x := by
  apply Tensor.Internal.Rep.ext
  rintro ⟨tap, c, ⟨⟩⟩
  rw [← get2_eq_apply, ← get2_eq_apply, padHistory, shiftHistoryTensor,
    get2_eq_getScalar_get, get2_eq_getScalar_get, get_dim, get_dim]
  rcases tap with ⟨t, ht⟩
  cases t with
  | zero =>
    have htake : ((#[x] ++ hist).take w)[0]? = some x := by
      simp [ht]
    rw [htake]
  | succ k =>
    have htake : ((#[x] ++ hist).take w)[k + 1]? = hist[k]? := by
      cases w with
      | zero => omega
      | succ w' =>
        rw [← Array.getElem?_toList, ← Array.getElem?_toList]
        simp [List.getElem?_take_of_lt (by omega : k < w')]
    rw [htake]
    dsimp only
    rw [padHistory, get_dim]

/-- Causal depthwise convolution from a fixed-width `[w, d]` buffer. -/
def causalConvBuf {α : Type} [Scalar α] {w d : ℕ}
    (kernel : Tensor α [w, d]) (bias : Tensor α [d]) (hist : Tensor α [w, d]) : Tensor α [d] :=
  Tensor.dim fun c : Fin d =>
    Tensor.scalar <|
      (List.finRange w).foldl
        (fun acc tap => acc + get2 hist tap c * get2 kernel tap c)
        (Tensor.getScalar bias c)

/-- On a padded history array, `causalConvBuf` agrees with
`SelectiveMambaBlockSpec.causalDepthwiseConv`. -/
theorem causalConvBuf_padHistory {α : Type} [Scalar α] {i d s o w : ℕ}
    (m : Models.SelectiveMambaBlockSpec α i d s o w) (hist : Array (Tensor α [d])) :
    causalConvBuf m.convKernel m.convBias (padHistory hist) = m.causalDepthwiseConv hist := by
  unfold causalConvBuf Models.SelectiveMambaBlockSpec.causalDepthwiseConv
  congr 1
  funext c
  congr 1
  refine foldl_congr (fun acc tap _ => ?_) _
  rw [padHistory, get2_eq_getScalar_get, get_dim]
  cases hist[tap.val]? with
  | none => simp
  | some tok => rfl

/-- A fixed-width buffer is the padding of the array of its taps. -/
theorem padHistory_ofFn {α : Type} [TorchLean.Storage α] [Zero α] {w d : ℕ}
    (hb : Tensor α [w, d]) : padHistory (w := w) (Array.ofFn fun tap : Fin w => get hb tap) = hb := by
  apply Tensor.Internal.Rep.ext
  rintro ⟨tap, c, ⟨⟩⟩
  rw [← get2_eq_apply, ← get2_eq_apply, padHistory, get2_eq_getScalar_get, get_dim,
    get2_eq_getScalar_get]
  simp

/-- The causal-convolution atom computes `causalConvBuf` on the buffer. -/
theorem causalConvAtom_eval {α : Type} [Scalar α] {w d : ℕ} (k : Tensor α [w, d])
    (b : Tensor α [d]) (hb : Tensor α [w, d]) :
    (Atom.causalConv w d).eval (.cons k (.cons b .nil)) (.cons hb .nil) =
      .cons (causalConvBuf k b hb) .nil := by
  have h := causalConvBuf_padHistory (i := 0) (s := 0) (o := 0)
    (selectiveBlock k b (Tensor.full _ 0) (Tensor.full _ 0) (Tensor.full _ 0) (Tensor.full _ 0)
      (Tensor.full _ 0) (Tensor.full _ 0)) (Array.ofFn fun tap : Fin w => get hb tap)
  rw [padHistory_ofFn] at h
  exact congrArg (fun t => TensorPack.cons t .nil) h.symm

/-- Shift a `[w, d]` convolution history buffer with a new `[d]` token. -/
def shiftHistoryOp (w d : ℕ) : Arch [] [[w, d], [d]] [[w, d]] :=
  atom (.shiftHistory w d)

/-- TorchLean's causal depthwise convolution over a fixed-width `[w, d]` history buffer. -/
def causalConvOp (w d : ℕ) : Arch [[w, d], [d]] [[w, d]] [[d]] :=
  atom (.causalConv w d)

/-- TorchLean's selective discretized diagonal SSM state update. -/
def selectiveStateOp (d s : ℕ) :
    Arch [[d, d], [d], [d, s], [d, s]] [[d, s], [d]] [[d, s]] :=
  atom (.selectiveState d s)

/-- TorchLean's selective state readout with per-channel skip connection. -/
def selectiveReadoutOp (d s : ℕ) : Arch [[d, s], [d]] [[d, s], [d]] [[d]] :=
  atom (.selectiveReadout d s)

/-- Parameter ABI of the selective Mamba block (all 11 tensors of `SelectiveMambaBlockSpec`). -/
abbrev selectiveMambaParams (i d s o w : ℕ) : List Shape :=
  [[i, d], [i, d], [w, d], [d], [d, d], [d], [d, s], [d, s], [d, s], [d], [d, o]]

/-- Stage 1 of the selective Mamba step. -/
def selMambaIn (i d s w : ℕ) :
    Arch [[i, d], [i, d]] [[d, s], [w, d], [i]] [[d, s], [w, d], [d]] :=
  post
    (seq (ps₁ := []) (par (id [[d, s], [w, d]]) (copy [[i]]))
      (par (id [[d, s], [w, d]]) (par (vecMat i d) (vecMat i d))))
    (par (id [[d, s]]) (par (shiftHistoryOp w d) (id [[d]])))

/-- Stage 2 of the selective Mamba step. -/
def selMambaConv (d s w : ℕ) :
    Arch [[w, d], [d]] [[d, s], [w, d], [d]] [[d, s], [w, d], [d], [d]] :=
  seq (ps₁ := []) (par (id [[d, s]]) (par (copy [[w, d]]) (id [[d]])))
    (par (id [[d, s], [w, d]])
      (parIdRight (c := [[d]]) (post (causalConvOp w d) (act .silu [d]))))

/-- Stage 3 of the selective Mamba step. -/
def selMambaSSM (d s w : ℕ) :
    Arch [[d, d], [d], [d, s], [d, s]]
      [[d, s], [w, d], [d], [d]] [[d, s], [w, d], [d], [d]] :=
  post
    (seq (ps₁ := []) (par (swap [[d, s]] [[w, d]]) (par (copy [[d]]) (id [[d]])))
      (par (id [[w, d]]) (parIdRight (c := [[d], [d]]) (selectiveStateOp d s))))
    (par (swap [[w, d]] [[d, s]]) (id [[d], [d]]))

/-- Stage 4 of the selective Mamba step. -/
def selMambaRead (d s o w : ℕ) :
    Arch [[d, s], [d], [d, o]] [[d, s], [w, d], [d], [d]] [[d, s], [w, d], [o]] :=
  seq (ps₁ := []) (par (copy [[d, s]]) (id [[w, d], [d], [d]]))
    (seq (ps₁ := []) (par (id [[d, s]]) (par (swap [[d, s]] [[w, d]]) (id [[d], [d]])))
      (seq (par (id [[d, s], [w, d]]) (par (selectiveReadoutOp d s) (act .silu [d])))
        (par (id [[d, s], [w, d]])
          (seq (ps₁ := []) (Ops.mul [d]) (vecMat d o)))))

/-- One full selective Mamba token step `(h, hist, x) ↦ (h', hist', y)` as a grammar term. -/
def selectiveMambaStep (i d s o w : ℕ) :
    Arch (selectiveMambaParams i d s o w)
      ([[d, s], [w, d]] ++ [[i]]) ([[d, s], [w, d]] ++ [[o]]) :=
  seq (selMambaIn i d s w)
    (seq (selMambaConv d s w)
      (seq (selMambaSSM d s w) (selMambaRead d s o w)))

/-- Parameter pack of a TorchLean `Models.SelectiveMambaBlockSpec`. -/
def selectiveMambaPack {α : Type} [TorchLean.Storage α] {i d s o w : ℕ}
    (m : Models.SelectiveMambaBlockSpec α i d s o w) :
    TensorPack α (selectiveMambaParams i d s o w) :=
  .cons m.xProj (.cons m.zProj (.cons m.convKernel (.cons m.convBias (.cons m.dtProj
    (.cons m.dtBias (.cons m.A (.cons m.bProj (.cons m.cProj (.cons m.dSkip
    (.cons m.outProj .nil))))))))))

/-- The selective Mamba step term computes `SelectiveMambaBlockSpec.stepWithConvolutionHistory`
under the padded history buffer encoding. -/
theorem selectiveMambaStep_spec_eq {α : Type} [Scalar α] {i d s o w : ℕ}
    (m : Models.SelectiveMambaBlockSpec α i d s o w)
    (h : Tensor α [d, s]) (hist : Array (Tensor α [d])) (x : Tensor α [i]) :
    (selectiveMambaStep i d s o w).eval (selectiveMambaPack m)
      (.cons h (.cons (padHistory hist) (.cons x .nil))) =
      .cons (m.stepWithConvolutionHistory (h, hist) x).1.1
        (.cons (padHistory (m.stepWithConvolutionHistory (h, hist) x).1.2)
          (.cons (m.stepWithConvolutionHistory (h, hist) x).2 .nil)) := by
  have hp : selectiveMambaPack m =
      (TensorPack.cons m.xProj (.cons m.zProj .nil)).append
        ((TensorPack.cons m.convKernel (.cons m.convBias .nil)).append
          ((TensorPack.cons m.dtProj (.cons m.dtBias (.cons m.A (.cons m.bProj .nil)))).append
            (.cons m.cProj (.cons m.dSkip (.cons m.outProj .nil))))) := rfl
  have hIn : (selMambaIn i d s w).eval (.cons m.xProj (.cons m.zProj .nil))
      (.cons h (.cons (padHistory hist) (.cons x .nil))) =
      .cons h (.cons (shiftHistoryTensor (padHistory hist) (vecMatMulSpec x m.xProj))
        (.cons (vecMatMulSpec x m.zProj) .nil)) := by
    simp only [selMambaIn, eval_post, eval_seq, eval_par, eval_id, eval_copy, eval_atom,
      vecMat, shiftHistoryOp]
    rfl
  have hConv : ∀ (hb : Tensor α [w, d]) (z : Tensor α [d]),
      (selMambaConv d s w).eval (.cons m.convKernel (.cons m.convBias .nil))
        (.cons h (.cons hb (.cons z .nil))) =
        .cons h (.cons hb (.cons (Activation.swishSpec (causalConvBuf m.convKernel m.convBias hb))
          (.cons z .nil))) := by
    intro hb z
    rw [selMambaConv]
    have h1 : (par (id [[d, s]]) (par (copy [[w, d]]) (id [[d]]))).eval .nil
        (.cons h (.cons hb (.cons z .nil))) =
        (TensorPack.cons h (.cons hb .nil)).append (.cons hb (.cons z .nil)) := rfl
    change (par (id [[d, s], [w, d]])
        (parIdRight (c := [[d]]) (post (causalConvOp w d) (act .silu [d])))).eval
      (TensorPack.nil.append (.cons m.convKernel (.cons m.convBias .nil)))
      ((par (id [[d, s]]) (par (copy [[w, d]]) (id [[d]]))).eval .nil
        (.cons h (.cons hb (.cons z .nil)))) = _
    rw [h1, eval_par_append, eval_id]
    have h2 : (TensorPack.cons hb (.cons z .nil) : TensorPack α [[w, d], [d]]) =
        (TensorPack.cons hb .nil).append (.cons z .nil) := rfl
    rw [h2, eval_parIdRight, eval_post]
    change (TensorPack.cons h (.cons hb .nil)).append
      (((act .silu [d]).eval .nil ((Atom.causalConv w d).eval
        (.cons m.convKernel (.cons m.convBias .nil)) (.cons hb .nil))).append (.cons z .nil)) = _
    rw [causalConvAtom_eval]
    rfl
  have hSSM : ∀ (hb : Tensor α [w, d]) (u z : Tensor α [d]),
      (selMambaSSM d s w).eval (.cons m.dtProj (.cons m.dtBias (.cons m.A (.cons m.bProj .nil))))
        (.cons h (.cons hb (.cons u (.cons z .nil)))) =
        .cons (m.selectiveStateStep h u) (.cons hb (.cons u (.cons z .nil))) := by
    intro hb u z
    rw [selMambaSSM, eval_post]
    have h1 : (par (swap [[d, s]] [[w, d]]) (par (copy [[d]]) (id [[d]]))).eval .nil
        (.cons h (.cons hb (.cons u (.cons z .nil)))) =
        (TensorPack.cons hb .nil).append
          ((TensorPack.cons h (.cons u .nil)).append (.cons u (.cons z .nil))) := rfl
    change (par (swap [[w, d]] [[d, s]]) (id [[d], [d]])).eval .nil
      ((par (id [[w, d]]) (parIdRight (c := [[d], [d]]) (selectiveStateOp d s))).eval
        (TensorPack.nil.append (.cons m.dtProj (.cons m.dtBias (.cons m.A (.cons m.bProj .nil)))))
        ((par (swap [[d, s]] [[w, d]]) (par (copy [[d]]) (id [[d]]))).eval .nil
          (.cons h (.cons hb (.cons u (.cons z .nil)))))) = _
    rw [h1, eval_par_append, eval_id, eval_parIdRight]
    rfl
  have hRead : ∀ (h' : Tensor α [d, s]) (hb : Tensor α [w, d]) (u z : Tensor α [d]),
      (selMambaRead d s o w).eval (.cons m.cProj (.cons m.dSkip (.cons m.outProj .nil)))
        (.cons h' (.cons hb (.cons u (.cons z .nil)))) =
        .cons h' (.cons hb (.cons (vecMatMulSpec
          (Tensor.mulSpec (m.stateReadout h' u) (Activation.swishSpec z)) m.outProj) .nil)) := by
    intro h' hb u z
    rw [selMambaRead]
    have hpR : (TensorPack.cons m.cProj (.cons m.dSkip (.cons m.outProj .nil)) :
        TensorPack α [[d, s], [d], [d, o]]) =
        (TensorPack.cons m.cProj (.cons m.dSkip .nil)).append (.cons m.outProj .nil) := rfl
    change (seq (par (id [[d, s], [w, d]]) (par (selectiveReadoutOp d s) (act .silu [d])))
        (par (id [[d, s], [w, d]])
          (seq (ps₁ := []) (Ops.mul [d]) (vecMat d o)))).eval
      (.cons m.cProj (.cons m.dSkip (.cons m.outProj .nil)))
      ((TensorPack.cons h' (.cons hb .nil)).append
        ((TensorPack.cons h' (.cons u .nil)).append (.cons z .nil))) = _
    rw [hpR, eval_seq_append]
    have hR1 : (par (id [[d, s], [w, d]]) (par (selectiveReadoutOp d s) (act .silu [d]))).eval
        (.cons m.cProj (.cons m.dSkip .nil))
        ((TensorPack.cons h' (.cons hb .nil)).append
          ((TensorPack.cons h' (.cons u .nil)).append (.cons z .nil))) =
        (TensorPack.cons h' (.cons hb .nil)).append
          (.cons (m.stateReadout h' u) (.cons (Activation.swishSpec z) .nil)) := by
      change (par (id [[d, s], [w, d]]) (par (selectiveReadoutOp d s) (act .silu [d]))).eval
          (TensorPack.nil.append ((TensorPack.cons m.cProj (.cons m.dSkip .nil)).append .nil))
          ((TensorPack.cons h' (.cons hb .nil)).append
            ((TensorPack.cons h' (.cons u .nil)).append (.cons z .nil))) = _
      rw [eval_par_append, eval_id, eval_par_append]
      rfl
    rw [hR1]
    change (par (id [[d, s], [w, d]])
        (seq (ps₁ := []) (Ops.mul [d]) (vecMat d o))).eval
      (TensorPack.nil.append (.cons m.outProj .nil))
      ((TensorPack.cons h' (.cons hb .nil)).append
        (.cons (m.stateReadout h' u) (.cons (Activation.swishSpec z) .nil))) = _
    rw [eval_par_append, eval_id]
    rfl
  rw [selectiveMambaStep, hp, eval_seq_append, hIn, ← padHistory_push,
    eval_seq_append, hConv, causalConvBuf_padHistory,
    eval_seq_append, hSSM, hRead]
  rfl

/-- The selective Mamba block over a sequence of length `T` with explicit initial state and
initial convolution history buffer `[h₀, hist₀, xs] ↦ [h_final, hist_final, ys]`. -/
def selectiveMambaWithHistory (T i d s o w : ℕ) :
    Arch (selectiveMambaParams i d s o w)
      [[d, s], [w, d], [T, i]] [[d, s], [w, d], [T, o]] :=
  scan (S := [[d, s], [w, d]]) (x := [i]) (y := [o]) T (selectiveMambaStep i d s o w)

/-- `selectiveMambaWithHistory` computes `SelectiveMambaBlockSpec.runArrayWithHistory`. -/
theorem selectiveMambaWithHistory_spec_eq {α : Type} [Scalar α] {T i d s o w : ℕ}
    (m : Models.SelectiveMambaBlockSpec α i d s o w)
    (h₀ : Tensor α [d, s]) (hist₀ : Array (Tensor α [d])) (xs : Tensor α [T, i]) :
    m.runArrayWithHistory h₀ hist₀ (Array.ofFn fun t => get xs t) =
      (((selectiveMambaWithHistory T i d s o w).eval (selectiveMambaPack m)
        (.cons h₀ (.cons (padHistory hist₀) (.cons xs .nil)))).head,
        Array.ofFn fun t =>
          get ((selectiveMambaWithHistory T i d s o w).eval (selectiveMambaPack m)
            (.cons h₀ (.cons (padHistory hist₀) (.cons xs .nil)))).tail.tail.head t) := by
  have hmap := mapAccum_map T
    (fun st : Tensor α [d, s] × Array (Tensor α [d]) =>
      TensorPack.cons st.1 (.cons (padHistory st.2) .nil))
    (h₀, hist₀)
    (fun t st => m.stepWithConvolutionHistory st (get xs t))
    (scanStep ((selectiveMambaStep i d s o w).eval (selectiveMambaPack m)) xs)
    (by
      intro t st
      simp only [scanStep, TensorPack.append, selectiveMambaStep_spec_eq]
      rfl)
  have hout : (selectiveMambaWithHistory T i d s o w).eval (selectiveMambaPack m)
      (.cons h₀ (.cons (padHistory hist₀) (.cons xs .nil))) =
      scanOut (Sequence.mapAccum T
        (TensorPack.cons h₀ (.cons (padHistory hist₀) .nil))
        (scanStep ((selectiveMambaStep i d s o w).eval (selectiveMambaPack m)) xs)) :=
    eval_scan T (selectiveMambaStep i d s o w) (selectiveMambaPack m)
      (.cons h₀ (.cons (padHistory hist₀) .nil)) xs
  rw [Models.SelectiveMambaBlockSpec.runArrayWithHistory, scanArray_ofFn, hout, hmap]
  simp only [scanOut, TensorPack.append, TensorPack.head, TensorPack.tail, get_dim]

/-- The selective Mamba block over a sequence of length `T` starting from empty convolution
history (GraphSpec `DAG.PrimOp.zero`): `[h₀, xs] ↦ [h_final, ys]`. -/
def selectiveMamba (T i d s o w : ℕ) :
    Arch (selectiveMambaParams i d s o w) [[d, s], [T, i]] [[d, s], [T, o]] :=
  post
    (seq (ps₁ := [])
      (par (id [[d, s]]) (par (Ops.zero [w, d]) (id [[T, i]])))
      (selectiveMambaWithHistory T i d s o w))
    (par (id [[d, s]]) (par (drop [[w, d]]) (id [[T, o]])))

/-- The `selectiveMamba` term computes TorchLean's `Models.SelectiveMambaBlockSpec.runArray` on the
rows of the sequence: same final state and same outputs. -/
theorem selectiveMamba_spec_eq {α : Type} [Scalar α] {T i d s o w : ℕ}
    (m : Models.SelectiveMambaBlockSpec α i d s o w)
    (h₀ : Tensor α [d, s]) (xs : Tensor α [T, i]) :
    m.runArray h₀ (Array.ofFn fun t => get xs t) =
      (((selectiveMamba T i d s o w).eval (selectiveMambaPack m) (.cons h₀ (.cons xs .nil))).head,
        Array.ofFn fun t =>
          get ((selectiveMamba T i d s o w).eval (selectiveMambaPack m)
            (.cons h₀ (.cons xs .nil))).tail.head t) := by
  have h := selectiveMambaWithHistory_spec_eq m h₀ #[] xs
  rw [padHistory_empty] at h
  rw [Models.SelectiveMambaBlockSpec.runArray, h]
  have hInit : (par (id [[d, s]]) (par (Ops.zero [w, d]) (id [[T, i]]))).eval
      .nil (.cons h₀ (.cons xs .nil)) =
      .cons h₀ (.cons (Tensor.full [w, d] 0) (.cons xs .nil)) := rfl
  have hout : (selectiveMamba T i d s o w).eval (selectiveMambaPack m) (.cons h₀ (.cons xs .nil)) =
      let r := (selectiveMambaWithHistory T i d s o w).eval (selectiveMambaPack m)
        (.cons h₀ (.cons (Tensor.full [w, d] 0) (.cons xs .nil)))
      .cons r.head (.cons r.tail.tail.head .nil) := by
    rw [selectiveMamba, eval_post]
    have hstep : (seq (ps₁ := [])
        (par (id [[d, s]]) (par (Ops.zero [w, d]) (id [[T, i]])))
        (selectiveMambaWithHistory T i d s o w)).eval (selectiveMambaPack m)
        (.cons h₀ (.cons xs .nil)) =
        (selectiveMambaWithHistory T i d s o w).eval (selectiveMambaPack m)
          (.cons h₀ (.cons (Tensor.full [w, d] 0) (.cons xs .nil))) := by
      change (seq (ps₁ := [])
        (par (id [[d, s]]) (par (Ops.zero [w, d]) (id [[T, i]])))
        (selectiveMambaWithHistory T i d s o w)).eval
        (TensorPack.nil.append (selectiveMambaPack m)) (.cons h₀ (.cons xs .nil)) = _
      rw [eval_seq_append, hInit]
    rw [hstep]
    generalize (selectiveMambaWithHistory T i d s o w).eval (selectiveMambaPack m)
      (.cons h₀ (.cons (Tensor.full [w, d] 0) (.cons xs .nil))) = r
    cases r with
    | cons a r₁ => cases r₁ with
      | cons b r₂ => cases r₂ with
        | cons c r₃ => cases r₃; rfl
  rw [hout]
  rfl

end OpenTheory.Objects.Architecture.Zoo
