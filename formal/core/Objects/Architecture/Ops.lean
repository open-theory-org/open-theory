import Objects.Architecture.Syntax

/-! # Named architecture grammar operations

Smart constructors for the atoms of `Objects.Architecture.Atom`, and the operations built from them
that the zoo uses. Each derived operation is a wiring of atoms, decomposed down to GraphSpec
primitives and single TorchLean or closed tensor functions. -/

open Spec TorchLean TorchLean.Tensor NN.GraphSpec

namespace OpenTheory.Objects.Architecture.Ops

open Arch

/-! ## Atoms -/

/-- GraphSpec affine layer `x ↦ W x + b`. -/
def linear (i o : ℕ) : Arch [[o, i], [o]] [[i]] [[o]] := atom (.linear i o)

/-- Pointwise activation of TorchLean kind `k` (ReLU, GELU, SiLU, tanh, sigmoid). -/
def act (k : Activation.Kind) (s : Shape) : Arch [] [s] [s] := atom (.act k s)

/-- GraphSpec addition. -/
def add (s : Shape) : Arch [] [s, s] [s] := atom (.add s)

/-- GraphSpec subtraction. -/
def sub (s : Shape) : Arch [] [s, s] [s] := atom (.sub s)

/-- GraphSpec coordinatewise product. -/
def mul (s : Shape) : Arch [] [s, s] [s] := atom (.mul s)

/-- GraphSpec all-one tensor. -/
def one (s : Shape) : Arch [] [] [s] := atom (.one s)

/-- GraphSpec all-zero tensor. -/
def zero (s : Shape) : Arch [] [] [s] := atom (.zero s)

/-- A parameter tensor on a wire. -/
def param (s : Shape) : Arch [s] [] [s] := atom (.param s)

/-- Concatenation of two vectors, `[x; h]` (TorchLean `concatAxisSpec .scalar`). -/
def concatVec (d h : ℕ) : Arch [] [[d], [h]] [[d + h]] := atom (.concatVec d h)

/-- Mean over the rows of an `n × d` matrix (graph-level mean readout). -/
def meanRows (n d : ℕ) (hn : n > 0) : Arch [] [[n, d]] [[d]] := atom (.meanRows n d hn)

/-- Layer normalization over the feature axis of an `n × d` matrix (TorchLean `layerNorm`). -/
def layerNorm (n d : ℕ) (h₁ : n > 0) (h₂ : d > 0) (ε : ScalarConst) :
    Arch [[d], [d]] [[n, d]] [[n, d]] :=
  atom (.layerNorm n d h₁ h₂ ε)

/-- Parameter ABI of multi-head attention: query, key, value and output projections. -/
abbrev mhaParams (H d hd : ℕ) : List Shape :=
  [[d, H * hd], [d, H * hd], [d, H * hd], [H * hd, d]]

/-- Multi-head self-attention (TorchLean `MultiHeadAttention.forward`). -/
def selfAttention (n : ℕ) (hn : n ≠ 0) (H d hd : ℕ) (mask : Option (Tensor Bool [n, n])) :
    Arch (mhaParams H d hd) [[n, d]] [[n, d]] :=
  atom (.selfAttention n hn H d hd mask)

/-- Multi-head cross-attention (TorchLean `multiHeadCrossAttention`): queries from the first
wire, keys and values from the second. -/
def crossAttention (nQ nK : ℕ) (hQ : nQ ≠ 0) (hK : nK ≠ 0) (H d : ℕ)
    (mask : Option (Tensor Bool [nQ, nK])) :
    Arch (mhaParams H d (d / H)) [[nQ, d], [nK, d]] [[nQ, d]] :=
  atom (.crossAttention nQ nK hQ hK H d mask)

/-- Rotary positional embedding (TorchLean `Spec.ropeApplySpec`). -/
def rope (seqLen headDim : ℕ) (startPos : ℕ := 0) :
    Arch [] [[seqLen, headDim]] [[seqLen, headDim]] :=
  atom (.rope seqLen headDim startPos)

/-- Cyclic 1D convolution `(i + k) % len`. -/
def circularConv1d (inC outC len kernelSize : ℕ) (hlen : 0 < len) :
    Arch [[outC, inC, kernelSize], [outC]] [[inC, len]] [[outC, len]] :=
  atom (.circularConv1d inC outC len kernelSize hlen)

/-- Sparse top-`kActive` Mixture-of-Experts layer. -/
def topKMoE (E kActive dIn dHidden dOut : ℕ) :
    Arch [[E, dIn], [E, dHidden, dIn], [E, dOut, dHidden]] [[dIn]] [[dOut]] :=
  atom (.topKMoE E kActive dIn dHidden dOut)

/-- Message-passing GNN layer `X ↦ A X W_msg + X W_self + b`. -/
def mpnn (n dIn dOut : ℕ) :
    Arch [[n, n], [dIn, dOut], [dIn, dOut], [dOut]] [[n, dIn]] [[n, dOut]] :=
  atom (.mpnn n dIn dOut)

/-! ## Linear maps from atoms -/

/-- Vector–matrix product `x ↦ x W` (projection without bias). -/
def vecMat (i o : ℕ) : Arch [[i, o]] [[i]] [[o]] :=
  seq (par (id [[i]]) (param [i, o])) (atom (.vecMat i o))

/-- Right matrix product `X ↦ X W` on an `n × i` matrix. -/
def matMulRight (n i o : ℕ) : Arch [[i, o]] [[n, i]] [[n, o]] :=
  seq (par (id [[n, i]]) (param [i, o])) (atom (.matMul n i o))

/-- Row-wise affine map `X ↦ X W + 1 bᵀ` on an `n × i` matrix (position-wise linear layer). -/
def rowAffine (n i o : ℕ) : Arch [[i, o], [o]] [[n, i]] [[n, o]] :=
  seq (par (matMulRight n i o) (seq (param [o]) (atom (.broadcastRows n o)))) (add [n, o])

/-- Graph convolution `X ↦ A X W + 1 bᵀ` with adjacency `A`, weight `W` and bias `b`
(TorchLean `gcnLayerSpec`). -/
def gcnLayer (n i o : ℕ) : Arch [[n, n], [i, o], [o]] [[n, i]] [[n, o]] :=
  seq (par (param [n, n]) (id [[n, i]])) (seq (atom (.matMul n n i)) (rowAffine n i o))

/-- Coordinatewise scaling by a parameter vector `u ↦ a ⊙ u`. -/
def scaleBy (s : ℕ) : Arch [[s]] [[s]] [[s]] := seq (par (param [s]) (id [[s]])) (mul [s])

/-- Diagonal state update `(h, u) ↦ A ⊙ h + B ⊙ u` (the formula of TorchLean
`DiagonalSSM.step`). -/
def ssmStep (s : ℕ) : Arch [[s], [s]] [[s], [s]] [[s]] :=
  seq (par (scaleBy s) (scaleBy s)) (add [s])

/-- Diagonal readout `(h, u) ↦ C ⊙ h + D ⊙ u` (the formula of TorchLean `DiagonalSSM.readout`). -/
def ssmReadout (s : ℕ) : Arch [[s], [s]] [[s], [s]] [[s]] :=
  seq (par (scaleBy s) (scaleBy s)) (add [s])

/-! ## Recurrent cells from gates -/

/-- A gate `c ↦ k(W c + b)`. -/
def gate (k : Activation.Kind) (i h : ℕ) : Arch [[h, i], [h]] [[i]] [[h]] :=
  seq (linear i h) (act k [h])

/-- `z ↦ 1 - z`. -/
def oneMinus (h : ℕ) : Arch [] [[h]] [[h]] := seq (par (one [h]) (id [[h]])) (sub [h])

/-- Parameter ABI of a GRU cell: reset, update and candidate weights and biases. -/
abbrev gruParams (d h : ℕ) : List Shape :=
  [[h, d + h], [h], [h, d + h], [h], [h, d + h], [h]]

/-- GRU stage 1: `(h, x) ↦ (h, x, r, z)` with `r, z = σ(W [x; h] + b)`. -/
def gruGates (d h : ℕ) : Arch [[h, d + h], [h], [h, d + h], [h]] [[h], [d]] [[h], [d], [h], [h]] :=
  seq (fork (id [[h], [d]]) (seq (swap [[h]] [[d]]) (concatVec d h)))
    (par (id [[h], [d]]) (fork (gate .sigmoid (d + h) h) (gate .sigmoid (d + h) h)))

/-- GRU stage 2: `(h, x, r, z) ↦ (z, h, x, r ⊙ h)`. -/
def gruReset (d h : ℕ) : Arch [] [[h], [d], [h], [h]] [[h], [h], [d], [h]] :=
  seq (par (id [[h], [d]]) (swap [[h]] [[h]]))
    (seq (swap [[h], [d]] [[h], [h]])
      (seq (par (id [[h]]) (par (id [[h]]) (par (copy [[h]]) (id [[d]]))))
        (seq (par (id [[h]]) (par (mul [h]) (id [[h], [d]])))
          (par (id [[h]]) (swap [[h]] [[h], [d]])))))

/-- GRU stage 3: `(z, h, x, rh) ↦ (z, h, n)` with `n = tanh(W_n [x; rh] + b_n)`. -/
def gruCandidate (d h : ℕ) : Arch [[h, d + h], [h]] [[h], [h], [d], [h]] [[h], [h], [h]] :=
  par (id [[h], [h]]) (seq (concatVec d h) (gate .tanh (d + h) h))

/-- GRU stage 4: `(z, h, n) ↦ (1 - z) ⊙ n + z ⊙ h`. -/
def gruMix (h : ℕ) : Arch [] [[h], [h], [h]] [[h]] :=
  seq (par (copy [[h]]) (id [[h], [h]]))
    (seq (par (id [[h]]) (par (swap [[h]] [[h]]) (id [[h]])))
      (seq (par (mul [h]) (seq (par (oneMinus h) (id [[h]])) (mul [h])))
        (seq (swap [[h]] [[h]]) (add [h]))))

/-- One GRU step `(h, x) ↦ h'` (Cho et al. 2014), wired from gates. -/
def gruCell (d h : ℕ) : Arch (gruParams d h) [[h], [d]] [[h]] :=
  seq (gruGates d h) (seq (gruReset d h) (seq (gruCandidate d h) (gruMix h)))

/-- Parameter ABI of an LSTM cell: forget, input, candidate and output gates. -/
abbrev lstmParams (d h : ℕ) : List Shape :=
  [[h, d + h], [h], [h, d + h], [h], [h, d + h], [h], [h, d + h], [h]]

/-- LSTM stage 1: `(h, c, x) ↦ (c, f, i, g, o)`. -/
def lstmGates (d h : ℕ) : Arch (lstmParams d h) [[h], [h], [d]] [[h], [h], [h], [h], [h]] :=
  seq (swap [[h]] [[h], [d]])
    (par (id [[h]]) (seq (concatVec d h)
      (fork (gate .sigmoid (d + h) h) (fork (gate .sigmoid (d + h) h)
        (fork (gate .tanh (d + h) h) (gate .sigmoid (d + h) h))))))

/-- LSTM stage 2: `(c, f, i, g, o) ↦ (c', o)` with `c' = f ⊙ c + i ⊙ g`. -/
def lstmCellUpdate (h : ℕ) : Arch [] [[h], [h], [h], [h], [h]] [[h], [h]] :=
  seq (par (swap [[h]] [[h]]) (id [[h], [h], [h]]))
    (seq (par (mul [h]) (par (mul [h]) (id [[h]]))) (par (add [h]) (id [[h]])))

/-- LSTM stage 3: `(c', o) ↦ (h', c')` with `h' = o ⊙ tanh c'`. -/
def lstmOut (h : ℕ) : Arch [] [[h], [h]] [[h], [h]] :=
  seq (par (copy [[h]]) (id [[h]]))
    (seq (par (id [[h]]) (seq (par (act .tanh [h]) (id [[h]])) (seq (swap [[h]] [[h]]) (mul [h]))))
      (swap [[h]] [[h]]))

/-- One LSTM step `(h, c, x) ↦ (h', c')` (Hochreiter and Schmidhuber 1997), wired from gates. -/
def lstmCell (d h : ℕ) : Arch (lstmParams d h) [[h], [h], [d]] [[h], [h]] :=
  post (lstmGates d h) (seq (lstmCellUpdate h) (lstmOut h))

end OpenTheory.Objects.Architecture.Ops
