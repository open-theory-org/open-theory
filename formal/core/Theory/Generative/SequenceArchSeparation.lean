import Assumptions.Generative.Contexts
import Models.Attention
import Theory.Function.AttentionLogitStability
import Theory.Training.Dynamics.InContextRetrieval
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank

/-! # Variable-Length Sequence Architectural Separation: Attention vs. Fixed-State SSMs

Formalizes OpenTheory's first true variable-length sequence architectural separation between
constant-width causal softmax Attention (2-layer Induction Head) and fixed-state causal
recurrent / state-space models (SSMs) as context length `M → ∞`:

1. **Variable-Length Associative Recall / Induction-Head Task (`SeqContext`):**
   * Sequences of length `2 * M + 1` over alphabet `Fin K` (`2 ≤ K`, arbitrary `M ≥ 1`):
     `M` key-value pairs `((k_0, v_0), ..., (k_{M-1}, v_{M-1}))` followed by query key `q = k_j`,
     with target output `v_j : Fin K`.
   * Both `UniqueQueryPrompt K M` (query key occurs uniquely, valid for all `M ≥ 1` and `K ≥ 2`)
     and `AssociativeRecallPrompt K M` (all `M` keys distinct, embedding into `UniqueQueryPrompt`),
     packaged into `Assumptions.Generative.Contexts.SeqContext`.

2. **Constant-Width 2-Layer Causal Softmax Attention Upper Bound (Independent of `M`):**
   * Genuine 2-layer causal dot-product `Real.exp` softmax Attention (`TwoLayerCausalAttention`)
     built directly on `OpenTheory.Attention` (`Spec.hardMaskedSoftmaxVecSpec`) and
     `OpenTheory.InContextRetrieval`.
   * Layer 1 uses a 3D parabolic positional dot-product score `-(s - (t - 1))²` (constant margin
     `Δ₁ = 1` independent of `M`) to shift `k_r` from position `2r` into position `2r + 1`,
     combined with a 1D odd/even parity bit in width `d = 2 * K + 4` (`O(K)` width and `O(K²)`
     parameters, strictly independent of `M`).
   * Layer 2 causally matches query `q` against shifted keys at odd positions, proving:
     - Exact quantitative retrieval error bound `≤ (2 * M) * Real.exp (-β₂ * Δ)` via
       `InContextRetrieval.icl_retrieval_error_exponential_decay`.
     - Exact zero 0-1 classification error on ALL valid prompts once `β₂ > Real.log (2 * M) / Δ`.

3. **Fixed-State Causal SSM / Recurrent Memory Bottleneck Lower Bounds (`Ω(M)`):**
   * General causal recurrent models `CausalRecurrentModel K S` (`init`, `step`, `readout`).
   * **Finite-State Information-Theoretic Lower Bound:** `K ^ M ≤ Fintype.card S` and
     `(M : ℝ) * Real.log K ≤ Real.log (Fintype.card S)` (`Ω(M log K)` state bits).
   * **Affine/Bilinear-Readout Real SSM Dimension Lower Bounds** (arbitrary nonlinear state
     transition `step`, arbitrary bias `b`):
     - Strict 0-1 classification (argmax) lower bound: `M ≤ d_s` via orthant-shattering duality.
     - Exact scaled indicator-logit lower bound: `M * (K - 1) ≤ d_s` via linear independence.
     - Bilinear inner-product readout specialization `∑ r, Q q r * (W_v h)_r`.

4. **Unbounded Asymptotic Separation (`Filter.Tendsto` & `ScaleContext`) + Concrete Witness:**
   * Growing-alphabet (`K = M → ∞`) separation for 2-layer Induction-Head Associative Recall:
     bits-to-width ratio `log |S(M)| / d_attn(M) → ∞` and exact SSM dim ratio `d_s(M) / d_attn(M) → ∞`.
   * Fixed-alphabet (`K ≥ 2` fixed, `M → ∞`) Indexed Associative Recall separation:
     causal softmax Attention has strictly `O(1)` width `K + 3` and `O(1)` params in `M`, while
     EVERY finite-state SSM requires `Ω(M log K)` state bits and EVERY 0-1 affine-readout SSM
     requires `d_s ≥ M → ∞`.
   * Explicit `ScaleContext` instantiation and concrete non-vacuous witness at `K = 8, M = 8`. -/

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators Classical ENNReal Topology

namespace OpenTheory.Generative.SequenceArchSeparation

open OpenTheory.Generative
open OpenTheory.Attention
open OpenTheory.AttentionLogitStability
open OpenTheory.InContextRetrieval

/-! ## Section 1: Variable-Length Associative Recall Task & `SeqContext` -/

section TaskDefinition

/-- A valid associative-recall prompt of context size `M` over alphabet `Fin K` whose query key
`keys queryIdx` occurs uniquely among the `M` context keys (valid for ALL `M ≥ 1`, `K ≥ 2`). -/
structure UniqueQueryPrompt (K M : ℕ) where
  keys : Fin M → Fin K
  vals : Fin M → Fin K
  queryIdx : Fin M
  query_unique : ∀ r : Fin M, keys r = keys queryIdx → r = queryIdx

/-- A full distinct-key associative-recall prompt of context size `M` over alphabet `Fin K`
(`M` pairwise distinct keys `k_0, ..., k_{M-1}`, values `v_0, ..., v_{M-1}`, query `q = k_j`). -/
structure AssociativeRecallPrompt (K M : ℕ) where
  keys : Fin M → Fin K
  vals : Fin M → Fin K
  queryIdx : Fin M
  keys_injective : Function.Injective keys

/-- Every distinct-key `AssociativeRecallPrompt` is in particular a `UniqueQueryPrompt`. -/
def AssociativeRecallPrompt.toUniqueQuery {K M : ℕ} (p : AssociativeRecallPrompt K M) :
    UniqueQueryPrompt K M where
  keys := p.keys
  vals := p.vals
  queryIdx := p.queryIdx
  query_unique := fun _ h => p.keys_injective h

/-- Interleaved length-`2 * M` key-value prefix `k_0, v_0, k_1, v_1, ..., k_{M-1}, v_{M-1}`. -/
def kvPrefix {K M : ℕ} (keys vals : Fin M → Fin K) : Fin (2 * M) → Fin K :=
  fun i =>
    if i.val % 2 = 0 then keys ⟨i.val / 2, by omega⟩
    else vals ⟨i.val / 2, by omega⟩

/-- Full length-`(2 * M + 1)` associative-recall sequence `k_0, v_0, ..., k_{M-1}, v_{M-1}, q`. -/
def arSeqOf {K M : ℕ} (keys vals : Fin M → Fin K) (q : Fin K) : Fin (2 * M + 1) → Fin K :=
  fun i =>
    if hi : i.val < 2 * M then kvPrefix keys vals ⟨i.val, hi⟩
    else q

/-- Encoded length-`(2 * M + 1)` prompt sequence of a `UniqueQueryPrompt`. -/
def arPromptSeq {K M : ℕ} (p : UniqueQueryPrompt K M) : Fin (2 * M + 1) → Fin K :=
  arSeqOf p.keys p.vals (p.keys p.queryIdx)

/-- Target retrieval value `v_j` for a `UniqueQueryPrompt`. -/
def arTarget {K M : ℕ} (p : UniqueQueryPrompt K M) : Fin K :=
  p.vals p.queryIdx

@[simp] theorem kvPrefix_even {K M : ℕ} (keys vals : Fin M → Fin K) (r : Fin M) :
    kvPrefix keys vals ⟨2 * r.val, by omega⟩ = keys r := by
  unfold kvPrefix
  simp only [Nat.mul_mod_right, ↓reduceIte]
  congr 1
  ext
  dsimp
  omega

@[simp] theorem kvPrefix_odd {K M : ℕ} (keys vals : Fin M → Fin K) (r : Fin M) :
    kvPrefix keys vals ⟨2 * r.val + 1, by omega⟩ = vals r := by
  unfold kvPrefix
  have hmod : (2 * r.val + 1) % 2 ≠ 0 := by omega
  simp only [hmod, ↓reduceIte]
  congr 1
  ext
  dsimp
  omega

@[simp] theorem arSeqOf_even {K M : ℕ} (keys vals : Fin M → Fin K) (q : Fin K) (r : Fin M) :
    arSeqOf keys vals q ⟨2 * r.val, by omega⟩ = keys r := by
  unfold arSeqOf
  have hlt : 2 * r.val < 2 * M := by omega
  simp only [hlt, ↓reduceDIte, kvPrefix_even]

@[simp] theorem arSeqOf_odd {K M : ℕ} (keys vals : Fin M → Fin K) (q : Fin K) (r : Fin M) :
    arSeqOf keys vals q ⟨2 * r.val + 1, by omega⟩ = vals r := by
  unfold arSeqOf
  have hlt : 2 * r.val + 1 < 2 * M := by omega
  simp only [hlt, ↓reduceDIte, kvPrefix_odd]

@[simp] theorem arSeqOf_last {K M : ℕ} (keys vals : Fin M → Fin K) (q : Fin K) :
    arSeqOf keys vals q (Fin.last (2 * M)) = q := by
  unfold arSeqOf
  simp [Fin.last]

/-- The sequence encoding `arPromptSeq` uniquely determines the entire `UniqueQueryPrompt`
(all keys, values, and query index), so associative recall is a well-defined deterministic
next-token prediction task on `Fin (2 * M + 1) → Fin K`. -/
theorem arPromptSeq_injective {K M : ℕ} :
    Function.Injective (arPromptSeq (K := K) (M := M)) := by
  intro p₁ p₂ hseq
  have hkeys : p₁.keys = p₂.keys := by
    funext r
    have h := congrFun hseq ⟨2 * r.val, by omega⟩
    simpa [arPromptSeq] using h
  have hvals : p₁.vals = p₂.vals := by
    funext r
    have h := congrFun hseq ⟨2 * r.val + 1, by omega⟩
    simpa [arPromptSeq] using h
  have hq : p₁.keys p₁.queryIdx = p₂.keys p₂.queryIdx := by
    have h := congrFun hseq (Fin.last (2 * M))
    simpa [arPromptSeq] using h
  have hidx : p₁.queryIdx = p₂.queryIdx := by
    rw [hkeys] at hq
    exact p₂.query_unique p₁.queryIdx hq
  cases p₁
  cases p₂
  simp only [UniqueQueryPrompt.mk.injEq]
  exact ⟨hkeys, hvals, hidx⟩

/-- One-hot indicator vector in `Fin K → ℝ` for token `c : Fin K`. -/
def oneHotVec {K : ℕ} (c : Fin K) : Fin K → ℝ :=
  fun u => if u = c then 1 else 0

/-- Argmax decoder from real-valued logits `Fin K → ℝ` to `Fin K` (for `NeZero K`). -/
def argmaxToken {K : ℕ} [NeZero K] (logits : Fin K → ℝ) : Fin K :=
  (Finset.exists_max_image (Finset.univ : Finset (Fin K)) logits Finset.univ_nonempty).choose

/-- If `c_star` strictly beats every other class in `logits`, then `argmaxToken logits = c_star`. -/
theorem argmaxToken_eq_of_strict_max {K : ℕ} [NeZero K] (logits : Fin K → ℝ) (c_star : Fin K)
    (hstrict : ∀ c : Fin K, c ≠ c_star → logits c < logits c_star) :
    argmaxToken logits = c_star := by
  unfold argmaxToken
  have hmax : ∀ c ∈ (Finset.univ : Finset (Fin K)),
      logits c ≤ logits
        (Finset.exists_max_image (Finset.univ : Finset (Fin K)) logits Finset.univ_nonempty).choose :=
    (Finset.exists_max_image (Finset.univ : Finset (Fin K)) logits Finset.univ_nonempty).choose_spec.2
  by_contra hne
  have hlt := hstrict _ hne
  have hge := hmax c_star (Finset.mem_univ c_star)
  linarith

/-- Ground-truth next-token function on `Fin (2 * M + 1) → Fin K` returning `arTarget p` on any
valid `UniqueQueryPrompt` sequence (and `0` outside the valid prompt support). -/
def arNextToken {K M : ℕ} [NeZero K] (seq : Fin (2 * M + 1) → Fin K) : Fin K :=
  if h : ∃ p : UniqueQueryPrompt K M, arPromptSeq p = seq then
    arTarget h.choose
  else 0

theorem arNextToken_eq_target {K M : ℕ} [NeZero K] (p : UniqueQueryPrompt K M) :
    arNextToken (arPromptSeq p) = arTarget p := by
  unfold arNextToken
  have hex : ∃ p' : UniqueQueryPrompt K M, arPromptSeq p' = arPromptSeq p := ⟨p, rfl⟩
  simp only [hex, ↓reduceDIte]
  have hp : hex.choose = p := arPromptSeq_injective hex.choose_spec
  rw [hp]

/-- Autoregressive `SeqContext` (from `Assumptions.Generative.Contexts`) for length-`(2 * M + 1)`
Associative Recall over alphabet `Fin K` with `0-1` next-token loss and teacher-forcing decoding. -/
def arSeqContext (K M : ℕ) [NeZero K]
    (promptLaw : Measure (Fin (2 * M + 1) → Fin K))
    {Θ : Type*} (pred : Θ → (Fin (2 * M + 1) → Fin K) → Fin K) :
    SeqContext (Fin K) Θ where
  contextLen := 2 * M + 1
  horizon := 1
  promptLaw := promptLaw
  nextTokenKernel := fun _ =>
    Kernel.deterministic (fun s => arNextToken (fun i : Fin (2 * M + 1) => s ⟨i.val, by omega⟩))
      (measurable_of_countable _)
  modelKernel := fun θ _ =>
    Kernel.deterministic (fun s => pred θ (fun i : Fin (2 * M + 1) => s ⟨i.val, by omega⟩))
      (measurable_of_countable _)
  tokenLoss := fun o y => if o = y then 0 else 1
  decodeMode := DecodeMode.teacherForcing

end TaskDefinition

/-! ## Section 2: Constant-Width 2-Layer Causal Softmax Attention (Induction Head) -/

section CausalSoftmaxAttention

/-- Causal mask row at query position `t : Fin L`: allows `s ≤ t` and blocks all future `s > t`. -/
def causalMaskRow {L : ℕ} (t : Fin L) : Fin L → Bool :=
  fun s => decide (s.val ≤ t.val)

theorem causalMaskRow_true_iff {L : ℕ} (t s : Fin L) :
    causalMaskRow t s = true ↔ s.val ≤ t.val := by
  simp [causalMaskRow]

theorem causalMaskRow_false_iff {L : ℕ} (t s : Fin L) :
    causalMaskRow t s = false ↔ t.val < s.val := by
  simp [causalMaskRow]

/-- Genuine 2-layer causal dot-product `Real.exp` softmax Attention architecture of width `d`,
Layer-1 key/query head dimension `d₁`, Layer-2 key/query head dimension `d₂`, and vocabulary
size `K`. Every weight matrix dimension is completely independent of sequence length `L`. -/
structure TwoLayerCausalAttention (K d d₁ d₂ : ℕ) where
  E : Fin K → Fin d → ℝ
  posEmb : ℕ → Fin d → ℝ
  WQ₁ : Fin d₁ → Fin d → ℝ
  WK₁ : Fin d₁ → Fin d → ℝ
  WV₁ : Fin d → Fin d → ℝ
  β₁ : ℝ
  WQ₂ : Fin d₂ → Fin d → ℝ
  WK₂ : Fin d₂ → Fin d → ℝ
  WV₂ : Fin K → Fin d → ℝ
  β₂ : ℝ

/-- Input token + positional embedding at position `t : Fin L`. -/
def attnInputEmb {K d d₁ d₂ L : ℕ} (θ : TwoLayerCausalAttention K d d₁ d₂)
    (seq : Fin L → Fin K) (t : Fin L) (u : Fin d) : ℝ :=
  θ.E (seq t) u + θ.posEmb t.val u

/-- Layer-1 unscaled dot-product attention score between query position `t` and key position `s`. -/
def layer1RawScore {K d d₁ d₂ L : ℕ} (θ : TwoLayerCausalAttention K d d₁ d₂)
    (seq : Fin L → Fin K) (t s : Fin L) : ℝ :=
  ∑ r : Fin d₁,
    (∑ u : Fin d, θ.WQ₁ r u * attnInputEmb θ seq t u) *
      (∑ u : Fin d, θ.WK₁ r u * attnInputEmb θ seq s u)

/-- Layer-1 temperature-scaled attention logit vector at query position `t`. -/
def layer1Score {K d d₁ d₂ L : ℕ} (θ : TwoLayerCausalAttention K d d₁ d₂)
    (seq : Fin L → Fin K) (t : Fin L) : Fin L → ℝ :=
  fun s => θ.β₁ * layer1RawScore θ seq t s

/-- Layer-1 value vector at position `s`. -/
def layer1Value {K d d₁ d₂ L : ℕ} (θ : TwoLayerCausalAttention K d d₁ d₂)
    (seq : Fin L → Fin K) (s : Fin L) (u : Fin d) : ℝ :=
  ∑ v : Fin d, θ.WV₁ u v * attnInputEmb θ seq s v

/-- Layer-1 causal `Real.exp` softmax attention output at position `t`, directly invoking
`OpenTheory.InContextRetrieval.iclRowOutput` (`OpenTheory.Attention.rowOutput`). -/
def layer1AttnOut {K d d₁ d₂ L : ℕ} (θ : TwoLayerCausalAttention K d d₁ d₂)
    (seq : Fin L → Fin K) (t : Fin L) : Fin d → ℝ :=
  iclRowOutput (layer1Score θ seq t) (causalMaskRow t) (layer1Value θ seq)

/-- Layer-1 post-residual hidden state `X₁(t) = X₀(t) + Attn₁(t)`. -/
def layer1Hidden {K d d₁ d₂ L : ℕ} (θ : TwoLayerCausalAttention K d d₁ d₂)
    (seq : Fin L → Fin K) (t : Fin L) (u : Fin d) : ℝ :=
  attnInputEmb θ seq t u + layer1AttnOut θ seq t u

/-- Layer-2 unscaled dot-product attention score between query position `t` and key position `s`. -/
def layer2RawScore {K d d₁ d₂ L : ℕ} (θ : TwoLayerCausalAttention K d d₁ d₂)
    (seq : Fin L → Fin K) (t s : Fin L) : ℝ :=
  ∑ r : Fin d₂,
    (∑ u : Fin d, θ.WQ₂ r u * layer1Hidden θ seq t u) *
      (∑ u : Fin d, θ.WK₂ r u * layer1Hidden θ seq s u)

/-- Layer-2 temperature-scaled attention logit vector at query position `t`. -/
def layer2Score {K d d₁ d₂ L : ℕ} (θ : TwoLayerCausalAttention K d d₁ d₂)
    (seq : Fin L → Fin K) (t : Fin L) : Fin L → ℝ :=
  fun s => θ.β₂ * layer2RawScore θ seq t s

/-- Layer-2 value projection at position `s` producing logits in `Fin K → ℝ`. -/
def layer2Value {K d d₁ d₂ L : ℕ} (θ : TwoLayerCausalAttention K d d₁ d₂)
    (seq : Fin L → Fin K) (s : Fin L) (c : Fin K) : ℝ :=
  ∑ u : Fin d, θ.WV₂ c u * layer1Hidden θ seq s u

/-- Layer-2 causal `Real.exp` softmax attention output at position `t`. -/
def layer2Out {K d d₁ d₂ L : ℕ} (θ : TwoLayerCausalAttention K d d₁ d₂)
    (seq : Fin L → Fin K) (t : Fin L) : Fin K → ℝ :=
  iclRowOutput (layer2Score θ seq t) (causalMaskRow t) (layer2Value θ seq)

/-- Final next-token logits of `TwoLayerCausalAttention` evaluated at the query position
`Fin.last (2 * M)` of a length-`(2 * M + 1)` sequence. -/
def attnLogits {K d d₁ d₂ M : ℕ} (θ : TwoLayerCausalAttention K d d₁ d₂)
    (seq : Fin (2 * M + 1) → Fin K) : Fin K → ℝ :=
  layer2Out θ seq (Fin.last (2 * M))

/-- Strict causality of both layers: every future key position `s > t` receives exact zero
attention weight in both Layer 1 and Layer 2. -/
theorem twoLayerAttn_strictly_causal {K d d₁ d₂ L : ℕ} (θ : TwoLayerCausalAttention K d d₁ d₂)
    (seq : Fin L → Fin K) (t s : Fin L) (hfut : t.val < s.val) :
    iclRowWeights (layer1Score θ seq t) (causalMaskRow t) s = 0 ∧
      iclRowWeights (layer2Score θ seq t) (causalMaskRow t) s = 0 := by
  have hmask : (maskTensor (causalMaskRow t)).getScalar s = false := by
    rw [getScalar_maskTensor]
    exact (causalMaskRow_false_iff t s).mpr hfut
  exact ⟨Attention.weight_blocked _ _ s hmask, Attention.weight_blocked _ _ s hmask⟩

/-- Multi-resource `CostVector` for `TwoLayerCausalAttention K d d₁ d₂`:
parameter count `K * d + (2 * d₁ + 2 * d₂ + K) * d + d * d + 2`, completely independent of
context length `M`! -/
def twoLayerAttnCost {K d d₁ d₂ : ℕ} (_θ : TwoLayerCausalAttention K d d₁ d₂) : CostVector where
  params := ((K * d + (2 * d₁ + 2 * d₂ + K) * d + d * d + 2 : ℕ) : ℝ≥0∞)
  flops := ((2 * (d₁ + d₂) * d + d * d + K * d : ℕ) : ℝ≥0∞)
  memory := ((K * d + (2 * d₁ + 2 * d₂ + K) * d + d * d + 2 + d : ℕ) : ℝ≥0∞)
  latency := (2 : ℝ≥0∞)
  queries := 0

/-- Explicit constant-width 2-layer causal softmax Induction Head of width `d = 2 * K + 4`,
Layer-1 head dim `d₁ = 3`, and Layer-2 head dim `d₂ = K + 1` (ALL independent of `M`):
* Coordinates `0 .. K - 1`: token one-hot embedding `oneHot(seq t)`.
* Coordinates `K .. 2 * K - 1`: shifted previous-token buffer written by Layer 1.
* Coordinates `2 * K .. 2 * K + 3`: 4D positional encoding `(t, t², 1, isOdd(t))`.
* Layer 1 implements the parabolic dot-product score `-(s - (t - 1))²` (margin `Δ₁ = 1` for
  ALL `M ≥ 1`) to copy `oneHot(seq (t - 1))` into the shifted buffer at position `t`.
* Layer 2 matches query `oneHot(q)` against the shifted buffer while penalizing even positions
  by `-2`, focusing on the unique odd value position `2 * j + 1` to retrieve `oneHot(v_j)`. -/
def inductionHeadAttn (K : ℕ) (β₁ β₂ : ℝ) :
    TwoLayerCausalAttention K (2 * K + 4) 3 (K + 1) where
  E c u := if u.val = c.val then 1 else 0
  posEmb t u :=
    if u.val = 2 * K then (t : ℝ)
    else if u.val = 2 * K + 1 then (t : ℝ) ^ 2
    else if u.val = 2 * K + 2 then 1
    else if u.val = 2 * K + 3 then (if t % 2 = 1 then 1 else 0)
    else 0
  WQ₁ r u :=
    if r.val = 0 then
      (if u.val = 2 * K then 1 else if u.val = 2 * K + 2 then -1 else 0)
    else if r.val = 1 then
      (if u.val = 2 * K + 2 then 1 else 0)
    else
      (if u.val = 2 * K then 2
       else if u.val = 2 * K + 1 then -1
       else if u.val = 2 * K + 2 then -1
       else 0)
  WK₁ r u :=
    if r.val = 0 then (if u.val = 2 * K then 2 else 0)
    else if r.val = 1 then (if u.val = 2 * K + 1 then -1 else 0)
    else (if u.val = 2 * K + 2 then 1 else 0)
  WV₁ u v :=
    if K ≤ u.val ∧ u.val < 2 * K ∧ v.val + K = u.val then 1 else 0
  β₁ := β₁
  WQ₂ r u :=
    if r.val < K then (if u.val = r.val then 1 else 0)
    else (if u.val = 2 * K + 2 then 2 else 0)
  WK₂ r u :=
    if r.val < K then (if u.val = K + r.val then 1 else 0)
    else (if u.val = 2 * K + 3 then 1 else if u.val = 2 * K + 2 then -1 else 0)
  WV₂ c u := if u.val = c.val then 1 else 0
  β₂ := β₂

/-- Exact `O(K²)` parameter count of `inductionHeadAttn`, completely independent of `M`:
`(twoLayerAttnCost (inductionHeadAttn K β₁ β₂)).params = 12 * K² + 48 * K + 50`. -/
theorem inductionHeadAttn_params_independent_of_M (K : ℕ) (β₁ β₂ : ℝ) :
    (twoLayerAttnCost (inductionHeadAttn K β₁ β₂)).params =
      ((12 * K * K + 48 * K + 50 : ℕ) : ℝ≥0∞) := by
  unfold twoLayerAttnCost
  dsimp only
  congr 1
  ring

/-- Helper: coordinate evaluation of `attnInputEmb` for `inductionHeadAttn`. -/
private theorem inductionHead_inputEmb_pos {K L : ℕ} (β₁ β₂ : ℝ) (seq : Fin L → Fin K)
    (t : Fin L) :
    attnInputEmb (inductionHeadAttn K β₁ β₂) seq t ⟨2 * K, by omega⟩ = (t.val : ℝ) ∧
    attnInputEmb (inductionHeadAttn K β₁ β₂) seq t ⟨2 * K + 1, by omega⟩ = (t.val : ℝ) ^ 2 ∧
    attnInputEmb (inductionHeadAttn K β₁ β₂) seq t ⟨2 * K + 2, by omega⟩ = 1 ∧
    attnInputEmb (inductionHeadAttn K β₁ β₂) seq t ⟨2 * K + 3, by omega⟩ =
      (if t.val % 2 = 1 then 1 else 0) := by
  have hlt : (seq t).val < K := (seq t).isLt
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (unfold attnInputEmb inductionHeadAttn; dsimp only;
     have hne : (2 * K ≠ (seq t).val) ∧ (2 * K + 1 ≠ (seq t).val) ∧
       (2 * K + 2 ≠ (seq t).val) ∧ (2 * K + 3 ≠ (seq t).val) := by omega
     simp [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2])

private theorem inductionHead_inputEmb_tok {K L : ℕ} (β₁ β₂ : ℝ) (seq : Fin L → Fin K)
    (t : Fin L) (c : Fin K) :
    attnInputEmb (inductionHeadAttn K β₁ β₂) seq t ⟨c.val, by omega⟩ =
      if seq t = c then 1 else 0 := by
  have hc : c.val < K := c.isLt
  unfold attnInputEmb inductionHeadAttn
  dsimp only
  have hne : c.val ≠ 2 * K ∧ c.val ≠ 2 * K + 1 ∧ c.val ≠ 2 * K + 2 ∧ c.val ≠ 2 * K + 3 := by omega
  simp only [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2, ↓reduceIte, add_zero]
  by_cases h : seq t = c
  · subst h; simp
  · have hval : c.val ≠ (seq t).val := fun hv => h (Fin.ext hv.symm)
    simp [h, hval]

private theorem inductionHead_inputEmb_shift {K L : ℕ} (β₁ β₂ : ℝ) (seq : Fin L → Fin K)
    (t : Fin L) (c : Fin K) :
    attnInputEmb (inductionHeadAttn K β₁ β₂) seq t ⟨K + c.val, by omega⟩ = 0 := by
  have hc : c.val < K := c.isLt
  have hs : (seq t).val < K := (seq t).isLt
  unfold attnInputEmb inductionHeadAttn
  dsimp only
  have hne : K + c.val ≠ (seq t).val ∧ K + c.val ≠ 2 * K ∧ K + c.val ≠ 2 * K + 1 ∧
      K + c.val ≠ 2 * K + 2 ∧ K + c.val ≠ 2 * K + 3 := by omega
  simp [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2]

/-- **Layer-1 Exact Parabolic Dot-Product Score Identity:** for EVERY vocabulary size `K`,
sequence length `L`, token sequence `seq`, and positions `t, s : Fin L`, the Layer-1 dot-product
score equals `-((s - (t - 1))²)` identically! -/
theorem inductionHead_layer1RawScore_eq {K L : ℕ} (β₁ β₂ : ℝ) (seq : Fin L → Fin K)
    (t s : Fin L) :
    layer1RawScore (inductionHeadAttn K β₁ β₂) seq t s =
      -(((s.val : ℝ) - ((t.val : ℝ) - 1)) ^ 2) := by
  let θ := inductionHeadAttn K β₁ β₂
  let p0 : Fin (2 * K + 4) := ⟨2 * K, by omega⟩
  let p1 : Fin (2 * K + 4) := ⟨2 * K + 1, by omega⟩
  let p2 : Fin (2 * K + 4) := ⟨2 * K + 2, by omega⟩
  have ht := inductionHead_inputEmb_pos β₁ β₂ seq t
  have hs := inductionHead_inputEmb_pos β₁ β₂ seq s
  have hQ0 : (∑ u : Fin (2 * K + 4), θ.WQ₁ 0 u * attnInputEmb θ seq t u) = (t.val : ℝ) - 1 := by
    have hpt : ∀ u : Fin (2 * K + 4), θ.WQ₁ 0 u * attnInputEmb θ seq t u =
        (if u = p0 then attnInputEmb θ seq t p0 else 0) +
        (if u = p2 then -attnInputEmb θ seq t p2 else 0) := by
      intro u
      by_cases h0 : u = p0
      · subst h0; simp [θ, inductionHeadAttn, p0, p2]
      · by_cases h2 : u = p2
        · subst h2; simp [θ, inductionHeadAttn, p0, p2]
        · have hv0 : u.val ≠ 2 * K := fun h => h0 (Fin.ext h)
          have hv2 : u.val ≠ 2 * K + 2 := fun h => h2 (Fin.ext h)
          simp [θ, inductionHeadAttn, h0, h2, hv0, hv2]
    simp_rw [hpt, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [ht.1, ht.2.2.1]; ring
  have hQ1 : (∑ u : Fin (2 * K + 4), θ.WQ₁ 1 u * attnInputEmb θ seq t u) = 1 := by
    have hpt : ∀ u : Fin (2 * K + 4), θ.WQ₁ 1 u * attnInputEmb θ seq t u =
        if u = p2 then attnInputEmb θ seq t p2 else 0 := by
      intro u
      by_cases h2 : u = p2
      · subst h2; simp [θ, inductionHeadAttn, p2]
      · have hv2 : u.val ≠ 2 * K + 2 := fun h => h2 (Fin.ext h)
        simp [θ, inductionHeadAttn, h2, hv2]
    simp_rw [hpt]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact ht.2.2.1
  have hQ2 : (∑ u : Fin (2 * K + 4), θ.WQ₁ 2 u * attnInputEmb θ seq t u) =
      -((t.val : ℝ) - 1) ^ 2 := by
    have hpt : ∀ u : Fin (2 * K + 4), θ.WQ₁ 2 u * attnInputEmb θ seq t u =
        (if u = p0 then 2 * attnInputEmb θ seq t p0 else 0) +
        (if u = p1 then -attnInputEmb θ seq t p1 else 0) +
        (if u = p2 then -attnInputEmb θ seq t p2 else 0) := by
      intro u
      by_cases h0 : u = p0
      · subst h0; simp [θ, inductionHeadAttn, p0, p1, p2]
      · by_cases h1 : u = p1
        · subst h1; simp [θ, inductionHeadAttn, p0, p1, p2]
        · by_cases h2 : u = p2
          · subst h2; simp [θ, inductionHeadAttn, p0, p1, p2]
          · have hv0 : u.val ≠ 2 * K := fun h => h0 (Fin.ext h)
            have hv1 : u.val ≠ 2 * K + 1 := fun h => h1 (Fin.ext h)
            have hv2 : u.val ≠ 2 * K + 2 := fun h => h2 (Fin.ext h)
            simp [θ, inductionHeadAttn, h0, h1, h2, hv0, hv1, hv2]
    simp_rw [hpt, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [ht.1, ht.2.1, ht.2.2.1]; ring
  have hK0 : (∑ u : Fin (2 * K + 4), θ.WK₁ 0 u * attnInputEmb θ seq s u) = 2 * (s.val : ℝ) := by
    have hpt : ∀ u : Fin (2 * K + 4), θ.WK₁ 0 u * attnInputEmb θ seq s u =
        if u = p0 then 2 * attnInputEmb θ seq s p0 else 0 := by
      intro u
      by_cases h0 : u = p0
      · subst h0; simp [θ, inductionHeadAttn, p0]
      · have hv0 : u.val ≠ 2 * K := fun h => h0 (Fin.ext h)
        simp [θ, inductionHeadAttn, h0, hv0]
    simp_rw [hpt]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hs.1]
  have hK1 : (∑ u : Fin (2 * K + 4), θ.WK₁ 1 u * attnInputEmb θ seq s u) = -((s.val : ℝ) ^ 2) := by
    have hpt : ∀ u : Fin (2 * K + 4), θ.WK₁ 1 u * attnInputEmb θ seq s u =
        if u = p1 then -attnInputEmb θ seq s p1 else 0 := by
      intro u
      by_cases h1 : u = p1
      · subst h1; simp [θ, inductionHeadAttn, p1]
      · have hv1 : u.val ≠ 2 * K + 1 := fun h => h1 (Fin.ext h)
        simp [θ, inductionHeadAttn, h1, hv1]
    simp_rw [hpt]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hs.2.1]
  have hK2 : (∑ u : Fin (2 * K + 4), θ.WK₁ 2 u * attnInputEmb θ seq s u) = 1 := by
    have hpt : ∀ u : Fin (2 * K + 4), θ.WK₁ 2 u * attnInputEmb θ seq s u =
        if u = p2 then attnInputEmb θ seq s p2 else 0 := by
      intro u
      by_cases h2 : u = p2
      · subst h2; simp [θ, inductionHeadAttn, p2]
      · have hv2 : u.val ≠ 2 * K + 2 := fun h => h2 (Fin.ext h)
        simp [θ, inductionHeadAttn, h2, hv2]
    simp_rw [hpt]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact hs.2.2.1
  unfold layer1RawScore
  rw [Fin.sum_univ_three]
  dsimp only [θ] at hQ0 hQ1 hQ2 hK0 hK1 hK2
  rw [hQ0, hQ1, hQ2, hK0, hK1, hK2]
  ring

/-- **Layer-1 Constant Logit Margin (`Δ₁ = 1`, Independent of `M`):** at every position `t` with
`1 ≤ t.val`, the immediately preceding token `prev = t - 1` is causally unmasked and beats every
other token `s ≠ prev` by at least `β₁` (when `0 ≤ β₁`). -/
theorem inductionHead_layer1_margin {K L : ℕ} (β₁ β₂ : ℝ) (hβ₁ : 0 ≤ β₁)
    (seq : Fin L → Fin K) (t : Fin L) (ht : 1 ≤ t.val) :
    (maskTensor (causalMaskRow t)).getScalar ⟨t.val - 1, by omega⟩ = true ∧
    ∀ s : Fin L, s ≠ ⟨t.val - 1, by omega⟩ → (maskTensor (causalMaskRow t)).getScalar s = true →
      (scoreTensor (layer1Score (inductionHeadAttn K β₁ β₂) seq t)).getScalar s ≤
        (scoreTensor (layer1Score (inductionHeadAttn K β₁ β₂) seq t)).getScalar ⟨t.val - 1, by omega⟩ - β₁ := by
  refine ⟨?_, ?_⟩
  · rw [getScalar_maskTensor, causalMaskRow_true_iff]
    dsimp
    omega
  · intro s hsne _
    rw [getScalar_scoreTensor, getScalar_scoreTensor]
    unfold layer1Score
    rw [inductionHead_layer1RawScore_eq, inductionHead_layer1RawScore_eq]
    have hprev_cast : ((t.val - 1 : ℕ) : ℝ) = (t.val : ℝ) - 1 := by
      rw [Nat.cast_sub ht, Nat.cast_one]
    have hprev0 : -((((t.val - 1 : ℕ) : ℝ) - ((t.val : ℝ) - 1)) ^ 2) = 0 := by
      rw [hprev_cast]; ring
    have hval_ne : s.val ≠ t.val - 1 := fun hv => hsne (Fin.ext hv)
    have hsq1 : (1 : ℝ) ≤ ((s.val : ℝ) - ((t.val : ℝ) - 1)) ^ 2 := by
      have hge1 : (1 : ℝ) ≤ |(s.val : ℝ) - ((t.val : ℝ) - 1)| := by
        rw [← hprev_cast]
        rcases Nat.lt_or_gt_of_ne hval_ne with hlt | hgt
        · have hle : s.val + 1 ≤ t.val - 1 := hlt
          have hcast : (s.val : ℝ) + 1 ≤ ((t.val - 1 : ℕ) : ℝ) := by exact_mod_cast hle
          rw [abs_of_neg (by linarith)]
          linarith
        · have hle : (t.val - 1) + 1 ≤ s.val := hgt
          have hcast : ((t.val - 1 : ℕ) : ℝ) + 1 ≤ (s.val : ℝ) := by exact_mod_cast hle
          rw [abs_of_nonneg (by linarith)]
          linarith
      have hsq := mul_le_mul hge1 hge1 (by norm_num) (abs_nonneg _)
      simpa [sq_abs, sq] using hsq
    have hmul : β₁ * 1 ≤ β₁ * (((s.val : ℝ) - ((t.val : ℝ) - 1)) ^ 2) :=
      mul_le_mul_of_nonneg_left hsq1 hβ₁
    have hβ_eq : (inductionHeadAttn K β₁ β₂).β₁ = β₁ := rfl
    rw [hprev0, hβ_eq]
    linarith

/-- **Layer-1 Concentration Bound:** on a length-`(2 * M + 1)` sequence, at every position
`t` with `1 ≤ t.val`, the complementary Layer-1 attention mass off `prev = t - 1` is at most
`(2 * M : ℝ) * Real.exp (-β₁)`. -/
theorem inductionHead_layer1_tail_bound {K M : ℕ} (β₁ β₂ : ℝ) (hβ₁ : 0 ≤ β₁)
    (seq : Fin (2 * M + 1) → Fin K) (t : Fin (2 * M + 1)) (ht : 1 ≤ t.val) :
    1 - iclRowWeights (layer1Score (inductionHeadAttn K β₁ β₂) seq t) (causalMaskRow t)
          ⟨t.val - 1, by omega⟩ ≤
      (2 * M : ℝ) * Real.exp (-β₁) := by
  have hm := inductionHead_layer1_margin β₁ β₂ hβ₁ seq t ht
  have hcert := (AttentionLogitStability.logit_margin_implies_focused
    (scoreTensor (layer1Score (inductionHeadAttn K β₁ β₂) seq t))
    (maskTensor (causalMaskRow t))
    ⟨t.val - 1, by omega⟩ β₁ hm.1 hm.2).2.1
  have hcast : ((2 * M + 1 - 1 : ℕ) : ℝ) = (2 * M : ℝ) := by
    simp
  rw [hcast] at hcert
  exact hcert

/-- Helper: exact evaluation of `layer1Value` for `inductionHeadAttn`. -/
private theorem inductionHead_layer1Value {K L : ℕ} (β₁ β₂ : ℝ) (seq : Fin L → Fin K)
    (s : Fin L) (u : Fin (2 * K + 4)) :
    layer1Value (inductionHeadAttn K β₁ β₂) seq s u =
      if hu : K ≤ u.val ∧ u.val < 2 * K then
        if seq s = ⟨u.val - K, by omega⟩ then 1 else 0
      else 0 := by
  unfold layer1Value
  by_cases hu : K ≤ u.val ∧ u.val < 2 * K
  · simp only [hu]
    let c : Fin K := ⟨u.val - K, by omega⟩
    let vstar : Fin (2 * K + 4) := ⟨c.val, by omega⟩
    have hpt : ∀ v : Fin (2 * K + 4),
        (inductionHeadAttn K β₁ β₂).WV₁ u v *
          attnInputEmb (inductionHeadAttn K β₁ β₂) seq s v =
        if v = vstar then attnInputEmb (inductionHeadAttn K β₁ β₂) seq s vstar else 0 := by
      intro v
      by_cases hv : v = vstar
      · subst hv
        have hcond : K ≤ u.val ∧ u.val < 2 * K ∧ vstar.val + K = u.val := by
          dsimp only [vstar, c]; omega
        simp [inductionHeadAttn, hcond]
      · have hne : v.val + K ≠ u.val := by
          intro heq
          apply hv
          ext
          dsimp only [vstar, c]
          omega
        simp [inductionHeadAttn, hv, hne]
    simp_rw [hpt]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simpa [vstar, c] using inductionHead_inputEmb_tok β₁ β₂ seq s c
  · simp only [hu, ↓reduceDIte]
    refine Finset.sum_eq_zero fun v _ => ?_
    have hnot : ¬ (K ≤ u.val ∧ u.val < 2 * K ∧ v.val + K = u.val) := fun h => hu ⟨h.1, h.2.1⟩
    simp [inductionHeadAttn, hnot]

/-- Helper: Layer-1 hidden representation preserves the exact token slot `0 .. K - 1` and
positional slot `2 * K .. 2 * K + 3`, and stores the Layer-1 attention average of shifted
one-hot tokens in the buffer slot `K .. 2 * K - 1`. -/
private theorem inductionHead_layer1Hidden_coords {K L : ℕ} (β₁ β₂ : ℝ) (seq : Fin L → Fin K)
    (t : Fin L) :
    (∀ c : Fin K, layer1Hidden (inductionHeadAttn K β₁ β₂) seq t ⟨c.val, by omega⟩ =
      if seq t = c then 1 else 0) ∧
    (∀ c : Fin K, layer1Hidden (inductionHeadAttn K β₁ β₂) seq t ⟨K + c.val, by omega⟩ =
      ∑ s : Fin L, iclRowWeights (layer1Score (inductionHeadAttn K β₁ β₂) seq t) (causalMaskRow t) s *
        (if seq s = c then 1 else 0)) ∧
    layer1Hidden (inductionHeadAttn K β₁ β₂) seq t ⟨2 * K + 2, by omega⟩ = 1 ∧
    layer1Hidden (inductionHeadAttn K β₁ β₂) seq t ⟨2 * K + 3, by omega⟩ =
      (if t.val % 2 = 1 then 1 else 0) := by
  let θ := inductionHeadAttn K β₁ β₂
  have hattn_coord : ∀ u : Fin (2 * K + 4), layer1AttnOut θ seq t u =
      ∑ s : Fin L, iclRowWeights (layer1Score θ seq t) (causalMaskRow t) s *
        layer1Value θ seq s u := by
    intro u
    unfold layer1AttnOut iclRowOutput Attention.rowOutput iclRowWeights
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c
    unfold layer1Hidden
    rw [inductionHead_inputEmb_tok, hattn_coord]
    have hzero : ∀ s : Fin L, layer1Value θ seq s ⟨c.val, by omega⟩ = 0 := by
      intro s
      rw [inductionHead_layer1Value]
      have hnot : ¬ (K ≤ c.val ∧ c.val < 2 * K) := by have := c.isLt; omega
      simp [hnot]
    simp [hzero]
  · intro c
    unfold layer1Hidden
    rw [inductionHead_inputEmb_shift, zero_add, hattn_coord]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [inductionHead_layer1Value]
    have hcond : K ≤ K + c.val ∧ K + c.val < 2 * K := by have := c.isLt; omega
    simp only [hcond, and_self, ↓reduceDIte]
    have hc_eq : (⟨K + c.val - K, by omega⟩ : Fin K) = c := by ext; dsimp; omega
    rw [hc_eq]
  · unfold layer1Hidden
    rw [(inductionHead_inputEmb_pos β₁ β₂ seq t).2.2.1, hattn_coord]
    have hzero : ∀ s : Fin L, layer1Value θ seq s ⟨2 * K + 2, by omega⟩ = 0 := by
      intro s
      rw [inductionHead_layer1Value]
      simp
    simp [hzero]
  · unfold layer1Hidden
    rw [(inductionHead_inputEmb_pos β₁ β₂ seq t).2.2.2, hattn_coord]
    have hzero : ∀ s : Fin L, layer1Value θ seq s ⟨2 * K + 3, by omega⟩ = 0 := by
      intro s
      rw [inductionHead_layer1Value]
      simp
    simp [hzero]

/-- Exact closed form of the Layer-2 unscaled attention score for `inductionHeadAttn`:
`layer2RawScore (inductionHeadAttn K β₁ β₂) seq t s = (shifted match for seq t at s) + 2 * (isOdd s - 1)`. -/
theorem inductionHead_layer2RawScore_eq {K L : ℕ} (β₁ β₂ : ℝ) (seq : Fin L → Fin K)
    (t s : Fin L) :
    layer2RawScore (inductionHeadAttn K β₁ β₂) seq t s =
      (∑ s' : Fin L,
          iclRowWeights (layer1Score (inductionHeadAttn K β₁ β₂) seq s) (causalMaskRow s) s' *
            (if seq s' = seq t then 1 else 0)) +
        2 * ((if s.val % 2 = 1 then (1 : ℝ) else 0) - 1) := by
  let θ := inductionHeadAttn K β₁ β₂
  have ht := inductionHead_layer1Hidden_coords β₁ β₂ seq t
  have hs := inductionHead_layer1Hidden_coords β₁ β₂ seq s
  have hQ : ∀ r : Fin (K + 1),
      (∑ u : Fin (2 * K + 4), θ.WQ₂ r u * layer1Hidden θ seq t u) =
      if hr : r.val < K then (if seq t = ⟨r.val, hr⟩ then 1 else 0) else 2 := by
    intro r
    by_cases hr : r.val < K
    · simp only [hr, ↓reduceDIte]
      let ustar : Fin (2 * K + 4) := ⟨r.val, by omega⟩
      have hpt : ∀ u : Fin (2 * K + 4), θ.WQ₂ r u * layer1Hidden θ seq t u =
          if u = ustar then layer1Hidden θ seq t ustar else 0 := by
        intro u
        by_cases hu : u = ustar
        · subst hu; simp [θ, inductionHeadAttn, hr, ustar]
        · have hv : u.val ≠ r.val := fun h => hu (Fin.ext h)
          simp [θ, inductionHeadAttn, hr, hu, hv]
      simp_rw [hpt]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact ht.1 ⟨r.val, hr⟩
    · simp only [hr, ↓reduceDIte]
      let p2 : Fin (2 * K + 4) := ⟨2 * K + 2, by omega⟩
      have hpt : ∀ u : Fin (2 * K + 4), θ.WQ₂ r u * layer1Hidden θ seq t u =
          if u = p2 then 2 * layer1Hidden θ seq t p2 else 0 := by
        intro u
        by_cases hu : u = p2
        · subst hu; simp [θ, inductionHeadAttn, hr, p2]
        · have hv : u.val ≠ 2 * K + 2 := fun h => hu (Fin.ext h)
          simp [θ, inductionHeadAttn, hr, hu, hv]
      simp_rw [hpt]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [ht.2.2.1]; ring
  have hK : ∀ r : Fin (K + 1),
      (∑ u : Fin (2 * K + 4), θ.WK₂ r u * layer1Hidden θ seq s u) =
      if hr : r.val < K then
        ∑ s' : Fin L, iclRowWeights (layer1Score θ seq s) (causalMaskRow s) s' *
          (if seq s' = ⟨r.val, hr⟩ then 1 else 0)
      else (if s.val % 2 = 1 then (1 : ℝ) else 0) - 1 := by
    intro r
    by_cases hr : r.val < K
    · simp only [hr, ↓reduceDIte]
      let ustar : Fin (2 * K + 4) := ⟨K + r.val, by omega⟩
      have hpt : ∀ u : Fin (2 * K + 4), θ.WK₂ r u * layer1Hidden θ seq s u =
          if u = ustar then layer1Hidden θ seq s ustar else 0 := by
        intro u
        by_cases hu : u = ustar
        · subst hu; simp [θ, inductionHeadAttn, hr, ustar]
        · have hv : u.val ≠ K + r.val := fun h => hu (Fin.ext h)
          simp [θ, inductionHeadAttn, hr, hu, hv]
      simp_rw [hpt]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact hs.2.1 ⟨r.val, hr⟩
    · simp only [hr, ↓reduceDIte]
      let p2 : Fin (2 * K + 4) := ⟨2 * K + 2, by omega⟩
      let p3 : Fin (2 * K + 4) := ⟨2 * K + 3, by omega⟩
      have hpt : ∀ u : Fin (2 * K + 4), θ.WK₂ r u * layer1Hidden θ seq s u =
          (if u = p3 then layer1Hidden θ seq s p3 else 0) +
          (if u = p2 then -layer1Hidden θ seq s p2 else 0) := by
        intro u
        by_cases h3 : u = p3
        · subst h3; simp [θ, inductionHeadAttn, hr, p2, p3]
        · by_cases h2 : u = p2
          · subst h2; simp [θ, inductionHeadAttn, hr, p2, p3]
          · have hv3 : u.val ≠ 2 * K + 3 := fun h => h3 (Fin.ext h)
            have hv2 : u.val ≠ 2 * K + 2 := fun h => h2 (Fin.ext h)
            simp [θ, inductionHeadAttn, hr, h2, h3, hv2, hv3]
      simp_rw [hpt, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hs.2.2.1, hs.2.2.2]; ring
  unfold layer2RawScore
  rw [Fin.sum_univ_castSucc]
  dsimp only [θ] at hQ hK
  simp_rw [hQ, hK]
  have hlast : ¬ ((Fin.last K).val < K) := by simp
  simp only [hlast, ↓reduceDIte]
  congr 1
  have hpt : ∀ r : Fin K,
      (if hr : (r.castSucc).val < K then if seq t = ⟨(r.castSucc).val, hr⟩ then (1 : ℝ) else 0 else 2) *
      (if hr : (r.castSucc).val < K then
        ∑ s' : Fin L, iclRowWeights (layer1Score θ seq s) (causalMaskRow s) s' *
          (if seq s' = ⟨(r.castSucc).val, hr⟩ then 1 else 0)
       else (if s.val % 2 = 1 then 1 else 0) - 1) =
      if r = seq t then
        ∑ s' : Fin L, iclRowWeights (layer1Score θ seq s) (causalMaskRow s) s' *
          (if seq s' = seq t then 1 else 0)
      else 0 := by
    intro r
    have hr : (r.castSucc).val < K := r.isLt
    simp only [hr, ↓reduceDIte]
    have hreq : (⟨(r.castSucc).val, hr⟩ : Fin K) = r := by ext; simp
    rw [hreq]
    by_cases hrt : r = seq t
    · subst hrt; simp
    · have htr : seq t ≠ r := Ne.symm hrt
      simp [hrt, htr]
  dsimp only [θ] at hpt
  simp_rw [hpt]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **Layer-2 Induction-Head Margin Theorem:** on ANY `UniqueQueryPrompt K M` (`1 ≤ M`), with
`ε₁ = (2 * M) * Real.exp (-β₁)` and effective margin `Δ = 1 - 2 * ε₁`:
the unique target value position `i_star = 2 * p.queryIdx + 1` beats EVERY other position
`s ≠ i_star` in `layer2RawScore` by at least `Δ`! -/
theorem inductionHead_layer2_margin {K M : ℕ} (β₁ β₂ : ℝ) (hβ₁ : 0 ≤ β₁)
    (p : UniqueQueryPrompt K M) :
    ∀ s : Fin (2 * M + 1), s ≠ ⟨2 * p.queryIdx.val + 1, by omega⟩ →
      layer2RawScore (inductionHeadAttn K β₁ β₂) (arPromptSeq p) (Fin.last (2 * M)) s ≤
        layer2RawScore (inductionHeadAttn K β₁ β₂) (arPromptSeq p) (Fin.last (2 * M))
          ⟨2 * p.queryIdx.val + 1, by omega⟩ -
          (1 - 2 * ((2 * M : ℝ) * Real.exp (-β₁))) := by
  let θ := inductionHeadAttn K β₁ β₂
  let q : Fin K := p.keys p.queryIdx
  let i_star : Fin (2 * M + 1) := ⟨2 * p.queryIdx.val + 1, by omega⟩
  let ε₁ : ℝ := (2 * M : ℝ) * Real.exp (-β₁)
  have hseq_last : arPromptSeq p (Fin.last (2 * M)) = q := arSeqOf_last p.keys p.vals q
  have hi_odd : i_star.val % 2 = 1 := by dsimp [i_star]; omega
  have hi_ge1 : 1 ≤ i_star.val := by dsimp [i_star]; omega
  let prev_i : Fin (2 * M + 1) := ⟨i_star.val - 1, by omega⟩
  have hprev_i_eq : prev_i = ⟨2 * p.queryIdx.val, by omega⟩ := by
    ext; dsimp [prev_i, i_star]
  have hseq_prev_i : arPromptSeq p prev_i = q := by
    rw [hprev_i_eq]; exact arSeqOf_even p.keys p.vals q p.queryIdx
  have htail_i : 1 - iclRowWeights (layer1Score θ (arPromptSeq p) i_star) (causalMaskRow i_star) prev_i ≤ ε₁ :=
    inductionHead_layer1_tail_bound β₁ β₂ hβ₁ (arPromptSeq p) i_star hi_ge1
  have htarget_lb : 1 - ε₁ ≤ layer2RawScore θ (arPromptSeq p) (Fin.last (2 * M)) i_star := by
    rw [inductionHead_layer2RawScore_eq, hseq_last]
    simp only [hi_odd, ↓reduceIte, sub_self, mul_zero, add_zero]
    have hsingle : iclRowWeights (layer1Score θ (arPromptSeq p) i_star) (causalMaskRow i_star) prev_i ≤
        ∑ s' : Fin (2 * M + 1),
          iclRowWeights (layer1Score θ (arPromptSeq p) i_star) (causalMaskRow i_star) s' *
            (if arPromptSeq p s' = q then 1 else 0) := by
      have hterm := Finset.single_le_sum (s := Finset.univ)
        (f := fun s' : Fin (2 * M + 1) =>
          iclRowWeights (layer1Score θ (arPromptSeq p) i_star) (causalMaskRow i_star) s' *
            (if arPromptSeq p s' = q then 1 else 0))
        (fun s' _ => mul_nonneg (Attention.weight_nonneg _ _ s') (by split_ifs <;> norm_num))
        (Finset.mem_univ prev_i)
      simpa [hseq_prev_i] using hterm
    linarith
  intro s hsne
  rw [inductionHead_layer2RawScore_eq, hseq_last]
  have hmask_s : ∃ u : Fin (2 * M + 1), (maskTensor (causalMaskRow s)).getScalar u = true :=
    ⟨s, by rw [getScalar_maskTensor, causalMaskRow_true_iff]⟩
  have hsum_one_s :
      ∑ s' : Fin (2 * M + 1), iclRowWeights (layer1Score θ (arPromptSeq p) s) (causalMaskRow s) s' = 1 :=
    Attention.weights_sum_one _ _ hmask_s
  by_cases hs_odd : s.val % 2 = 1
  · have hs_ge1 : 1 ≤ s.val := by omega
    have hs_lt : s.val < 2 * M := by have := s.isLt; omega
    let r : Fin M := ⟨s.val / 2, by omega⟩
    let prev_s : Fin (2 * M + 1) := ⟨s.val - 1, by omega⟩
    have hprev_s_eq : prev_s = ⟨2 * r.val, by omega⟩ := by
      ext; dsimp [prev_s, r]; omega
    have hr_ne : r ≠ p.queryIdx := by
      intro hr
      apply hsne
      ext
      have hv := congrArg Fin.val hr
      dsimp [r, i_star] at hv ⊢
      omega
    have hkey_ne : arPromptSeq p prev_s ≠ q := by
      rw [hprev_s_eq, show arPromptSeq p ⟨2 * r.val, by omega⟩ = p.keys r from arSeqOf_even p.keys p.vals q r]
      intro hEq
      exact hr_ne (p.query_unique r hEq)
    have htail_s : 1 - iclRowWeights (layer1Score θ (arPromptSeq p) s) (causalMaskRow s) prev_s ≤ ε₁ :=
      inductionHead_layer1_tail_bound β₁ β₂ hβ₁ (arPromptSeq p) s hs_ge1
    have hsum_le :
        (∑ s' : Fin (2 * M + 1),
          iclRowWeights (layer1Score θ (arPromptSeq p) s) (causalMaskRow s) s' *
            (if arPromptSeq p s' = q then 1 else 0)) ≤
        ∑ s' ∈ Finset.univ.erase prev_s,
          iclRowWeights (layer1Score θ (arPromptSeq p) s) (causalMaskRow s) s' := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ prev_s)]
      simp only [hkey_ne, ↓reduceIte, mul_zero, zero_add]
      refine Finset.sum_le_sum fun s' _ => ?_
      have hnn : 0 ≤ iclRowWeights (layer1Score θ (arPromptSeq p) s) (causalMaskRow s) s' :=
        Attention.weight_nonneg (scoreTensor (layer1Score θ (arPromptSeq p) s))
          (maskTensor (causalMaskRow s)) s'
      split_ifs <;> linarith
    have herase :
        ∑ s' ∈ Finset.univ.erase prev_s,
          iclRowWeights (layer1Score θ (arPromptSeq p) s) (causalMaskRow s) s' =
        1 - iclRowWeights (layer1Score θ (arPromptSeq p) s) (causalMaskRow s) prev_s :=
      AttentionLogitStability.tail_mass_eq _ _ prev_s hmask_s
    simp only [hs_odd, ↓reduceIte, sub_self, mul_zero, add_zero]
    linarith
  · have hsum_le1 :
        (∑ s' : Fin (2 * M + 1),
          iclRowWeights (layer1Score θ (arPromptSeq p) s) (causalMaskRow s) s' *
            (if arPromptSeq p s' = q then 1 else 0)) ≤ 1 := by
      calc
        (∑ s' : Fin (2 * M + 1),
          iclRowWeights (layer1Score θ (arPromptSeq p) s) (causalMaskRow s) s' *
            (if arPromptSeq p s' = q then 1 else 0))
            ≤ ∑ s' : Fin (2 * M + 1),
                iclRowWeights (layer1Score θ (arPromptSeq p) s) (causalMaskRow s) s' := by
              refine Finset.sum_le_sum fun s' _ => ?_
              have hnn : 0 ≤ iclRowWeights (layer1Score θ (arPromptSeq p) s) (causalMaskRow s) s' :=
                Attention.weight_nonneg (scoreTensor (layer1Score θ (arPromptSeq p) s))
                  (maskTensor (causalMaskRow s)) s'
              split_ifs <;> linarith
        _ = 1 := hsum_one_s
    have hε₁_nn : 0 ≤ ε₁ := mul_nonneg (by positivity) (Real.exp_pos _).le
    simp only [hs_odd, ↓reduceIte]
    linarith

/-- Helper: `layer2Value` of `inductionHeadAttn` equals the exact one-hot vector `oneHotVec (seq s)`. -/
private theorem inductionHead_layer2Value_eq_oneHot {K L : ℕ} (β₁ β₂ : ℝ) (seq : Fin L → Fin K)
    (s : Fin L) :
    layer2Value (inductionHeadAttn K β₁ β₂) seq s = oneHotVec (seq s) := by
  let θ := inductionHeadAttn K β₁ β₂
  funext c
  unfold layer2Value oneHotVec
  let ustar : Fin (2 * K + 4) := ⟨c.val, by omega⟩
  have hpt : ∀ u : Fin (2 * K + 4), θ.WV₂ c u * layer1Hidden θ seq s u =
      if u = ustar then layer1Hidden θ seq s ustar else 0 := by
    intro u
    by_cases hu : u = ustar
    · subst hu; simp [θ, inductionHeadAttn, ustar]
    · have hv : u.val ≠ c.val := fun h => hu (Fin.ext h)
      simp [θ, inductionHeadAttn, hu, hv]
  dsimp only [θ] at hpt
  simp_rw [hpt]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [(inductionHead_layer1Hidden_coords β₁ β₂ seq s).1 c]
  by_cases h : c = seq s
  · subst h; simp
  · have h' : seq s ≠ c := Ne.symm h
    simp [h, h']

/-- **Theorem 2A (Constant-Width 2-Layer Causal Softmax Attention Quantitative Retrieval Error):**
At width `d = 2 * K + 4` (COMPLETELY INDEPENDENT of context length `M`), for EVERY `M ≥ 1`,
EVERY `β₁ ≥ 0`, EVERY `β₂ ≥ 0`, and EVERY valid prompt `p : UniqueQueryPrompt K M`, bridging
directly through `InContextRetrieval.icl_retrieval_error_exponential_decay`:
`‖attnLogits (inductionHeadAttn K β₁ β₂) (arPromptSeq p) - oneHotVec (arTarget p)‖ ≤ (2 * M) * Real.exp (-β₂ * Δ)`
where `Δ = 1 - 2 * (2 * M) * Real.exp (-β₁)` (and `Δ ≥ 1 / 2` whenever `β₁ ≥ Real.log (8 * M)`). -/
theorem inductionHead_retrieval_error_bound {K M : ℕ} (β₁ β₂ : ℝ)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (p : UniqueQueryPrompt K M) :
    ‖attnLogits (inductionHeadAttn K β₁ β₂) (arPromptSeq p) - oneHotVec (arTarget p)‖ ≤
      (2 * M : ℝ) * Real.exp (-β₂ * (1 - 2 * ((2 * M : ℝ) * Real.exp (-β₁)))) := by
  let θ := inductionHeadAttn K β₁ β₂
  let seq := arPromptSeq p
  let i_star : Fin (2 * M + 1) := ⟨2 * p.queryIdx.val + 1, by omega⟩
  let Δ : ℝ := 1 - 2 * ((2 * M : ℝ) * Real.exp (-β₁))
  have hval_eq : layer2Value θ seq = fun s => oneHotVec (seq s) :=
    funext fun s => inductionHead_layer2Value_eq_oneHot β₁ β₂ seq s
  have htarget_val : layer2Value θ seq i_star = oneHotVec (arTarget p) := by
    rw [hval_eq]
    dsimp only [seq, arPromptSeq, arTarget, i_star]
    rw [arSeqOf_odd]
  have hscore_traj :
      layer2Score θ seq (Fin.last (2 * M)) =
        scoreTrajectory β₂ (fun _ : Fin (2 * M + 1) => (0 : ℝ))
          (fun _ => layer2RawScore θ seq (Fin.last (2 * M))) 1 := by
    funext s
    simp [layer2Score, scoreTrajectory, scoreStep, θ, inductionHeadAttn]
  have hD : ∀ j : Fin (2 * M + 1),
      (maskTensor (causalMaskRow (Fin.last (2 * M)))).getScalar j = true →
      ‖layer2Value θ seq j - layer2Value θ seq i_star‖ ≤ (1 : ℝ) := by
    intro j _
    rw [hval_eq, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro c
    simp only [Pi.sub_apply, oneHotVec, Real.norm_eq_abs]
    split_ifs <;> norm_num
  have hdecay := InContextRetrieval.icl_retrieval_error_exponential_decay
    (n := 2 * M + 1) (E := Fin K → ℝ)
    β₂ 0 Δ 1
    (fun _ => 0)
    (fun _ => layer2RawScore θ seq (Fin.last (2 * M)))
    (maskTensor (causalMaskRow (Fin.last (2 * M))))
    (layer2Value θ seq)
    i_star
    hβ₂
    (by rw [getScalar_maskTensor, causalMaskRow_true_iff]; dsimp [i_star, Fin.last]; omega)
    (fun j _ _ => by norm_num)
    (fun _ j _ hjne => inductionHead_layer2_margin β₁ β₂ hβ₁ p j hjne)
    (by norm_num)
    hD
    1
  have hcast : ((2 * M + 1 : ℕ) : ℝ) - 1 = (2 * M : ℝ) := by push_cast; ring
  have hlhs : attnLogits θ seq =
      Attention.rowOutput
        (scoreTensor (scoreTrajectory β₂ (fun _ => 0)
          (fun _ => layer2RawScore θ seq (Fin.last (2 * M))) 1))
        (maskTensor (causalMaskRow (Fin.last (2 * M))))
        (layer2Value θ seq) := by
    unfold attnLogits layer2Out iclRowOutput
    rw [hscore_traj]
  rw [hlhs, ← htarget_val]
  calc
    ‖Attention.rowOutput
        (scoreTensor (scoreTrajectory β₂ (fun _ => 0)
          (fun _ => layer2RawScore θ seq (Fin.last (2 * M))) 1))
        (maskTensor (causalMaskRow (Fin.last (2 * M))))
        (layer2Value θ seq) - layer2Value θ seq i_star‖
        ≤ (((2 * M + 1 : ℕ) : ℝ) - 1) * 1 * Real.exp (-0) * Real.exp (-(1 : ℕ) * β₂ * Δ) := hdecay
    _ = (2 * M : ℝ) * Real.exp (-β₂ * Δ) := by
        rw [hcast]
        simp only [neg_zero, Real.exp_zero, Nat.cast_one, mul_one, one_mul, neg_mul]

/-- Explicit margin floor for Layer 1: whenever `1 ≤ M` and `Real.log (8 * M) ≤ β₁`, the
Layer-2 effective margin satisfies `1 / 2 ≤ 1 - 2 * (2 * M) * Real.exp (-β₁)`. -/
theorem inductionHead_margin_ge_half {M : ℕ} (hM : 1 ≤ M) {β₁ : ℝ}
    (hβ₁ : Real.log (8 * (M : ℝ)) ≤ β₁) :
    (1 / 2 : ℝ) ≤ 1 - 2 * ((2 * M : ℝ) * Real.exp (-β₁)) := by
  have h8M : (0 : ℝ) < 8 * (M : ℝ) := by positivity
  have hexp : Real.exp (-β₁) ≤ 1 / (8 * (M : ℝ)) := by
    calc Real.exp (-β₁) ≤ Real.exp (-Real.log (8 * (M : ℝ))) :=
          Real.exp_le_exp.mpr (neg_le_neg hβ₁)
      _ = 1 / (8 * (M : ℝ)) := by rw [Real.exp_neg, Real.exp_log h8M, one_div]
  have hprod : 2 * ((2 * M : ℝ) * Real.exp (-β₁)) ≤ 1 / 2 := by
    have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc 2 * ((2 * M : ℝ) * Real.exp (-β₁))
        ≤ 2 * ((2 * M : ℝ) * (1 / (8 * (M : ℝ)))) := by
          gcongr
      _ = 1 / 2 := by field_simp [hMne]; ring
  linarith

/-- **Theorem 2B (Exact Zero 0-1 Classification Error at Finite Temperature `β₂ > log (2 M) / Δ`):**
For EVERY `M ≥ 1`, `β₁ ≥ 0`, `β₂ > 0` with `Δ = 1 - 2 * (2 * M) * Real.exp (-β₁) > 0` and
`Real.log (2 * M) / Δ < β₂`, the constant-width 2-layer causal softmax Attention
`inductionHeadAttn K β₁ β₂` achieves strict margin optimality and **EXACT ZERO 0-1 CLASSIFICATION
ERROR** on ALL valid prompts `p : UniqueQueryPrompt K M` (and hence all `AssociativeRecallPrompt`)! -/
theorem inductionHead_zero_classification_error {K M : ℕ} [NeZero K] (hM : 1 ≤ M)
    (β₁ β₂ : ℝ) (hβ₁ : 0 ≤ β₁)
    (hΔ : 0 < 1 - 2 * ((2 * M : ℝ) * Real.exp (-β₁)))
    (hβ₂ : Real.log (2 * (M : ℝ)) / (1 - 2 * ((2 * M : ℝ) * Real.exp (-β₁))) < β₂)
    (p : UniqueQueryPrompt K M) :
    (∀ c : Fin K, c ≠ arTarget p →
      attnLogits (inductionHeadAttn K β₁ β₂) (arPromptSeq p) c <
        attnLogits (inductionHeadAttn K β₁ β₂) (arPromptSeq p) (arTarget p)) ∧
    argmaxToken (attnLogits (inductionHeadAttn K β₁ β₂) (arPromptSeq p)) = arTarget p := by
  let θ := inductionHeadAttn K β₁ β₂
  let seq := arPromptSeq p
  let i_star : Fin (2 * M + 1) := ⟨2 * p.queryIdx.val + 1, by omega⟩
  let Δ : ℝ := 1 - 2 * ((2 * M : ℝ) * Real.exp (-β₁))
  let sTensor := scoreTensor (layer2Score θ seq (Fin.last (2 * M)))
  let mTensor := maskTensor (causalMaskRow (Fin.last (2 * M)))
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have h2M_pos : (0 : ℝ) < 2 * (M : ℝ) := by positivity
  have hβ₂_pos : 0 < β₂ := by
    have hlog_nn : 0 ≤ Real.log (2 * (M : ℝ)) := Real.log_nonneg (by linarith)
    exact lt_of_le_of_lt (div_nonneg hlog_nn hΔ.le) hβ₂
  have hβΔ_gt : Real.log (2 * (M : ℝ)) < β₂ * Δ := (div_lt_iff₀ hΔ).mp hβ₂
  have hexp_lt : (2 * M : ℝ) * Real.exp (-(β₂ * Δ)) < 1 := by
    have h1 : Real.exp (-(β₂ * Δ)) < Real.exp (-Real.log (2 * (M : ℝ))) :=
      Real.exp_lt_exp.mpr (neg_lt_neg hβΔ_gt)
    have hrhs : Real.exp (-Real.log (2 * (M : ℝ))) = (2 * (M : ℝ))⁻¹ := by
      rw [Real.exp_neg, Real.exp_log h2M_pos]
    rw [hrhs] at h1
    have h2 := mul_lt_mul_of_pos_left h1 h2M_pos
    rwa [mul_inv_cancel₀ h2M_pos.ne'] at h2
  have hi_mask : mTensor.getScalar i_star = true := by
    rw [getScalar_maskTensor, causalMaskRow_true_iff]
    dsimp [i_star, Fin.last]; omega
  have hmargin : ∀ j ≠ i_star, mTensor.getScalar j = true →
      sTensor.getScalar j ≤ sTensor.getScalar i_star - β₂ * Δ := by
    intro j hjne _
    rw [getScalar_scoreTensor, getScalar_scoreTensor]
    unfold layer2Score
    have hraw := inductionHead_layer2_margin β₁ β₂ hβ₁ p j hjne
    have hβ_eq : θ.β₂ = β₂ := rfl
    rw [hβ_eq]
    have hmul := mul_le_mul_of_nonneg_left hraw hβ₂_pos.le
    linarith
  have hpair := (AttentionLogitStability.logit_margin_implies_focused
    sTensor mTensor i_star (β₂ * Δ) hi_mask hmargin).1
  have hdom_pos : 0 < (Attention.rowWeights sTensor mTensor).getScalar i_star := by
    have hnn := Attention.weight_nonneg sTensor mTensor i_star
    rcases lt_or_eq_of_le hnn with hpos | hzero
    · exact hpos
    · exfalso
      have hall0 : ∀ j : Fin (2 * M + 1), (Attention.rowWeights sTensor mTensor).getScalar j = 0 := by
        intro j
        by_cases hj : j = i_star
        · rw [hj, ← hzero]
        · have hle := hpair j hj
          rw [← hzero, mul_zero] at hle
          exact le_antisymm hle (Attention.weight_nonneg sTensor mTensor j)
      have hsum1 := Attention.weights_sum_one sTensor mTensor ⟨i_star, hi_mask⟩
      simp [hall0] at hsum1
  have htail_lt_dom :
      (∑ j ∈ Finset.univ.erase i_star, (Attention.rowWeights sTensor mTensor).getScalar j) <
        (Attention.rowWeights sTensor mTensor).getScalar i_star := by
    calc
      ∑ j ∈ Finset.univ.erase i_star, (Attention.rowWeights sTensor mTensor).getScalar j
          ≤ ∑ _j ∈ Finset.univ.erase i_star,
              Real.exp (-(β₂ * Δ)) * (Attention.rowWeights sTensor mTensor).getScalar i_star :=
            Finset.sum_le_sum fun j hj => hpair j (Finset.ne_of_mem_erase hj)
      _ = (2 * M : ℝ) * (Real.exp (-(β₂ * Δ)) *
            (Attention.rowWeights sTensor mTensor).getScalar i_star) := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i_star),
              Finset.card_univ, Fintype.card_fin]
            simp
      _ = ((2 * M : ℝ) * Real.exp (-(β₂ * Δ))) *
            (Attention.rowWeights sTensor mTensor).getScalar i_star := by ring
      _ < 1 * (Attention.rowWeights sTensor mTensor).getScalar i_star :=
            mul_lt_mul_of_pos_right hexp_lt hdom_pos
      _ = (Attention.rowWeights sTensor mTensor).getScalar i_star := one_mul _
  have hlogit_eval : ∀ c : Fin K, attnLogits θ seq c =
      ∑ j : Fin (2 * M + 1), (Attention.rowWeights sTensor mTensor).getScalar j *
        (if c = seq j then 1 else 0) := by
    intro c
    unfold attnLogits layer2Out iclRowOutput Attention.rowOutput
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inductionHead_layer2Value_eq_oneHot]
    rfl
  have hseq_istar : seq i_star = arTarget p :=
    arSeqOf_odd p.keys p.vals (p.keys p.queryIdx) p.queryIdx
  have hstrict : ∀ c : Fin K, c ≠ arTarget p → attnLogits θ seq c < attnLogits θ seq (arTarget p) := by
    intro c hcne
    rw [hlogit_eval c, hlogit_eval (arTarget p)]
    have htarget_ge : (Attention.rowWeights sTensor mTensor).getScalar i_star ≤
        ∑ j : Fin (2 * M + 1), (Attention.rowWeights sTensor mTensor).getScalar j *
          (if arTarget p = seq j then 1 else 0) := by
      have hterm := Finset.single_le_sum (s := Finset.univ)
        (f := fun j : Fin (2 * M + 1) =>
          (Attention.rowWeights sTensor mTensor).getScalar j *
            (if arTarget p = seq j then 1 else 0))
        (fun j _ => mul_nonneg (Attention.weight_nonneg _ _ j) (by split_ifs <;> norm_num))
        (Finset.mem_univ i_star)
      simpa [hseq_istar] using hterm
    have hother_le :
        (∑ j : Fin (2 * M + 1), (Attention.rowWeights sTensor mTensor).getScalar j *
          (if c = seq j then 1 else 0)) ≤
        ∑ j ∈ Finset.univ.erase i_star, (Attention.rowWeights sTensor mTensor).getScalar j := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i_star)]
      simp only [hseq_istar, hcne, ↓reduceIte, mul_zero, zero_add]
      refine Finset.sum_le_sum fun j _ => ?_
      have hnn := Attention.weight_nonneg sTensor mTensor j
      split_ifs <;> linarith
    linarith
  exact ⟨hstrict, argmaxToken_eq_of_strict_max _ (arTarget p) hstrict⟩

end CausalSoftmaxAttention

/-! ## Section 3: Fixed-State Causal SSM / Recurrent Memory Bottleneck Lower Bounds -/

section RecurrentLowerBounds

/-- General causal fixed-state recurrent model over alphabet `Fin K` with state space `S`
(covering all causal SSMs, RNNs, LSTMs, GRUs, and selective state-space recurrences). -/
structure CausalRecurrentModel (K : ℕ) (S : Type*) where
  init : S
  step : S → Fin K → S
  readout : S → Fin K → Fin K

/-- A step-then-readout model (`readout' (step h q)`) is a special case of `CausalRecurrentModel`. -/
def CausalRecurrentModel.ofStepReadout {K : ℕ} {S : Type*}
    (init : S) (step : S → Fin K → S) (out : S → Fin K) : CausalRecurrentModel K S where
  init := init
  step := step
  readout := fun h q => out (step h q)

/-- Causal recurrent state after sequentially scanning a token prefix `xs : Fin L → Fin K`. -/
def runCausalState {K L : ℕ} {S : Type*} (m : CausalRecurrentModel K S)
    (xs : Fin L → Fin K) : S :=
  Fin.foldl L (fun s i => m.step s (xs i)) m.init

/-- Prediction of a causal recurrent model on a length-`(2 * M + 1)` associative-recall sequence:
compress the `2 * M` key-value prefix into state `h : S`, then answer query `seq (Fin.last (2 * M))`. -/
def causalRecurrentPred {K M : ℕ} {S : Type*} (m : CausalRecurrentModel K S)
    (seq : Fin (2 * M + 1) → Fin K) : Fin K :=
  m.readout (runCausalState m (fun i : Fin (2 * M) => seq ⟨i.val, by omega⟩))
    (seq (Fin.last (2 * M)))

/-- Helper: canonical embedding of `M` distinct keys into `Fin K` whenever `M ≤ K`. -/
def canonicalDistinctKeys {K M : ℕ} (hMK : M ≤ K) : Fin M → Fin K :=
  fun r => ⟨r.val, lt_of_lt_of_le r.isLt hMK⟩

theorem canonicalDistinctKeys_injective {K M : ℕ} (hMK : M ≤ K) :
    Function.Injective (canonicalDistinctKeys hMK) := by
  intro r₁ r₂ h
  exact Fin.ext (Fin.mk.inj h)

/-- **Theorem 3A (Finite-State Information-Theoretic / Pigeonhole Lower Bound):**
ANY causal fixed-state recurrent model with finite state space `S` that solves Associative Recall
on all `AssociativeRecallPrompt K M` (`M ≤ K`) MUST satisfy `K ^ M ≤ Fintype.card S`
(and for `1 ≤ K`, `(M : ℝ) * Real.log K ≤ Real.log (Fintype.card S)` — `Ω(M log K)` state bits)! -/
theorem finiteState_ssm_card_lower_bound {K M : ℕ} (hMK : M ≤ K)
    {S : Type*} [Fintype S] (m : CausalRecurrentModel K S)
    (hsolve : ∀ p : AssociativeRecallPrompt K M,
      causalRecurrentPred m (arPromptSeq p.toUniqueQuery) = arTarget p.toUniqueQuery) :
    K ^ M ≤ Fintype.card S ∧
      (1 ≤ K → (M : ℝ) * Real.log (K : ℝ) ≤ Real.log (Fintype.card S : ℝ)) := by
  let keys := canonicalDistinctKeys hMK
  have hinj_keys := canonicalDistinctKeys_injective hMK
  let Φ : (Fin M → Fin K) → S := fun vals => runCausalState m (kvPrefix keys vals)
  have hΦ_inj : Function.Injective Φ := by
    intro vals₁ vals₂ hEq
    funext j
    let p₁ : AssociativeRecallPrompt K M := ⟨keys, vals₁, j, hinj_keys⟩
    let p₂ : AssociativeRecallPrompt K M := ⟨keys, vals₂, j, hinj_keys⟩
    have h1 := hsolve p₁
    have h2 := hsolve p₂
    have hpref₁ : (fun i : Fin (2 * M) => arPromptSeq p₁.toUniqueQuery ⟨i.val, by omega⟩) =
        kvPrefix keys vals₁ := by
      funext i
      simp [arPromptSeq, AssociativeRecallPrompt.toUniqueQuery, arSeqOf, p₁]
    have hpref₂ : (fun i : Fin (2 * M) => arPromptSeq p₂.toUniqueQuery ⟨i.val, by omega⟩) =
        kvPrefix keys vals₂ := by
      funext i
      simp [arPromptSeq, AssociativeRecallPrompt.toUniqueQuery, arSeqOf, p₂]
    have hq₁ : arPromptSeq p₁.toUniqueQuery (Fin.last (2 * M)) = keys j :=
      arSeqOf_last keys vals₁ (keys j)
    have hq₂ : arPromptSeq p₂.toUniqueQuery (Fin.last (2 * M)) = keys j :=
      arSeqOf_last keys vals₂ (keys j)
    unfold causalRecurrentPred at h1 h2
    rw [hpref₁, hq₁] at h1
    rw [hpref₂, hq₂] at h2
    change m.readout (Φ vals₁) (keys j) = vals₁ j at h1
    change m.readout (Φ vals₂) (keys j) = vals₂ j at h2
    rw [← h1, hEq, h2]
  have hcard : K ^ M ≤ Fintype.card S := by
    have hle := Fintype.card_le_of_injective Φ hΦ_inj
    simpa [Fintype.card_fun, Fintype.card_fin] using hle
  refine ⟨hcard, fun hK1 => ?_⟩
  have hKM_pos : (0 : ℝ) < (K : ℝ) ^ M := by
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    exact pow_pos hK_pos M
  have hle_real : ((K : ℝ) ^ M) ≤ (Fintype.card S : ℝ) := by
    exact_mod_cast hcard
  have hlog := Real.log_le_log hKM_pos hle_real
  rwa [Real.log_pow] at hlog

/-- Real-valued causal state-space model with state `h ∈ Fin d_s → ℝ`, ARBITRARY (possibly
nonlinear / gated / selective) transition `step`, and affine/bilinear query-value readout
`f(h, q)_v = ∑ r : Fin d_s, U q v r * h r + b q v`. -/
structure LinearReadoutSSM (K d_s : ℕ) where
  init : Fin d_s → ℝ
  step : (Fin d_s → ℝ) → Fin K → (Fin d_s → ℝ)
  U : Fin K → Fin K → Fin d_s → ℝ
  b : Fin K → Fin K → ℝ

/-- Sequential state of `LinearReadoutSSM` after reading prefix `xs : Fin L → Fin K`. -/
def linearSSMState {K d_s L : ℕ} (m : LinearReadoutSSM K d_s) (xs : Fin L → Fin K) :
    Fin d_s → ℝ :=
  Fin.foldl L (fun s i => m.step s (xs i)) m.init

/-- Output logit for candidate value `v : Fin K` produced by `LinearReadoutSSM` on a
length-`(2 * M + 1)` sequence. -/
def linearSSMLogit {K d_s M : ℕ} (m : LinearReadoutSSM K d_s)
    (seq : Fin (2 * M + 1) → Fin K) (v : Fin K) : ℝ :=
  (∑ r : Fin d_s,
    m.U (seq (Fin.last (2 * M))) v r *
      linearSSMState m (fun i : Fin (2 * M) => seq ⟨i.val, by omega⟩) r) +
    m.b (seq (Fin.last (2 * M))) v

/-- Inner-product query-key readout SSM `f(h, q)_v = ∑ r, Q q r * (W_v h)_r` packaged as a
special case of `LinearReadoutSSM` (with zero bias). -/
def LinearReadoutSSM.ofBilinearQuery {K d_s d_q : ℕ}
    (init : Fin d_s → ℝ)
    (step : (Fin d_s → ℝ) → Fin K → (Fin d_s → ℝ))
    (Q : Fin K → Fin d_q → ℝ)
    (W : Fin K → Fin d_q → Fin d_s → ℝ) : LinearReadoutSSM K d_s where
  init := init
  step := step
  U := fun q v r => ∑ u : Fin d_q, Q q u * W v u r
  b := fun _ _ => 0

theorem linearReadoutSSM_ofBilinearQuery_logit {K d_s d_q M : ℕ}
    (init : Fin d_s → ℝ)
    (step : (Fin d_s → ℝ) → Fin K → (Fin d_s → ℝ))
    (Q : Fin K → Fin d_q → ℝ)
    (W : Fin K → Fin d_q → Fin d_s → ℝ)
    (seq : Fin (2 * M + 1) → Fin K) (v : Fin K) :
    linearSSMLogit (LinearReadoutSSM.ofBilinearQuery init step Q W) seq v =
      ∑ u : Fin d_q, Q (seq (Fin.last (2 * M))) u *
        (∑ r : Fin d_s, W v u r *
          linearSSMState (LinearReadoutSSM.ofBilinearQuery init step Q W)
            (fun i : Fin (2 * M) => seq ⟨i.val, by omega⟩) r) := by
  unfold linearSSMLogit LinearReadoutSSM.ofBilinearQuery
  dsimp only
  rw [add_zero]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun r _ => by ring

/-- System of `M` affine linear functionals on `ℝ^{d_s}` for orthant-shattering duality. -/
private structure AffineSignSystem (M d_s : ℕ) where
  w : Fin M → Fin d_s → ℝ
  τ : Fin M → ℝ

/-- **Core Orthant-Shattering Linear-Algebra Lower Bound (`M ≤ d_s`):**
if a family of `M` affine functionals `x ↦ ∑ r, sys.w j r * x r - sys.τ j` on `ℝ^{d_s}` can
realize every sign pattern `σ : Fin M → Bool` (attained by some `x_σ : Fin d_s → ℝ`), then
`M ≤ d_s`! -/
private theorem orthant_shattering_dim_lower_bound {M d_s : ℕ}
    (sys : AffineSignSystem M d_s)
    (hshatter : ∀ σ : Fin M → Bool, ∃ x : Fin d_s → ℝ,
      ∀ j : Fin M, if σ j = true then 0 < (∑ r : Fin d_s, sys.w j r * x r) - sys.τ j
                   else (∑ r : Fin d_s, sys.w j r * x r) - sys.τ j < 0) :
    M ≤ d_s := by
  let w := sys.w
  let τ := sys.τ
  change ∀ σ : Fin M → Bool, ∃ x : Fin d_s → ℝ,
      ∀ j : Fin M, if σ j = true then 0 < (∑ r : Fin d_s, w j r * x r) - τ j
                   else (∑ r : Fin d_s, w j r * x r) - τ j < 0 at hshatter
  by_contra hlt
  push Not at hlt
  let Ψ : (Fin M → ℝ) →ₗ[ℝ] (Fin d_s → ℝ) :=
    { toFun := fun c r => ∑ j : Fin M, c j * w j r
      map_add' := fun c₁ c₂ => by funext r; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        funext r; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
  have hnot_inj : ¬ Function.Injective Ψ := by
    intro hinj
    have hfr := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at hfr
    omega
  have hker : ∃ c : Fin M → ℝ, c ≠ 0 ∧ Ψ c = 0 := by
    by_contra hall
    push Not at hall
    apply hnot_inj
    rw [injective_iff_map_eq_zero]
    intro c hc
    by_contra hcne
    exact hall c hcne hc
  obtain ⟨c, hc_ne, hΨc⟩ := hker
  have hex_j0 : ∃ j₀ : Fin M, c j₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hc_ne (funext hall)
  obtain ⟨j₀, hj₀⟩ := hex_j0
  have horth : ∀ x : Fin d_s → ℝ,
      ∑ j : Fin M, c j * (∑ r : Fin d_s, w j r * x r) = 0 := by
    intro x
    calc
      ∑ j : Fin M, c j * (∑ r : Fin d_s, w j r * x r)
          = ∑ j : Fin M, ∑ r : Fin d_s, c j * (w j r * x r) :=
            Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
      _ = ∑ r : Fin d_s, ∑ j : Fin M, (c j * w j r) * x r := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ r : Fin d_s, (Ψ c r) * x r :=
            Finset.sum_congr rfl fun r _ => by rw [← Finset.sum_mul]; rfl
      _ = 0 := by simp [hΨc]
  let Sbias : ℝ := ∑ j : Fin M, c j * τ j
  have hsplit : ∀ x : Fin d_s → ℝ,
      (∑ j : Fin M, c j * ((∑ r : Fin d_s, w j r * x r) - τ j)) = -Sbias := by
    intro x
    have h1 : (∑ j : Fin M, c j * ((∑ r : Fin d_s, w j r * x r) - τ j)) =
        (∑ j : Fin M, c j * (∑ r : Fin d_s, w j r * x r)) - ∑ j : Fin M, c j * τ j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1, horth x, zero_sub]
  -- Positive orthant witness forces `Sbias < 0`
  obtain ⟨xPos, hxPos⟩ := hshatter (fun j => decide (0 < c j))
  have hpos_sum : 0 < ∑ j : Fin M, c j * ((∑ r : Fin d_s, w j r * xPos r) - τ j) := by
    refine Finset.sum_pos' (fun j _ => ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
    · have hj := hxPos j
      by_cases hc : 0 < c j
      · simp only [decide_eq_true hc, ↓reduceIte] at hj
        exact mul_nonneg hc.le hj.le
      · simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte] at hj
        exact mul_nonneg_of_nonpos_of_nonpos (not_lt.mp hc) hj.le
    · have hj := hxPos j₀
      rcases lt_or_gt_of_ne hj₀ with hcneg | hcpos
      · have hcnot : ¬ (0 < c j₀) := not_lt.mpr hcneg.le
        simp only [decide_eq_false hcnot, Bool.false_eq_true, ↓reduceIte] at hj
        exact mul_pos_of_neg_of_neg hcneg hj
      · simp only [decide_eq_true hcpos, ↓reduceIte] at hj
        exact mul_pos hcpos hj
  rw [hsplit xPos] at hpos_sum
  -- Negative orthant witness forces `0 < Sbias`
  obtain ⟨xNeg, hxNeg⟩ := hshatter (fun j => decide (c j < 0))
  have hneg_sum : 0 < ∑ j : Fin M, -(c j * ((∑ r : Fin d_s, w j r * xNeg r) - τ j)) := by
    refine Finset.sum_pos' (fun j _ => ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
    · have hj := hxNeg j
      by_cases hc : c j < 0
      · simp only [decide_eq_true hc, ↓reduceIte] at hj
        have hle := mul_nonpos_of_nonpos_of_nonneg hc.le hj.le
        linarith
      · simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte] at hj
        have hle := mul_nonpos_of_nonneg_of_nonpos (not_lt.mp hc) hj.le
        linarith
    · have hj := hxNeg j₀
      rcases lt_or_gt_of_ne hj₀ with hcneg | hcpos
      · simp only [decide_eq_true hcneg, ↓reduceIte] at hj
        have hlt' := mul_neg_of_neg_of_pos hcneg hj
        linarith
      · have hcnot : ¬ (c j₀ < 0) := not_lt.mpr hcpos.le
        simp only [decide_eq_false hcnot, Bool.false_eq_true, ↓reduceIte] at hj
        have hlt' := mul_neg_of_pos_of_neg hcpos hj
        linarith
  rw [Finset.sum_neg_distrib, hsplit xNeg, neg_neg] at hneg_sum
  linarith

/-- **Theorem 3B-1 (General 0-1 Classification / Argmax Dimension Lower Bound `M ≤ d_s`):**
ANY `LinearReadoutSSM K d_s` (arbitrary nonlinear state transition `step`, arbitrary bias `b`,
NO exact one-hot assumption!) that achieves strict argmax 0-1 classification on all
`AssociativeRecallPrompt K M` (`2 ≤ K`, `M ≤ K`) MUST satisfy **`M ≤ d_s`**! -/
theorem linearReadout_ssm_argmax_dim_lower_bound {K M d_s : ℕ}
    (hK : 2 ≤ K) (hMK : M ≤ K) (m : LinearReadoutSSM K d_s)
    (hcls : ∀ p : AssociativeRecallPrompt K M, ∀ v : Fin K, v ≠ arTarget p.toUniqueQuery →
      linearSSMLogit m (arPromptSeq p.toUniqueQuery) v <
        linearSSMLogit m (arPromptSeq p.toUniqueQuery) (arTarget p.toUniqueQuery)) :
    M ≤ d_s := by
  let keys := canonicalDistinctKeys hMK
  have hinj_keys := canonicalDistinctKeys_injective hMK
  let v₀ : Fin K := ⟨0, by omega⟩
  let v₁ : Fin K := ⟨1, by omega⟩
  have hv_ne : v₀ ≠ v₁ := by
    intro h; have := congrArg Fin.val h; dsimp [v₀, v₁] at this; omega
  refine orthant_shattering_dim_lower_bound
    ⟨fun j r => m.U (keys j) v₁ r - m.U (keys j) v₀ r,
     fun j => m.b (keys j) v₀ - m.b (keys j) v₁⟩
    (fun σ => ?_)
  let vals : Fin M → Fin K := fun j => if σ j = true then v₁ else v₀
  refine ⟨linearSSMState m (kvPrefix keys vals), fun j => ?_⟩
  let p : AssociativeRecallPrompt K M := ⟨keys, vals, j, hinj_keys⟩
  have hpref : (fun i : Fin (2 * M) => arPromptSeq p.toUniqueQuery ⟨i.val, by omega⟩) =
      kvPrefix keys vals := by
    funext i; simp [p, arPromptSeq, AssociativeRecallPrompt.toUniqueQuery, arSeqOf]
  have hq : arPromptSeq p.toUniqueQuery (Fin.last (2 * M)) = keys j :=
    arSeqOf_last keys vals (keys j)
  have hdiff : linearSSMLogit m (arPromptSeq p.toUniqueQuery) v₁ -
      linearSSMLogit m (arPromptSeq p.toUniqueQuery) v₀ =
      (∑ r : Fin d_s, (m.U (keys j) v₁ r - m.U (keys j) v₀ r) *
        linearSSMState m (kvPrefix keys vals) r) - (m.b (keys j) v₀ - m.b (keys j) v₁) := by
    unfold linearSSMLogit
    rw [hpref, hq]
    have hsub : (∑ r : Fin d_s, m.U (keys j) v₁ r * linearSSMState m (kvPrefix keys vals) r) -
        (∑ r : Fin d_s, m.U (keys j) v₀ r * linearSSMState m (kvPrefix keys vals) r) =
        ∑ r : Fin d_s, (m.U (keys j) v₁ r - m.U (keys j) v₀ r) *
          linearSSMState m (kvPrefix keys vals) r := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    linarith
  by_cases hσ : σ j = true
  · simp [hσ]
    have htar : arTarget p.toUniqueQuery = v₁ := by
      simp [p, arTarget, AssociativeRecallPrompt.toUniqueQuery, vals, hσ]
    have hlt := hcls p v₀ (by rw [htar]; exact hv_ne)
    rw [htar] at hlt
    linarith
  · simp [hσ]
    have htar : arTarget p.toUniqueQuery = v₀ := by
      simp [p, arTarget, AssociativeRecallPrompt.toUniqueQuery, vals, hσ]
    have hlt := hcls p v₁ (by rw [htar]; exact hv_ne.symm)
    rw [htar] at hlt
    linarith

/-- **Theorem 3B-2 (Exact Scaled Indicator-Logit Dimension Lower Bound `M * (K - 1) ≤ d_s`):**
ANY `LinearReadoutSSM K d_s` producing exact scaled indicator logits (`α ≠ 0`) across all
`AssociativeRecallPrompt K M` (`2 ≤ K`, `M ≤ K`) MUST satisfy **`M * (K - 1) ≤ d_s`**! -/
theorem linearReadout_ssm_exact_dim_lower_bound {K M d_s : ℕ}
    (hK : 2 ≤ K) (hMK : M ≤ K) (m : LinearReadoutSSM K d_s)
    (α : ℝ) (hα : α ≠ 0)
    (hexact : ∀ p : AssociativeRecallPrompt K M, ∀ v : Fin K,
      linearSSMLogit m (arPromptSeq p.toUniqueQuery) v =
        if v = arTarget p.toUniqueQuery then α else 0) :
    M * (K - 1) ≤ d_s := by
  let keys := canonicalDistinctKeys hMK
  have hinj_keys := canonicalDistinctKeys_injective hMK
  let v₀ : Fin K := ⟨0, by omega⟩
  let valsBase : Fin M → Fin K := fun _ => v₀
  let hBase : Fin d_s → ℝ := linearSSMState m (kvPrefix keys valsBase)
  let valsBump : Fin M × Fin (K - 1) → (Fin M → Fin K) := fun ⟨j, u⟩ j' =>
    if j' = j then ⟨u.val + 1, by omega⟩ else v₀
  let δ : Fin M × Fin (K - 1) → (Fin d_s → ℝ) := fun ju r =>
    linearSSMState m (kvPrefix keys (valsBump ju)) r - hBase r
  have heval : ∀ (vals : Fin M → Fin K) (j : Fin M) (v : Fin K),
      (∑ r : Fin d_s, m.U (keys j) v r * linearSSMState m (kvPrefix keys vals) r) +
        m.b (keys j) v = if v = vals j then α else 0 := by
    intro vals j v
    have h := hexact ⟨keys, vals, j, hinj_keys⟩ v
    have hpref : (fun i : Fin (2 * M) =>
        arPromptSeq (AssociativeRecallPrompt.mk keys vals j hinj_keys).toUniqueQuery
          ⟨i.val, by omega⟩) = kvPrefix keys vals := by
      funext i; simp [arPromptSeq, AssociativeRecallPrompt.toUniqueQuery, arSeqOf]
    have hq : arPromptSeq (AssociativeRecallPrompt.mk keys vals j hinj_keys).toUniqueQuery
        (Fin.last (2 * M)) = keys j := arSeqOf_last keys vals (keys j)
    unfold linearSSMLogit at h
    rw [hpref, hq] at h
    exact h
  have hdual : ∀ (ju ju' : Fin M × Fin (K - 1)),
      (∑ r : Fin d_s, m.U (keys ju'.1) ⟨ju'.2.val + 1, by omega⟩ r * δ ju r) =
        if ju' = ju then α else 0 := by
    intro ⟨j, u⟩ ⟨j', u'⟩
    let v' : Fin K := ⟨u'.val + 1, by omega⟩
    have hv'_ne : v' ≠ v₀ := by
      intro h; have := congrArg Fin.val h; dsimp [v', v₀] at this; omega
    have h1 := heval (valsBump (j, u)) j' v'
    have h0 := heval valsBase j' v'
    simp only [valsBase, hv'_ne, ↓reduceIte] at h0
    have hsub : (∑ r : Fin d_s, m.U (keys j') v' r * δ (j, u) r) =
        ((∑ r : Fin d_s, m.U (keys j') v' r * linearSSMState m (kvPrefix keys (valsBump (j, u))) r) +
          m.b (keys j') v') -
        ((∑ r : Fin d_s, m.U (keys j') v' r * hBase r) + m.b (keys j') v') := by
      have hs : (∑ r : Fin d_s, m.U (keys j') v' r * δ (j, u) r) =
          (∑ r : Fin d_s, m.U (keys j') v' r * linearSSMState m (kvPrefix keys (valsBump (j, u))) r) -
          (∑ r : Fin d_s, m.U (keys j') v' r * hBase r) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => by dsimp [δ]; ring
      linarith
    rw [hsub, h1, h0, sub_zero]
    by_cases heq : (j', u') = (j, u)
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      simp [valsBump, v']
    · simp only [heq, ↓reduceIte]
      have hne_val : v' ≠ valsBump (j, u) j' := by
        dsimp only [valsBump, v']
        split_ifs with hjj
        · subst hjj
          intro hv
          apply heq
          refine Prod.ext rfl (Fin.ext ?_)
          have hvv : u'.val + 1 = u.val + 1 := by simpa [v'] using congrArg Fin.val hv
          exact Nat.add_right_cancel hvv
        · exact hv'_ne
      simp [hne_val]
  have hind : LinearIndependent ℝ δ := by
    rw [Fintype.linearIndependent_iff]
    intro g hg ju'
    let v' : Fin K := ⟨ju'.2.val + 1, by omega⟩
    have happly : ∑ r : Fin d_s, m.U (keys ju'.1) v' r * (∑ ju, g ju • δ ju) r = 0 := by
      rw [hg]
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    have hswap : (∑ r : Fin d_s, m.U (keys ju'.1) v' r * (∑ ju, g ju • δ ju) r) =
        ∑ ju : Fin M × Fin (K - 1), g ju * (∑ r : Fin d_s, m.U (keys ju'.1) v' r * δ ju r) := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ju _ => Finset.sum_congr rfl fun r _ => by ring
    rw [hswap] at happly
    dsimp only [v'] at happly
    simp_rw [hdual] at happly
    have hpt : ∀ ju : Fin M × Fin (K - 1),
        g ju * (if ju' = ju then α else 0) = if ju = ju' then g ju' * α else 0 := by
      intro ju
      by_cases h : ju = ju'
      · subst h; simp
      · have h' : ju' ≠ ju := Ne.symm h
        simp [h, h']
    simp_rw [hpt] at happly
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at happly
    exact (mul_eq_zero.mp happly).resolve_right hα
  have hle := hind.fintype_card_le_finrank
  simpa [Fintype.card_prod, Fintype.card_fin, Module.finrank_fin_fun] using hle

end RecurrentLowerBounds

/-! ## Section 4: Fixed-Alphabet Indexed Recall, Unbounded Asymptotic Separation (`Filter.Tendsto`
& `ScaleContext`), and Concrete Non-Vacuous Witness (`K = 8, M = 8`) -/

section AsymptoticSeparation

/-- **Fixed-Alphabet (`K ≥ 2` fixed, arbitrary `M ≥ 1`) Causal Parabolic-PE Softmax Attention**
for Indexed Associative Recall: processes `M` tokens `vals : Fin M → Fin K` followed by a query
index `q : Fin M` using strictly **`O(1)` width `K + 3`** and **`O(K²)` parameters** independent
of `M`! -/
def indexedAttnLogits {K M : ℕ} (β : ℝ) (vals : Fin M → Fin K) (q : Fin M) : Fin K → ℝ :=
  let scores : Fin M → ℝ := fun t => β * (-(((t.val : ℝ) - (q.val : ℝ)) ^ 2))
  let mask : Fin M → Bool := fun _ => true
  iclRowOutput scores mask (fun t => oneHotVec (vals t))

/-- Multi-resource `CostVector` for the fixed-alphabet parabolic-PE Attention model (width `K + 3`,
key/query dim `3`, readout dim `K`): strictly constant in `M`! -/
def indexedAttnCost (K : ℕ) : CostVector where
  params := ((K * (K + 3) + 6 * (K + 3) + K * (K + 3) + 1 : ℕ) : ℝ≥0∞)
  flops := ((6 * (K + 3) + K * (K + 3) : ℕ) : ℝ≥0∞)
  memory := ((2 * K * (K + 3) + 6 * (K + 3) + 1 + (K + 3) : ℕ) : ℝ≥0∞)
  latency := (1 : ℝ≥0∞)
  queries := 0

/-- **Fixed-Alphabet Indexed Recall Upper Bound (Strictly `O(1)` Width/Params in `M`):**
For EVERY fixed alphabet `K ≥ 2`, EVERY sequence length `M ≥ 1`, EVERY `β ≥ 0`, every value
sequence `vals : Fin M → Fin K`, and every query index `q : Fin M`:
1. `‖indexedAttnLogits β vals q - oneHotVec (vals q)‖ ≤ ((M : ℝ) - 1) * Real.exp (-β)`
   (bridging directly through `InContextRetrieval.icl_retrieval_error_exponential_decay`), and
2. Whenever `Real.log (M : ℝ) < β`, `argmaxToken (indexedAttnLogits β vals q) = vals q`! -/
theorem indexedAttn_retrieval_and_zero_error {K M : ℕ} [NeZero K] (hM : 1 ≤ M)
    (β : ℝ) (hβ : 0 ≤ β) (vals : Fin M → Fin K) (q : Fin M) :
    ‖indexedAttnLogits β vals q - oneHotVec (vals q)‖ ≤ ((M : ℝ) - 1) * Real.exp (-β) ∧
    (Real.log (M : ℝ) < β → argmaxToken (indexedAttnLogits β vals q) = vals q) := by
  let raw : Fin M → ℝ := fun t => -(((t.val : ℝ) - (q.val : ℝ)) ^ 2)
  have hraw_gap : ∀ t : Fin M, t ≠ q → raw t ≤ raw q - 1 := by
    intro t htne
    dsimp only [raw]
    have hne : t.val ≠ q.val := fun hv => htne (Fin.ext hv)
    have hge1 : (1 : ℝ) ≤ |(t.val : ℝ) - (q.val : ℝ)| := by
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hcast : (t.val : ℝ) + 1 ≤ (q.val : ℝ) := by exact_mod_cast (show t.val + 1 ≤ q.val by omega)
        rw [abs_of_neg (by linarith)]; linarith
      · have hcast : (q.val : ℝ) + 1 ≤ (t.val : ℝ) := by exact_mod_cast (show q.val + 1 ≤ t.val by omega)
        rw [abs_of_nonneg (by linarith)]; linarith
    have hsq := mul_le_mul hge1 hge1 (by norm_num) (abs_nonneg _)
    simp only [sq_abs, ← sq] at hsq
    linarith
  have hD : ∀ t : Fin M, (maskTensor (fun _ : Fin M => true)).getScalar t = true →
      ‖oneHotVec (vals t) - oneHotVec (vals q)‖ ≤ (1 : ℝ) := by
    intro t _
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro c
    simp only [Pi.sub_apply, oneHotVec, Real.norm_eq_abs]
    split_ifs <;> norm_num
  have hdecay := InContextRetrieval.icl_retrieval_error_exponential_decay
    (n := M) (E := Fin K → ℝ) β 0 1 1 (fun _ => 0) (fun _ => raw)
    (maskTensor (fun _ => true)) (fun t => oneHotVec (vals t)) q hβ
    (by simp) (fun _ _ _ => by norm_num) (fun _ t _ htne => hraw_gap t htne)
    (by norm_num) hD 1
  have htraj : (fun t : Fin M => β * raw t) =
      scoreTrajectory β (fun _ => 0) (fun _ => raw) 1 := by
    funext t; simp [scoreTrajectory, scoreStep]
  have hnorm : ‖indexedAttnLogits β vals q - oneHotVec (vals q)‖ ≤ ((M : ℝ) - 1) * Real.exp (-β) := by
    unfold indexedAttnLogits iclRowOutput
    rw [show (fun t : Fin M => β * (-(((t.val : ℝ) - (q.val : ℝ)) ^ 2))) =
        scoreTrajectory β (fun _ => 0) (fun _ => raw) 1 from htraj]
    calc
      ‖Attention.rowOutput (scoreTensor (scoreTrajectory β (fun _ => 0) (fun _ => raw) 1))
          (maskTensor (fun _ => true)) (fun t => oneHotVec (vals t)) - oneHotVec (vals q)‖
          ≤ ((M : ℝ) - 1) * 1 * Real.exp (-0) * Real.exp (-(1 : ℕ) * β * 1) := hdecay
      _ = ((M : ℝ) - 1) * Real.exp (-β) := by simp
  refine ⟨hnorm, fun hβlog => ?_⟩
  let sTensor := scoreTensor (fun t : Fin M => β * raw t)
  let mTensor := maskTensor (fun _ : Fin M => true)
  have hmargin : ∀ j ≠ q, mTensor.getScalar j = true →
      sTensor.getScalar j ≤ sTensor.getScalar q - β := by
    intro j hjne _
    rw [getScalar_scoreTensor, getScalar_scoreTensor]
    have hmul := mul_le_mul_of_nonneg_left (hraw_gap j hjne) hβ
    linarith
  have hpair := (AttentionLogitStability.logit_margin_implies_focused
    sTensor mTensor q β (by simp [mTensor]) hmargin).1
  have hdom_pos : 0 < (Attention.rowWeights sTensor mTensor).getScalar q := by
    have hnn := Attention.weight_nonneg sTensor mTensor q
    rcases lt_or_eq_of_le hnn with hpos | hzero
    · exact hpos
    · exfalso
      have hall0 : ∀ j : Fin M, (Attention.rowWeights sTensor mTensor).getScalar j = 0 := by
        intro j
        by_cases hj : j = q
        · rw [hj, ← hzero]
        · have hle := hpair j hj
          rw [← hzero, mul_zero] at hle
          exact le_antisymm hle (Attention.weight_nonneg sTensor mTensor j)
      have hsum1 := Attention.weights_sum_one sTensor mTensor ⟨q, by simp [mTensor]⟩
      simp [hall0] at hsum1
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp_lt : ((M - 1 : ℕ) : ℝ) * Real.exp (-β) < 1 := by
    have h1 : Real.exp (-β) < Real.exp (-Real.log (M : ℝ)) := Real.exp_lt_exp.mpr (neg_lt_neg hβlog)
    have hrhs : Real.exp (-Real.log (M : ℝ)) = (M : ℝ)⁻¹ := by
      rw [Real.exp_neg, Real.exp_log hM_pos]
    rw [hrhs] at h1
    have hleM : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M 1
    calc ((M - 1 : ℕ) : ℝ) * Real.exp (-β)
        ≤ (M : ℝ) * Real.exp (-β) := mul_le_mul_of_nonneg_right hleM (Real.exp_pos _).le
      _ < (M : ℝ) * (M : ℝ)⁻¹ := mul_lt_mul_of_pos_left h1 hM_pos
      _ = 1 := mul_inv_cancel₀ hM_pos.ne'
  have htail_lt :
      (∑ j ∈ Finset.univ.erase q, (Attention.rowWeights sTensor mTensor).getScalar j) <
        (Attention.rowWeights sTensor mTensor).getScalar q := by
    calc
      ∑ j ∈ Finset.univ.erase q, (Attention.rowWeights sTensor mTensor).getScalar j
          ≤ ∑ _j ∈ Finset.univ.erase q,
              Real.exp (-β) * (Attention.rowWeights sTensor mTensor).getScalar q :=
            Finset.sum_le_sum fun j hj => hpair j (Finset.ne_of_mem_erase hj)
      _ = (((M - 1 : ℕ) : ℝ) * Real.exp (-β)) *
            (Attention.rowWeights sTensor mTensor).getScalar q := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ q),
              Finset.card_univ, Fintype.card_fin]
            ring
      _ < 1 * (Attention.rowWeights sTensor mTensor).getScalar q :=
            mul_lt_mul_of_pos_right hexp_lt hdom_pos
      _ = (Attention.rowWeights sTensor mTensor).getScalar q := one_mul _
  refine argmaxToken_eq_of_strict_max _ (vals q) fun c hcne => ?_
  have heval : ∀ u : Fin K, indexedAttnLogits β vals q u =
      ∑ j : Fin M, (Attention.rowWeights sTensor mTensor).getScalar j *
        (if u = vals j then 1 else 0) := by
    intro u
    unfold indexedAttnLogits iclRowOutput Attention.rowOutput
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, oneHotVec, sTensor, mTensor, raw]
  rw [heval c, heval (vals q)]
  have hge : (Attention.rowWeights sTensor mTensor).getScalar q ≤
      ∑ j : Fin M, (Attention.rowWeights sTensor mTensor).getScalar j *
        (if vals q = vals j then 1 else 0) := by
    have hterm := Finset.single_le_sum (s := Finset.univ)
      (f := fun j : Fin M => (Attention.rowWeights sTensor mTensor).getScalar j *
        (if vals q = vals j then 1 else 0))
      (fun j _ => mul_nonneg (Attention.weight_nonneg _ _ j) (by split_ifs <;> norm_num))
      (Finset.mem_univ q)
    simpa using hterm
  have hle :
      (∑ j : Fin M, (Attention.rowWeights sTensor mTensor).getScalar j *
        (if c = vals j then 1 else 0)) ≤
      ∑ j ∈ Finset.univ.erase q, (Attention.rowWeights sTensor mTensor).getScalar j := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ q)]
    simp only [hcne, ↓reduceIte, mul_zero, zero_add]
    refine Finset.sum_le_sum fun j _ => ?_
    have hnn := Attention.weight_nonneg sTensor mTensor j
    split_ifs <;> linarith
  linarith

/-- Causal fixed-state recurrent model for fixed-alphabet `Fin K` Indexed Recall (`M` values
followed by query index `q : Fin M`). -/
structure IndexedRecurrentModel (K M : ℕ) (S : Type*) where
  init : S
  step : S → Fin K → S
  readout : S → Fin M → Fin K

/-- Real affine-readout SSM for fixed-alphabet `Fin K` Indexed Recall. -/
structure IndexedLinearSSM (K M d_s : ℕ) where
  init : Fin d_s → ℝ
  step : (Fin d_s → ℝ) → Fin K → (Fin d_s → ℝ)
  U : Fin M → Fin K → Fin d_s → ℝ
  b : Fin M → Fin K → ℝ

/-- Finite-state lower bound for fixed-alphabet Indexed Recall: `K ^ M ≤ |S|` for ALL `M ≥ 1`
even when `K = 2` is FIXED! -/
theorem indexed_finiteState_ssm_lower_bound {K M : ℕ} (hK : 1 ≤ K)
    {S : Type*} [Fintype S] (m : IndexedRecurrentModel K M S)
    (hsolve : ∀ (vals : Fin M → Fin K) (q : Fin M),
      m.readout (Fin.foldl M (fun s i => m.step s (vals i)) m.init) q = vals q) :
    K ^ M ≤ Fintype.card S ∧
      (M : ℝ) * Real.log (K : ℝ) ≤ Real.log (Fintype.card S : ℝ) := by
  let Φ : (Fin M → Fin K) → S := fun vals => Fin.foldl M (fun s i => m.step s (vals i)) m.init
  have hΦ_inj : Function.Injective Φ := by
    intro v₁ v₂ hEq
    funext q
    rw [← hsolve v₁ q, ← hsolve v₂ q]
    exact congrArg (fun s => m.readout s q) hEq
  have hcard : K ^ M ≤ Fintype.card S := by
    have hle := Fintype.card_le_of_injective Φ hΦ_inj
    simpa [Fintype.card_fun, Fintype.card_fin] using hle
  refine ⟨hcard, ?_⟩
  have hKM_pos : (0 : ℝ) < (K : ℝ) ^ M := pow_pos (Nat.cast_pos.mpr (by omega)) M
  have hlog := Real.log_le_log hKM_pos (show ((K : ℝ) ^ M) ≤ (Fintype.card S : ℝ) by exact_mod_cast hcard)
  rwa [Real.log_pow] at hlog

/-- Real 0-1 argmax dimension lower bound for fixed-alphabet Indexed Recall: `M ≤ d_s` for ALL
`M ≥ 1` even when `K = 2` is FIXED! -/
theorem indexed_linearSSM_argmax_lower_bound {K M d_s : ℕ} (hK : 2 ≤ K)
    (m : IndexedLinearSSM K M d_s)
    (hcls : ∀ (vals : Fin M → Fin K) (q : Fin M) (v : Fin K), v ≠ vals q →
      (∑ r : Fin d_s, m.U q v r * (Fin.foldl M (fun s i => m.step s (vals i)) m.init) r) + m.b q v <
      (∑ r : Fin d_s, m.U q (vals q) r * (Fin.foldl M (fun s i => m.step s (vals i)) m.init) r) +
        m.b q (vals q)) :
    M ≤ d_s := by
  let v₀ : Fin K := ⟨0, by omega⟩
  let v₁ : Fin K := ⟨1, by omega⟩
  have hv_ne : v₀ ≠ v₁ := by intro h; have := congrArg Fin.val h; dsimp [v₀, v₁] at this; omega
  refine orthant_shattering_dim_lower_bound
    ⟨fun j r => m.U j v₁ r - m.U j v₀ r,
     fun j => m.b j v₀ - m.b j v₁⟩
    (fun σ => ?_)
  let vals : Fin M → Fin K := fun j => if σ j = true then v₁ else v₀
  let hst : Fin d_s → ℝ := Fin.foldl M (fun s i => m.step s (vals i)) m.init
  refine ⟨hst, fun j => ?_⟩
  have hsub : ((∑ r : Fin d_s, m.U j v₁ r * hst r) + m.b j v₁) -
      ((∑ r : Fin d_s, m.U j v₀ r * hst r) + m.b j v₀) =
      (∑ r : Fin d_s, (m.U j v₁ r - m.U j v₀ r) * hst r) - (m.b j v₀ - m.b j v₁) := by
    have hs : (∑ r : Fin d_s, m.U j v₁ r * hst r) - (∑ r : Fin d_s, m.U j v₀ r * hst r) =
        ∑ r : Fin d_s, (m.U j v₁ r - m.U j v₀ r) * hst r := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun r _ => by ring
    linarith
  by_cases hσ : σ j = true
  · simp [hσ]
    have hval : vals j = v₁ := by simp [vals, hσ]
    have hlt := hcls vals j v₀ (by rw [hval]; exact hv_ne)
    rw [hval] at hlt
    change (∑ r : Fin d_s, m.U j v₀ r * hst r) + m.b j v₀ <
      (∑ r : Fin d_s, m.U j v₁ r * hst r) + m.b j v₁ at hlt
    linarith
  · simp [hσ]
    have hval : vals j = v₀ := by simp [vals, hσ]
    have hlt := hcls vals j v₁ (by rw [hval]; exact hv_ne.symm)
    rw [hval] at hlt
    change (∑ r : Fin d_s, m.U j v₁ r * hst r) + m.b j v₁ <
      (∑ r : Fin d_s, m.U j v₀ r * hst r) + m.b j v₀ at hlt
    linarith

/-- Family of solving finite-state and affine-readout SSMs for fixed-alphabet `Fin K` Indexed
Recall across all sequence lengths `M : ℕ`. -/
structure FixedAlphabetSSMFamily (K : ℕ) where
  S : ℕ → Type
  instFintype : ∀ M, Fintype (S M)
  mFin : ∀ M, IndexedRecurrentModel K M (S M)
  hFin : ∀ M (vals : Fin M → Fin K) (q : Fin M),
    (mFin M).readout (Fin.foldl M (fun s i => (mFin M).step s (vals i)) (mFin M).init) q = vals q
  d_s : ℕ → ℕ
  mLin : ∀ M, IndexedLinearSSM K M (d_s M)
  hLin : ∀ M (vals : Fin M → Fin K) (q : Fin M) (v : Fin K), v ≠ vals q →
    (∑ r : Fin (d_s M), (mLin M).U q v r *
      (Fin.foldl M (fun s i => (mLin M).step s (vals i)) (mLin M).init) r) + (mLin M).b q v <
    (∑ r : Fin (d_s M), (mLin M).U q (vals q) r *
      (Fin.foldl M (fun s i => (mLin M).step s (vals i)) (mLin M).init) r) +
      (mLin M).b q (vals q)

/-- **Theorem 4A (Unbounded Asymptotic Separation — Fixed Alphabet `K ≥ 2`, `M → ∞`):**
For ANY fixed alphabet `K ≥ 2`, as sequence length `M → ∞`:
1. Causal softmax Attention achieves exact zero 0-1 error on ALL length-`M` indexed recall prompts
   at **CONSTANT `O(1)` width `K + 3`** and **CONSTANT `O(K²)` parameters** (`indexedAttnCost K`).
2. EVERY solving finite-state recurrent model family `fam.S M` requires `Ω(M log K)` state bits,
   so `Real.log (Fintype.card (fam.S M)) / (K + 3) → +∞` along `Filter.atTop`.
3. EVERY solving 0-1 affine-readout SSM family `fam.d_s M` requires `fam.d_s M ≥ M`,
   so `fam.d_s M / (K + 3) → +∞` along `Filter.atTop`! -/
theorem attentionVsSSM_separation_fixed_alphabet (K : ℕ) [NeZero K] (hK : 2 ≤ K)
    (fam : FixedAlphabetSSMFamily K) :
    (∀ M : ℕ, 1 ≤ M → ∀ (vals : Fin M → Fin K) (q : Fin M),
      argmaxToken (indexedAttnLogits (Real.log (M : ℝ) + 1) vals q) = vals q) ∧
    Filter.Tendsto
      (fun M : ℕ =>
        Real.log (@Fintype.card (fam.S M) (fam.instFintype M) : ℝ) / ((K + 3 : ℕ) : ℝ))
      Filter.atTop Filter.atTop ∧
    Filter.Tendsto (fun M : ℕ => (fam.d_s M : ℝ) / ((K + 3 : ℕ) : ℝ))
      Filter.atTop Filter.atTop := by
  have hK1 : 1 ≤ K := by omega
  have hK3_pos : (0 : ℝ) < ((K + 3 : ℕ) : ℝ) := by positivity
  have hlogK_pos : 0 < Real.log (K : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < K by omega))
  refine ⟨?_, ?_, ?_⟩
  · intro M hM vals q
    have hβ_nn : 0 ≤ Real.log (M : ℝ) + 1 := by
      have hlog : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
      linarith
    exact (indexedAttn_retrieval_and_zero_error hM (Real.log (M : ℝ) + 1) hβ_nn vals q).2
      (by linarith)
  · have hlin_atTop :
        Filter.Tendsto (fun M : ℕ => (M : ℝ) * (Real.log (K : ℝ) / ((K + 3 : ℕ) : ℝ)))
          Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_mul_const (div_pos hlogK_pos hK3_pos) tendsto_natCast_atTop_atTop
    refine Filter.tendsto_atTop_mono (fun M => ?_) hlin_atTop
    let _ := fam.instFintype M
    have hlb := (indexed_finiteState_ssm_lower_bound hK1 (fam.mFin M) (fam.hFin M)).2
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hlb hK3_pos.le
  · have hlin_atTop :
        Filter.Tendsto (fun M : ℕ => (M : ℝ) * (1 / ((K + 3 : ℕ) : ℝ)))
          Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_mul_const (div_pos one_pos hK3_pos) tendsto_natCast_atTop_atTop
    refine Filter.tendsto_atTop_mono (fun M => ?_) hlin_atTop
    have hlb : (M : ℝ) ≤ (fam.d_s M : ℝ) := by
      exact_mod_cast indexed_linearSSM_argmax_lower_bound hK (fam.mLin M) (fam.hLin M)
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right hlb hK3_pos.le

/-- **Theorem 4B (Unbounded Asymptotic Separation — Single-Token 2-Layer Induction Head, `K = M → ∞`):**
On length-`(2 * M + 1)` single-token Associative Recall with `K = M`:
1. 2-layer causal softmax Attention (`inductionHeadAttn M`) solves EVERY prompt with exact zero
   0-1 error at width `d_attn(M) = 2 * M + 4` (`O(M)`).
2. EVERY solving finite-state causal SSM family `S(M)` requires `M * log M` state bits, so
   `Real.log (Fintype.card (S M)) / (2 * M + 4) → +∞` along `Filter.atTop`.
3. EVERY solving exact indicator-logit `LinearReadoutSSM` family `d_s(M)` requires
   `M * (M - 1) ≤ d_s(M)` (`Ω(M²)`), so `d_s(M) / (2 * M + 4) → +∞` along `Filter.atTop`! -/
theorem attentionVsSSM_separation_growing_alphabet
    (S : ℕ → Type*) [∀ M, Fintype (S M)]
    (mFin : ∀ M, CausalRecurrentModel M (S M))
    (hFin : ∀ M (p : AssociativeRecallPrompt M M),
      causalRecurrentPred (mFin M) (arPromptSeq p.toUniqueQuery) = arTarget p.toUniqueQuery)
    (d_s : ℕ → ℕ) (mLin : ∀ M, LinearReadoutSSM M (d_s M)) (α : ℝ) (hα : α ≠ 0)
    (hLin : ∀ M (p : AssociativeRecallPrompt M M) (v : Fin M),
      linearSSMLogit (mLin M) (arPromptSeq p.toUniqueQuery) v =
        if v = arTarget p.toUniqueQuery then α else 0) :
    (∀ (M : ℕ) [NeZero M] (p : AssociativeRecallPrompt M M),
      argmaxToken (attnLogits
        (inductionHeadAttn M (Real.log (8 * (M : ℝ))) (2 * Real.log (2 * (M : ℝ)) + 1))
        (arPromptSeq p.toUniqueQuery)) = arTarget p.toUniqueQuery) ∧
    Filter.Tendsto (fun M : ℕ => Real.log (Fintype.card (S M) : ℝ) / ((2 * M + 4 : ℕ) : ℝ))
      Filter.atTop Filter.atTop ∧
    Filter.Tendsto (fun M : ℕ => (d_s M : ℝ) / ((2 * M + 4 : ℕ) : ℝ))
      Filter.atTop Filter.atTop := by
  refine ⟨?_, ?_, ?_⟩
  · intro M _ p
    have hM : 1 ≤ M := Nat.pos_of_ne_zero (NeZero.ne M)
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hβ₁_nn : 0 ≤ Real.log (8 * (M : ℝ)) := Real.log_nonneg (by linarith)
    have hΔ_half : (1 / 2 : ℝ) ≤ 1 - 2 * ((2 * M : ℝ) * Real.exp (-Real.log (8 * (M : ℝ)))) :=
      inductionHead_margin_ge_half hM le_rfl
    have hΔ_pos : 0 < 1 - 2 * ((2 * M : ℝ) * Real.exp (-Real.log (8 * (M : ℝ)))) := by linarith
    have hlog2M_nn : 0 ≤ Real.log (2 * (M : ℝ)) := Real.log_nonneg (by linarith)
    have hβ₂_gt :
        Real.log (2 * (M : ℝ)) / (1 - 2 * ((2 * M : ℝ) * Real.exp (-Real.log (8 * (M : ℝ))))) <
          2 * Real.log (2 * (M : ℝ)) + 1 := by
      have hle : Real.log (2 * (M : ℝ)) /
          (1 - 2 * ((2 * M : ℝ) * Real.exp (-Real.log (8 * (M : ℝ))))) ≤
          Real.log (2 * (M : ℝ)) / (1 / 2) :=
        div_le_div_of_nonneg_left hlog2M_nn (by norm_num) hΔ_half
      linarith
    exact (inductionHead_zero_classification_error hM
      (Real.log (8 * (M : ℝ))) (2 * Real.log (2 * (M : ℝ)) + 1)
      hβ₁_nn hΔ_pos hβ₂_gt p.toUniqueQuery).2
  · have hlog_atTop :
        Filter.Tendsto (fun M : ℕ => (1 / 4 : ℝ) * Real.log (M : ℝ))
          Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num)
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hlog_atTop
    filter_upwards [Filter.eventually_ge_atTop 2] with M hM2
    have hM1 : 1 ≤ M := by omega
    have hlb := (finiteState_ssm_card_lower_bound (le_refl M) (mFin M) (hFin M)).2 hM1
    have hden_pos : (0 : ℝ) < ((2 * M + 4 : ℕ) : ℝ) := by positivity
    have hlog_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM1)
    have hfrac : (1 / 4 : ℝ) ≤ (M : ℝ) / ((2 * M + 4 : ℕ) : ℝ) := by
      rw [le_div_iff₀ hden_pos]
      have h2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
      push_cast; linarith
    calc (1 / 4 : ℝ) * Real.log (M : ℝ)
        ≤ ((M : ℝ) / ((2 * M + 4 : ℕ) : ℝ)) * Real.log (M : ℝ) :=
          mul_le_mul_of_nonneg_right hfrac hlog_nn
      _ = ((M : ℝ) * Real.log (M : ℝ)) / ((2 * M + 4 : ℕ) : ℝ) := by ring
      _ ≤ Real.log (Fintype.card (S M) : ℝ) / ((2 * M + 4 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hlb hden_pos.le
  · have hlin_atTop :
        Filter.Tendsto (fun M : ℕ => (1 / 4 : ℝ) * ((M - 1 : ℕ) : ℝ))
          Filter.atTop Filter.atTop := by
      have hadd : Filter.Tendsto (fun M : ℕ => (M : ℝ) + (-1 : ℝ)) Filter.atTop Filter.atTop :=
        Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop (tendsto_const_nhds (x := (-1 : ℝ)))
      have hsub : Filter.Tendsto (fun M : ℕ => ((M - 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
        refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hadd
        filter_upwards [Filter.eventually_ge_atTop 1] with M hM1
        rw [Nat.cast_sub hM1, Nat.cast_one]; linarith
      exact Filter.Tendsto.const_mul_atTop (by norm_num) hsub
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hlin_atTop
    filter_upwards [Filter.eventually_ge_atTop 2] with M hM2
    have hlb : (M * (M - 1) : ℕ) ≤ d_s M :=
      linearReadout_ssm_exact_dim_lower_bound hM2 (le_refl M) (mLin M) α hα (hLin M)
    have hlb_r : (M : ℝ) * ((M - 1 : ℕ) : ℝ) ≤ (d_s M : ℝ) := by exact_mod_cast hlb
    have hden_pos : (0 : ℝ) < ((2 * M + 4 : ℕ) : ℝ) := by positivity
    have hfrac : (1 / 4 : ℝ) ≤ (M : ℝ) / ((2 * M + 4 : ℕ) : ℝ) := by
      rw [le_div_iff₀ hden_pos]
      have h2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
      push_cast; linarith
    calc (1 / 4 : ℝ) * ((M - 1 : ℕ) : ℝ)
        ≤ ((M : ℝ) / ((2 * M + 4 : ℕ) : ℝ)) * ((M - 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hfrac (Nat.cast_nonneg _)
      _ = ((M : ℝ) * ((M - 1 : ℕ) : ℝ)) / ((2 * M + 4 : ℕ) : ℝ) := by ring
      _ ≤ (d_s M : ℝ) / ((2 * M + 4 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hlb_r hden_pos.le

/-- Concrete `Assumptions.Generative.Contexts.ScaleContext` for the fixed-alphabet `K ≥ 2`,
`M → ∞` Indexed Associative Recall family, using constant-width `O(1)` Attention parameters
achieving identically zero `classRiskCurve` along `Filter.atTop`. -/
def indexedRecallScaleContext (K : ℕ) [NeZero K]
    (valsSeq : ∀ M : ℕ, Fin (max M 1) → Fin K)
    (qSeq : ∀ M : ℕ, Fin (max M 1)) :
    ScaleContext ℕ (ℕ × ℕ) (Fin K) (Fin K) where
  limitFilter := Filter.atTop
  paramSpace _ := ℝ
  stateSpace _ := ℝ
  instMeasState _ := inferInstance
  sampleSize M := max M 1
  setting M :=
    let L := max M 1
    let x0 : ℕ × ℕ := (M, (qSeq M).val)
    { population := Measure.dirac x0
      task := Kernel.deterministic (fun _ => valsSeq M (qSeq M)) (measurable_of_countable _)
      sampling := Measure.dirac (fun _ => (x0, valsSeq M (qSeq M)))
      model := fun β _ => argmaxToken (indexedAttnLogits β (valsSeq M) (qSeq M))
      algorithm :=
        { init := Measure.dirac (Real.log (L : ℝ) + 1)
          step := fun _ _ u => Measure.dirac u
          params := id }
      loss := fun o y => if o = y then 0 else 1 }

/-- Along `indexedRecallScaleContext`, the constant-width causal softmax Attention family achieves
exact zero `classRiskCurve` identically (tending to `0` along `Filter.atTop`). -/
theorem indexedRecallScaleContext_classRisk_tendsto_zero (K : ℕ) [NeZero K]
    (valsSeq : ∀ M : ℕ, Fin (max M 1) → Fin K)
    (qSeq : ∀ M : ℕ, Fin (max M 1)) :
    Filter.Tendsto (indexedRecallScaleContext K valsSeq qSeq).classRiskCurve
      (indexedRecallScaleContext K valsSeq qSeq).limitFilter (nhds 0) := by
  have hzero : ∀ M : ℕ, (indexedRecallScaleContext K valsSeq qSeq).classRiskCurve M = 0 := by
    intro M
    let L := max M 1
    have hL : 1 ≤ L := le_max_right M 1
    have hβ_nn : 0 ≤ Real.log (L : ℝ) + 1 := by
      have hlog : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast hL)
      linarith
    have hacc := (indexedAttn_retrieval_and_zero_error hL (Real.log (L : ℝ) + 1) hβ_nn
      (valsSeq M) (qSeq M)).2 (by linarith)
    refine le_antisymm ?_ zero_le
    let _ : MeasurableSpace ((indexedRecallScaleContext K valsSeq qSeq).stateSpace M) :=
      (indexedRecallScaleContext K valsSeq qSeq).instMeasState M
    calc (indexedRecallScaleContext K valsSeq qSeq).classRiskCurve M
        ≤ ennRisk ((indexedRecallScaleContext K valsSeq qSeq).setting M) (Real.log (L : ℝ) + 1) :=
          ennClassRisk_le_ennRisk _ _
      _ = 0 := by
          unfold ennRisk Assumptions.Setting.law Assumptions.dataLaw indexedRecallScaleContext
          dsimp only
          rw [Measure.lintegral_compProd (measurable_of_countable _)]
          simp only [Assumptions.Setting.pointLoss, Kernel.deterministic_apply,
            lintegral_dirac' _ (measurable_of_countable _), hacc, ↓reduceIte, ENNReal.ofReal_zero]
  rw [show (indexedRecallScaleContext K valsSeq qSeq).classRiskCurve = fun _ => 0 from funext hzero]
  exact tendsto_const_nhds

/-! ### Concrete Non-Vacuous Witness (`K = 8, M = 8`) -/

/-- Concrete valid `AssociativeRecallPrompt 8 8` (length `17`) witnessing non-vacuity of the
task family (`keys = id`, `vals r = 7 - r`, `queryIdx = 3`, target `4`). -/
def witnessPrompt8 : AssociativeRecallPrompt 8 8 where
  keys := id
  vals := fun r => ⟨7 - r.val, by omega⟩
  queryIdx := ⟨3, by omega⟩
  keys_injective := Function.injective_id

/-- **Concrete Non-Vacuous Witness (`K = 8, M = 8`):**
With `β₁ = 5` and `β₂ = 6`, our 2-layer causal softmax Attention `inductionHeadAttn 8 5 6` has:
1. Width `d = 20` and `1202` parameters (`twoLayerAttnCost`).
2. Strictly positive Layer-2 margin `Δ ≥ 1 / 2`, quantitative retrieval error `≤ 16 * exp (-3) < 1`,
   and **EXACT ZERO 0-1 CLASSIFICATION ERROR** on ALL `AssociativeRecallPrompt 8 8` (evaluated
   concretely on `witnessPrompt8`, recovering target token `4`).
3. Meanwhile, EVERY solving finite-state causal SSM requires `16777216 ≤ Fintype.card S` (`8^8`),
   EVERY solving exact indicator-logit `LinearReadoutSSM` requires `56 ≤ d_s` (`56 > 20`), and
   EVERY solving 0-1 argmax `LinearReadoutSSM` requires `8 ≤ d_s`! -/
theorem associative_recall_concrete_witness_8_8
    {S : Type*} [Fintype S] (mFin : CausalRecurrentModel 8 S)
    (hFin : ∀ p : AssociativeRecallPrompt 8 8,
      causalRecurrentPred mFin (arPromptSeq p.toUniqueQuery) = arTarget p.toUniqueQuery)
    {d_s d_exact : ℕ} (mArg : LinearReadoutSSM 8 d_s)
    (hArg : ∀ p : AssociativeRecallPrompt 8 8, ∀ v : Fin 8, v ≠ arTarget p.toUniqueQuery →
      linearSSMLogit mArg (arPromptSeq p.toUniqueQuery) v <
        linearSSMLogit mArg (arPromptSeq p.toUniqueQuery) (arTarget p.toUniqueQuery))
    (mEx : LinearReadoutSSM 8 d_exact) (α : ℝ) (hα : α ≠ 0)
    (hEx : ∀ p : AssociativeRecallPrompt 8 8, ∀ v : Fin 8,
      linearSSMLogit mEx (arPromptSeq p.toUniqueQuery) v =
        if v = arTarget p.toUniqueQuery then α else 0) :
    (twoLayerAttnCost (inductionHeadAttn 8 5 6)).params = (1202 : ℝ≥0∞) ∧
    (∀ p : AssociativeRecallPrompt 8 8,
      ‖attnLogits (inductionHeadAttn 8 5 6) (arPromptSeq p.toUniqueQuery) -
          oneHotVec (arTarget p.toUniqueQuery)‖ ≤ 16 * Real.exp (-3) ∧
      argmaxToken (attnLogits (inductionHeadAttn 8 5 6) (arPromptSeq p.toUniqueQuery)) =
        arTarget p.toUniqueQuery) ∧
    argmaxToken (attnLogits (inductionHeadAttn 8 5 6) (arPromptSeq witnessPrompt8.toUniqueQuery)) =
      ⟨4, by omega⟩ ∧
    16777216 ≤ Fintype.card S ∧
    8 ≤ d_s ∧
    56 ≤ d_exact := by
  have he_gt : (2.7 : ℝ) < Real.exp 1 := by
    have h := Real.exp_one_gt_d9
    linarith
  have hlog64 : Real.log (8 * ((8 : ℕ) : ℝ)) ≤ 5 := by
    have hpow : (8 * ((8 : ℕ) : ℝ)) < Real.exp 5 := by
      have h5 : (2.7 : ℝ) ^ 5 < (Real.exp 1) ^ 5 := by
        gcongr
      rw [← Real.exp_nat_mul] at h5
      norm_num at h5 ⊢
      linarith
    exact le_of_lt ((Real.log_lt_iff_lt_exp (by norm_num)).mpr hpow)
  have hΔ_half : (1 / 2 : ℝ) ≤ 1 - 2 * ((2 * (8 : ℕ) : ℝ) * Real.exp (-5)) :=
    inductionHead_margin_ge_half (M := 8) (by omega) hlog64
  have hΔ_half_num : (1 / 2 : ℝ) ≤ 1 - 32 * Real.exp (-5) := by
    have hcast : (2 : ℝ) * ((2 * (8 : ℕ) : ℝ) * Real.exp (-5)) = 32 * Real.exp (-5) := by
      push_cast; ring
    linarith [hΔ_half, hcast]
  have hΔ_pos : 0 < 1 - 2 * ((2 * (8 : ℕ) : ℝ) * Real.exp (-5)) := by
    have hcast : (2 : ℝ) * ((2 * (8 : ℕ) : ℝ) * Real.exp (-5)) = 32 * Real.exp (-5) := by
      push_cast; ring
    linarith [hΔ_half_num, hcast]
  have hlog16 : Real.log (2 * ((8 : ℕ) : ℝ)) < 3 := by
    have hpow : (2 * ((8 : ℕ) : ℝ)) < Real.exp 3 := by
      have h3 : (2.7 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := by
        gcongr
      rw [← Real.exp_nat_mul] at h3
      norm_num at h3 ⊢
      linarith
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hpow
  have hβ₂_gt :
      Real.log (2 * ((8 : ℕ) : ℝ)) / (1 - 2 * ((2 * (8 : ℕ) : ℝ) * Real.exp (-5))) < (6 : ℝ) := by
    have hlog16_nn : 0 ≤ Real.log (2 * ((8 : ℕ) : ℝ)) := Real.log_nonneg (by norm_num)
    have hle : Real.log (2 * ((8 : ℕ) : ℝ)) /
        (1 - 2 * ((2 * (8 : ℕ) : ℝ) * Real.exp (-5))) ≤ Real.log (2 * ((8 : ℕ) : ℝ)) / (1 / 2) :=
      div_le_div_of_nonneg_left hlog16_nn (by norm_num) hΔ_half
    have hdiv : Real.log (2 * ((8 : ℕ) : ℝ)) / (1 / 2) = 2 * Real.log (2 * ((8 : ℕ) : ℝ)) := by ring
    calc Real.log (2 * ((8 : ℕ) : ℝ)) / (1 - 2 * ((2 * (8 : ℕ) : ℝ) * Real.exp (-5)))
        ≤ Real.log (2 * ((8 : ℕ) : ℝ)) / (1 / 2) := hle
      _ = 2 * Real.log (2 * ((8 : ℕ) : ℝ)) := hdiv
      _ < 6 := by linarith [hlog16]
  have hall : ∀ p : AssociativeRecallPrompt 8 8,
      ‖attnLogits (inductionHeadAttn 8 5 6) (arPromptSeq p.toUniqueQuery) -
          oneHotVec (arTarget p.toUniqueQuery)‖ ≤ 16 * Real.exp (-3) ∧
      argmaxToken (attnLogits (inductionHeadAttn 8 5 6) (arPromptSeq p.toUniqueQuery)) =
        arTarget p.toUniqueQuery := by
    intro p
    have herr := inductionHead_retrieval_error_bound (K := 8) (M := 8) 5 6
      (by norm_num) (by norm_num) p.toUniqueQuery
    have hmono : (2 * (8 : ℕ) : ℝ) * Real.exp (-6 * (1 - 2 * ((2 * (8 : ℕ) : ℝ) * Real.exp (-5)))) ≤
        16 * Real.exp (-3) := by
      have hcast : (2 : ℝ) * ((2 * (8 : ℕ) : ℝ) * Real.exp (-5)) = 32 * Real.exp (-5) := by
        push_cast; ring
      have hexp_le : Real.exp (-6 * (1 - 2 * ((2 * (8 : ℕ) : ℝ) * Real.exp (-5)))) ≤ Real.exp (-3) :=
        Real.exp_le_exp.mpr (by linarith [hΔ_half_num, hcast])
      have h16 : (2 * (8 : ℕ) : ℝ) = 16 := by norm_num
      calc (2 * (8 : ℕ) : ℝ) * Real.exp (-6 * (1 - 2 * ((2 * (8 : ℕ) : ℝ) * Real.exp (-5))))
          = 16 * Real.exp (-6 * (1 - 2 * ((2 * (8 : ℕ) : ℝ) * Real.exp (-5)))) := by rw [h16]
        _ ≤ 16 * Real.exp (-3) := mul_le_mul_of_nonneg_left hexp_le (by norm_num)
    have hcls := (inductionHead_zero_classification_error (K := 8) (M := 8) (by omega)
      5 6 (by norm_num) hΔ_pos hβ₂_gt p.toUniqueQuery).2
    exact ⟨herr.trans hmono, hcls⟩
  have hparams : (twoLayerAttnCost (inductionHeadAttn 8 5 6)).params = (1202 : ℝ≥0∞) := by
    rw [inductionHeadAttn_params_independent_of_M]
    norm_num
  have hwit : argmaxToken (attnLogits (inductionHeadAttn 8 5 6)
      (arPromptSeq witnessPrompt8.toUniqueQuery)) = ⟨4, by omega⟩ := by
    rw [(hall witnessPrompt8).2]
    rfl
  have hS : 16777216 ≤ Fintype.card S := by
    have h := (finiteState_ssm_card_lower_bound (K := 8) (M := 8) (le_refl 8) mFin hFin).1
    norm_num at h
    exact h
  have hds : 8 ≤ d_s :=
    linearReadout_ssm_argmax_dim_lower_bound (K := 8) (M := 8) (by omega) (le_refl 8) mArg hArg
  have hdex : 56 ≤ d_exact := by
    have h := linearReadout_ssm_exact_dim_lower_bound (K := 8) (M := 8) (by omega) (le_refl 8)
      mEx α hα hEx
    norm_num at h
    exact h
  exact ⟨hparams, hall, hwit, hS, hds, hdex⟩

end AsymptoticSeparation

end OpenTheory.Generative.SequenceArchSeparation
