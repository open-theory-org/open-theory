import Models.Grammar.Features
import Models.Grammar.Zoo2

/-! # Components of a grammar term: attention heads, masks, activations, MLP shapes

Properties read off the atoms of a term at its live subterms (`Arch.Live`), like the features of
`Models/Grammar/Features.lean`. A "for every live atom" property is the negation of "some live
atom violates it", so a branch whose outputs are all discarded never counts.

* `HeadsLE H`: every live attention atom has at most `H` heads. `HeadsGE H`: every live attention
  atom has at least `H` heads. `HeadsEq H`: the term uses attention and both hold.
* `CausalAttention`: the term uses attention and every live self-attention atom carries
  TorchLean's causal mask `Spec.causalMask` (each position attends to itself and the past).
* `UsesActivation k`: some live activation atom is `k`. `ActivationsAre k`: the term uses `k` and
  every live activation atom is `k` (a ReLU network, a GELU network).

Two feed-forward terms extend the zoo:

* `Zoo.deepMlp k d hs o`: `Linear → k → … → Linear` with hidden widths `hs` (any depth); with
  ReLU and one hidden layer it is the two-layer MLP `Zoo.mlp` (`deepMlp_relu_single`).
* `Zoo.gatedMlp k d h o`: the gated feed-forward block `x ↦ W₂ (k(W₁ x + b₁) ⊙ (V x + c)) + b₂`,
  which is GLU for the sigmoid and ReGLU, GeGLU, SwiGLU for ReLU, GELU, SiLU.

The last section places the zoo on these components: every Transformer layer and stack has
exactly `H` heads, the encoder with TorchLean's causal mask is causal (a decoder-only language
model), the encoder and the MLPs are ReLU networks, the deep and gated MLPs use exactly their
activation, the Elman RNN is a tanh network and the GRU and LSTM use only sigmoid and tanh.
Negative facts go through `AnySub` (`not_live_of_not_anySub`, `anySub_stack`); positive ones
follow the needed wires to one live atom (`liveAny_stack`). -/

open Spec TorchLean NN.GraphSpec

namespace OpenTheory.Grammar

namespace Atom

/-- The number of heads of an attention atom (`none` for every other atom). -/
def heads : {ps ins outs : List Shape} → Atom ps ins outs → Option ℕ
  | _, _, _, .selfAttention _ _ H _ _ _ => some H
  | _, _, _, .crossAttention _ _ _ _ H _ _ => some H
  | _, _, _, _ => none

/-- A self-attention atom whose mask is not TorchLean's causal mask. -/
def NonCausal : {ps ins outs : List Shape} → Atom ps ins outs → Prop
  | _, _, _, .selfAttention n _ _ _ _ mask => mask ≠ some (causalMask n)
  | _, _, _, _ => False

/-- The kind of an activation atom (`none` for every other atom). -/
def activation : {ps ins outs : List Shape} → Atom ps ins outs → Option Activation.Kind
  | _, _, _, .act k _ => some k
  | _, _, _, _ => none

end Atom

namespace Arch

/-! ## Node predicates -/

/-- The node is an attention atom with more than `H` heads. -/
def MoreHeadsThan (H : ℕ) : {ps ins outs : List Shape} → Arch ps ins outs → Prop
  | _, _, _, .atom a => ∃ h, a.heads = some h ∧ H < h
  | _, _, _, _ => False

/-- The node is an attention atom with fewer than `H` heads. -/
def FewerHeadsThan (H : ℕ) : {ps ins outs : List Shape} → Arch ps ins outs → Prop
  | _, _, _, .atom a => ∃ h, a.heads = some h ∧ h < H
  | _, _, _, _ => False

/-- The node is a self-attention atom without the causal mask. -/
def IsNonCausalNode : {ps ins outs : List Shape} → Arch ps ins outs → Prop
  | _, _, _, .atom a => a.NonCausal
  | _, _, _, _ => False

/-- The node is an activation atom of kind `k`. -/
def IsActivationNode (k : Activation.Kind) : {ps ins outs : List Shape} → Arch ps ins outs → Prop
  | _, _, _, .atom a => a.activation = some k
  | _, _, _, _ => False

/-- The node is an activation atom of a kind other than `k`. -/
def IsOtherActivationNode (k : Activation.Kind) :
    {ps ins outs : List Shape} → Arch ps ins outs → Prop
  | _, _, _, .atom a => ∃ k', a.activation = some k' ∧ k' ≠ k
  | _, _, _, _ => False

/-- The node is an activation atom whose kind is not in `ks`. -/
def IsActivationOutsideNode (ks : List Activation.Kind) :
    {ps ins outs : List Shape} → Arch ps ins outs → Prop
  | _, _, _, .atom a => ∃ k, a.activation = some k ∧ k ∉ ks
  | _, _, _, _ => False

/-! ## Term properties -/

variable {ps ins outs : List Shape}

/-- Every live attention atom of `t` has at most `H` heads (vacuous without attention). -/
def HeadsLE (H : ℕ) (t : Arch ps ins outs) : Prop := ¬ t.Live (MoreHeadsThan H)

/-- Every live attention atom of `t` has at least `H` heads (vacuous without attention). -/
def HeadsGE (H : ℕ) (t : Arch ps ins outs) : Prop := ¬ t.Live (FewerHeadsThan H)

/-- `t` uses attention, and every live attention atom has exactly `H` heads. -/
def HeadsEq (H : ℕ) (t : Arch ps ins outs) : Prop := t.UsesAttention ∧ t.HeadsLE H ∧ t.HeadsGE H

/-- `t` uses attention, and every live self-attention atom carries the causal mask. -/
def CausalAttention (t : Arch ps ins outs) : Prop := t.UsesAttention ∧ ¬ t.Live IsNonCausalNode

/-- Some live activation atom of `t` is `k`. -/
def UsesActivation (k : Activation.Kind) (t : Arch ps ins outs) : Prop :=
  t.Live (IsActivationNode k)

/-- `t` uses the activation `k`, and every live activation atom of `t` is `k`. -/
def ActivationsAre (k : Activation.Kind) (t : Arch ps ins outs) : Prop :=
  t.UsesActivation k ∧ ¬ t.Live (IsOtherActivationNode k)

/-- Every live activation atom of `t` is one of `ks` (a GRU or an LSTM: sigmoid and tanh). -/
def ActivationsIn (ks : List Activation.Kind) (t : Arch ps ins outs) : Prop :=
  ¬ t.Live (IsActivationOutsideNode ks)

theorem HeadsEq.headsLE {H : ℕ} {t : Arch ps ins outs} (h : t.HeadsEq H) : t.HeadsLE H := h.2.1

theorem HeadsEq.usesAttention {H : ℕ} {t : Arch ps ins outs} (h : t.HeadsEq H) :
    t.UsesAttention := h.1

theorem CausalAttention.usesAttention {t : Arch ps ins outs} (h : t.CausalAttention) :
    t.UsesAttention := h.1

theorem ActivationsAre.usesActivation {k : Activation.Kind} {t : Arch ps ins outs}
    (h : t.ActivationsAre k) : t.UsesActivation k := h.1


/-! ## Every live atom: from live subterms to all subterms

A negative fact "no live atom of `t` violates the property" follows from "no subterm of `t`
violates it", which is read off the term structurally (`AnySub`), without computing which wires
are needed. -/

/-- Some subterm of `t` (live or not, possibly `t` itself) satisfies `P`. -/
def AnySub (P : ∀ {ps ins outs : List Shape}, Arch ps ins outs → Prop) :
    {ps ins outs : List Shape} → Arch ps ins outs → Prop
  | _, _, _, .seq f g => P (.seq f g) ∨ AnySub P f ∨ AnySub P g
  | _, _, _, .par f g => P (.par f g) ∨ AnySub P f ∨ AnySub P g
  | _, _, _, .reparam r f => P (.reparam r f) ∨ AnySub P f
  | _, _, _, .scan T cell => P (.scan T cell) ∨ AnySub P cell
  | _, _, _, t => P t

/-- A live subterm is a subterm. -/
theorem anySub_of_liveAny (P : ∀ {ps ins outs : List Shape}, Arch ps ins outs → Prop) :
    ∀ {ps ins outs : List Shape} (t : Arch ps ins outs) (N : List Bool),
      t.LiveAny P N → t.AnySub P
  | _, _, _, .atom _, _, h => h.2
  | _, _, _, .id _, _, h => h.2
  | _, _, _, .copy _, _, h => h.2
  | _, _, _, .drop _, _, h => h.2
  | _, _, _, .swap _ _, _, h => h.2
  | _, _, _, .seq f g, _, h => by
    rcases h with ⟨-, h⟩ | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (anySub_of_liveAny P f _ h))
    · exact Or.inr (Or.inr (anySub_of_liveAny P g _ h))
  | _, _, _, .par f g, _, h => by
    rcases h with ⟨-, h⟩ | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (anySub_of_liveAny P f _ h))
    · exact Or.inr (Or.inr (anySub_of_liveAny P g _ h))
  | _, _, _, .reparam _ f, _, h => by
    rcases h with ⟨-, h⟩ | h
    · exact Or.inl h
    · exact Or.inr (anySub_of_liveAny P f _ h)
  | _, _, _, .scan _ cell, _, h => by
    rcases h with ⟨-, h | ⟨-, h⟩⟩
    · exact Or.inl h
    · exact Or.inr (anySub_of_liveAny P cell _ h)

/-- No subterm satisfies `P`, so no live subterm does. -/
theorem not_live_of_not_anySub {P : ∀ {ps ins outs : List Shape}, Arch ps ins outs → Prop}
    {t : Arch ps ins outs} (h : ¬ t.AnySub P) : ¬ t.Live P :=
  fun h' => h (anySub_of_liveAny P t _ h')

/-- `P` holds only at atoms. -/
def AtomOnly (P : ∀ {ps ins outs : List Shape}, Arch ps ins outs → Prop) : Prop :=
  ∀ {ps ins outs : List Shape} (t : Arch ps ins outs), P t → ∃ a, t.head = .atom a

theorem atomOnly_moreHeadsThan (H : ℕ) : AtomOnly (MoreHeadsThan H) := by
  intro _ _ _ t h; cases t <;> first | exact ⟨_, rfl⟩ | exact h.elim

theorem atomOnly_fewerHeadsThan (H : ℕ) : AtomOnly (FewerHeadsThan H) := by
  intro _ _ _ t h; cases t <;> first | exact ⟨_, rfl⟩ | exact h.elim

theorem atomOnly_isNonCausalNode : AtomOnly IsNonCausalNode := by
  intro _ _ _ t h; cases t <;> first | exact ⟨_, rfl⟩ | exact h.elim

theorem atomOnly_isActivationNode (k : Activation.Kind) : AtomOnly (IsActivationNode k) := by
  intro _ _ _ t h; cases t <;> first | exact ⟨_, rfl⟩ | exact h.elim

theorem atomOnly_isOtherActivationNode (k : Activation.Kind) :
    AtomOnly (IsOtherActivationNode k) := by
  intro _ _ _ t h; cases t <;> first | exact ⟨_, rfl⟩ | exact h.elim

/-- A stack of copies of `f` has a subterm in `P` only if `f` has one. -/
theorem anySub_stack {P : ∀ {ps ins outs : List Shape}, Arch ps ins outs → Prop} (hP : AtomOnly P)
    {qs a : List Shape} (f : Arch qs a a) : ∀ k, (stack f k).AnySub P → f.AnySub P
  | 0, h => by obtain ⟨_, h⟩ := hP _ h; exact absurd h (by simp [stack, head])
  | k + 1, h => by
    rcases h with h | h | h
    · obtain ⟨_, h⟩ := hP _ h; exact absurd h (by simp [head])
    · exact h
    · exact anySub_stack hP f k h

/-- A live subterm satisfying `P` satisfies every weaker `Q`. -/
theorem liveAny_mono {P Q : ∀ {ps ins outs : List Shape}, Arch ps ins outs → Prop}
    (hPQ : ∀ {ps ins outs : List Shape} (t : Arch ps ins outs), P t → Q t) :
    ∀ {ps ins outs : List Shape} (t : Arch ps ins outs) (N : List Bool),
      t.LiveAny P N → t.LiveAny Q N
  | _, _, _, .atom _, _, h => ⟨h.1, hPQ _ h.2⟩
  | _, _, _, .id _, _, h => ⟨h.1, hPQ _ h.2⟩
  | _, _, _, .copy _, _, h => ⟨h.1, hPQ _ h.2⟩
  | _, _, _, .drop _, _, h => ⟨h.1, hPQ _ h.2⟩
  | _, _, _, .swap _ _, _, h => ⟨h.1, hPQ _ h.2⟩
  | _, _, _, .seq f g, _, h => by
    rcases h with ⟨hN, h⟩ | h | h
    · exact Or.inl ⟨hN, hPQ _ h⟩
    · exact Or.inr (Or.inl (liveAny_mono hPQ f _ h))
    · exact Or.inr (Or.inr (liveAny_mono hPQ g _ h))
  | _, _, _, .par f g, _, h => by
    rcases h with ⟨hN, h⟩ | h | h
    · exact Or.inl ⟨hN, hPQ _ h⟩
    · exact Or.inr (Or.inl (liveAny_mono hPQ f _ h))
    · exact Or.inr (Or.inr (liveAny_mono hPQ g _ h))
  | _, _, _, .reparam _ f, _, h => by
    rcases h with ⟨hN, h⟩ | h
    · exact Or.inl ⟨hN, hPQ _ h⟩
    · exact Or.inr (liveAny_mono hPQ f _ h)
  | _, _, _, .scan _ cell, _, h => by
    rcases h with ⟨hN, h | ⟨hT, h⟩⟩
    · exact ⟨hN, Or.inl (hPQ _ h)⟩
    · exact ⟨hN, Or.inr ⟨hT, liveAny_mono hPQ cell _ h⟩⟩

theorem atomOnly_isActivationOutsideNode (ks : List Activation.Kind) :
    AtomOnly (IsActivationOutsideNode ks) := by
  intro _ _ _ t h; cases t <;> first | exact ⟨_, rfl⟩ | exact h.elim

/-- A term whose only activation is `k` has its activations in `[k]`. -/
theorem ActivationsAre.activationsIn {k : Activation.Kind} {t : Arch ps ins outs}
    (h : t.ActivationsAre k) : t.ActivationsIn [k] := by
  refine fun h' => h.2 (liveAny_mono (fun v hv => ?_) t _ h')
  cases v <;> first | exact hv.elim | skip
  obtain ⟨k', hk', hn⟩ := hv
  exact ⟨k', hk', by simpa using hn⟩

section AtomOnly

variable {P : ∀ {ps ins outs : List Shape}, Arch ps ins outs → Prop} (hP : AtomOnly P)
include hP

theorem anySub_seq_iff {ps₁ ps₂ a b c : List Shape} (f : Arch ps₁ a b) (g : Arch ps₂ b c) :
    (seq f g).AnySub P ↔ f.AnySub P ∨ g.AnySub P := by
  constructor
  · rintro (h | h | h)
    · obtain ⟨_, h⟩ := hP _ h; simp [head] at h
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

theorem anySub_par_iff {ps₁ ps₂ a b c d : List Shape} (f : Arch ps₁ a b) (g : Arch ps₂ c d) :
    (par f g).AnySub P ↔ f.AnySub P ∨ g.AnySub P := by
  constructor
  · rintro (h | h | h)
    · obtain ⟨_, h⟩ := hP _ h; simp [head] at h
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

theorem anySub_reparam_iff {ps qs a b : List Shape} (r : ParamMap ps qs) (f : Arch qs a b) :
    (reparam r f).AnySub P ↔ f.AnySub P := by
  constructor
  · rintro (h | h)
    · obtain ⟨_, h⟩ := hP _ h; simp [head] at h
    · exact h
  · exact fun h => Or.inr h

theorem not_anySub_id (ws : List Shape) : ¬ (Arch.id ws).AnySub P := fun h => by
  obtain ⟨_, h⟩ := hP _ h; simp [head] at h

theorem not_anySub_drop (ws : List Shape) : ¬ (drop ws).AnySub P := fun h => by
  obtain ⟨_, h⟩ := hP _ h; simp [head] at h

theorem not_anySub_swap (a b : List Shape) : ¬ (swap a b).AnySub P := fun h => by
  obtain ⟨_, h⟩ := hP _ h; simp [head] at h

end AtomOnly

/-- A live subterm of `f` is a live subterm of every nonempty stack of copies of `f` (the last
copy receives the needed outputs). -/
theorem liveAny_stack {P : ∀ {ps ins outs : List Shape}, Arch ps ins outs → Prop}
    {qs a : List Shape} (f : Arch qs a a) (N : List Bool) (h : f.LiveAny P N) :
    ∀ k, (stack f (k + 1)).LiveAny P N
  | 0 => Or.inr (Or.inl h)
  | k + 1 => Or.inr (Or.inr (liveAny_stack f N h k))

end Arch

namespace Zoo

open Arch Ops

/-! ## MLP of any depth -/

/-- The parameter shapes of `deepMlp`: a weight `[out, in]` and a bias `[out]` per linear layer,
in the order of the term. -/
def deepMlpParams : ℕ → List ℕ → ℕ → List Shape
  | d, [], o => [[o, d], [o]]
  | d, h :: hs, o => [[h, d], [h]] ++ ([] ++ deepMlpParams h hs o)

/-- The MLP `Linear(d, h₁) → k → Linear(h₁, h₂) → k → … → Linear(hₗ, o)` with hidden widths
`hs = [h₁, …, hₗ]` and activation `k` (no hidden layer: one linear map). -/
def deepMlp (k : Activation.Kind) : (d : ℕ) → (hs : List ℕ) → (o : ℕ) →
    Arch (deepMlpParams d hs o) [[d]] [[o]]
  | d, [], o => linear d o
  | d, h :: hs, o => seq (linear d h) (seq (act k [h]) (deepMlp k h hs o))

/-- With ReLU and one hidden layer, the deep MLP is the two-layer MLP of the zoo. -/
theorem deepMlp_relu_single (d m o : ℕ) : deepMlp .relu d [m] o = mlp d m o := rfl

/-! ## Gated feed-forward block -/

/-- The parameter shapes of `gatedMlp`: `W₁, b₁` (gate), `V, c` (value), `W₂, b₂` (output). -/
abbrev gatedMlpParams (d h o : ℕ) : List Shape :=
  [[h, d], [h], [h, d], [h], [o, h], [o]]

/-- The gated feed-forward block `x ↦ W₂ (k(W₁ x + b₁) ⊙ (V x + c)) + b₂`: GLU for the sigmoid,
ReGLU, GeGLU and SwiGLU for ReLU, GELU and SiLU. -/
def gatedMlp (k : Activation.Kind) (d h o : ℕ) : Arch (gatedMlpParams d h o) [[d]] [[o]] :=
  seq (seq (copy [[d]]) (par (seq (linear d h) (act k [h])) (linear d h)))
    (seq (mul [h]) (linear h o))


/-! ## The zoo on these components -/

section Facts

variable {n H d f : ℕ} (h₁ : n > 0) (h₂ : d > 0) (ε : ScalarConst)

/-! ### Transformer encoder layer and stack -/

theorem encoderLayer_not_anySub_moreHeads (mask : Option (Tensor Bool [n, n])) :
    ¬ (encoderLayer n H d f h₁ h₂ mask ε).AnySub (MoreHeadsThan H) := by
  simp [AnySub, encoderLayer, Arch.residual, Arch.post, Arch.fork, Ops.selfAttention, Ops.layerNorm,
    feedForward, rowAffine, Ops.matMulRight, Ops.act, Ops.add, Ops.param, MoreHeadsThan, Atom.heads]

theorem encoderLayer_not_anySub_fewerHeads (mask : Option (Tensor Bool [n, n])) :
    ¬ (encoderLayer n H d f h₁ h₂ mask ε).AnySub (FewerHeadsThan H) := by
  simp [AnySub, encoderLayer, Arch.residual, Arch.post, Arch.fork, Ops.selfAttention, Ops.layerNorm,
    feedForward, rowAffine, Ops.matMulRight, Ops.act, Ops.add, Ops.param, FewerHeadsThan, Atom.heads]

theorem encoderLayer_not_anySub_nonCausal :
    ¬ (encoderLayer n H d f h₁ h₂ (some (causalMask n)) ε).AnySub IsNonCausalNode := by
  simp [AnySub, encoderLayer, Arch.residual, Arch.post, Arch.fork, Ops.selfAttention, Ops.layerNorm,
    feedForward, rowAffine, Ops.matMulRight, Ops.act, Ops.add, Ops.param, IsNonCausalNode,
    Atom.NonCausal]

theorem encoderLayer_not_anySub_otherActivation (mask : Option (Tensor Bool [n, n])) :
    ¬ (encoderLayer n H d f h₁ h₂ mask ε).AnySub (IsOtherActivationNode .relu) := by
  simp [AnySub, encoderLayer, Arch.residual, Arch.post, Arch.fork, Ops.selfAttention, Ops.layerNorm,
    feedForward, rowAffine, Ops.matMulRight, Ops.act, Ops.add, Ops.param, IsOtherActivationNode,
    Atom.activation]

/-- The feed-forward block of an encoder layer is live and uses ReLU. -/
theorem encoderLayer_usesActivation_relu (mask : Option (Tensor Bool [n, n])) :
    (encoderLayer n H d f h₁ h₂ mask ε).UsesActivation .relu := by
  simp [UsesActivation, Live, LiveAny, encoderLayer, Arch.residual, Arch.post, Arch.fork,
    Ops.selfAttention, Ops.layerNorm, feedForward, rowAffine, Ops.matMulRight, Ops.act, Ops.add,
    Ops.param, needIn, IsActivationNode, Atom.activation]

/-- An encoder layer has exactly `H` heads. -/
theorem encoderLayer_headsEq (mask : Option (Tensor Bool [n, n])) :
    (encoderLayer n H d f h₁ h₂ mask ε).HeadsEq H :=
  ⟨encoderLayer_usesAttention n H d f h₁ h₂ mask ε,
    not_live_of_not_anySub (encoderLayer_not_anySub_moreHeads h₁ h₂ ε mask),
    not_live_of_not_anySub (encoderLayer_not_anySub_fewerHeads h₁ h₂ ε mask)⟩

/-- A stack of `L > 0` encoder layers has exactly `H` heads. -/
theorem encoder_headsEq {L : ℕ} (hL : 0 < L) (mask : Option (Tensor Bool [n, n])) :
    (encoder L n H d f h₁ h₂ mask ε).HeadsEq H := by
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
  exact ⟨liveAny_stack _ _ (encoderLayer_usesAttention n H d f h₁ h₂ mask ε) k,
    not_live_of_not_anySub fun h => encoderLayer_not_anySub_moreHeads h₁ h₂ ε mask
      (anySub_stack (atomOnly_moreHeadsThan H) _ _ h),
    not_live_of_not_anySub fun h => encoderLayer_not_anySub_fewerHeads h₁ h₂ ε mask
      (anySub_stack (atomOnly_fewerHeadsThan H) _ _ h)⟩

/-- With TorchLean's causal mask, a stack of `L > 0` encoder layers is causal: the decoder-only
Transformer of language models. -/
theorem encoder_causalAttention {L : ℕ} (hL : 0 < L) :
    (encoder L n H d f h₁ h₂ (some (causalMask n)) ε).CausalAttention := by
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
  exact ⟨liveAny_stack _ _ (encoderLayer_usesAttention n H d f h₁ h₂ _ ε) k,
    not_live_of_not_anySub fun h => encoderLayer_not_anySub_nonCausal h₁ h₂ ε
      (anySub_stack atomOnly_isNonCausalNode _ _ h)⟩

/-- A stack of `L > 0` encoder layers is a ReLU network (attention is one atom; the feed-forward
blocks use ReLU). -/
theorem encoder_activationsAre_relu {L : ℕ} (hL : 0 < L) (mask : Option (Tensor Bool [n, n])) :
    (encoder L n H d f h₁ h₂ mask ε).ActivationsAre .relu := by
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
  exact ⟨liveAny_stack _ _ (encoderLayer_usesActivation_relu h₁ h₂ ε mask) k,
    not_live_of_not_anySub fun h => encoderLayer_not_anySub_otherActivation h₁ h₂ ε mask
      (anySub_stack (atomOnly_isOtherActivationNode _) _ _ h)⟩

/-! ### Transformer encoder–decoder -/

theorem decoderLayerCarry_not_anySub_moreHeads (tm mm : Option (Tensor Bool [n, n])) :
    ¬ (decoderLayerCarry n H d f h₁ h₂ tm mm ε).AnySub (MoreHeadsThan H) := by
  simp [AnySub, decoderLayerCarry, decoderLayer, decoderSelfStage, decoderCrossRes, parIdRight,
    Arch.residual, Arch.residualCtx, Arch.post, Arch.fork, Arch.first, Ops.selfAttention,
    Ops.crossAttention, Ops.layerNorm, feedForward, rowAffine, Ops.matMulRight, Ops.act, Ops.add,
    Ops.param, MoreHeadsThan, Atom.heads]

theorem decoderLayerCarry_not_anySub_fewerHeads (tm mm : Option (Tensor Bool [n, n])) :
    ¬ (decoderLayerCarry n H d f h₁ h₂ tm mm ε).AnySub (FewerHeadsThan H) := by
  simp [AnySub, decoderLayerCarry, decoderLayer, decoderSelfStage, decoderCrossRes, parIdRight,
    Arch.residual, Arch.residualCtx, Arch.post, Arch.fork, Arch.first, Ops.selfAttention,
    Ops.crossAttention, Ops.layerNorm, feedForward, rowAffine, Ops.matMulRight, Ops.act, Ops.add,
    Ops.param, FewerHeadsThan, Atom.heads]

/-- The self-attention of a decoder layer is live when its target output is needed. -/
theorem decoderLayerCarry_liveAny_attention (tm mm : Option (Tensor Bool [n, n])) :
    (decoderLayerCarry n H d f h₁ h₂ tm mm ε).LiveAny IsAttentionNode [true, false] := by
  simp [LiveAny, decoderLayerCarry, decoderLayer, decoderSelfStage, decoderCrossRes, parIdRight,
    Arch.residual, Arch.residualCtx, Arch.post, Arch.fork, Arch.first, Ops.selfAttention,
    Ops.crossAttention, Ops.layerNorm, feedForward, rowAffine, Ops.matMulRight, Ops.act, Ops.add,
    Ops.param, needIn, IsAttentionNode, head, Atom.tag]

/-- No subterm of the encoder–decoder satisfies an atom predicate that neither of its layers
nor its GraphSpec projections satisfy. -/
theorem transformer_not_anySub {P : ∀ {ps ins outs : List Shape}, Arch ps ins outs → Prop}
    (hP : AtomOnly P) (L : ℕ) (tm mm : Option (Tensor Bool [n, n]))
    (henc : ¬ (encoderLayer n H d f h₁ h₂ none ε).AnySub P)
    (hdec : ¬ (decoderLayerCarry n H d f h₁ h₂ tm mm ε).AnySub P)
    (hproj : ¬ (Ops.matMulRight n d d).AnySub P) :
    ¬ (transformer L n H d f h₁ h₂ tm mm ε).AnySub P := by
  intro h
  simp only [transformer, decoder, encoder, Arch.post, anySub_seq_iff hP, anySub_par_iff hP,
    anySub_reparam_iff hP] at h
  rcases h with ((h | h) | h) | h | (h | h | h) | h
  · exact hproj h
  · exact henc (anySub_stack hP _ _ h)
  · exact hproj h
  · exact not_anySub_swap hP _ _ h
  · exact hdec (anySub_stack hP _ _ h)
  · exact not_anySub_id hP _ h
  · exact not_anySub_drop hP _ h
  · exact hproj h

theorem matMulRight_not_anySub_moreHeads (H : ℕ) : ¬ (Ops.matMulRight n d d).AnySub (MoreHeadsThan H) := by
  simp [AnySub, Ops.matMulRight, Ops.param, MoreHeadsThan, Atom.heads]

theorem matMulRight_not_anySub_fewerHeads (H : ℕ) : ¬ (Ops.matMulRight n d d).AnySub (FewerHeadsThan H) := by
  simp [AnySub, Ops.matMulRight, Ops.param, FewerHeadsThan, Atom.heads]

/-- The encoder–decoder over `L > 0` layers uses attention: the self-attention of the last decoder
layer is live. -/
theorem transformer_usesAttention {L : ℕ} (hL : 0 < L) (tm mm : Option (Tensor Bool [n, n])) :
    (transformer L n H d f h₁ h₂ tm mm ε).UsesAttention := by
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl
    (liveAny_stack _ _ (decoderLayerCarry_liveAny_attention h₁ h₂ ε tm mm) k)))))))))

/-- Every attention atom of the encoder–decoder (encoder and decoder self-attention,
cross-attention) has exactly `H` heads. -/
theorem transformer_headsEq {L : ℕ} (hL : 0 < L) (tm mm : Option (Tensor Bool [n, n])) :
    (transformer L n H d f h₁ h₂ tm mm ε).HeadsEq H :=
  ⟨transformer_usesAttention h₁ h₂ ε hL tm mm,
    not_live_of_not_anySub (transformer_not_anySub h₁ h₂ ε (atomOnly_moreHeadsThan H) L tm mm
      (encoderLayer_not_anySub_moreHeads h₁ h₂ ε none)
      (decoderLayerCarry_not_anySub_moreHeads h₁ h₂ ε tm mm) (matMulRight_not_anySub_moreHeads H)),
    not_live_of_not_anySub (transformer_not_anySub h₁ h₂ ε (atomOnly_fewerHeadsThan H) L tm mm
      (encoderLayer_not_anySub_fewerHeads h₁ h₂ ε none)
      (decoderLayerCarry_not_anySub_fewerHeads h₁ h₂ ε tm mm) (matMulRight_not_anySub_fewerHeads H))⟩


/-! ### MLPs -/

/-- The deep MLP needs its single input wire when its output is needed. -/
theorem needIn_deepMlp (k : Activation.Kind) : ∀ (d : ℕ) (hs : List ℕ) (o : ℕ),
    needIn (deepMlp k d hs o) [true] = [true]
  | _, [], _ => rfl
  | _, h :: hs, o => by
    simp only [deepMlp, needIn, needIn_deepMlp k h hs o]; rfl

theorem deepMlp_not_anySub_otherActivation (k : Activation.Kind) :
    ∀ (d : ℕ) (hs : List ℕ) (o : ℕ), ¬ (deepMlp k d hs o).AnySub (IsOtherActivationNode k)
  | _, [], _ => by simp [deepMlp, AnySub, Ops.linear, IsOtherActivationNode, Atom.activation]
  | _, h :: hs, o => by
    have := deepMlp_not_anySub_otherActivation k h hs o
    simp [deepMlp, AnySub, Ops.linear, Ops.act, IsOtherActivationNode, Atom.activation, this]

/-- A deep MLP with at least one hidden layer uses its activation `k` and no other. -/
theorem deepMlp_activationsAre (k : Activation.Kind) (d : ℕ) {hs : List ℕ} (hne : hs ≠ [])
    (o : ℕ) : (deepMlp k d hs o).ActivationsAre k := by
  obtain ⟨h, hs, rfl⟩ := List.exists_cons_of_ne_nil hne
  refine ⟨Or.inr (Or.inr (Or.inr (Or.inl ?_))),
    not_live_of_not_anySub (deepMlp_not_anySub_otherActivation k d _ o)⟩
  rw [show List.replicate [[o]].length true = [true] from rfl, needIn_deepMlp]
  exact ⟨rfl, rfl⟩

/-- The two-layer MLP of the zoo is a ReLU network. -/
theorem mlp_activationsAre_relu (d m o : ℕ) : (mlp d m o).ActivationsAre .relu := by
  rw [← deepMlp_relu_single]
  exact deepMlp_activationsAre .relu d (List.cons_ne_nil m []) o

/-- The gated feed-forward block uses its activation `k` and no other. -/
theorem gatedMlp_activationsAre (k : Activation.Kind) (d h o : ℕ) :
    (gatedMlp k d h o).ActivationsAre k := by
  refine ⟨?_, not_live_of_not_anySub ?_⟩
  · simp [UsesActivation, Live, LiveAny, gatedMlp, Ops.linear, Ops.act, Ops.mul, needIn,
      IsActivationNode, Atom.activation]
  · simp [gatedMlp, AnySub, Ops.linear, Ops.act, Ops.mul, IsOtherActivationNode, Atom.activation]

/-! ### Recurrent networks -/

/-- The Elman RNN over `T > 0` steps is a tanh network. -/
theorem rnn_activationsAre_tanh {T : ℕ} (hT : 0 < T) (d h : ℕ) :
    (rnn T d h).ActivationsAre .tanh := by
  refine ⟨?_, not_live_of_not_anySub ?_⟩
  · simp [UsesActivation, Live, LiveAny, rnn, recurrent, emitState, rnnCell, Arch.post, Ops.linear,
      Ops.act, Ops.concatVec, needIn, IsActivationNode, Atom.activation, Nat.pos_iff_ne_zero.mp hT]
  · simp [AnySub, rnn, recurrent, emitState, rnnCell, Arch.post, Ops.linear, Ops.act,
      Ops.concatVec, IsOtherActivationNode, Atom.activation]

/-- The GRU uses only sigmoid and tanh (its gates and its candidate state). -/
theorem gru_activationsIn (T d h : ℕ) : (gru T d h).ActivationsIn [.sigmoid, .tanh] :=
  not_live_of_not_anySub (by
    simp [AnySub, gru, recurrent, emitState, gruCell, gruGates, gruReset, gruCandidate, gruMix,
      gate, oneMinus, Arch.post, Arch.fork, Ops.linear, Ops.act, Ops.mul, Ops.add, Ops.sub, Ops.one,
      Ops.concatVec, IsActivationOutsideNode, Atom.activation])

/-- The LSTM uses only sigmoid and tanh. -/
theorem lstm_activationsIn (T d h : ℕ) : (lstm T d h).ActivationsIn [.sigmoid, .tanh] :=
  not_live_of_not_anySub (by
    simp [AnySub, lstm, lstmStep, lstmCell, lstmGates, lstmCellUpdate, lstmOut, gate, Arch.post,
      Arch.fork, Ops.linear, Ops.act, Ops.mul, Ops.add, Ops.concatVec, IsActivationOutsideNode,
      Atom.activation])

end Facts

end Zoo

end OpenTheory.Grammar
