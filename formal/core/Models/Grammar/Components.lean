import Models.Grammar.Features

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
  which is GLU for the sigmoid and ReGLU, GeGLU, SwiGLU for ReLU, GELU, SiLU. -/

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

theorem HeadsEq.headsLE {H : ℕ} {t : Arch ps ins outs} (h : t.HeadsEq H) : t.HeadsLE H := h.2.1

theorem HeadsEq.usesAttention {H : ℕ} {t : Arch ps ins outs} (h : t.HeadsEq H) :
    t.UsesAttention := h.1

theorem CausalAttention.usesAttention {t : Arch ps ins outs} (h : t.CausalAttention) :
    t.UsesAttention := h.1

theorem ActivationsAre.usesActivation {k : Activation.Kind} {t : Arch ps ins outs}
    (h : t.ActivationsAre k) : t.UsesActivation k := h.1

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

end Zoo

end OpenTheory.Grammar
