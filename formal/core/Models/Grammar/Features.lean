import Models.Grammar.Feedforward
import Models.Grammar.Transformer
import Models.Grammar.Recurrent

/-! # Syntactic features of grammar terms

Features of an architecture read off its term: a residual connection, an attention atom,
weight sharing, a recurrence. Each is "some *live* subterm has this form" (`Arch.Live`): a
branch whose outputs are all discarded does not count. They are properties of the given term,
not of the function it computes: the architecture axis pairs a term with a model through
`Assumptions.Architecture.ArchitectureIs` and never asks whether *some* term has a feature.

* `HasResidual`: a live `residual f` (`x ↦ x + f x`) or `residualCtx f` (`(x, m) ↦ x + f(x, m)`).
* `UsesAttention`: a live self- or cross-attention atom.
* `WeightTied`: a live reparameterization that reads some parameter tensor with at least one
  scalar at least twice (`tie` and `iterate` with nonempty parameters, a selection with a repeat).
* `IsRecurrent`: a live scan over `T > 0` steps whose state carries at least one scalar (a scan
  with an empty state is a map over the sequence).

The lemmas compute the features, depth and width of named models of the zoo, including the
negative facts that the MLP uses no attention and that a stateless scan is not recurrent. -/

open Spec TorchLean NN.GraphSpec

namespace OpenTheory.Grammar.Arch

/-- The node is a residual connection, with or without context wires. -/
def IsResidualNode {ps ins outs : List Shape} (v : Arch ps ins outs) : Prop :=
  (∃ (qs : List Shape) (s : Shape) (f : Arch qs [s] [s]),
    (⟨ps, ins, outs, v⟩ : Σ a b c, Arch a b c) = ⟨qs, [s], [s], residual f⟩) ∨
  (∃ (qs c : List Shape) (s : Shape) (f : Arch qs (s :: c) [s]),
    (⟨ps, ins, outs, v⟩ : Σ a b c, Arch a b c) = ⟨qs, s :: c, [s], residualCtx f⟩)

/-- The node is a self- or cross-attention atom. -/
def IsAttentionNode {ps ins outs : List Shape} (v : Arch ps ins outs) : Prop :=
  v.head = .atom .selfAttention ∨ v.head = .atom .crossAttention

/-- The node reads some parameter tensor with at least one scalar at least twice. -/
def SharesParams : {ps ins outs : List Shape} → Arch ps ins outs → Prop
  | _, _, _, .reparam r _ => r.Shares
  | _, _, _, _ => False

/-- The node is a scan over `T > 0` steps whose state carries at least one scalar. -/
def IsStatefulScan : {ps ins outs : List Shape} → Arch ps ins outs → Prop
  | _, _, _, .scan (S := S) T _ => 0 < wireSize S ∧ 0 < T
  | _, _, _, _ => False

/-- The term has a live residual connection. -/
def HasResidual {ps ins outs : List Shape} (t : Arch ps ins outs) : Prop := t.Live IsResidualNode

/-- The term has a live attention atom. -/
def UsesAttention {ps ins outs : List Shape} (t : Arch ps ins outs) : Prop :=
  t.Live IsAttentionNode

/-- The term has a live weight-sharing reparameterization. -/
def WeightTied {ps ins outs : List Shape} (t : Arch ps ins outs) : Prop := t.Live SharesParams

/-- The term has a live recurrence. -/
def IsRecurrent {ps ins outs : List Shape} (t : Arch ps ins outs) : Prop :=
  t.Live IsStatefulScan

private theorem any_single : ([true] : List Bool).any (fun b => b) = true := rfl

/-- A residual block has a residual connection. -/
theorem hasResidual_residual {ps : List Shape} {s : Shape} (f : Arch ps [s] [s]) :
    (residual f).HasResidual :=
  liveAny_self _ _ _ any_single (Or.inl ⟨ps, s, f, rfl⟩)

/-- A residual block with context has a residual connection. -/
theorem hasResidual_residualCtx {ps c : List Shape} {s : Shape} (f : Arch ps (s :: c) [s]) :
    (residualCtx f).HasResidual :=
  liveAny_self _ _ _ any_single (Or.inr ⟨ps, c, s, f, rfl⟩)

/-- A tied block with nonempty parameters and outputs is weight-tied. -/
theorem weightTied_tie {ps a b : List Shape} (f : Arch (ps ++ ps) a b)
    (hps : 0 < numParams ps) (hb : b ≠ []) : (tie f).WeightTied := by
  apply liveAny_self _ _ _ _ hps
  cases b with
  | nil => exact absurd rfl hb
  | cons _ _ => simp [List.replicate_succ]

/-- Weight-shared depth `k ≥ 2` with nonempty parameters and wires is weight-tied. -/
theorem weightTied_iterate {ps a : List Shape} (f : Arch ps a a) {k : ℕ} (hk : 2 ≤ k)
    (hps : 0 < numParams ps) (ha : a ≠ []) : (iterate f k).WeightTied := by
  apply liveAny_self _ _ _ _ ⟨hk, hps⟩
  cases a with
  | nil => exact absurd rfl ha
  | cons _ _ => simp [List.replicate_succ]

/-- Tying with no parameters is not weight tying. -/
theorem not_sharesParams_tie_nil {a b : List Shape} (f : Arch ([] ++ []) a b) :
    ¬ (tie (ps := []) f).SharesParams := by
  simp [SharesParams, tie, dupParams, ParamMap.Shares, ParamMap.numParams]

end OpenTheory.Grammar.Arch

namespace OpenTheory.Grammar.Zoo

open Arch Ops

/-- The MLP term has depth 2 (two affine layers). -/
theorem mlp_depth (d m o : ℕ) : (mlp d m o).depth = 2 := rfl

/-- The MLP term has width `max d (max m o)`. -/
theorem mlp_width (d m o : ℕ) : (mlp d m o).width = max d (max m o) := by
  simp [mlp, width, linear, act, wireSize, Shape.size, max_def]
  split_ifs <;> omega

/-- The MLP uses no attention. -/
theorem mlp_not_usesAttention (d m o : ℕ) : ¬ (mlp d m o).UsesAttention := by
  simp [UsesAttention, Live, mlp, LiveAny, IsAttentionNode, head, Atom.tag, linear, act, needIn]

/-- The MLP does not contain a self-attention atom (occurrence compares shape indices, so this
negative fact is provable). -/
theorem mlp_not_contains_selfAttention (d m o n : ℕ) (hn : n ≠ 0) (H d' hd : ℕ)
    (mask : Option (Tensor Bool [n, n])) :
    ¬ (mlp d m o).Contains (Ops.selfAttention n hn H d' hd mask) := by
  intro h
  simp only [Contains, Live, mlp, linear, act, LiveAny] at h
  rcases h with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;>
    exact absurd (head_eq_of_sigma_eq h) (by simp [head, Atom.tag, Ops.selfAttention])

/-- The residual MLP has a residual connection. -/
theorem residualMlp_hasResidual (d m : ℕ) : (residualMlp d m).HasResidual :=
  hasResidual_residual _

/-- The Transformer encoder layer has a residual connection. -/
theorem encoderLayer_hasResidual (n H d f : ℕ) (h₁ : n > 0) (h₂ : d > 0)
    (mask : Option (Tensor Bool [n, n])) (ε : ScalarConst) :
    (encoderLayer n H d f h₁ h₂ mask ε).HasResidual :=
  Or.inr (Or.inl (liveAny_self _ _ _ rfl
    (Or.inl ⟨_, _, Ops.selfAttention n (Nat.ne_of_gt h₁) H d (d / H) mask, rfl⟩)))

/-- The Transformer encoder layer uses multi-head self-attention. -/
theorem encoderLayer_usesAttention (n H d f : ℕ) (h₁ : n > 0) (h₂ : d > 0)
    (mask : Option (Tensor Bool [n, n])) (ε : ScalarConst) :
    (encoderLayer n H d f h₁ h₂ mask ε).UsesAttention :=
  Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr
    ⟨rfl, Or.inl rfl⟩))))))))

/-- The RNN over `T > 0` steps with a nonempty hidden state is recurrent. -/
theorem rnn_isRecurrent {T d h : ℕ} (hT : 0 < T) (hh : 0 < h) : (rnn T d h).IsRecurrent := by
  refine Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl ⟨?_, hT⟩⟩))
  simpa [wireSize, Shape.size] using hh

/-- A scan with an empty state (a map over the sequence) is not recurrent. -/
theorem not_isRecurrent_map (T h v : ℕ) :
    ¬ (scan (S := []) (x := [h]) (y := [v]) T (linear h v)).IsRecurrent := by
  simp [IsRecurrent, Live, LiveAny, IsStatefulScan, wireSize, linear]

/-- A stateless scan has the depth of its cell: a time-distributed linear head has depth 1. -/
theorem depth_map_linear (T h v : ℕ) :
    (scan (S := []) (x := [h]) (y := [v]) T (linear h v)).depth = 1 := rfl

end OpenTheory.Grammar.Zoo
