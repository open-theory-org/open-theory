import Objects.Architecture.Feedforward
import Objects.Architecture.Transformer
import Objects.Architecture.Recurrent
import Objects.Architecture.Zoo2

/-! # Syntactic features of architecture grammar terms

Features of an architecture read off its term at live subterms (`Arch.Live`): a branch whose
outputs are all discarded does not count. Includes `HasResidual`, `UsesAttention`, `WeightTied`,
`IsRecurrent`, and SOTA atom detectors (`UsesRoPE`, `UsesCircularConv`, `UsesMoE`, `UsesMPNN`). -/

open Spec TorchLean NN.GraphSpec

namespace OpenTheory.Objects.Architecture.Arch

/-- The node is a residual connection, with or without context wires. -/
def IsResidualNode {ps ins outs : List Shape} (v : Arch ps ins outs) : Prop :=
  (∃ (qs : List Shape) (s : Shape) (f : Arch qs [s] [s]),
    (⟨ps, ins, outs, v⟩ : PackedArch) = ⟨qs, [s], [s], residual f⟩) ∨
  (∃ (qs c : List Shape) (s : Shape) (f : Arch qs (s :: c) [s]),
    (⟨ps, ins, outs, v⟩ : PackedArch) = ⟨qs, s :: c, [s], residualCtx f⟩)

/-- The node is a self- or cross-attention atom. -/
def IsAttentionNode {ps ins outs : List Shape} (v : Arch ps ins outs) : Prop :=
  v.head = .atom .selfAttention ∨ v.head = .atom .crossAttention

/-- The node is a RoPE positional-encoding atom. -/
def IsRoPENode {ps ins outs : List Shape} (v : Arch ps ins outs) : Prop :=
  v.head = .atom .rope

/-- The node is a cyclic 1D convolution atom. -/
def IsCircularConvNode {ps ins outs : List Shape} (v : Arch ps ins outs) : Prop :=
  v.head = .atom .circularConv1d

/-- The node is a sparse top-`k` Mixture-of-Experts atom. -/
def IsMoENode {ps ins outs : List Shape} (v : Arch ps ins outs) : Prop :=
  v.head = .atom .topKMoE

/-- The node is a message-passing GNN atom. -/
def IsMPNNNode {ps ins outs : List Shape} (v : Arch ps ins outs) : Prop :=
  v.head = .atom .mpnn

/-- The node is a scan over `T > 0` steps whose state carries at least one scalar. -/
def IsStatefulScan : {ps ins outs : List Shape} → Arch ps ins outs → Prop
  | _, _, _, .scan (S := S) T _ => 0 < wireSize S ∧ 0 < T
  | _, _, _, _ => False

/-- The term has a live residual connection. -/
def HasResidual {ps ins outs : List Shape} (t : Arch ps ins outs) : Prop := t.Live IsResidualNode

/-- The term has a live attention atom. -/
def UsesAttention {ps ins outs : List Shape} (t : Arch ps ins outs) : Prop :=
  t.Live IsAttentionNode

/-- The term has a live RoPE atom. -/
def UsesRoPE {ps ins outs : List Shape} (t : Arch ps ins outs) : Prop :=
  t.Live IsRoPENode

/-- The term has a live circular 1D convolution atom. -/
def UsesCircularConv {ps ins outs : List Shape} (t : Arch ps ins outs) : Prop :=
  t.Live IsCircularConvNode

/-- The term has a live sparse top-`k` MoE atom. -/
def UsesMoE {ps ins outs : List Shape} (t : Arch ps ins outs) : Prop :=
  t.Live IsMoENode

/-- The term has a live MPNN atom. -/
def UsesMPNN {ps ins outs : List Shape} (t : Arch ps ins outs) : Prop :=
  t.Live IsMPNNNode

/-- The term reads one parameter tensor in two places that live outputs both need. -/
def WeightTied {ps ins outs : List Shape} (t : Arch ps ins outs) : Prop :=
  t.TiedAt (List.replicate outs.length true)

/-- The term has a live recurrence. -/
def IsRecurrent {ps ins outs : List Shape} (t : Arch ps ins outs) : Prop :=
  t.Live IsStatefulScan

/-- A residual block has a residual connection. -/
theorem hasResidual_residual {ps : List Shape} {s : Shape} (f : Arch ps [s] [s]) :
    (residual f).HasResidual :=
  liveAny_self _ _ _ rfl (Or.inl ⟨ps, s, f, rfl⟩)

/-- A residual block with context has a residual connection. -/
theorem hasResidual_residualCtx {ps c : List Shape} {s : Shape} (f : Arch ps (s :: c) [s]) :
    (residualCtx f).HasResidual :=
  liveAny_self _ _ _ rfl (Or.inr ⟨ps, c, s, f, rfl⟩)

/-- Tying with no parameters is not weight tying. -/
theorem not_weightTied_tie_nil {a b : List Shape} (f : Arch ([] ++ []) a b)
    (hf : ¬ f.WeightTied) : ¬ (tie (ps := []) f).WeightTied := by
  intro h
  simp only [WeightTied, tie, TiedAt] at h
  rcases h with ⟨s, v, -, -⟩ | h
  · cases v
  · exact hf h

/-- A zero-step scan uses no attention: its cell never runs. -/
theorem not_usesAttention_scan_zero {ps S : List Shape} {x y : Shape}
    (cell : Arch ps (S ++ [x]) (S ++ [y])) (N : List Bool) :
    ¬ (scan 0 cell).LiveAny IsAttentionNode N := by
  rintro ⟨-, h | ⟨h0, -⟩⟩
  · rcases h with h | h <;> cases h
  · exact h0 rfl

end OpenTheory.Objects.Architecture.Arch

namespace OpenTheory.Objects.Architecture.Zoo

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

/-- The MLP does not contain a self-attention atom. -/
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

/-- RoPE self-attention uses both RoPE and attention. -/
theorem ropeSelfAttention_usesRoPE_and_attention (n : ℕ) (hn : n ≠ 0) (H d hd : ℕ)
    (mask : Option (Tensor Bool [n, n])) (startPos : ℕ := 0) :
    (ropeSelfAttention n hn H d hd mask startPos).UsesRoPE ∧
    (ropeSelfAttention n hn H d hd mask startPos).UsesAttention := by
  refine ⟨?_, ?_⟩
  · simp [UsesRoPE, Live, LiveAny, ropeSelfAttention, Ops.rope, Ops.selfAttention, needIn,
      IsRoPENode, head, Atom.tag]
  · simp [UsesAttention, Live, LiveAny, ropeSelfAttention, Ops.rope, Ops.selfAttention, needIn,
      IsAttentionNode, head, Atom.tag]

/-- Residual top-`k` MoE has both a residual connection and a live MoE atom. -/
theorem residualTopKMoE_hasResidual_and_usesMoE (E kActive d dHidden : ℕ) :
    (residualTopKMoE E kActive d dHidden).HasResidual ∧
    (residualTopKMoE E kActive d dHidden).UsesMoE := by
  refine ⟨hasResidual_residual _, ?_⟩
  simp [UsesMoE, Live, LiveAny, residualTopKMoE, Arch.residual, Arch.post, Arch.fork,
    Ops.topKMoE, needIn, IsMoENode, head, Atom.tag]

/-- The RNN over `T > 0` steps with a nonempty hidden state is recurrent. -/
theorem rnn_isRecurrent {T d h : ℕ} (hT : 0 < T) (hh : 0 < h) : (rnn T d h).IsRecurrent := by
  refine Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl ⟨?_, hT⟩⟩))
  simpa [wireSize, Shape.size] using hh

/-- A scan with an empty state (a map over the sequence) is not recurrent. -/
theorem not_isRecurrent_map (T h v : ℕ) :
    ¬ (scan (S := []) (x := [h]) (y := [v]) T (linear h v)).IsRecurrent := by
  simp [IsRecurrent, Live, LiveAny, IsStatefulScan, wireSize, linear]

/-- A stateless scan over `T > 0` steps has the depth of its cell. -/
theorem depth_map_linear {T : ℕ} (hT : 0 < T) (h v : ℕ) :
    (scan (S := []) (x := [h]) (y := [v]) T (linear h v)).depth = 1 := by
  rw [depth_scan_stateless hT]
  rfl

/-- Depth is per wire: two linear layers on separate wires have depth 1. -/
theorem depth_parallel_linear (i o : ℕ) :
    (seq (par (linear i o) (id [[i]])) (par (id [[o]]) (linear i o))).depth = 1 := rfl

/-- Depth does not depend on where parameters are loaded. -/
theorem depth_scaleBy_twice (s : ℕ) :
    (seq (scaleBy s) (scaleBy s)).depth = 2 ∧
    (seq (par (param [s]) (seq (par (param [s]) (id [[s]])) (mul [s]))) (mul [s])).depth = 2 :=
  ⟨rfl, rfl⟩

/-- Weight-shared depth: two applications of the same linear layer are weight-tied. -/
theorem iterate_linear_weightTied {d : ℕ} (hd : 0 < d) :
    (iterate (linear d d) 2).WeightTied := by
  refine Or.inl ⟨[d, d], .head, by simpa [Shape.size] using Nat.mul_pos hd hd, ?_⟩
  simp [ParamMap.sources, Arch.replicate, needParam, needIn, stack, linear, varIndex, repPs]
  decide

/-- A parameter duplicated onto two wires whose second copy is discarded. -/
def deadDuplicate (s : Shape) : Arch [s] [] [s] :=
  tie (seq (ps₁ := [s, s]) (ps₂ := []) (par (param s) (param s)) (par (id [s]) (drop [s])))

/-- A duplicate whose second use is discarded is not weight tying. -/
theorem deadDuplicate_not_weightTied (s : Shape) : ¬ (deadDuplicate s).WeightTied := by
  intro h
  simp only [WeightTied, deadDuplicate, tie, dupParams, TiedAt] at h
  rcases h with ⟨s', v, -, h⟩ | h
  · cases v with
    | head =>
      simp [ParamMap.sources, needParam, needIn, varIndex, param] at h
    | tail v => cases v
  · simp [TiedAt, param, needIn] at h

end OpenTheory.Objects.Architecture.Zoo
