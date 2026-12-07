import Objects.Architecture.Syntax
import NN.Spec.Core.Context.Real
import Mathlib.Basic.ENNReal.Basic

/-! # Length-Polymorphic Sequence Architectures, Nonlinear Recurrent/SSM Models, and Cost Vectors

This module addresses variable-length sequence models and sparse compute accounting:

- `SeqArch ps vIn vOut`: ONE fixed parameter pack `TensorPack ℝ ps` evaluating on arbitrary
  sequence length `L : ℕ` (lifting `Arch.scan`'s fixed-length `T` limitation), with strict
  causality `SeqArch.IsStrictlyCausal` and canonical lifting `SeqArch.ofCell` (proved strictly
  causal!).
- `RecurrentArch V S O`: general causal recurrent model with explicit state space `S` (covering
  arbitrary nonlinear/gated/selective transitions).
- `LinearReadoutSSMArch V d_s O`: real-state nonlinear-transition state-space model with
  affine/bilinear query-value readout and canonical embedding into `RecurrentArch`.
- `CostVector`: multi-resource compute/parameter vector separating `params` vs `activeParams`
  and `totalFlops` vs `activeFlops` (essential for sparse Mixture-of-Experts `Atom.topKMoE`). -/

open Spec TorchLean TorchLean.Tensor
open scoped BigOperators ENNReal

namespace OpenTheory.Objects.Architecture

/-! ## Length-Polymorphic Sequence Architectures -/

/-- Length-polymorphic sequence architecture: ONE fixed parameter pack `TensorPack ℝ ps`
evaluating on arbitrary sequence length `L : ℕ`. -/
structure SeqArch (ps : List Shape) (vIn vOut : Shape) where
  evalSeq : TensorPack ℝ ps → (L : ℕ) → Tensor ℝ (Shape.dim L vIn) → Tensor ℝ (Shape.dim L vOut)

/-- Strict causality: output at step `t < L` depends only on prefix tokens `0..t`. -/
def SeqArch.IsStrictlyCausal {ps : List Shape} {vIn vOut : Shape} (m : SeqArch ps vIn vOut) : Prop :=
  ∀ (p : TensorPack ℝ ps) (L : ℕ) (x y : Tensor ℝ (Shape.dim L vIn)) (t : Fin L),
    (∀ i : Fin L, i.val ≤ t.val → Tensor.get x i = Tensor.get y i) →
    Tensor.get (m.evalSeq p L x) t = Tensor.get (m.evalSeq p L y) t

/-- Lift any fixed-ABI recurrent cell `Arch ps (S ++ [vIn]) (S ++ [vOut])` with initial state
`initState : TensorPack ℝ ps → TensorPack ℝ S` to a length-polymorphic `SeqArch ps vIn vOut`
via `Arch.scan L`. -/
noncomputable def SeqArch.ofCell {ps S : List Shape} {vIn vOut : Shape}
    (cell : Arch ps (S ++ [vIn]) (S ++ [vOut]))
    (initState : TensorPack ℝ ps → TensorPack ℝ S) : SeqArch ps vIn vOut where
  evalSeq p L xs :=
    (TensorPack.split (ss₁ := S)
      ((Arch.scan L cell).eval p ((initState p).append (.cons xs .nil)))).2.head

private theorem mapAccumLoop_prefix_get {S R : Type} (L : ℕ)
    (step : Fin L → S → S × R) :
    ∀ (k i : ℕ) (hi : i ≤ L) (s : S) (acc : Array R) (hacc : acc.size = i), L - i = k →
      ∀ (j : ℕ) (hj : j < i),
        ((Sequence.Internal.mapAccumLoop L step i hi s acc hacc).2.val)[j]'(by
          rw [(Sequence.Internal.mapAccumLoop L step i hi s acc hacc).2.property]; omega) =
        acc[j]'(by omega) := by
  intro k
  induction k with
  | zero =>
    intro i hi s acc hacc hk j hj
    have hni : ¬ i < L := by omega
    rw [Sequence.Internal.mapAccumLoop]
    simp only [hni, dite_false]
  | succ k ih =>
    intro i hi s acc hacc hk j hj
    have hni : i < L := by omega
    rw [Sequence.Internal.mapAccumLoop]
    simp only [hni, dite_true]
    have hrec := ih (i + 1) hni (step ⟨i, hni⟩ s).1 (acc.push (step ⟨i, hni⟩ s).2)
      (by simp [hacc]) (by omega) j (by omega)
    rw [hrec, Array.getElem_push_lt (by omega)]

private theorem mapAccumLoop_causal {S R : Type} (L : ℕ)
    (step₁ step₂ : Fin L → S → S × R) (t : Fin L)
    (hstep : ∀ i : Fin L, i.val ≤ t.val → ∀ s, step₁ i s = step₂ i s) :
    ∀ (k i : ℕ) (hi : i ≤ L) (s : S) (acc₁ acc₂ : Array R)
      (hacc₁ : acc₁.size = i) (hacc₂ : acc₂.size = i),
      L - i = k →
      (i ≤ t.val + 1) →
      (∀ (j : ℕ) (hj : j < i), acc₁[j]'(by omega) = acc₂[j]'(by omega)) →
      ((Sequence.Internal.mapAccumLoop L step₁ i hi s acc₁ hacc₁).2.val)[t.val]'(by
        rw [(Sequence.Internal.mapAccumLoop L step₁ i hi s acc₁ hacc₁).2.property]; exact t.isLt) =
      ((Sequence.Internal.mapAccumLoop L step₂ i hi s acc₂ hacc₂).2.val)[t.val]'(by
        rw [(Sequence.Internal.mapAccumLoop L step₂ i hi s acc₂ hacc₂).2.property]; exact t.isLt) := by
  intro k
  induction k with
  | zero =>
    intro i hi s acc₁ acc₂ hacc₁ hacc₂ hk _ haccEq
    have hni : ¬ i < L := by omega
    have hti : t.val < i := by omega
    rw [Sequence.Internal.mapAccumLoop, Sequence.Internal.mapAccumLoop]
    simp only [hni, dite_false]
    exact haccEq t.val hti
  | succ k ih =>
    intro i hi s acc₁ acc₂ hacc₁ hacc₂ hk hle haccEq
    have hni : i < L := by omega
    by_cases hit : i ≤ t.val
    · rw [Sequence.Internal.mapAccumLoop, Sequence.Internal.mapAccumLoop]
      have hsame : step₁ ⟨i, hni⟩ s = step₂ ⟨i, hni⟩ s := hstep ⟨i, hni⟩ hit s
      simp only [hni, dite_true, ← hsame]
      refine ih (i + 1) hni (step₁ ⟨i, hni⟩ s).1
        (acc₁.push (step₁ ⟨i, hni⟩ s).2) (acc₂.push (step₁ ⟨i, hni⟩ s).2)
        (by simp [hacc₁]) (by simp [hacc₂]) (by omega) (by omega) ?_
      intro j hj
      by_cases hji : j < i
      · rw [Array.getElem_push_lt (by omega), Array.getElem_push_lt (by omega)]
        exact haccEq j hji
      · have hjeq : j = i := by omega
        subst hjeq
        have h1 : (acc₁.push (step₁ ⟨j, hni⟩ s).2)[j]'(by simp [hacc₁]) =
            (step₁ ⟨j, hni⟩ s).2 := by
          simpa [hacc₁] using (Array.getElem_push_eq (xs := acc₁) (x := (step₁ ⟨j, hni⟩ s).2))
        have h2 : (acc₂.push (step₁ ⟨j, hni⟩ s).2)[j]'(by simp [hacc₂]) =
            (step₁ ⟨j, hni⟩ s).2 := by
          simpa [hacc₂] using (Array.getElem_push_eq (xs := acc₂) (x := (step₁ ⟨j, hni⟩ s).2))
        exact h1.trans h2.symm
    · have hti : t.val < i := by omega
      rw [mapAccumLoop_prefix_get L step₁ (k + 1) i hi s acc₁ hacc₁ hk t.val hti,
          mapAccumLoop_prefix_get L step₂ (k + 1) i hi s acc₂ hacc₂ hk t.val hti]
      exact haccEq t.val hti

/-- Every recurrent cell lifted via `SeqArch.ofCell` is provably strictly causal. -/
theorem SeqArch.ofCell_isStrictlyCausal {ps S : List Shape} {vIn vOut : Shape}
    (cell : Arch ps (S ++ [vIn]) (S ++ [vOut]))
    (initState : TensorPack ℝ ps → TensorPack ℝ S) :
    (SeqArch.ofCell cell initState).IsStrictlyCausal := by
  intro p L x y t hpre
  unfold SeqArch.ofCell
  dsimp only
  rw [Arch.eval_scan, Arch.eval_scan]
  simp only [Arch.scanOut, TensorPack.split_append, TensorPack.head, get_dim]
  unfold Sequence.mapAccum
  rw [Tensor.getScalar_ofFn, Tensor.getScalar_ofFn]
  exact mapAccumLoop_causal L
    (Arch.scanStep (cell.eval p) x) (Arch.scanStep (cell.eval p) y) t
    (fun i hi s => by
      simp only [Arch.scanStep, hpre i hi])
    L 0 (Nat.zero_le L) (initState p) #[] #[] rfl rfl (by omega) (Nat.zero_le _)
    (fun j hj => absurd hj (Nat.not_lt_zero j))

/-! ## General Nonlinear Recurrent & Linear-Readout SSM Models -/

/-- General causal recurrent model with explicit state space `S` (arbitrary nonlinear/gated/
selective transitions — grounds fixed-state associative-recall lower bounds). -/
structure RecurrentArch (V S O : Type*) where
  init : S
  step : S → V → S
  readout : S → V → O

/-- A step-then-readout model (`out (step h q)`) is a special case of `RecurrentArch`. -/
def RecurrentArch.ofStepReadout {V S O : Type*}
    (init : S) (step : S → V → S) (out : S → O) : RecurrentArch V S O where
  init := init
  step := step
  readout := fun h q => out (step h q)

/-- Causal recurrent state after sequentially scanning a prefix `xs : Fin L → V`. -/
def RecurrentArch.runState {V S O : Type*} {L : ℕ} (m : RecurrentArch V S O)
    (xs : Fin L → V) : S :=
  Fin.foldl L (fun s i => m.step s (xs i)) m.init

/-- Output produced by reading prefix `xs` followed by query token `q`. -/
def RecurrentArch.evalAfter {V S O : Type*} {L : ℕ} (m : RecurrentArch V S O)
    (xs : Fin L → V) (q : V) : O :=
  m.readout (m.runState xs) q

/-- Nonlinear-transition state-space model with real state dimension `d_s` and affine/bilinear
query-value readout (grounds continuous-state SSM rank / orthant-shattering lower bounds). -/
structure LinearReadoutSSMArch (V : Type*) (d_s : ℕ) (O : Type*) where
  init : Fin d_s → ℝ
  step : (Fin d_s → ℝ) → V → (Fin d_s → ℝ)
  U : V → O → Fin d_s → ℝ
  b : V → O → ℝ

/-- Sequential state of `LinearReadoutSSMArch` after reading prefix `xs : Fin L → V`. -/
def LinearReadoutSSMArch.runState {V O : Type*} {d_s L : ℕ}
    (m : LinearReadoutSSMArch V d_s O) (xs : Fin L → V) : Fin d_s → ℝ :=
  Fin.foldl L (fun s i => m.step s (xs i)) m.init

/-- Output logit for candidate `o : O` given prefix `xs` and query `q`. -/
def LinearReadoutSSMArch.logit {V O : Type*} {d_s L : ℕ}
    (m : LinearReadoutSSMArch V d_s O) (xs : Fin L → V) (q : V) (o : O) : ℝ :=
  (∑ r : Fin d_s, m.U q o r * m.runState xs r) + m.b q o

/-- Canonical embedding of `LinearReadoutSSMArch` into `RecurrentArch`. -/
def LinearReadoutSSMArch.toRecurrent {V O : Type*} {d_s : ℕ}
    (m : LinearReadoutSSMArch V d_s O) : RecurrentArch V (Fin d_s → ℝ) (O → ℝ) where
  init := m.init
  step := m.step
  readout := fun h q v => (∑ r : Fin d_s, m.U q v r * h r) + m.b q v

/-- `toRecurrent` preserves exact state evolution and readout logits. -/
theorem LinearReadoutSSMArch.toRecurrent_evalAfter {V O : Type*} {d_s L : ℕ}
    (m : LinearReadoutSSMArch V d_s O) (xs : Fin L → V) (q : V) (o : O) :
    m.toRecurrent.evalAfter xs q o = m.logit xs q o := rfl

/-- Inner-product query-key readout SSM `f(h, q)_o = ∑ u, Q q u * (W_o h)_u` packaged as a
`LinearReadoutSSMArch` with zero bias. -/
def LinearReadoutSSMArch.ofBilinearQuery {V O : Type*} {d_s d_q : ℕ}
    (init : Fin d_s → ℝ)
    (step : (Fin d_s → ℝ) → V → (Fin d_s → ℝ))
    (Q : V → Fin d_q → ℝ)
    (W : O → Fin d_q → Fin d_s → ℝ) : LinearReadoutSSMArch V d_s O where
  init := init
  step := step
  U := fun q o r => ∑ u : Fin d_q, Q q u * W o u r
  b := fun _ _ => 0

theorem LinearReadoutSSMArch.ofBilinearQuery_logit {V O : Type*} {d_s d_q L : ℕ}
    (init : Fin d_s → ℝ)
    (step : (Fin d_s → ℝ) → V → (Fin d_s → ℝ))
    (Q : V → Fin d_q → ℝ)
    (W : O → Fin d_q → Fin d_s → ℝ)
    (xs : Fin L → V) (q : V) (o : O) :
    (LinearReadoutSSMArch.ofBilinearQuery init step Q W).logit xs q o =
      ∑ u : Fin d_q, Q q u *
        (∑ r : Fin d_s, W o u r *
          (LinearReadoutSSMArch.ofBilinearQuery init step Q W).runState xs r) := by
  unfold LinearReadoutSSMArch.logit LinearReadoutSSMArch.ofBilinearQuery
  dsimp only
  rw [add_zero]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun r _ => by ring

/-! ## Multi-Resource Cost Vector (Separating Total vs Active Parameters & FLOPs) -/

/-- Multi-resource architecture cost vector separating total vs active parameters and total vs
active FLOPs (essential for sparse Mixture-of-Experts `Atom.topKMoE` and scaling tradeoffs). -/
@[ext]
structure CostVector where
  params : ℝ≥0∞
  activeParams : ℝ≥0∞ := params
  totalFlops : ℝ≥0∞
  activeFlops : ℝ≥0∞ := totalFlops
  memory : ℝ≥0∞
  latency : ℝ≥0∞
  queries : ℝ≥0∞

namespace CostVector

/-- Dense model cost vector where active parameters and FLOPs equal total parameters and FLOPs. -/
def dense (params totalFlops memory latency queries : ℝ≥0∞) : CostVector where
  params := params
  activeParams := params
  totalFlops := totalFlops
  activeFlops := totalFlops
  memory := memory
  latency := latency
  queries := queries

/-- Sparse Mixture-of-Experts cost vector tracking total and active parameters/FLOPs separately. -/
def sparseMoE (totalParams activeParams totalFlops activeFlops memory latency queries : ℝ≥0∞) :
    CostVector where
  params := totalParams
  activeParams := activeParams
  totalFlops := totalFlops
  activeFlops := activeFlops
  memory := memory
  latency := latency
  queries := queries

/-- Zero cost vector. -/
def zero : CostVector where
  params := 0
  activeParams := 0
  totalFlops := 0
  activeFlops := 0
  memory := 0
  latency := 0
  queries := 0

instance : Zero CostVector := ⟨zero⟩

instance : Add CostVector where
  add a b :=
    { params := a.params + b.params
      activeParams := a.activeParams + b.activeParams
      totalFlops := a.totalFlops + b.totalFlops
      activeFlops := a.activeFlops + b.activeFlops
      memory := a.memory + b.memory
      latency := a.latency + b.latency
      queries := a.queries + b.queries }

instance : PartialOrder CostVector where
  le a b :=
    a.params ≤ b.params ∧
    a.activeParams ≤ b.activeParams ∧
    a.totalFlops ≤ b.totalFlops ∧
    a.activeFlops ≤ b.activeFlops ∧
    a.memory ≤ b.memory ∧
    a.latency ≤ b.latency ∧
    a.queries ≤ b.queries
  le_refl _ := ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
  le_trans _ _ _ h₁ h₂ :=
    ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.1.trans h₂.2.2.1,
     h₁.2.2.2.1.trans h₂.2.2.2.1, h₁.2.2.2.2.1.trans h₂.2.2.2.2.1,
     h₁.2.2.2.2.2.1.trans h₂.2.2.2.2.2.1, h₁.2.2.2.2.2.2.trans h₂.2.2.2.2.2.2⟩
  le_antisymm _ _ h₁ h₂ := by
    ext
    · exact le_antisymm h₁.1 h₂.1
    · exact le_antisymm h₁.2.1 h₂.2.1
    · exact le_antisymm h₁.2.2.1 h₂.2.2.1
    · exact le_antisymm h₁.2.2.2.1 h₂.2.2.2.1
    · exact le_antisymm h₁.2.2.2.2.1 h₂.2.2.2.2.1
    · exact le_antisymm h₁.2.2.2.2.2.1 h₂.2.2.2.2.2.1
    · exact le_antisymm h₁.2.2.2.2.2.2 h₂.2.2.2.2.2.2

/-- Soundness condition that active resources never exceed total resources. -/
def ActiveLeTotal (c : CostVector) : Prop :=
  c.activeParams ≤ c.params ∧ c.activeFlops ≤ c.totalFlops

theorem dense_activeLeTotal (params totalFlops memory latency queries : ℝ≥0∞) :
    (dense params totalFlops memory latency queries).ActiveLeTotal :=
  ⟨le_rfl, le_rfl⟩

theorem add_activeLeTotal {a b : CostVector} (ha : a.ActiveLeTotal) (hb : b.ActiveLeTotal) :
    (a + b).ActiveLeTotal :=
  ⟨add_le_add ha.1 hb.1, add_le_add ha.2 hb.2⟩

/-- Attach an architecture's exact parameter count `Arch.numParams ps` to a `CostVector`. -/
def ofArch {ps ins outs : List Shape} (_t : Arch ps ins outs)
    (activeParams totalFlops activeFlops memory latency queries : ℝ≥0∞) : CostVector where
  params := (Arch.numParams ps : ℝ≥0∞)
  activeParams := activeParams
  totalFlops := totalFlops
  activeFlops := activeFlops
  memory := memory
  latency := latency
  queries := queries

end CostVector

end OpenTheory.Objects.Architecture
