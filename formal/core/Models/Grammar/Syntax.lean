import Models.Grammar.Atom

/-! # The model grammar: every architecture is a term

This file is the syntax and the meaning of the architecture axis `θ ↦ f_θ` of the atlas
(`docs/atlas.md`). A model is a term `t : Arch ps ins outs`; its function is `t.eval`.

**Atoms are a closed set.** The atoms (`Grammar.Atom`, `Models/Grammar/Atom.lean`) are an
inductive type: each atom is one named TorchLean operation (a GraphSpec primitive, a GraphSpec
DAG primitive, or a TorchLean `Spec` function), and its meaning is that function. A term
therefore cannot hide an arbitrary function in one node, and depth, width and the syntactic
features below are read off a composition of named operations.

**Why a grammar beside GraphSpec.** TorchLean's typed architecture language is GraphSpec. Its
sequential `Chain` is unary (no skip connection, no two-input recurrent cell, no weight sharing),
and its `DAG` terms are de Bruijn environments, so editing one feature of a model means
rewriting variable indices. Both have open primitive sets (`Primitive` and `DAG.PrimOp` are
structures), so neither bounds what one node computes. The grammar here is a small point-free
language over *wires* (lists of tensor shapes): atoms, the combinators of a cartesian monoidal
category (`seq`, `par`, `id`, `copy`, `drop`, `swap`), a closed set of parameter reindexings
(`reparam`: duplication, replication, selection) and a scan over a fixed-length sequence
(`scan`: unrolled recurrence). Residual connections, forks, stacks and tied repetition are
derived (`residual`, `residualCtx`, `fork`, `stack`, `iterate`, `tie`), each with its evaluation
lemma, so changing one feature of a model is editing one subterm.

**Parameters.** As in GraphSpec, the parameter ABI is a list of shapes in the type, and
sequential and parallel composition concatenate it (`numParams_append`).

**Scalars.** `eval` is polymorphic in the scalar type, like GraphSpec's `Interp.spec`: it needs
TorchLean's `Context` and a decidable order (`Grammar.Scalar`). The atlas reads it at `ℝ`
(`Assumptions.Architecture.ArchitectureIs`). -/

open Spec TorchLean NN.GraphSpec

namespace OpenTheory.Grammar

/-- The parameter ABI of `k` copies of a block with ABI `ps`. -/
def repPs (ps : List Shape) : ℕ → List Shape
  | 0 => []
  | k + 1 => ps ++ repPs ps k

/-- Position of a typed variable in its environment. -/
def varIndex : {ps : List Shape} → {s : Shape} → DAG.Var ps s → ℕ
  | _, _, .head => 0
  | _, _, .tail v => varIndex v + 1

/-- The tensor of a pack at a typed position. -/
def packGet {α : Type} [TorchLean.Storage α] :
    {ps : List Shape} → {s : Shape} → TensorPack α ps → DAG.Var ps s → TorchLean.Tensor α s
  | _ :: _, _, .cons x _, .head => x
  | _ :: _, _, .cons _ xs, .tail v => packGet xs v

/-- A selection of parameter tensors: each tensor of the new ABI `qs` is one tensor of `ps`.
Selecting a tensor twice shares it. -/
inductive Select (ps : List Shape) : List Shape → Type where
  | nil : Select ps []
  | cons {s : Shape} {qs : List Shape} : DAG.Var ps s → Select ps qs → Select ps (s :: qs)

/-- The positions a selection reads. -/
def Select.indices {ps : List Shape} : {qs : List Shape} → Select ps qs → List ℕ
  | _, .nil => []
  | _, .cons v sel => varIndex v :: sel.indices

/-- Apply a selection to a parameter pack. -/
def Select.map {α : Type} [TorchLean.Storage α] {ps : List Shape} :
    {qs : List Shape} → Select ps qs → TensorPack α ps → TensorPack α qs
  | _, .nil, _ => .nil
  | _, .cons v sel, p => .cons (packGet p v) (sel.map p)

/-- The closed set of parameter reindexings. -/
inductive ParamMap : List Shape → List Shape → Type where
  /-- `ps ↦ ps ++ []` (bookkeeping for postcomposition). -/
  | appendNil (ps : List Shape) : ParamMap ps (ps ++ [])
  /-- Two uses of the same parameters (weight tying). -/
  | dup (ps : List Shape) : ParamMap ps (ps ++ ps)
  /-- `k` uses of the same parameters (weight-shared depth). -/
  | replicate (ps : List Shape) (k : ℕ) : ParamMap ps (repPs ps k)
  /-- An arbitrary selection (reordering, sharing of individual tensors). -/
  | select {ps qs : List Shape} (sel : Select ps qs) : ParamMap ps qs

/-- `k` copies of a parameter pack. -/
def replicatePack {α : Type} [TorchLean.Storage α] {ps : List Shape} (p : TensorPack α ps) :
    (k : ℕ) → TensorPack α (repPs ps k)
  | 0 => .nil
  | k + 1 => p.append (replicatePack p k)

namespace ParamMap

/-- Apply a reindexing to a parameter pack. -/
def map {α : Type} [TorchLean.Storage α] : {ps qs : List Shape} → ParamMap ps qs →
    TensorPack α ps → TensorPack α qs
  | _, _, .appendNil _, p => p.append .nil
  | _, _, .dup _, p => p.append p
  | _, _, .replicate _ k, p => replicatePack p k
  | _, _, .select sel, p => sel.map p

/-- Number of scalars of an ABI. -/
def numParams (ps : List Shape) : ℕ := (ps.map Shape.size).sum

/-- For each parameter slot of the new ABI `qs`, the position in `ps` it reads. -/
def sources : {ps qs : List Shape} → ParamMap ps qs → List ℕ
  | _, _, .appendNil ps => List.range ps.length
  | _, _, .dup ps => List.range ps.length ++ List.range ps.length
  | _, _, .replicate ps k => (List.replicate k (List.range ps.length)).flatten
  | _, _, .select sel => sel.indices

/-- Among the slots of `qs` marked in `M` (the slots some live output needs), two read the same
parameter tensor of `ps`, and that tensor has at least one scalar. -/
def SharesAt {ps qs : List Shape} (r : ParamMap ps qs) (M : List Bool) : Prop :=
  ∃ (s : Shape) (v : DAG.Var ps s), 0 < s.size ∧
    1 < ((r.sources.zip M).filter (fun p => p.2 && p.1 == varIndex v)).length

variable {α : Type} [TorchLean.Storage α]

@[simp]
theorem map_appendNil {ps : List Shape} (p : TensorPack α ps) :
    (appendNil ps).map p = p.append .nil := rfl

@[simp]
theorem map_dup {ps : List Shape} (p : TensorPack α ps) : (dup ps).map p = p.append p := rfl

@[simp]
theorem map_replicate {ps : List Shape} (k : ℕ) (p : TensorPack α ps) :
    (replicate ps k).map p = replicatePack p k := rfl

end ParamMap

/-- Architecture terms with parameter ABI `ps`, input wires `ins` and output wires `outs`. -/
inductive Arch : List Shape → List Shape → List Shape → Type 1 where
  /-- One atom: a named TorchLean operation. -/
  | atom {ps ins outs : List Shape} (a : Atom ps ins outs) : Arch ps ins outs
  /-- The identity on wires `ws`. -/
  | id (ws : List Shape) : Arch [] ws ws
  /-- Duplicate the wires (fan-out, sharing of an intermediate value). -/
  | copy (ws : List Shape) : Arch [] ws (ws ++ ws)
  /-- Discard the wires. -/
  | drop (ws : List Shape) : Arch [] ws []
  /-- Exchange two bundles of wires. -/
  | swap (a b : List Shape) : Arch [] (a ++ b) (b ++ a)
  /-- Sequential composition; parameter ABIs concatenate. -/
  | seq {ps₁ ps₂ a b c : List Shape} : Arch ps₁ a b → Arch ps₂ b c → Arch (ps₁ ++ ps₂) a c
  /-- Parallel composition on disjoint wires; parameter ABIs concatenate. -/
  | par {ps₁ ps₂ a b c d : List Shape} :
      Arch ps₁ a b → Arch ps₂ c d → Arch (ps₁ ++ ps₂) (a ++ c) (b ++ d)
  /-- Read the parameters of a term through a parameter reindexing. -/
  | reparam {ps qs a b : List Shape} : ParamMap ps qs → Arch qs a b → Arch ps a b
  /-- Unroll a cell `(state, x_t) ↦ (state', y_t)` over a sequence of length `T`, with the
  same parameters at every step; returns the final state and the stacked outputs. With an empty
  state `S = []` it is a map over the sequence (no recurrence). -/
  | scan {ps S : List Shape} {x y : Shape} (T : ℕ) :
      Arch ps (S ++ [x]) (S ++ [y]) → Arch ps (S ++ [.dim T x]) (S ++ [.dim T y])

namespace Arch

section Eval

variable {α : Type} [Scalar α]

/-- One step of a scan: feed the state and the `i`-th input to the cell, split its output into
the next state and the emitted value. -/
def scanStep {S : List Shape} {x y : Shape} {T : ℕ}
    (cell : TensorPack α (S ++ [x]) → TensorPack α (S ++ [y])) (xs : Tensor α (.dim T x))
    (i : Fin T) (s : TensorPack α S) : TensorPack α S × Tensor α y :=
  let o := TensorPack.split (ss₁ := S) (cell (s.append (.cons (get xs i) .nil)))
  (o.1, o.2.head)

/-- The output of a scan: the final state, then the emitted values stacked along time. -/
def scanOut {S : List Shape} {y : Shape} {T : ℕ} (run : TensorPack α S × Tensor (Tensor α y) [T]) :
    TensorPack α (S ++ [.dim T y]) :=
  run.1.append (.cons (Tensor.dim run.2.getScalar) .nil)

/-- The meaning of a term: a function of the parameters and the input wires. -/
def eval : {ps ins outs : List Shape} → Arch ps ins outs →
    TensorPack α ps → TensorPack α ins → TensorPack α outs
  | _, _, _, .atom a, p, x => a.eval p x
  | _, _, _, .id _, _, x => x
  | _, _, _, .copy _, _, x => x.append x
  | _, _, _, .drop _, _, _ => .nil
  | _, _, _, .swap a _, _, x =>
      match TensorPack.split (ss₁ := a) x with
      | (x₁, x₂) => x₂.append x₁
  | _, _, _, .seq (ps₁ := ps₁) f g, p, x =>
      match TensorPack.split (ss₁ := ps₁) p with
      | (p₁, p₂) => eval g p₂ (eval f p₁ x)
  | _, _, _, .par (ps₁ := ps₁) (a := a) f g, p, x =>
      match TensorPack.split (ss₁ := ps₁) p, TensorPack.split (ss₁ := a) x with
      | (p₁, p₂), (x₁, x₂) => (eval f p₁ x₁).append (eval g p₂ x₂)
  | _, _, _, .reparam r f, p, x => eval f (r.map p) x
  | _, _, _, .scan (S := S) T cell, p, x =>
      scanOut (Sequence.mapAccum T (TensorPack.split (ss₁ := S) x).1
        (scanStep (eval cell p) (TensorPack.split (ss₁ := S) x).2.head))

/-- A single-wire term as a function `θ ↦ (x ↦ f_θ x)`. -/
def apply {ps : List Shape} {σ τ : Shape} (t : Arch ps [σ] [τ]) (p : TensorPack α ps)
    (x : Tensor α σ) : Tensor α τ :=
  (t.eval p (.cons x .nil)).head

@[simp]
theorem eval_atom {ps ins outs : List Shape} (a : Atom ps ins outs)
    (p : TensorPack α ps) (x : TensorPack α ins) : (atom a).eval p x = a.eval p x := rfl

@[simp]
theorem eval_id (ws : List Shape) (p : TensorPack α []) (x : TensorPack α ws) :
    (id ws).eval p x = x := rfl

@[simp]
theorem eval_copy (ws : List Shape) (p : TensorPack α []) (x : TensorPack α ws) :
    (copy ws).eval p x = x.append x := rfl

@[simp]
theorem eval_seq {ps₁ ps₂ a b c : List Shape} (f : Arch ps₁ a b) (g : Arch ps₂ b c)
    (p : TensorPack α (ps₁ ++ ps₂)) (x : TensorPack α a) :
    (seq f g).eval p x = g.eval (TensorPack.split p).2 (f.eval (TensorPack.split p).1 x) := rfl

/-- Sequential composition on concatenated parameters runs the first block on the first pack. -/
theorem eval_seq_append {ps₁ ps₂ a b c : List Shape} (f : Arch ps₁ a b) (g : Arch ps₂ b c)
    (p₁ : TensorPack α ps₁) (p₂ : TensorPack α ps₂) (x : TensorPack α a) :
    (seq f g).eval (p₁.append p₂) x = g.eval p₂ (f.eval p₁ x) := by
  simp

@[simp]
theorem eval_par {ps₁ ps₂ a b c d : List Shape} (f : Arch ps₁ a b) (g : Arch ps₂ c d)
    (p : TensorPack α (ps₁ ++ ps₂)) (x : TensorPack α (a ++ c)) :
    (par f g).eval p x =
      (f.eval (TensorPack.split p).1 (TensorPack.split x).1).append
        (g.eval (TensorPack.split p).2 (TensorPack.split x).2) := rfl

/-- Parallel composition acts blockwise on concatenated parameters and inputs. -/
theorem eval_par_append {ps₁ ps₂ a b c d : List Shape} (f : Arch ps₁ a b) (g : Arch ps₂ c d)
    (p₁ : TensorPack α ps₁) (p₂ : TensorPack α ps₂) (x : TensorPack α a) (y : TensorPack α c) :
    (par f g).eval (p₁.append p₂) (x.append y) = (f.eval p₁ x).append (g.eval p₂ y) := by
  simp

/-- A scan run from initial state `s₀` on the sequence `xs`. -/
theorem eval_scan {ps S : List Shape} {x y : Shape} (T : ℕ) (cell : Arch ps (S ++ [x]) (S ++ [y]))
    (p : TensorPack α ps) (s₀ : TensorPack α S) (xs : Tensor α (.dim T x)) :
    (scan T cell).eval p (s₀.append (.cons xs .nil)) =
      scanOut (Sequence.mapAccum T s₀ (scanStep (cell.eval p) xs)) := by
  simp only [eval, TensorPack.split_append]
  rfl

@[simp]
theorem eval_reparam {ps qs a b : List Shape} (r : ParamMap ps qs) (f : Arch qs a b)
    (p : TensorPack α ps) (x : TensorPack α a) : (reparam r f).eval p x = f.eval (r.map p) x :=
  rfl

end Eval

/-! ## Derived combinators -/

/-- Append the empty parameter pack: the reindexing `ps → ps ++ []`. -/
def appendNil (ps : List Shape) : ParamMap ps (ps ++ []) := .appendNil ps

/-- Postcompose a parameter-free term without changing the parameter ABI. -/
def post {ps a b c : List Shape} (f : Arch ps a b) (g : Arch [] b c) : Arch ps a c :=
  reparam (appendNil ps) (seq f g)

/-- Fork: run two terms on the same input and keep both outputs. -/
def fork {ps₁ ps₂ a b c : List Shape} (f : Arch ps₁ a b) (g : Arch ps₂ a c) :
    Arch (ps₁ ++ ps₂) a (b ++ c) :=
  seq (ps₁ := []) (ps₂ := ps₁ ++ ps₂) (copy a) (par f g)

/-- The residual connection `x ↦ x + f x` (He et al. 2016), with GraphSpec's addition node. -/
def residual {ps : List Shape} {s : Shape} (f : Arch ps [s] [s]) : Arch ps [s] [s] :=
  post (fork (id [s]) f) (atom (.add s))

/-- Keep the first wire and discard the context wires. -/
def first (s : Shape) (c : List Shape) : Arch [] (s :: c) [s] :=
  par (id [s]) (drop c)

/-- The residual connection with context `(x, m) ↦ x + f(x, m)` (for example a cross-attention
block reading an encoder memory `m`). -/
def residualCtx {ps c : List Shape} {s : Shape} (f : Arch ps (s :: c) [s]) : Arch ps (s :: c) [s] :=
  post (fork (first s c) f) (atom (.add s))

/-- Depth: `k` copies of a block in sequence, each with its own parameters. -/
def stack {ps a : List Shape} (f : Arch ps a a) : (k : ℕ) → Arch (repPs ps k) a a
  | 0 => id a
  | k + 1 => seq f (stack f k)

/-- Duplicate a parameter pack (one copy per use). -/
def dupParams (ps : List Shape) : ParamMap ps (ps ++ ps) := .dup ps

/-- Replicate a parameter pack `k` times. -/
def replicate (ps : List Shape) (k : ℕ) : ParamMap ps (repPs ps k) := .replicate ps k

/-- Weight tying: both halves of a term's parameter ABI read the same weights. -/
def tie {ps a b : List Shape} (f : Arch (ps ++ ps) a b) : Arch ps a b :=
  reparam (dupParams ps) f

/-- Weight-shared depth: `k` applications of the same block with the same parameters. -/
def iterate {ps a : List Shape} (f : Arch ps a a) (k : ℕ) : Arch ps a a :=
  reparam (replicate ps k) (stack f k)

section DerivedEval

variable {α : Type} [Scalar α]

/-- Splitting off an empty prefix of the parameters returns everything on the right. -/
@[simp]
theorem split_nil_left {ss : List Shape} (p : TensorPack α ([] ++ ss)) :
    TensorPack.split (ss₁ := []) p = (.nil, p) := rfl

@[simp]
theorem eval_post {ps a b c : List Shape} (f : Arch ps a b) (g : Arch [] b c)
    (p : TensorPack α ps) (x : TensorPack α a) :
    (post f g).eval p x = g.eval .nil (f.eval p x) := by
  simp [post, appendNil]

theorem eval_fork {ps₁ ps₂ a b c : List Shape} (f : Arch ps₁ a b) (g : Arch ps₂ a c)
    (p : TensorPack α (ps₁ ++ ps₂)) (x : TensorPack α a) :
    (fork f g).eval p x =
      (f.eval (TensorPack.split p).1 x).append (g.eval (TensorPack.split p).2 x) := by
  simp [fork]

/-- The residual block computes `x + f x`. -/
theorem eval_residual {ps : List Shape} {s : Shape} (f : Arch ps [s] [s])
    (p : TensorPack α ps) (x : Tensor α s) :
    (residual f).apply p x = Tensor.addSpec x (f.apply p x) := by
  simp only [apply, residual, eval_post, eval_fork, eval_id, eval_atom, split_nil_left]
  generalize f.eval p (.cons x .nil) = y
  cases y with
  | cons y rest => cases rest; rfl

/-- The residual block with context computes `x + f(x, m)`. -/
theorem eval_residualCtx {ps c : List Shape} {s : Shape} (f : Arch ps (s :: c) [s])
    (p : TensorPack α ps) (x : Tensor α s) (m : TensorPack α c) :
    (residualCtx f).eval p (.cons x m) =
      .cons (Tensor.addSpec x (f.eval p (.cons x m)).head) .nil := by
  simp only [residualCtx, eval_post, eval_fork, eval_atom, split_nil_left]
  generalize f.eval p (.cons x m) = y
  cases y with
  | cons y rest => cases rest; rfl

@[simp]
theorem eval_stack_zero {ps a : List Shape} (f : Arch ps a a) (p : TensorPack α [])
    (x : TensorPack α a) : (stack f 0).eval p x = x := rfl

theorem eval_stack_succ {ps a : List Shape} (f : Arch ps a a) (k : ℕ)
    (p : TensorPack α ps) (q : TensorPack α (repPs ps k)) (x : TensorPack α a) :
    (stack f (k + 1)).eval (p.append q) x = (stack f k).eval q (f.eval p x) :=
  eval_seq_append f (stack f k) p q x

/-- Tying evaluates the untied term on two copies of the same parameters. -/
@[simp]
theorem eval_tie {ps a b : List Shape} (f : Arch (ps ++ ps) a b) (p : TensorPack α ps)
    (x : TensorPack α a) : (tie f).eval p x = f.eval (p.append p) x := rfl

/-- Weight-shared depth `k` is the `k`-fold iterate of the block at fixed parameters. -/
theorem eval_iterate {ps a : List Shape} (f : Arch ps a a) (k : ℕ) (p : TensorPack α ps)
    (x : TensorPack α a) : (iterate f k).eval p x = (fun y => f.eval p y)^[k] x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [iterate, eval_reparam, replicate, ParamMap.map_replicate] at ih ⊢
    rw [Function.iterate_succ_apply]
    exact (eval_stack_succ f k p _ x).trans (ih _)

/-- The parameter pack of `k` stacked blocks, from the pack of each block. -/
def stackPack {ps : List Shape} : {k : ℕ} → (Fin k → TensorPack α ps) → TensorPack α (repPs ps k)
  | 0, _ => .nil
  | _ + 1, packs => (packs 0).append (stackPack fun i => packs i.succ)

/-- A stack of `k` blocks folds the block over the list of its parameter packs. -/
theorem eval_stack {ps a : List Shape} (f : Arch ps a a) (k : ℕ) (packs : Fin k → TensorPack α ps)
    (x : TensorPack α a) :
    (stack f k).eval (stackPack packs) x =
      List.foldl (fun y p => f.eval p y) x (List.ofFn packs) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [stackPack, eval_stack_succ, ih, List.ofFn_succ, List.foldl_cons]

/-- A single-wire pack is its only tensor. -/
theorem pack_single {σ : Shape} (y : TensorPack α [σ]) : y = .cons y.head .nil := by
  cases y with
  | cons y rest => cases rest; rfl

/-- On a single wire, `eval` is `apply`. -/
theorem eval_single {ps : List Shape} {σ τ : Shape} (t : Arch ps [σ] [τ]) (p : TensorPack α ps)
    (x : Tensor α σ) : t.eval p (.cons x .nil) = .cons (t.apply p x) .nil :=
  pack_single _

/-- Applying a sequential composition of single-wire terms composes their functions. -/
theorem apply_seq_append {ps₁ ps₂ : List Shape} {σ τ υ : Shape}
    (f : Arch ps₁ [σ] [τ]) (g : Arch ps₂ [τ] [υ])
    (p₁ : TensorPack α ps₁) (p₂ : TensorPack α ps₂) (x : Tensor α σ) :
    (seq f g).apply (p₁.append p₂) x = g.apply p₂ (f.apply p₁ x) := by
  unfold apply
  rw [eval_seq_append, eval_single]
  rfl

/-- Folding a single-wire block over encoded parameters folds its function. -/
theorem foldl_apply {β : Type} {ps : List Shape} {σ : Shape} (f : Arch ps [σ] [σ])
    (enc : β → TensorPack α ps) (F : β → Tensor α σ → Tensor α σ)
    (hF : ∀ b y, f.apply (enc b) y = F b y) (l : List β) (x : Tensor α σ) :
    List.foldl (fun y p => f.eval p y) (.cons x .nil) (l.map enc) =
      .cons (List.foldl (fun y b => F b y) x l) .nil := by
  induction l generalizing x with
  | nil => rfl
  | cons b l ih => rw [List.map_cons, List.foldl_cons, eval_single, hF, ih, List.foldl_cons]

end DerivedEval

/-! ## Parameter count, depth and width -/

/-- Number of scalar parameters of an ABI. -/
abbrev numParams (ps : List Shape) : ℕ := ParamMap.numParams ps

/-- Concatenating ABIs (sequential or parallel composition) adds parameter counts. -/
@[simp]
theorem numParams_append (ps qs : List Shape) :
    numParams (ps ++ qs) = numParams ps + numParams qs := by
  simp [numParams, ParamMap.numParams]

/-- `k` untied copies of a block have `k` times its parameters. -/
theorem numParams_repPs (ps : List Shape) (k : ℕ) : numParams (repPs ps k) = k * numParams ps := by
  induction k with
  | zero => simp [repPs, numParams, ParamMap.numParams]
  | succ k ih => rw [repPs, numParams_append, ih, Nat.succ_mul, Nat.add_comm]

/-- Number of scalars carried by a bundle of wires. -/
def wireSize (ws : List Shape) : ℕ := (ws.map Shape.size).sum

/-- The depth carried by a wire, and whether the wire carries a parameter tensor (`param`). -/
abbrev WireDepth := ℕ × Bool

/-- The largest depth among wires (`0` for no wire). -/
def maxDepth (xs : List WireDepth) : ℕ := xs.foldl (fun m w => max m w.1) 0

/-- Per-wire depth: from the depths of the input wires, the depths of the output wires. An atom
that has parameters, or that consumes a parameter placed on a wire by `param`, adds one to the
largest depth of its inputs; other atoms (activations, additions) add zero; wiring moves depths
without changing them. A scan over `T > 0` steps adds `T` times the depth of its cell (once if
the state is empty: a map over the sequence); a scan over `0` steps runs no cell, returns its
state unchanged and an empty sequence. -/
def depthOut : {ps ins outs : List Shape} → Arch ps ins outs → List WireDepth → List WireDepth
  | _, _, _, .atom (.param _), _ => [(0, true)]
  | _, _, _, .atom (ps := ps) (outs := outs) _, xs =>
      List.replicate outs.length
        (maxDepth xs + (if !ps.isEmpty || xs.any (fun w => w.2) then 1 else 0), false)
  | _, _, _, .id _, xs => xs
  | _, _, _, .copy _, xs => xs ++ xs
  | _, _, _, .drop _, _ => []
  | _, _, _, .swap a _, xs => xs.drop a.length ++ xs.take a.length
  | _, _, _, .seq f g, xs => depthOut g (depthOut f xs)
  | _, _, _, .par (a := a) f g, xs => depthOut f (xs.take a.length) ++ depthOut g (xs.drop a.length)
  | _, _, _, .reparam _ f, xs => depthOut f xs
  | _, _, _, .scan (S := S) (x := x) (y := y) T cell, xs =>
      if T = 0 then xs.take S.length ++ [(0, false)]
      else
        let c := maxDepth (depthOut cell (List.replicate (S ++ [x]).length (0, false)))
        List.replicate (S ++ [y]).length
          (maxDepth xs + (if S.isEmpty then c else T * c), false)

/-- Depth: the largest number of parametrized operations on a path from an input wire to an
output wire, computed per wire (`depthOut`), so it does not depend on where parameters are
loaded. It is a property of the term and of its atom granularity: a layer-level atom
(attention, layer norm, a selective-SSM update) counts one. -/
def depth {ps ins outs : List Shape} (t : Arch ps ins outs) : ℕ :=
  maxDepth (t.depthOut (List.replicate ins.length (0, false)))

/-- Width: the largest number of scalars carried at once by the wires of any stage. The cell of
a zero-step scan never runs and does not count. -/
def width : {ps ins outs : List Shape} → Arch ps ins outs → ℕ
  | _, _, _, .atom (ins := ins) (outs := outs) _ => max (wireSize ins) (wireSize outs)
  | _, _, _, .id ws => wireSize ws
  | _, _, _, .copy ws => wireSize (ws ++ ws)
  | _, _, _, .drop ws => wireSize ws
  | _, _, _, .swap a b => wireSize (a ++ b)
  | _, _, _, .seq f g => max (width f) (width g)
  | _, _, _, .par f g => width f + width g
  | _, _, _, .reparam _ f => width f
  | _, _, _, .scan (S := S) (x := x) (y := y) T cell =>
      max (if T = 0 then 0 else width cell)
        (max (wireSize (S ++ [.dim T x])) (wireSize (S ++ [.dim T y])))

/-- Composition does not add width. -/
theorem width_seq {ps₁ ps₂ a b c : List Shape} (f : Arch ps₁ a b) (g : Arch ps₂ b c) :
    (seq f g).width = max f.width g.width := rfl

/-- A stateless scan over `T > 0` steps (a map over the sequence) has the depth of its cell. -/
theorem depth_scan_stateless {ps : List Shape} {x y : Shape} {T : ℕ} (hT : 0 < T)
    (cell : Arch ps ([] ++ [x]) ([] ++ [y])) : (scan (S := []) T cell).depth = cell.depth := by
  simp [depth, depthOut, Nat.pos_iff_ne_zero.mp hT, maxDepth]

/-- A zero-step scan has depth zero: its cell never runs. -/
theorem depth_scan_zero {ps S : List Shape} {x y : Shape} (cell : Arch ps (S ++ [x]) (S ++ [y])) :
    (scan 0 cell).depth = 0 := by
  have h0 : ∀ n, (List.replicate n ((0 : ℕ), false)).foldl (fun m w => max m w.1) 0 = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simpa [List.replicate_succ'] using ih
  simp [depth, depthOut, maxDepth, List.take_replicate, h0]

/-- The cell of a zero-step scan does not contribute width. -/
theorem width_scan_zero {ps S : List Shape} {x y : Shape} (cell : Arch ps (S ++ [x]) (S ++ [y])) :
    (scan 0 cell).width = max (wireSize (S ++ [.dim 0 x])) (wireSize (S ++ [.dim 0 y])) := by
  simp [width]

/-! ## Liveness and subterms

A subterm is *live* when some output of the whole term depends on its outputs through the wiring
(`needIn` is the syntactic dependency of input wires on output wires). Features of a term are
read only at live subterms, so a branch whose outputs are all discarded (`drop`) does not count.
Liveness is syntactic: it does not detect semantic cancellations such as `x - x`. -/

/-- The input wires needed to produce the output wires marked in `N` (one flag per wire). -/
def needIn : {ps ins outs : List Shape} → Arch ps ins outs → List Bool → List Bool
  | _, _, _, .atom (ins := ins) _, N => List.replicate ins.length (N.any (fun b => b))
  | _, _, _, .id _, N => N
  | _, _, _, .copy ws, N => List.zipWith (· || ·) (N.take ws.length) (N.drop ws.length)
  | _, _, _, .drop ws, _ => List.replicate ws.length false
  | _, _, _, .swap _ b, N => N.drop b.length ++ N.take b.length
  | _, _, _, .seq f g, N => needIn f (needIn g N)
  | _, _, _, .par (b := b) f g, N => needIn f (N.take b.length) ++ needIn g (N.drop b.length)
  | _, _, _, .reparam _ f, N => needIn f N
  | _, _, _, .scan (S := S) (x := x) T _, N =>
      if T = 0 then N.take S.length ++ [false]
      else List.replicate (S ++ [x]).length (N.any (fun b => b))

/-- Some live subterm of `t` (possibly `t` itself), given the needed outputs `N`, satisfies `P`. -/
def LiveAny (P : ∀ {ps ins outs : List Shape}, Arch ps ins outs → Prop) :
    {ps ins outs : List Shape} → Arch ps ins outs → List Bool → Prop
  | _, _, _, .seq f g, N =>
      (N.any (fun b => b) = true ∧ P (.seq f g)) ∨ LiveAny P f (needIn g N) ∨ LiveAny P g N
  | _, _, _, .par (b := b) f g, N =>
      (N.any (fun b => b) = true ∧ P (.par f g)) ∨ LiveAny P f (N.take b.length) ∨
        LiveAny P g (N.drop b.length)
  | _, _, _, .reparam r f, N => (N.any (fun b => b) = true ∧ P (.reparam r f)) ∨ LiveAny P f N
  | _, _, _, .scan (S := S) (y := y) T cell, N =>
      N.any (fun b => b) = true ∧
        (P (.scan T cell) ∨ (T ≠ 0 ∧ LiveAny P cell (List.replicate (S ++ [y]).length true)))
  | _, _, _, t, N => N.any (fun b => b) = true ∧ P t

/-- The parameter slots needed to produce the output wires marked in `N` (one flag per slot). -/
def needParam : {ps ins outs : List Shape} → Arch ps ins outs → List Bool → List Bool
  | _, _, _, .atom (ps := ps) _, N => List.replicate ps.length (N.any (fun b => b))
  | _, _, _, .id _, _ => []
  | _, _, _, .copy _, _ => []
  | _, _, _, .drop _, _ => []
  | _, _, _, .swap _ _, _ => []
  | _, _, _, .seq f g, N => needParam f (needIn g N) ++ needParam g N
  | _, _, _, .par (b := b) f g, N =>
      needParam f (N.take b.length) ++ needParam g (N.drop b.length)
  | _, _, _, .reparam (ps := ps) r f, N =>
      (List.range ps.length).map fun i =>
        (r.sources.zip (needParam f N)).any fun p => p.2 && p.1 == i
  | _, _, _, .scan (ps := ps) (S := S) (y := y) T cell, N =>
      if T = 0 then List.replicate ps.length false
      else if N.any (fun b => b) then needParam cell (List.replicate (S ++ [y]).length true)
      else List.replicate ps.length false

/-- Some live reparameterization of `t` (given the needed outputs `N`) reads one parameter tensor
in two slots that live outputs both need. -/
def TiedAt : {ps ins outs : List Shape} → Arch ps ins outs → List Bool → Prop
  | _, _, _, .seq f g, N => TiedAt f (needIn g N) ∨ TiedAt g N
  | _, _, _, .par (b := b) f g, N => TiedAt f (N.take b.length) ∨ TiedAt g (N.drop b.length)
  | _, _, _, .reparam r f, N => r.SharesAt (needParam f N) ∨ TiedAt f N
  | _, _, _, .scan (S := S) (y := y) T cell, N =>
      T ≠ 0 ∧ N.any (fun b => b) = true ∧ TiedAt cell (List.replicate (S ++ [y]).length true)
  | _, _, _, _, _ => False

/-- Some live subterm of `t` satisfies `P` (all outputs of `t` are needed). -/
def Live (P : ∀ {ps ins outs : List Shape}, Arch ps ins outs → Prop)
    {ps ins outs : List Shape} (t : Arch ps ins outs) : Prop :=
  t.LiveAny P (List.replicate outs.length true)

/-- `t.Contains u`: the term `u` (with its shape indices) occurs as a live subterm of `t`. -/
def Contains {ps ins outs : List Shape} (t : Arch ps ins outs)
    {ps' ins' outs' : List Shape} (u : Arch ps' ins' outs') : Prop :=
  t.Live fun {ps₁ ins₁ outs₁} v =>
    (⟨ps₁, ins₁, outs₁, v⟩ : Σ a b c, Arch a b c) = ⟨ps', ins', outs', u⟩

/-- The head constructor of a term (with the kind of its atom). -/
inductive Head where
  | atom (t : AtomTag) | id | copy | drop | swap | seq | par | reparam | scan
  deriving DecidableEq

/-- The head constructor of a term. -/
def head : {ps ins outs : List Shape} → Arch ps ins outs → Head
  | _, _, _, .atom a => .atom a.tag
  | _, _, _, .id _ => .id
  | _, _, _, .copy _ => .copy
  | _, _, _, .drop _ => .drop
  | _, _, _, .swap _ _ => .swap
  | _, _, _, .seq _ _ => .seq
  | _, _, _, .par _ _ => .par
  | _, _, _, .reparam _ _ => .reparam
  | _, _, _, .scan _ _ => .scan

/-- Equal terms (with their indices) have the same head. -/
theorem head_eq_of_sigma_eq {ps ins outs ps' ins' outs' : List Shape} {v : Arch ps ins outs}
    {u : Arch ps' ins' outs'}
    (h : (⟨ps, ins, outs, v⟩ : Σ a b c, Arch a b c) = ⟨ps', ins', outs', u⟩) :
    v.head = u.head := by
  cases h
  rfl

/-- A term whose outputs are needed and which satisfies `P` is a live subterm of itself. -/
theorem liveAny_self (P : ∀ {ps ins outs : List Shape}, Arch ps ins outs → Prop)
    {ps ins outs : List Shape} (t : Arch ps ins outs) (N : List Bool)
    (hN : N.any (fun b => b) = true) (hP : P t) : t.LiveAny P N := by
  cases t <;> unfold LiveAny <;>
    first | exact ⟨hN, hP⟩ | exact Or.inl ⟨hN, hP⟩ | exact ⟨hN, Or.inl hP⟩

/-- A term with at least one output wire contains itself. -/
theorem contains_self {ps ins outs : List Shape} (t : Arch ps ins outs)
    (hout : outs ≠ []) : t.Contains t := by
  apply liveAny_self _ t _ _ rfl
  cases outs with
  | nil => exact absurd rfl hout
  | cons _ _ => simp [List.replicate_succ]

end Arch

end OpenTheory.Grammar
