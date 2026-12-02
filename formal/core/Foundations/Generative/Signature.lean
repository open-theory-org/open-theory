import Mathlib.Data.List.Nodup

/-! # Finite budgeted signatures for the generative theory-exploration core

Defines `Ty`, sort-indexed structural capability declarations `StructDecl`, plain computable
`OpDecl`/`PredDecl`/`Sig` (with zero `Prop` fields so `DecidableEq`/`Repr` derive cleanly and
JSON export is 1-to-1), separate `Sig.WF : Prop`, and signature inclusion `SubSig`.
-/

namespace OpenTheory.Generative

/-- Types indexed intrinsically by `Fin nSorts`, ruling out ghost base sorts by construction. -/
inductive Ty (nSorts : Nat) where
  | base (i : Fin nSorts)
  | prod (a b : Ty nSorts)
  | arrow (a b : Ty nSorts)
  | set (a : Ty nSorts)
  deriving DecidableEq, Repr

/-- Strictly positive structural size of a type. -/
def Ty.size {nSorts : Nat} : Ty nSorts → Nat
  | .base _ => 1
  | .prod a b => 1 + a.size + b.size
  | .arrow a b => 1 + a.size + b.size
  | .set a => 1 + a.size

theorem Ty.size_pos {nSorts : Nat} (τ : Ty nSorts) : 1 ≤ τ.size := by
  cases τ <;> simp [Ty.size] <;> omega

/-- Lift a type along an inclusion of base-sort counts `h : n₀ ≤ n₁`. -/
def Ty.lift {n₀ n₁ : Nat} (h : n₀ ≤ n₁) : Ty n₀ → Ty n₁
  | .base i => .base ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩
  | .prod a b => .prod (a.lift h) (b.lift h)
  | .arrow a b => .arrow (a.lift h) (b.lift h)
  | .set a => .set (a.lift h)

theorem Ty.lift_injective {n₀ n₁ : Nat} (h : n₀ ≤ n₁) : Function.Injective (Ty.lift h) := by
  intro a b hab
  induction a generalizing b with
  | base i =>
    cases b with
    | base j =>
      simp only [Ty.lift, Ty.base.injEq, Fin.mk.injEq] at hab
      exact congrArg Ty.base (Fin.ext hab)
    | _ => simp [Ty.lift] at hab
  | prod a₁ a₂ ih₁ ih₂ =>
    cases b with
    | prod b₁ b₂ =>
      simp only [Ty.lift, Ty.prod.injEq] at hab
      exact congrArg₂ Ty.prod (ih₁ hab.1) (ih₂ hab.2)
    | _ => simp [Ty.lift] at hab
  | arrow a₁ a₂ ih₁ ih₂ =>
    cases b with
    | arrow b₁ b₂ =>
      simp only [Ty.lift, Ty.arrow.injEq] at hab
      exact congrArg₂ Ty.arrow (ih₁ hab.1) (ih₂ hab.2)
    | _ => simp [Ty.lift] at hab
  | set a₁ ih₁ =>
    cases b with
    | set b₁ =>
      simp only [Ty.lift, Ty.set.injEq] at hab
      exact congrArg Ty.set (ih₁ hab)
    | _ => simp [Ty.lift] at hab

theorem Ty.lift_size {n₀ n₁ : Nat} (h : n₀ ≤ n₁) (τ : Ty n₀) : (τ.lift h).size = τ.size := by
  induction τ with
  | base _ => rfl
  | prod a b iha ihb => simp [Ty.lift, Ty.size, iha, ihb]
  | arrow a b iha ihb => simp [Ty.lift, Ty.size, iha, ihb]
  | set a iha => simp [Ty.lift, Ty.size, iha]

/-- Explicit mathematical capability kinds declared in contexts (never silently injected). -/
inductive StructKind where
  | nonempty
  | topological
  | metric
  | measurable
  | borel
  | measurableSingleton
  | probSpace
  | costModel
  | group
  | normed
  | paramScaling
  | initLaw
  | evalMetric
  | flowDynamics
  | singular
  | whiteBoxRep
  | oracleClass
  deriving DecidableEq, Repr

/-- Sort-indexed capability requirement (e.g. `metric [X]` vs `metric [Z]`). -/
structure StructDecl (nSorts : Nat) where
  kind : StructKind
  targetSorts : List (Ty nSorts)
  deriving DecidableEq, Repr

def StructDecl.lift {n₀ n₁ : Nat} (h : n₀ ≤ n₁) (s : StructDecl n₀) : StructDecl n₁ :=
  { kind := s.kind, targetSorts := s.targetSorts.map (Ty.lift h) }

/-- Operator declaration with definitional positive cost `extraCost + 1 ≥ 1` (zero `Prop` fields). -/
structure OpDecl (nSorts : Nat) where
  id : String
  argTys : List (Ty nSorts)
  retTy : Ty nSorts
  extraCost : Nat
  reqStructs : List (StructDecl nSorts)
  deriving DecidableEq, Repr

def OpDecl.cost {nSorts : Nat} (d : OpDecl nSorts) : Nat := d.extraCost + 1

theorem OpDecl.cost_pos {nSorts : Nat} (d : OpDecl nSorts) : 1 ≤ d.cost :=
  Nat.succ_le_succ (Nat.zero_le d.extraCost)

def OpDecl.lift {n₀ n₁ : Nat} (h : n₀ ≤ n₁) (d : OpDecl n₀) : OpDecl n₁ :=
  { id := d.id
    argTys := d.argTys.map (Ty.lift h)
    retTy := d.retTy.lift h
    extraCost := d.extraCost
    reqStructs := d.reqStructs.map (StructDecl.lift h) }

/-- Predicate declaration with definitional positive cost `extraCost + 1 ≥ 1` (zero `Prop` fields). -/
structure PredDecl (nSorts : Nat) where
  id : String
  argTys : List (Ty nSorts)
  extraCost : Nat
  reqStructs : List (StructDecl nSorts)
  deriving DecidableEq, Repr

def PredDecl.cost {nSorts : Nat} (d : PredDecl nSorts) : Nat := d.extraCost + 1

theorem PredDecl.cost_pos {nSorts : Nat} (d : PredDecl nSorts) : 1 ≤ d.cost :=
  Nat.succ_le_succ (Nat.zero_le d.extraCost)

def PredDecl.lift {n₀ n₁ : Nat} (h : n₀ ≤ n₁) (d : PredDecl n₀) : PredDecl n₁ :=
  { id := d.id
    argTys := d.argTys.map (Ty.lift h)
    extraCost := d.extraCost
    reqStructs := d.reqStructs.map (StructDecl.lift h) }

/-- Plain computable finite budgeted signature (zero `Prop` fields). -/
structure Sig where
  baseSorts : List String
  ops : List (OpDecl baseSorts.length)
  preds : List (PredDecl baseSorts.length)
  quantTys : List (Ty baseSorts.length)
  eqTys : List (Ty baseSorts.length)
  sepTys : List (Ty baseSorts.length)
  deriving DecidableEq, Repr

abbrev Sig.nSorts (sig : Sig) : Nat := sig.baseSorts.length

/-- Well-formedness invariants of a finite signature (separated into `Prop`). -/
structure Sig.WF (sig : Sig) : Prop where
  nodup_base : sig.baseSorts.Nodup
  nodup_ops : (sig.ops.map OpDecl.id).Nodup
  nodup_preds : (sig.preds.map PredDecl.id).Nodup
  nodup_quant : sig.quantTys.Nodup
  nodup_eq : sig.eqTys.Nodup
  nodup_sep : sig.sepTys.Nodup

/-- Prefix-preserving signature extension `SubSig sig₀ sig₁`, preserving all `Fin` indices,
costs, and required structures across vocabulary expansion `Σ₀ ⊆ Σ₁`. -/
structure SubSig (sig₀ sig₁ : Sig) : Prop where
  base_prefix : sig₀.baseSorts <+: sig₁.baseSorts
  ops_prefix : sig₀.ops.map (OpDecl.lift base_prefix.length_le) <+: sig₁.ops
  preds_prefix : sig₀.preds.map (PredDecl.lift base_prefix.length_le) <+: sig₁.preds
  quant_sub : ∀ τ ∈ sig₀.quantTys, τ.lift base_prefix.length_le ∈ sig₁.quantTys
  eq_sub : ∀ τ ∈ sig₀.eqTys, τ.lift base_prefix.length_le ∈ sig₁.eqTys
  sep_sub : ∀ τ ∈ sig₀.sepTys, τ.lift base_prefix.length_le ∈ sig₁.sepTys

theorem SubSig.nSorts_le {sig₀ sig₁ : Sig} (h : SubSig sig₀ sig₁) :
    sig₀.nSorts ≤ sig₁.nSorts :=
  h.base_prefix.length_le

theorem SubSig.op_getElem? {sig₀ sig₁ : Sig} (h : SubSig sig₀ sig₁) {i : Nat}
    {d : OpDecl sig₀.nSorts} (hi : sig₀.ops[i]? = some d) :
    sig₁.ops[i]? = some (d.lift h.nSorts_le) := by
  rcases h.ops_prefix with ⟨rest, hrest⟩
  rw [← hrest]
  have hlt : i < sig₀.ops.length := by
    by_contra hge
    have hge' : sig₀.ops.length ≤ i := Nat.le_of_not_lt hge
    simp [List.getElem?_eq_none hge'] at hi
  have hlt' : i < (sig₀.ops.map (OpDecl.lift h.nSorts_le)).length := by
    simpa using hlt
  rw [List.getElem?_append_left hlt', List.getElem?_map, hi]
  rfl

theorem SubSig.pred_getElem? {sig₀ sig₁ : Sig} (h : SubSig sig₀ sig₁) {i : Nat}
    {d : PredDecl sig₀.nSorts} (hi : sig₀.preds[i]? = some d) :
    sig₁.preds[i]? = some (d.lift h.nSorts_le) := by
  rcases h.preds_prefix with ⟨rest, hrest⟩
  rw [← hrest]
  have hlt : i < sig₀.preds.length := by
    by_contra hge
    have hge' : sig₀.preds.length ≤ i := Nat.le_of_not_lt hge
    simp [List.getElem?_eq_none hge'] at hi
  have hlt' : i < (sig₀.preds.map (PredDecl.lift h.nSorts_le)).length := by
    simpa using hlt
  rw [List.getElem?_append_left hlt', List.getElem?_map, hi]
  rfl

end OpenTheory.Generative

