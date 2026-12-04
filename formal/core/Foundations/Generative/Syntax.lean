import Foundations.Generative.Context

/-! # Single non-mutual canonical de Bruijn AST (`RawNode`), `size`, `boolDepth`, and `unpack`

Uses one plain unindexed inductive `RawNode nSorts` covering terms, argument spines
(`argNil`/`argCons`), set comprehension (`sep`), atomic/relational formulas (`eq`/`pred`), and
bounded boolean/quantifier formulas — avoiding `mutual ... end` blocks (parser constraint B5)
and GADT dependent casts while yielding instant `DecidableEq`, `Repr`, and fast kernel reduction.
-/

namespace OpenTheory.Generative

/-- Canonical de Bruijn AST node for terms, argument spines, and formulas. -/
inductive RawNode (nSorts : Nat) where
  | var (idx : Nat)
  | op (opIdx : Nat) (args : RawNode nSorts)
  | sep (elemTy : Ty nSorts) (body : RawNode nSorts)
  | argNil
  | argCons (head tail : RawNode nSorts)
  | eq (ty : Ty nSorts) (lhs rhs : RawNode nSorts)
  | pred (predIdx : Nat) (args : RawNode nSorts)
  | top
  | bot
  | not (φ : RawNode nSorts)
  | and (φ ψ : RawNode nSorts)
  | or (φ ψ : RawNode nSorts)
  | imp (φ ψ : RawNode nSorts)
  | iff (φ ψ : RawNode nSorts)
  | all (ty : Ty nSorts) (body : RawNode nSorts)
  | ex (ty : Ty nSorts) (body : RawNode nSorts)
  deriving DecidableEq, Repr

/-- Complexity measure `nodeSize sig e`. Every term and formula has strictly positive size `≥ 1`;
only `argNil` has size `0` (always wrapped by `op`/`pred` whose `cost ≥ 1`). -/
def nodeSize (sig : Sig) : RawNode sig.nSorts → Nat
  | .var _ => 1
  | .op opIdx args =>
      let c := match sig.ops[opIdx]? with | some d => d.cost | none => 1
      c + nodeSize sig args
  | .sep _ body => 1 + nodeSize sig body
  | .argNil => 0
  | .argCons h t => nodeSize sig h + nodeSize sig t
  | .eq _ l r => 1 + nodeSize sig l + nodeSize sig r
  | .pred predIdx args =>
      let c := match sig.preds[predIdx]? with | some d => d.cost | none => 1
      c + nodeSize sig args
  | .top => 1
  | .bot => 1
  | .not φ => 1 + nodeSize sig φ
  | .and φ ψ => 1 + nodeSize sig φ + nodeSize sig ψ
  | .or φ ψ => 1 + nodeSize sig φ + nodeSize sig ψ
  | .imp φ ψ => 1 + nodeSize sig φ + nodeSize sig ψ
  | .iff φ ψ => 1 + nodeSize sig φ + nodeSize sig ψ
  | .all _ body => 1 + nodeSize sig body
  | .ex _ body => 1 + nodeSize sig body

/-- Stratification depth `boolDepth`: `0` on pure atomic/relational formulas (`eq`, `pred`) and
terms; increments by `1` on propositional connectives and quantifiers (anti-tautology budget). -/
def boolDepth {nSorts : Nat} : RawNode nSorts → Nat
  | .var _ => 0
  | .op _ args => boolDepth args
  | .sep _ body => boolDepth body
  | .argNil => 0
  | .argCons h t => max (boolDepth h) (boolDepth t)
  | .eq _ l r => max (boolDepth l) (boolDepth r)
  | .pred _ args => boolDepth args
  | .top => 1
  | .bot => 1
  | .not φ => 1 + boolDepth φ
  | .and φ ψ => 1 + max (boolDepth φ) (boolDepth ψ)
  | .or φ ψ => 1 + max (boolDepth φ) (boolDepth ψ)
  | .imp φ ψ => 1 + max (boolDepth φ) (boolDepth ψ)
  | .iff φ ψ => 1 + max (boolDepth φ) (boolDepth ψ)
  | .all _ body => 1 + boolDepth body
  | .ex _ body => 1 + boolDepth body

/-- Lift a `RawNode` along a base-sort count inclusion `h : n₀ ≤ n₁`. -/
def RawNode.lift {n₀ n₁ : Nat} (h : n₀ ≤ n₁) : RawNode n₀ → RawNode n₁
  | .var i => .var i
  | .op i args => .op i (args.lift h)
  | .sep τ body => .sep (τ.lift h) (body.lift h)
  | .argNil => .argNil
  | .argCons hd tl => .argCons (hd.lift h) (tl.lift h)
  | .eq τ l r => .eq (τ.lift h) (l.lift h) (r.lift h)
  | .pred i args => .pred i (args.lift h)
  | .top => .top
  | .bot => .bot
  | .not φ => .not (φ.lift h)
  | .and φ ψ => .and (φ.lift h) (ψ.lift h)
  | .or φ ψ => .or (φ.lift h) (ψ.lift h)
  | .imp φ ψ => .imp (φ.lift h) (ψ.lift h)
  | .iff φ ψ => .iff (φ.lift h) (ψ.lift h)
  | .all τ body => .all (τ.lift h) (body.lift h)
  | .ex τ body => .ex (τ.lift h) (body.lift h)

theorem RawNode.lift_injective {n₀ n₁ : Nat} (h : n₀ ≤ n₁) :
    Function.Injective (RawNode.lift h) := by
  intro a b hab
  induction a generalizing b with
  | var i =>
    cases b with
    | var j => simpa [RawNode.lift] using hab
    | _ => simp [RawNode.lift] at hab
  | op i args ih =>
    cases b with
    | op j args' =>
      simp only [RawNode.lift, RawNode.op.injEq] at hab
      exact congrArg₂ RawNode.op hab.1 (ih hab.2)
    | _ => simp [RawNode.lift] at hab
  | sep τ body ih =>
    cases b with
    | sep τ' body' =>
      simp only [RawNode.lift, RawNode.sep.injEq] at hab
      exact congrArg₂ RawNode.sep (Ty.lift_injective h hab.1) (ih hab.2)
    | _ => simp [RawNode.lift] at hab
  | argNil =>
    cases b with
    | argNil => rfl
    | _ => simp [RawNode.lift] at hab
  | argCons hd tl ih1 ih2 =>
    cases b with
    | argCons hd' tl' =>
      simp only [RawNode.lift, RawNode.argCons.injEq] at hab
      exact congrArg₂ RawNode.argCons (ih1 hab.1) (ih2 hab.2)
    | _ => simp [RawNode.lift] at hab
  | eq τ l r ih1 ih2 =>
    cases b with
    | eq τ' l' r' =>
      simp only [RawNode.lift, RawNode.eq.injEq] at hab
      rw [Ty.lift_injective h hab.1, ih1 hab.2.1, ih2 hab.2.2]
    | _ => simp [RawNode.lift] at hab
  | pred i args ih =>
    cases b with
    | pred j args' =>
      simp only [RawNode.lift, RawNode.pred.injEq] at hab
      exact congrArg₂ RawNode.pred hab.1 (ih hab.2)
    | _ => simp [RawNode.lift] at hab
  | top =>
    cases b with
    | top => rfl
    | _ => simp [RawNode.lift] at hab
  | bot =>
    cases b with
    | bot => rfl
    | _ => simp [RawNode.lift] at hab
  | not φ ih =>
    cases b with
    | not φ' =>
      simp only [RawNode.lift, RawNode.not.injEq] at hab
      exact congrArg RawNode.not (ih hab)
    | _ => simp [RawNode.lift] at hab
  | and φ ψ ih1 ih2 =>
    cases b with
    | and φ' ψ' =>
      simp only [RawNode.lift, RawNode.and.injEq] at hab
      exact congrArg₂ RawNode.and (ih1 hab.1) (ih2 hab.2)
    | _ => simp [RawNode.lift] at hab
  | or φ ψ ih1 ih2 =>
    cases b with
    | or φ' ψ' =>
      simp only [RawNode.lift, RawNode.or.injEq] at hab
      exact congrArg₂ RawNode.or (ih1 hab.1) (ih2 hab.2)
    | _ => simp [RawNode.lift] at hab
  | imp φ ψ ih1 ih2 =>
    cases b with
    | imp φ' ψ' =>
      simp only [RawNode.lift, RawNode.imp.injEq] at hab
      exact congrArg₂ RawNode.imp (ih1 hab.1) (ih2 hab.2)
    | _ => simp [RawNode.lift] at hab
  | iff φ ψ ih1 ih2 =>
    cases b with
    | iff φ' ψ' =>
      simp only [RawNode.lift, RawNode.iff.injEq] at hab
      exact congrArg₂ RawNode.iff (ih1 hab.1) (ih2 hab.2)
    | _ => simp [RawNode.lift] at hab
  | all τ body ih =>
    cases b with
    | all τ' body' =>
      simp only [RawNode.lift, RawNode.all.injEq] at hab
      exact congrArg₂ RawNode.all (Ty.lift_injective h hab.1) (ih hab.2)
    | _ => simp [RawNode.lift] at hab
  | ex τ body ih =>
    cases b with
    | ex τ' body' =>
      simp only [RawNode.lift, RawNode.ex.injEq] at hab
      exact congrArg₂ RawNode.ex (Ty.lift_injective h hab.1) (ih hab.2)
    | _ => simp [RawNode.lift] at hab

theorem RawNode.lift_boolDepth {n₀ n₁ : Nat} (h : n₀ ≤ n₁) (e : RawNode n₀) :
    boolDepth (e.lift h) = boolDepth e := by
  induction e <;> simp [RawNode.lift, boolDepth, *]

end OpenTheory.Generative

