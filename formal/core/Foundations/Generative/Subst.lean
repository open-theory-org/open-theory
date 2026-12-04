import Foundations.Generative.Typing

/-! # Capture-avoiding de Bruijn renaming and substitution (`rename`, `subst0`)

Provides renaming and single-variable substitution on `RawNode`, proves typing preservation
(`NodeWF.rename`, `NodeWF.subst`, `NodeWF.subst0`), and implements properly shifted hereditary
outer-horn unpacking `unpackShifted` (`ML-2`, `ML-8`).
-/

namespace OpenTheory.Generative

/-- Lift a variable renaming under one new binder (`0 ↦ 0`, `n + 1 ↦ ρ n + 1`). -/
def liftRen (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => ρ n + 1

/-- Capture-avoiding de Bruijn variable renaming on `RawNode`. -/
def RawNode.rename {nSorts : Nat} (ρ : Nat → Nat) : RawNode nSorts → RawNode nSorts
  | .var i => .var (ρ i)
  | .op i args => .op i (args.rename ρ)
  | .sep τ body => .sep τ (body.rename (liftRen ρ))
  | .argNil => .argNil
  | .argCons hd tl => .argCons (hd.rename ρ) (tl.rename ρ)
  | .eq τ l r => .eq τ (l.rename ρ) (r.rename ρ)
  | .pred i args => .pred i (args.rename ρ)
  | .top => .top
  | .bot => .bot
  | .not φ => .not (φ.rename ρ)
  | .and φ ψ => .and (φ.rename ρ) (ψ.rename ρ)
  | .or φ ψ => .or (φ.rename ρ) (ψ.rename ρ)
  | .imp φ ψ => .imp (φ.rename ρ) (ψ.rename ρ)
  | .iff φ ψ => .iff (φ.rename ρ) (ψ.rename ρ)
  | .all τ body => .all τ (body.rename (liftRen ρ))
  | .ex τ body => .ex τ (body.rename (liftRen ρ))

/-- Shift every free de Bruijn index up by 1 when entering one binder. -/
def RawNode.shift1 {nSorts : Nat} (e : RawNode nSorts) : RawNode nSorts :=
  e.rename (fun i => i + 1)

/-- Lift a substitution under one new binder. -/
def liftSubst {nSorts : Nat} (σ : Nat → RawNode nSorts) : Nat → RawNode nSorts
  | 0 => .var 0
  | n + 1 => (σ n).shift1

/-- Capture-avoiding parallel de Bruijn substitution on `RawNode`. -/
def RawNode.subst {nSorts : Nat} (σ : Nat → RawNode nSorts) : RawNode nSorts → RawNode nSorts
  | .var i => σ i
  | .op i args => .op i (args.subst σ)
  | .sep τ body => .sep τ (body.subst (liftSubst σ))
  | .argNil => .argNil
  | .argCons hd tl => .argCons (hd.subst σ) (tl.subst σ)
  | .eq τ l r => .eq τ (l.subst σ) (r.subst σ)
  | .pred i args => .pred i (args.subst σ)
  | .top => .top
  | .bot => .bot
  | .not φ => .not (φ.subst σ)
  | .and φ ψ => .and (φ.subst σ) (ψ.subst σ)
  | .or φ ψ => .or (φ.subst σ) (ψ.subst σ)
  | .imp φ ψ => .imp (φ.subst σ) (ψ.subst σ)
  | .iff φ ψ => .iff (φ.subst σ) (ψ.subst σ)
  | .all τ body => .all τ (body.subst (liftSubst σ))
  | .ex τ body => .ex τ (body.subst (liftSubst σ))

/-- Single-variable substitution replacing bound variable `0` with `u` and lowering higher indices. -/
def subst0Map {nSorts : Nat} (u : RawNode nSorts) : Nat → RawNode nSorts
  | 0 => u
  | n + 1 => .var n

def RawNode.subst0 {nSorts : Nat} (e u : RawNode nSorts) : RawNode nSorts :=
  e.subst (subst0Map u)

/-- Typing preservation for capture-avoiding renaming. -/
theorem NodeWF.rename {sig : Sig} {active : List (StructDecl sig.nSorts)}
    {env₁ env₂ : List (Ty sig.nSorts)} {ρ : Nat → Nat}
    {g : TypingGoal sig.nSorts} {e : RawNode sig.nSorts}
    (h : NodeWF sig active env₁ g e)
    (hρ : ∀ i τ, env₁[i]? = some τ → env₂[ρ i]? = some τ) :
    NodeWF sig active env₂ g (e.rename ρ) := by
  induction h generalizing env₂ ρ with
  | var hv => exact NodeWF.var (hρ _ _ hv)
  | op hd hreq _ ih => exact NodeWF.op hd hreq (ih hρ)
  | sep hsep _ ih =>
    refine NodeWF.sep hsep (ih (env₂ := _ :: env₂) (ρ := liftRen ρ) ?_)
    intro i τ hi
    cases i with
    | zero => simpa [liftRen] using hi
    | succ j => simpa [liftRen] using hρ j τ (by simpa using hi)
  | argNil => exact NodeWF.argNil
  | argCons _ _ ih1 ih2 => exact NodeWF.argCons (ih1 hρ) (ih2 hρ)
  | eq heq _ _ ih1 ih2 => exact NodeWF.eq heq (ih1 hρ) (ih2 hρ)
  | pred hd hreq _ ih => exact NodeWF.pred hd hreq (ih hρ)
  | top => exact NodeWF.top
  | bot => exact NodeWF.bot
  | not _ ih => exact NodeWF.not (ih hρ)
  | and _ _ ih1 ih2 => exact NodeWF.and (ih1 hρ) (ih2 hρ)
  | or _ _ ih1 ih2 => exact NodeWF.or (ih1 hρ) (ih2 hρ)
  | imp _ _ ih1 ih2 => exact NodeWF.imp (ih1 hρ) (ih2 hρ)
  | iff _ _ ih1 ih2 => exact NodeWF.iff (ih1 hρ) (ih2 hρ)
  | all hq _ ih =>
    refine NodeWF.all hq (ih (env₂ := _ :: env₂) (ρ := liftRen ρ) ?_)
    intro i τ hi
    cases i with
    | zero => simpa [liftRen] using hi
    | succ j => simpa [liftRen] using hρ j τ (by simpa using hi)
  | ex hq _ ih =>
    refine NodeWF.ex hq (ih (env₂ := _ :: env₂) (ρ := liftRen ρ) ?_)
    intro i τ hi
    cases i with
    | zero => simpa [liftRen] using hi
    | succ j => simpa [liftRen] using hρ j τ (by simpa using hi)

theorem NodeWF.shift1 {sig : Sig} {active : List (StructDecl sig.nSorts)}
    {env : List (Ty sig.nSorts)} {τ₀ : Ty sig.nSorts}
    {g : TypingGoal sig.nSorts} {e : RawNode sig.nSorts}
    (h : NodeWF sig active env g e) :
    NodeWF sig active (τ₀ :: env) g e.shift1 :=
  h.rename (fun _ _ hi => by simpa using hi)

/-- Typing preservation for parallel substitution. -/
theorem NodeWF.subst {sig : Sig} {active : List (StructDecl sig.nSorts)}
    {env₁ env₂ : List (Ty sig.nSorts)} {σ : Nat → RawNode sig.nSorts}
    {g : TypingGoal sig.nSorts} {e : RawNode sig.nSorts}
    (h : NodeWF sig active env₁ g e)
    (hσ : ∀ i τ, env₁[i]? = some τ → HasType sig active env₂ (σ i) τ) :
    NodeWF sig active env₂ g (e.subst σ) := by
  induction h generalizing env₂ σ with
  | var hv => exact hσ _ _ hv
  | op hd hreq _ ih => exact NodeWF.op hd hreq (ih hσ)
  | sep hsep _ ih =>
    refine NodeWF.sep hsep (ih (env₂ := _ :: env₂) (σ := liftSubst σ) ?_)
    intro i τ hi
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      exact NodeWF.var (by simp)
    | succ j =>
      simp only [List.getElem?_cons_succ] at hi
      exact (hσ j τ hi).shift1
  | argNil => exact NodeWF.argNil
  | argCons _ _ ih1 ih2 => exact NodeWF.argCons (ih1 hσ) (ih2 hσ)
  | eq heq _ _ ih1 ih2 => exact NodeWF.eq heq (ih1 hσ) (ih2 hσ)
  | pred hd hreq _ ih => exact NodeWF.pred hd hreq (ih hσ)
  | top => exact NodeWF.top
  | bot => exact NodeWF.bot
  | not _ ih => exact NodeWF.not (ih hσ)
  | and _ _ ih1 ih2 => exact NodeWF.and (ih1 hσ) (ih2 hσ)
  | or _ _ ih1 ih2 => exact NodeWF.or (ih1 hσ) (ih2 hσ)
  | imp _ _ ih1 ih2 => exact NodeWF.imp (ih1 hσ) (ih2 hσ)
  | iff _ _ ih1 ih2 => exact NodeWF.iff (ih1 hσ) (ih2 hσ)
  | all hq _ ih =>
    refine NodeWF.all hq (ih (env₂ := _ :: env₂) (σ := liftSubst σ) ?_)
    intro i τ hi
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      exact NodeWF.var (by simp)
    | succ j =>
      simp only [List.getElem?_cons_succ] at hi
      exact (hσ j τ hi).shift1
  | ex hq _ ih =>
    refine NodeWF.ex hq (ih (env₂ := _ :: env₂) (σ := liftSubst σ) ?_)
    intro i τ hi
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      exact NodeWF.var (by simp)
    | succ j =>
      simp only [List.getElem?_cons_succ] at hi
      exact (hσ j τ hi).shift1

/-- Typing preservation for single-variable substitution `subst0`. -/
theorem NodeWF.subst0 {sig : Sig} {active : List (StructDecl sig.nSorts)}
    {env : List (Ty sig.nSorts)} {τ₀ : Ty sig.nSorts}
    {u : RawNode sig.nSorts} {g : TypingGoal sig.nSorts} {e : RawNode sig.nSorts}
    (he : NodeWF sig active (τ₀ :: env) g e)
    (hu : HasType sig active env u τ₀) :
    NodeWF sig active env g (e.subst0 u) := by
  unfold RawNode.subst0
  refine he.subst ?_
  intro i τ hi
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi
    exact hu
  | succ j =>
    simp only [List.getElem?_cons_succ] at hi
    exact NodeWF.var hi

/-- Properly de-Bruijn-shifted hereditary outer-horn unpacking (`ML-2`):
unpacks outer `∀`, `P → Q` (stopping ONLY when `Q = ⊥`, i.e., syntactic negation `P → ⊥`, so
`∅ ⊢ InconsistentP → ¬R` still unpacks `InconsistentP` and cannot launder vacuity!), and `∧`,
shifting accumulated hypotheses by `shift1` whenever crossing a universal binder. -/
def RawNode.unpackShifted {nSorts : Nat} (env : List (Ty nSorts))
    (hyps : List (RawNode nSorts)) : RawNode nSorts → List (List (Ty nSorts) × List (RawNode nSorts))
  | .all τ body =>
      body.unpackShifted (τ :: env) (hyps.map RawNode.shift1)
  | .imp _ .bot => [(env, hyps)]
  | .imp p q => q.unpackShifted env (hyps ++ [p])
  | .and φ ψ => φ.unpackShifted env hyps ++ ψ.unpackShifted env hyps
  | _ => [(env, hyps)]

end OpenTheory.Generative

