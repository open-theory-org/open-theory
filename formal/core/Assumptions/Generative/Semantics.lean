import Foundations.Generative.Subst

/-! # Universe-polymorphic denotational semantics (`InterpretedSig.{u}`, `CtxModel`) and dual judgments

Separates model families (`CtxModel`) from variable assignments (`Env`), fixing quantifier
polarities (`∀ M ρ` for `Valid`/`Inconsistent`, `∃ M ρ` for `Witnessed`/`Disproved`, `ML-1`,
`MS-5`), supporting `Type 1` (`Models.Grammar.Arch`, `LT-5`), guarding refutation/inconsistency
with explicit `FormWF` (strictly separating syntax/admissibility from semantics), and proving
`denoteNode_rename`, `denoteNode_subst`, `denoteNode_subst0`, and `denoteNode_weaken_free`. -/

namespace OpenTheory.Generative

universe u

/-- Universe-polymorphic interpretation of a finite signature `sig`, indexed by `Fin` (no
dependent `List.Mem` matching). -/
structure InterpretedSig (sig : Sig) where
  tyVal : Fin sig.nSorts → Type u

/-- Denotation of a type `τ : Ty sig.nSorts` into `Type u`. -/
def Ty.denote {sig : Sig} (I : InterpretedSig.{u} sig) : Ty sig.nSorts → Type u
  | .base i => I.tyVal i
  | .prod a b => a.denote I × b.denote I
  | .arrow a b => a.denote I → b.denote I
  | .set a => Set (a.denote I)

/-- Heterogeneous product of denoted argument types (in `Type u`). -/
def ArgsDenote {sig : Sig} (I : InterpretedSig.{u} sig) : List (Ty sig.nSorts) → Type u
  | [] => PUnit.{u + 1}
  | τ :: rest => τ.denote I × ArgsDenote I rest

/-- Full signature interpretation bundling sort carriers, `Fin`-indexed operators, and predicates. -/
structure FullInterp (sig : Sig) extends InterpretedSig.{u} sig where
  opVal : (i : Fin sig.ops.length) →
    ArgsDenote toInterpretedSig sig.ops[i].argTys → sig.ops[i].retTy.denote toInterpretedSig
  predVal : (i : Fin sig.preds.length) →
    ArgsDenote toInterpretedSig sig.preds[i].argTys → Prop

/-- Admissible model of `(sig, active)`: a `FullInterp` together with explicit `Nonempty`
witnesses ONLY for sorts declared `nonempty` in `active` (`ML-7`). -/
structure CtxModel (sig : Sig) (active : List (StructDecl sig.nSorts)) where
  interp : FullInterp.{u} sig
  nonemptyInst : ∀ τ : Ty sig.nSorts,
    StructDecl.mk .nonempty [τ] ∈ active → Nonempty (τ.denote interp.toInterpretedSig)

/-- Variable assignment environment `Env I env` matching de Bruijn type list `env`. -/
def Env {sig : Sig} (I : InterpretedSig.{u} sig) : List (Ty sig.nSorts) → Type u
  | [] => PUnit.{u + 1}
  | τ :: rest => τ.denote I × Env I rest

/-- Total de Bruijn lookup in `Env I env` given typing proof `env[idx]? = some τ`. -/
def Env.lookup {sig : Sig} {I : InterpretedSig.{u} sig} :
    {env : List (Ty sig.nSorts)} → (ρ : Env I env) → {idx : Nat} → {τ : Ty sig.nSorts} →
    env[idx]? = some τ → τ.denote I
  | [], _, _, _, h => by simp at h
  | _ :: _, (v, _), 0, _, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      exact h ▸ v
  | _ :: _, (_, rest), idx + 1, _, h =>
      Env.lookup rest (by simpa using h)

/-- Append two variable environments (matching `B ++ Γ_free` or `env ++ Δ_free`). -/
def Env.append {sig : Sig} {I : InterpretedSig.{u} sig} :
    {env₁ env₂ : List (Ty sig.nSorts)} → Env I env₁ → Env I env₂ → Env I (env₁ ++ env₂)
  | [], _, _, ρ₂ => ρ₂
  | _ :: _, _, (v, ρ₁), ρ₂ => (v, Env.append ρ₁ ρ₂)

theorem Env.lookup_append_left {sig : Sig} {I : InterpretedSig.{u} sig}
    {env₁ env₂ : List (Ty sig.nSorts)} (ρ₁ : Env I env₁) (ρ₂ : Env I env₂)
    {idx : Nat} {τ : Ty sig.nSorts} (h : env₁[idx]? = some τ)
    (h' : (env₁ ++ env₂)[idx]? = some τ) :
    Env.lookup (Env.append ρ₁ ρ₂) h' = Env.lookup ρ₁ h := by
  induction env₁ generalizing idx with
  | nil => simp at h
  | cons σ rest ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h h'
      subst h
      rfl
    | succ j =>
      exact ih ρ₁.2 (by simpa using h) (by simpa using h')

/-- Unified denotation target type `GoalVal` (`abbrev` so `GoalVal I (.term τ)` is reducible to
`τ.denote I`, `GoalVal I (.args ts)` to `ArgsDenote I ts`, and `GoalVal I .form` to `ULift Prop`). -/
abbrev GoalVal {sig : Sig} (I : InterpretedSig.{u} sig) : TypingGoal sig.nSorts → Type u
  | .term τ => τ.denote I
  | .args ts => ArgsDenote I ts
  | .form => ULift.{u} Prop

/-- Noncomputable denotational semantics of any well-formed `RawNode` (`denote_sound` by structural
recursion on `e : RawNode`, eliminating `NodeWF` strictly into `Prop`, zero `HEq` casts). -/
noncomputable def denoteNode {sig : Sig} (I : FullInterp.{u} sig)
    {active : List (StructDecl sig.nSorts)} {env : List (Ty sig.nSorts)}
    {g : TypingGoal sig.nSorts} {e : RawNode sig.nSorts}
    (hwf : NodeWF sig active env g e) (ρ : Env I.toInterpretedSig env) :
    GoalVal I.toInterpretedSig g :=
  match g, e with
  | .term τ, .var idx =>
      Env.lookup ρ (by cases hwf with | var hv => exact hv)
  | .term τ, .op opIdx args =>
      match hopt : sig.ops[opIdx]? with
      | none =>
          False.elim (by cases hwf with | op hd _ _ => rw [hopt] at hd; cases hd)
      | some d =>
          have hlt : opIdx < sig.ops.length := by
            by_contra hge
            have hge' : sig.ops.length ≤ opIdx := Nat.le_of_not_lt hge
            rw [List.getElem?_eq_none hge'] at hopt
            cases hopt
          have hd_eq : sig.ops[opIdx] = d := by
            rw [List.getElem?_eq_getElem hlt] at hopt
            exact Option.some.inj hopt
          have hret : d.retTy = τ := by
            cases hwf with
            | op hd _ _ =>
              rw [hopt] at hd
              injection hd with hdeq
              subst hdeq
              rfl
          have hargs : NodeWF sig active env (.args d.argTys) args := by
            cases hwf with
            | op hd _ ha =>
              rw [hopt] at hd
              injection hd with hdeq
              subst hdeq
              exact ha
          hret ▸ (hd_eq ▸ I.opVal ⟨opIdx, hlt⟩ (hd_eq.symm ▸ denoteNode I hargs ρ))
  | .term τ, .sep elemTy body =>
      have heq : Ty.set elemTy = τ := by cases hwf with | sep _ _ => rfl
      have hbody : FormWF sig active (elemTy :: env) body := by
        cases hwf with | sep _ hb => exact hb
      heq ▸ ({x : elemTy.denote I.toInterpretedSig | (denoteNode I hbody (x, ρ)).down} :
        Ty.denote I.toInterpretedSig (.set elemTy))
  | .args [], .argNil => PUnit.unit
  | .args (τ :: ts), .argCons hd tl =>
      have hhd : HasType sig active env hd τ := by
        cases hwf with | argCons h1 _ => exact h1
      have htl : ArgsHaveType sig active env tl ts := by
        cases hwf with | argCons _ h2 => exact h2
      (denoteNode I hhd ρ, denoteNode I htl ρ)
  | .form, .eq τ l r =>
      have hl : HasType sig active env l τ := by
        cases hwf with | eq _ h1 _ => exact h1
      have hr : HasType sig active env r τ := by
        cases hwf with | eq _ _ h2 => exact h2
      ULift.up (denoteNode I hl ρ = denoteNode I hr ρ)
  | .form, .pred predIdx args =>
      match hopt : sig.preds[predIdx]? with
      | none =>
          False.elim (by cases hwf with | pred hd _ _ => rw [hopt] at hd; cases hd)
      | some d =>
          have hlt : predIdx < sig.preds.length := by
            by_contra hge
            have hge' : sig.preds.length ≤ predIdx := Nat.le_of_not_lt hge
            rw [List.getElem?_eq_none hge'] at hopt
            cases hopt
          have hd_eq : sig.preds[predIdx] = d := by
            rw [List.getElem?_eq_getElem hlt] at hopt
            exact Option.some.inj hopt
          have hargs : ArgsHaveType sig active env args d.argTys := by
            cases hwf with
            | pred hd _ ha =>
              rw [hopt] at hd
              injection hd with hdeq
              subst hdeq
              exact ha
          ULift.up (I.predVal ⟨predIdx, hlt⟩ (hd_eq.symm ▸ denoteNode I hargs ρ))
  | .form, .top => ULift.up True
  | .form, .bot => ULift.up False
  | .form, .not φ =>
      have hφ : FormWF sig active env φ := by cases hwf with | not h => exact h
      ULift.up (¬ (denoteNode I hφ ρ).down)
  | .form, .and φ ψ =>
      have hφ : FormWF sig active env φ := by cases hwf with | and h1 _ => exact h1
      have hψ : FormWF sig active env ψ := by cases hwf with | and _ h2 => exact h2
      ULift.up ((denoteNode I hφ ρ).down ∧ (denoteNode I hψ ρ).down)
  | .form, .or φ ψ =>
      have hφ : FormWF sig active env φ := by cases hwf with | or h1 _ => exact h1
      have hψ : FormWF sig active env ψ := by cases hwf with | or _ h2 => exact h2
      ULift.up ((denoteNode I hφ ρ).down ∨ (denoteNode I hψ ρ).down)
  | .form, .imp φ ψ =>
      have hφ : FormWF sig active env φ := by cases hwf with | imp h1 _ => exact h1
      have hψ : FormWF sig active env ψ := by cases hwf with | imp _ h2 => exact h2
      ULift.up ((denoteNode I hφ ρ).down → (denoteNode I hψ ρ).down)
  | .form, .iff φ ψ =>
      have hφ : FormWF sig active env φ := by cases hwf with | iff h1 _ => exact h1
      have hψ : FormWF sig active env ψ := by cases hwf with | iff _ h2 => exact h2
      ULift.up ((denoteNode I hφ ρ).down ↔ (denoteNode I hψ ρ).down)
  | .form, .all τ body =>
      have hbody : FormWF sig active (τ :: env) body := by
        cases hwf with | all _ hb => exact hb
      ULift.up (∀ x : τ.denote I.toInterpretedSig, (denoteNode I hbody (x, ρ)).down)
  | .form, .ex τ body =>
      have hbody : FormWF sig active (τ :: env) body := by
        cases hwf with | ex _ hb => exact hb
      ULift.up (∃ x : τ.denote I.toInterpretedSig, (denoteNode I hbody (x, ρ)).down)
  | .term _, .argNil | .term _, .argCons _ _ | .term _, .eq _ _ _ | .term _, .pred _ _
  | .term _, .top | .term _, .bot | .term _, .not _ | .term _, .and _ _ | .term _, .or _ _
  | .term _, .imp _ _ | .term _, .iff _ _ | .term _, .all _ _ | .term _, .ex _ _ =>
      False.elim (by cases hwf)
  | .args _, .var _ | .args _, .op _ _ | .args _, .sep _ _ | .args (_ :: _), .argNil
  | .args [], .argCons _ _ | .args _, .eq _ _ _ | .args _, .pred _ _
  | .args _, .top | .args _, .bot | .args _, .not _ | .args _, .and _ _ | .args _, .or _ _
  | .args _, .imp _ _ | .args _, .iff _ _ | .args _, .all _ _ | .args _, .ex _ _ =>
      False.elim (by cases hwf)
  | .form, .var _ | .form, .op _ _ | .form, .sep _ _ | .form, .argNil | .form, .argCons _ _ =>
      False.elim (by cases hwf)

/-- Proof-irrelevance: `denoteNode` depends only on the AST `e`, not on which `NodeWF` derivation
was supplied (`NodeWF` lives in `Prop`, so `Subsingleton.elim` gives this immediately). -/
theorem denoteNode_proof_irrel {sig : Sig} (I : FullInterp.{u} sig)
    {active : List (StructDecl sig.nSorts)} {env : List (Ty sig.nSorts)}
    {g : TypingGoal sig.nSorts} {e : RawNode sig.nSorts}
    (h1 h2 : NodeWF sig active env g e) (ρ : Env I.toInterpretedSig env) :
    denoteNode I h1 ρ = denoteNode I h2 ρ := by
  cases Subsingleton.elim h1 h2
  rfl

private theorem denoteNode_op_eq {sig : Sig} (I : FullInterp.{u} sig)
    {active : List (StructDecl sig.nSorts)} {env : List (Ty sig.nSorts)}
    {opIdx : Nat} {d : OpDecl sig.nSorts} {args : RawNode sig.nSorts}
    (hd : sig.ops[opIdx]? = some d)
    (hreq : ∀ s ∈ d.reqStructs, s ∈ active)
    (hargs : ArgsHaveType sig active env args d.argTys)
    (ρ : Env I.toInterpretedSig env)
    {hlt : opIdx < sig.ops.length} (hd_eq : sig.ops[opIdx] = d) :
    denoteNode I (NodeWF.op hd hreq hargs) ρ =
      hd_eq ▸ I.opVal ⟨opIdx, hlt⟩ (hd_eq.symm ▸ denoteNode I hargs ρ) := by
  rw [denoteNode]
  split
  · next h => rw [hd] at h; cases h
  · next d' h =>
    rw [hd] at h
    cases h
    rfl

private theorem denoteNode_op_congr {sig : Sig} (I : FullInterp.{u} sig)
    {active₁ active₂ : List (StructDecl sig.nSorts)}
    {env₁ env₂ : List (Ty sig.nSorts)}
    {opIdx : Nat} {d : OpDecl sig.nSorts} {a₁ a₂ : RawNode sig.nSorts}
    (hd : sig.ops[opIdx]? = some d)
    (hreq₁ : ∀ s ∈ d.reqStructs, s ∈ active₁) (hreq₂ : ∀ s ∈ d.reqStructs, s ∈ active₂)
    (ha₁ : ArgsHaveType sig active₁ env₁ a₁ d.argTys)
    (ha₂ : ArgsHaveType sig active₂ env₂ a₂ d.argTys)
    (ρ₁ : Env I.toInterpretedSig env₁) (ρ₂ : Env I.toInterpretedSig env₂)
    (hEq : denoteNode I ha₁ ρ₁ = denoteNode I ha₂ ρ₂) :
    denoteNode I (NodeWF.op hd hreq₁ ha₁) ρ₁ =
    denoteNode I (NodeWF.op hd hreq₂ ha₂) ρ₂ := by
  have hlt : opIdx < sig.ops.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hd
    cases hd
  have hd_eq : sig.ops[opIdx] = d :=
    Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hd)
  rw [denoteNode_op_eq I hd hreq₁ ha₁ ρ₁ hd_eq, denoteNode_op_eq I hd hreq₂ ha₂ ρ₂ hd_eq, hEq]

private theorem denoteNode_pred_eq {sig : Sig} (I : FullInterp.{u} sig)
    {active : List (StructDecl sig.nSorts)} {env : List (Ty sig.nSorts)}
    {predIdx : Nat} {d : PredDecl sig.nSorts} {args : RawNode sig.nSorts}
    (hd : sig.preds[predIdx]? = some d)
    (hreq : ∀ s ∈ d.reqStructs, s ∈ active)
    (hargs : ArgsHaveType sig active env args d.argTys)
    (ρ : Env I.toInterpretedSig env)
    {hlt : predIdx < sig.preds.length} (hd_eq : sig.preds[predIdx] = d) :
    denoteNode I (NodeWF.pred hd hreq hargs) ρ =
      ULift.up (I.predVal ⟨predIdx, hlt⟩ (hd_eq.symm ▸ denoteNode I hargs ρ)) := by
  rw [denoteNode]
  split
  · next h => rw [hd] at h; cases h
  · next d' h =>
    rw [hd] at h
    cases h
    rfl

private theorem denoteNode_pred_congr {sig : Sig} (I : FullInterp.{u} sig)
    {active₁ active₂ : List (StructDecl sig.nSorts)}
    {env₁ env₂ : List (Ty sig.nSorts)}
    {predIdx : Nat} {d : PredDecl sig.nSorts} {a₁ a₂ : RawNode sig.nSorts}
    (hd : sig.preds[predIdx]? = some d)
    (hreq₁ : ∀ s ∈ d.reqStructs, s ∈ active₁) (hreq₂ : ∀ s ∈ d.reqStructs, s ∈ active₂)
    (ha₁ : ArgsHaveType sig active₁ env₁ a₁ d.argTys)
    (ha₂ : ArgsHaveType sig active₂ env₂ a₂ d.argTys)
    (ρ₁ : Env I.toInterpretedSig env₁) (ρ₂ : Env I.toInterpretedSig env₂)
    (hEq : denoteNode I ha₁ ρ₁ = denoteNode I ha₂ ρ₂) :
    denoteNode I (NodeWF.pred hd hreq₁ ha₁) ρ₁ =
    denoteNode I (NodeWF.pred hd hreq₂ ha₂) ρ₂ := by
  have hlt : predIdx < sig.preds.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hd
    cases hd
  have hd_eq : sig.preds[predIdx] = d :=
    Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hd)
  rw [denoteNode_pred_eq I hd hreq₁ ha₁ ρ₁ hd_eq, denoteNode_pred_eq I hd hreq₂ ha₂ ρ₂ hd_eq, hEq]

/-- Denotation of a well-formed formula into `Prop`. -/
noncomputable def denoteForm {sig : Sig} (I : FullInterp.{u} sig)
    {active : List (StructDecl sig.nSorts)} {env : List (Ty sig.nSorts)}
    {φ : RawNode sig.nSorts} (h : FormWF sig active env φ)
    (ρ : Env I.toInterpretedSig env) : Prop :=
  (denoteNode I h ρ).down

/-- Classical total formula denotation for arbitrary `RawNode` (evaluates to `denoteForm` when
well-formed, `False` otherwise; always paired with `FormWF` in formal judgments). -/
noncomputable def denoteFormOrFalse {sig : Sig} (I : FullInterp.{u} sig)
    (active : List (StructDecl sig.nSorts)) (env : List (Ty sig.nSorts))
    (φ : RawNode sig.nSorts) (ρ : Env I.toInterpretedSig env) : Prop :=
  ∃ h : FormWF sig active env φ, denoteForm I h ρ

theorem denoteFormOrFalse_iff {sig : Sig} (I : FullInterp.{u} sig)
    {active : List (StructDecl sig.nSorts)} {env : List (Ty sig.nSorts)}
    {φ : RawNode sig.nSorts} (h : FormWF sig active env φ) (ρ : Env I.toInterpretedSig env) :
    denoteFormOrFalse I active env φ ρ ↔ denoteForm I h ρ := by
  constructor
  · rintro ⟨h', hd⟩
    simpa [denoteForm, denoteNode_proof_irrel I h' h ρ] using hd
  · intro hd
    exact ⟨h, hd⟩

/-- Semantic typing soundness (`SPEC.md §2.6`): whenever `checkForm` accepts `φ`, `denoteFormOrFalse`
agrees identically with the kernel-typed denotation `denoteForm`. -/
theorem denote_sound {sig : Sig} (I : FullInterp.{u} sig)
    {active : List (StructDecl sig.nSorts)} {env : List (Ty sig.nSorts)}
    {φ : RawNode sig.nSorts} (hchk : checkForm sig active env φ = true)
    (ρ : Env I.toInterpretedSig env) :
    denoteFormOrFalse I active env φ ρ ↔
      denoteForm I ((checkForm_eq_true_iff sig active env φ).mp hchk) ρ :=
  denoteFormOrFalse_iff I ((checkForm_eq_true_iff sig active env φ).mp hchk) ρ

/-- Semantic invariance of `denoteNode` under capture-avoiding variable renaming (`ML-8`). -/
theorem denoteNode_rename {sig : Sig} (I : FullInterp.{u} sig)
    {active : List (StructDecl sig.nSorts)} {env₁ env₂ : List (Ty sig.nSorts)}
    {ren : Nat → Nat} {g : TypingGoal sig.nSorts} {e : RawNode sig.nSorts}
    (h : NodeWF sig active env₁ g e)
    (hren : ∀ i τ, env₁[i]? = some τ → env₂[ren i]? = some τ)
    (ρ₁ : Env I.toInterpretedSig env₁) (ρ₂ : Env I.toInterpretedSig env₂)
    (hagree : ∀ i τ (h1 : env₁[i]? = some τ) (h2 : env₂[ren i]? = some τ),
      Env.lookup ρ₂ h2 = Env.lookup ρ₁ h1) :
    denoteNode I (h.rename hren) ρ₂ = denoteNode I h ρ₁ := by
  induction h generalizing env₂ ren with
  | var hv =>
    exact hagree _ _ hv (hren _ _ hv)
  | op hd hreq hargs ih =>
    exact denoteNode_op_congr I hd hreq hreq (hargs.rename hren) hargs ρ₂ ρ₁ (ih hren ρ₁ ρ₂ hagree)
  | sep hsep hbody ih =>
    dsimp only [RawNode.rename, denoteNode]
    funext x
    have hstep := ih (env₂ := _ :: env₂) (ren := liftRen ren)
      (fun i τ hi => by
        cases i with
        | zero => simpa [liftRen] using hi
        | succ j => simpa [liftRen] using hren j τ (by simpa using hi))
      (x, ρ₁) (x, ρ₂)
      (fun i τ h1 h2 => by
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
          subst h1
          rfl
        | succ j => exact hagree j τ (by simpa using h1) (by simpa [liftRen] using h2))
    exact congrArg ULift.down hstep
  | argNil => rfl
  | argCons hhd htl ih1 ih2 =>
    dsimp only [RawNode.rename, denoteNode]
    rw [ih1 hren ρ₁ ρ₂ hagree, ih2 hren ρ₁ ρ₂ hagree]
  | eq heq hl hr ih1 ih2 =>
    dsimp only [RawNode.rename, denoteNode]
    rw [ih1 hren ρ₁ ρ₂ hagree, ih2 hren ρ₁ ρ₂ hagree]
  | pred hd hreq hargs ih =>
    exact denoteNode_pred_congr I hd hreq hreq (hargs.rename hren) hargs ρ₂ ρ₁ (ih hren ρ₁ ρ₂ hagree)
  | top => rfl
  | bot => rfl
  | not hφ ih =>
    dsimp only [RawNode.rename, denoteNode]
    rw [ih hren ρ₁ ρ₂ hagree]
  | and hφ hψ ih1 ih2 =>
    dsimp only [RawNode.rename, denoteNode]
    rw [ih1 hren ρ₁ ρ₂ hagree, ih2 hren ρ₁ ρ₂ hagree]
  | or hφ hψ ih1 ih2 =>
    dsimp only [RawNode.rename, denoteNode]
    rw [ih1 hren ρ₁ ρ₂ hagree, ih2 hren ρ₁ ρ₂ hagree]
  | imp hφ hψ ih1 ih2 =>
    dsimp only [RawNode.rename, denoteNode]
    rw [ih1 hren ρ₁ ρ₂ hagree, ih2 hren ρ₁ ρ₂ hagree]
  | iff hφ hψ ih1 ih2 =>
    dsimp only [RawNode.rename, denoteNode]
    rw [ih1 hren ρ₁ ρ₂ hagree, ih2 hren ρ₁ ρ₂ hagree]
  | all hq hbody ih =>
    dsimp only [RawNode.rename, denoteNode]
    congr 1
    apply propext
    constructor <;> intro hall x
    · have hstep := ih (env₂ := _ :: env₂) (ren := liftRen ren)
        (fun i τ hi => by
          cases i with
          | zero => simpa [liftRen] using hi
          | succ j => simpa [liftRen] using hren j τ (by simpa using hi))
        (x, ρ₁) (x, ρ₂)
        (fun i τ h1 h2 => by
          cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
            subst h1
            rfl
          | succ j => exact hagree j τ (by simpa using h1) (by simpa [liftRen] using h2))
      rw [← hstep]
      exact hall x
    · have hstep := ih (env₂ := _ :: env₂) (ren := liftRen ren)
        (fun i τ hi => by
          cases i with
          | zero => simpa [liftRen] using hi
          | succ j => simpa [liftRen] using hren j τ (by simpa using hi))
        (x, ρ₁) (x, ρ₂)
        (fun i τ h1 h2 => by
          cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
            subst h1
            rfl
          | succ j => exact hagree j τ (by simpa using h1) (by simpa [liftRen] using h2))
      rw [hstep]
      exact hall x
  | ex hq hbody ih =>
    dsimp only [RawNode.rename, denoteNode]
    congr 1
    apply propext
    constructor <;> rintro ⟨x, hx⟩ <;> refine ⟨x, ?_⟩
    · have hstep := ih (env₂ := _ :: env₂) (ren := liftRen ren)
        (fun i τ hi => by
          cases i with
          | zero => simpa [liftRen] using hi
          | succ j => simpa [liftRen] using hren j τ (by simpa using hi))
        (x, ρ₁) (x, ρ₂)
        (fun i τ h1 h2 => by
          cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
            subst h1
            rfl
          | succ j => exact hagree j τ (by simpa using h1) (by simpa [liftRen] using h2))
      rw [← hstep]
      exact hx
    · have hstep := ih (env₂ := _ :: env₂) (ren := liftRen ren)
        (fun i τ hi => by
          cases i with
          | zero => simpa [liftRen] using hi
          | succ j => simpa [liftRen] using hren j τ (by simpa using hi))
        (x, ρ₁) (x, ρ₂)
        (fun i τ h1 h2 => by
          cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
            subst h1
            rfl
          | succ j => exact hagree j τ (by simpa using h1) (by simpa [liftRen] using h2))
      rw [hstep]
      exact hx

theorem denoteNode_shift1 {sig : Sig} (I : FullInterp.{u} sig)
    {active : List (StructDecl sig.nSorts)} {env : List (Ty sig.nSorts)}
    {τ₀ : Ty sig.nSorts} {g : TypingGoal sig.nSorts} {e : RawNode sig.nSorts}
    (h : NodeWF sig active env g e) (x : τ₀.denote I.toInterpretedSig)
    (ρ : Env I.toInterpretedSig env) :
    denoteNode I h.shift1 (x, ρ) = denoteNode I h ρ :=
  denoteNode_rename I h (env₂ := τ₀ :: env) (fun _ _ hi => by simpa using hi) ρ (x, ρ) (fun _ _ _ _ => rfl)

/-- Semantic substitution lemma (`denote_subst`, required by `ML-8` for quantifier rules). -/
theorem denoteNode_subst {sig : Sig} (I : FullInterp.{u} sig)
    {active : List (StructDecl sig.nSorts)} {env₁ env₂ : List (Ty sig.nSorts)}
    {σ : Nat → RawNode sig.nSorts} {g : TypingGoal sig.nSorts} {e : RawNode sig.nSorts}
    (h : NodeWF sig active env₁ g e)
    (hσ : ∀ i τ, env₁[i]? = some τ → HasType sig active env₂ (σ i) τ)
    (ρ₁ : Env I.toInterpretedSig env₁) (ρ₂ : Env I.toInterpretedSig env₂)
    (hagree : ∀ i τ (hi : env₁[i]? = some τ),
      denoteNode I (hσ i τ hi) ρ₂ = Env.lookup ρ₁ hi) :
    denoteNode I (h.subst hσ) ρ₂ = denoteNode I h ρ₁ := by
  induction h generalizing env₂ σ with
  | var hv => exact hagree _ _ hv
  | op hd hreq hargs ih =>
    exact denoteNode_op_congr I hd hreq hreq (hargs.subst hσ) hargs ρ₂ ρ₁ (ih hσ ρ₁ ρ₂ hagree)
  | sep hsep hbody ih =>
    dsimp only [RawNode.subst, denoteNode]
    funext x
    have hstep := ih (env₂ := _ :: env₂) (σ := liftSubst σ)
      (fun i τ hi => by
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          subst hi
          exact NodeWF.var (by simp)
        | succ j => exact (hσ j τ (by simpa using hi)).shift1)
      (x, ρ₁) (x, ρ₂)
      (fun i τ hi => by
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          subst hi
          rfl
        | succ j =>
          have hsh := denoteNode_shift1 I (hσ j τ (by simpa using hi)) x ρ₂
          exact hsh.trans (hagree j τ (by simpa using hi)))
    exact congrArg ULift.down hstep
  | argNil => rfl
  | argCons hhd htl ih1 ih2 =>
    dsimp only [RawNode.subst, denoteNode]
    rw [ih1 hσ ρ₁ ρ₂ hagree, ih2 hσ ρ₁ ρ₂ hagree]
  | eq heq hl hr ih1 ih2 =>
    dsimp only [RawNode.subst, denoteNode]
    rw [ih1 hσ ρ₁ ρ₂ hagree, ih2 hσ ρ₁ ρ₂ hagree]
  | pred hd hreq hargs ih =>
    exact denoteNode_pred_congr I hd hreq hreq (hargs.subst hσ) hargs ρ₂ ρ₁ (ih hσ ρ₁ ρ₂ hagree)
  | top => rfl
  | bot => rfl
  | not hφ ih =>
    dsimp only [RawNode.subst, denoteNode]
    rw [ih hσ ρ₁ ρ₂ hagree]
  | and hφ hψ ih1 ih2 =>
    dsimp only [RawNode.subst, denoteNode]
    rw [ih1 hσ ρ₁ ρ₂ hagree, ih2 hσ ρ₁ ρ₂ hagree]
  | or hφ hψ ih1 ih2 =>
    dsimp only [RawNode.subst, denoteNode]
    rw [ih1 hσ ρ₁ ρ₂ hagree, ih2 hσ ρ₁ ρ₂ hagree]
  | imp hφ hψ ih1 ih2 =>
    dsimp only [RawNode.subst, denoteNode]
    rw [ih1 hσ ρ₁ ρ₂ hagree, ih2 hσ ρ₁ ρ₂ hagree]
  | iff hφ hψ ih1 ih2 =>
    dsimp only [RawNode.subst, denoteNode]
    rw [ih1 hσ ρ₁ ρ₂ hagree, ih2 hσ ρ₁ ρ₂ hagree]
  | all hq hbody ih =>
    dsimp only [RawNode.subst, denoteNode]
    congr 1
    apply propext
    constructor <;> intro hall x
    · have hstep := ih (env₂ := _ :: env₂) (σ := liftSubst σ)
        (fun i τ hi => by
          cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
            subst hi
            exact NodeWF.var (by simp)
          | succ j => exact (hσ j τ (by simpa using hi)).shift1)
        (x, ρ₁) (x, ρ₂)
        (fun i τ hi => by
          cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
            subst hi
            rfl
          | succ j =>
            have hsh := denoteNode_shift1 I (hσ j τ (by simpa using hi)) x ρ₂
            exact hsh.trans (hagree j τ (by simpa using hi)))
      rw [← hstep]
      exact hall x
    · have hstep := ih (env₂ := _ :: env₂) (σ := liftSubst σ)
        (fun i τ hi => by
          cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
            subst hi
            exact NodeWF.var (by simp)
          | succ j => exact (hσ j τ (by simpa using hi)).shift1)
        (x, ρ₁) (x, ρ₂)
        (fun i τ hi => by
          cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
            subst hi
            rfl
          | succ j =>
            have hsh := denoteNode_shift1 I (hσ j τ (by simpa using hi)) x ρ₂
            exact hsh.trans (hagree j τ (by simpa using hi)))
      rw [hstep]
      exact hall x
  | ex hq hbody ih =>
    dsimp only [RawNode.subst, denoteNode]
    congr 1
    apply propext
    constructor <;> rintro ⟨x, hx⟩ <;> refine ⟨x, ?_⟩
    · have hstep := ih (env₂ := _ :: env₂) (σ := liftSubst σ)
        (fun i τ hi => by
          cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
            subst hi
            exact NodeWF.var (by simp)
          | succ j => exact (hσ j τ (by simpa using hi)).shift1)
        (x, ρ₁) (x, ρ₂)
        (fun i τ hi => by
          cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
            subst hi
            rfl
          | succ j =>
            have hsh := denoteNode_shift1 I (hσ j τ (by simpa using hi)) x ρ₂
            exact hsh.trans (hagree j τ (by simpa using hi)))
      rw [← hstep]
      exact hx
    · have hstep := ih (env₂ := _ :: env₂) (σ := liftSubst σ)
        (fun i τ hi => by
          cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
            subst hi
            exact NodeWF.var (by simp)
          | succ j => exact (hσ j τ (by simpa using hi)).shift1)
        (x, ρ₁) (x, ρ₂)
        (fun i τ hi => by
          cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
            subst hi
            rfl
          | succ j =>
            have hsh := denoteNode_shift1 I (hσ j τ (by simpa using hi)) x ρ₂
            exact hsh.trans (hagree j τ (by simpa using hi)))
      rw [hstep]
      exact hx

/-- Single-variable substitution soundness (`denote_subst0`). -/
theorem denoteNode_subst0 {sig : Sig} (I : FullInterp.{u} sig)
    {active : List (StructDecl sig.nSorts)} {env : List (Ty sig.nSorts)}
    {τ₀ : Ty sig.nSorts} {u : RawNode sig.nSorts} {g : TypingGoal sig.nSorts}
    {e : RawNode sig.nSorts} (hu : HasType sig active env u τ₀)
    (he : NodeWF sig active (τ₀ :: env) g e) (ρ : Env I.toInterpretedSig env) :
    denoteNode I (he.subst0 hu) ρ = denoteNode I he (denoteNode I hu ρ, ρ) := by
  let hσ : ∀ i τ, (τ₀ :: env)[i]? = some τ → HasType sig active env (subst0Map u i) τ := by
    intro i τ hi
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      exact hu
    | succ j =>
      simp only [List.getElem?_cons_succ] at hi
      exact NodeWF.var hi
  have hEq := denoteNode_subst I he hσ (denoteNode I hu ρ, ρ) ρ (by
    intro i τ hi
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      rfl
    | succ j => rfl)
  simpa [NodeWF.subst0, RawNode.subst0, denoteNode_proof_irrel I (he.subst0 hu) (he.subst hσ) ρ] using hEq

/-- Semantic weakening along right-appended free variables (`ML-10`). -/
theorem denoteNode_weaken_free {sig : Sig} (I : FullInterp.{u} sig)
    {active₁ active₂ : List (StructDecl sig.nSorts)}
    (hact : ∀ s ∈ active₁, s ∈ active₂) (Δ_free : List (Ty sig.nSorts))
    {env : List (Ty sig.nSorts)} {g : TypingGoal sig.nSorts} {e : RawNode sig.nSorts}
    (h : NodeWF sig active₁ env g e)
    (ρ : Env I.toInterpretedSig env) (ρΔ : Env I.toInterpretedSig Δ_free) :
    denoteNode I (h.weaken_free hact Δ_free) (Env.append ρ ρΔ) = denoteNode I h ρ := by
  induction h with
  | var hv =>
    exact Env.lookup_append_left ρ ρΔ hv _
  | op hd hreq hargs ih =>
    exact denoteNode_op_congr I hd (fun s hs => hact s (hreq s hs)) hreq
      (hargs.weaken_free hact Δ_free) hargs (Env.append ρ ρΔ) ρ (ih ρ)
  | sep _ _ ih =>
    dsimp only [denoteNode]
    funext x
    have hstep := ih (x, ρ)
    dsimp only [Env.append] at hstep
    exact congrArg ULift.down hstep
  | argNil => rfl
  | argCons _ _ ih1 ih2 =>
    dsimp only [denoteNode]
    rw [ih1 ρ, ih2 ρ]
  | eq _ _ _ ih1 ih2 =>
    dsimp only [denoteNode]
    rw [ih1 ρ, ih2 ρ]
  | pred hd hreq hargs ih =>
    exact denoteNode_pred_congr I hd (fun s hs => hact s (hreq s hs)) hreq
      (hargs.weaken_free hact Δ_free) hargs (Env.append ρ ρΔ) ρ (ih ρ)
  | top => rfl
  | bot => rfl
  | not _ ih =>
    dsimp only [denoteNode]
    rw [ih ρ]
  | and _ _ ih1 ih2 =>
    dsimp only [denoteNode]
    rw [ih1 ρ, ih2 ρ]
  | or _ _ ih1 ih2 =>
    dsimp only [denoteNode]
    rw [ih1 ρ, ih2 ρ]
  | imp _ _ ih1 ih2 =>
    dsimp only [denoteNode]
    rw [ih1 ρ, ih2 ρ]
  | iff _ _ ih1 ih2 =>
    dsimp only [denoteNode]
    rw [ih1 ρ, ih2 ρ]
  | all _ _ ih =>
    dsimp only [denoteNode]
    congr 1
    apply propext
    constructor <;> intro hall x
    · have hstep := ih (x, ρ)
      simpa [Env.append] using congrArg ULift.down hstep |>.mp (hall x)
    · have hstep := ih (x, ρ)
      simpa [Env.append] using congrArg ULift.down hstep |>.mpr (hall x)
  | ex _ _ ih =>
    dsimp only [denoteNode]
    congr 1
    apply propext
    constructor <;> rintro ⟨x, hx⟩ <;> refine ⟨x, ?_⟩
    · have hstep := ih (x, ρ)
      simpa [Env.append] using congrArg ULift.down hstep |>.mp hx
    · have hstep := ih (x, ρ)
      simpa [Env.append] using congrArg ULift.down hstep |>.mpr hx

/-! ## Polymorphic model families and exact four dual judgments (`ML-1`, `ML-2`, `MS-5`) -/

/-- A model family `ModelFamily sig active` packages all admissible Lean models (polymorphic
across carriers or restricted to a specific fiber) satisfying `active`. -/
structure ModelFamily (sig : Sig) (active : List (StructDecl sig.nSorts)) where
  Carrier : Type (u + 1)
  toModel : Carrier → CtxModel.{u} sig active

/-- Polymorphic validity (`proved`): holds for ALL admissible models `m` and ALL assignments `ρ`. -/
def SequentValid {sig : Sig} {active : List (StructDecl sig.nSorts)}
    (F : ModelFamily.{u} sig active) (env : List (Ty sig.nSorts))
    (hyps : List (RawNode sig.nSorts)) (concl : RawNode sig.nSorts) : Prop :=
  ∀ (m : F.Carrier) (ρ : Env (F.toModel m).interp.toInterpretedSig env),
    (∀ h ∈ hyps, denoteFormOrFalse (F.toModel m).interp active env h ρ) →
    denoteFormOrFalse (F.toModel m).interp active env concl ρ

/-- Polymorphic formal refutation (`disproved`): requires well-formedness of all premises and the
conclusion (strictly separating ill-formed syntax from semantic falsity!), together with a
countermodel `∃ m ρ, (⋀ hyps) ∧ ¬ concl`. -/
def SequentDisproved {sig : Sig} {active : List (StructDecl sig.nSorts)}
    (F : ModelFamily.{u} sig active) (env : List (Ty sig.nSorts))
    (hyps : List (RawNode sig.nSorts)) (concl : RawNode sig.nSorts) : Prop :=
  (∀ h ∈ hyps, FormWF sig active env h) ∧
  FormWF sig active env concl ∧
  ∃ (m : F.Carrier) (ρ : Env (F.toModel m).interp.toInterpretedSig env),
    (∀ h ∈ hyps, denoteFormOrFalse (F.toModel m).interp active env h ρ) ∧
    ¬ denoteFormOrFalse (F.toModel m).interp active env concl ρ

/-- Polymorphic satisfiability (`witnessed`): `∃ m ρ, ⋀ hyps` (note: `denoteFormOrFalse` already
implies `FormWF` for every `h ∈ hyps`!). -/
def AssumptionsWitnessed {sig : Sig} {active : List (StructDecl sig.nSorts)}
    (F : ModelFamily.{u} sig active) (env : List (Ty sig.nSorts))
    (hyps : List (RawNode sig.nSorts)) : Prop :=
  ∃ (m : F.Carrier) (ρ : Env (F.toModel m).interp.toInterpretedSig env),
    ∀ h ∈ hyps, denoteFormOrFalse (F.toModel m).interp active env h ρ

/-- Polymorphic inconsistency (`refuted-inconsistent`): requires well-formedness of all premises
(so ill-formed formulas cannot be called semantically inconsistent!) and `∀ m ρ, ¬ ⋀ hyps`. -/
def AssumptionsInconsistent {sig : Sig} {active : List (StructDecl sig.nSorts)}
    (F : ModelFamily.{u} sig active) (env : List (Ty sig.nSorts))
    (hyps : List (RawNode sig.nSorts)) : Prop :=
  (∀ h ∈ hyps, FormWF sig active env h) ∧
  ∀ (m : F.Carrier) (ρ : Env (F.toModel m).interp.toInterpretedSig env),
    ¬ (∀ h ∈ hyps, denoteFormOrFalse (F.toModel m).interp active env h ρ)

/-- Hereditary non-vacuity (`ML-2`): EVERY branch of `concl.unpackShifted env hyps` is witnessed,
blocking `impIntro` from laundering a `proved-vacuous` sequent into `proved-nonvacuous` (even for
negated conclusions `InconsistentP → ¬R`) while preserving genuine impossibility theorems `A ⊢ ¬ P`. -/
def SequentNonVacuous {sig : Sig} {active : List (StructDecl sig.nSorts)}
    (F : ModelFamily.{u} sig active) (env : List (Ty sig.nSorts))
    (hyps : List (RawNode sig.nSorts)) (concl : RawNode sig.nSorts) : Prop :=
  ∀ br ∈ concl.unpackShifted env hyps, AssumptionsWitnessed F br.1 br.2

/-- Exact classical negation duality between `SequentValid` and `SequentDisproved` on well-formed
sequents (`ML-1`, `AGENTS.md` Rule 3). -/
theorem not_sequentValid_iff_disproved {sig : Sig} {active : List (StructDecl sig.nSorts)}
    (F : ModelFamily.{u} sig active) (env : List (Ty sig.nSorts))
    (hyps : List (RawNode sig.nSorts)) (concl : RawNode sig.nSorts)
    (hhyps : ∀ h ∈ hyps, FormWF sig active env h)
    (hconcl : FormWF sig active env concl) :
    ¬ SequentValid F env hyps concl ↔ SequentDisproved F env hyps concl := by
  unfold SequentValid SequentDisproved
  push Not
  exact ⟨fun h => ⟨hhyps, hconcl, h⟩, fun h => h.2.2⟩

/-- Exact classical negation duality between `AssumptionsWitnessed` and `AssumptionsInconsistent`
on well-formed premise sets. -/
theorem not_assumptionsWitnessed_iff_inconsistent {sig : Sig} {active : List (StructDecl sig.nSorts)}
    (F : ModelFamily.{u} sig active) (env : List (Ty sig.nSorts))
    (hyps : List (RawNode sig.nSorts))
    (hhyps : ∀ h ∈ hyps, FormWF sig active env h) :
    ¬ AssumptionsWitnessed F env hyps ↔ AssumptionsInconsistent F env hyps := by
  unfold AssumptionsWitnessed AssumptionsInconsistent
  push Not
  exact ⟨fun h => ⟨hhyps, h⟩, fun h => h.2⟩

/-- Sound propagation law (`ML-13`): any formal countermodel (`disproved`) automatically witnesses
satisfiability of its premise set `hyps`. -/
theorem AssumptionsWitnessed.of_disproved {sig : Sig} {active : List (StructDecl sig.nSorts)}
    {F : ModelFamily.{u} sig active} {env : List (Ty sig.nSorts)}
    {hyps : List (RawNode sig.nSorts)} {concl : RawNode sig.nSorts}
    (h : SequentDisproved F env hyps concl) :
    AssumptionsWitnessed F env hyps := by
  rcases h with ⟨_, _, m, ρ, hhyps, _⟩
  exact ⟨m, ρ, hhyps⟩

/-- Sound upward propagation law (`SPEC.md §5.2`): if `hyps` is witnessed and `hyps ⊢ concl` is valid,
then `[concl]` is also witnessed. -/
theorem AssumptionsWitnessed.of_valid {sig : Sig} {active : List (StructDecl sig.nSorts)}
    {F : ModelFamily.{u} sig active} {env : List (Ty sig.nSorts)}
    {hyps : List (RawNode sig.nSorts)} {concl : RawNode sig.nSorts}
    (hw : AssumptionsWitnessed F env hyps)
    (hv : SequentValid F env hyps concl) :
    AssumptionsWitnessed F env [concl] := by
  rcases hw with ⟨m, ρ, hhyps⟩
  refine ⟨m, ρ, fun h hm => ?_⟩
  cases hm with
  | head => exact hv m ρ hhyps
  | tail _ hm => cases hm

/-- Vacuity laundering prevention (`ML-2`): if `p` is inconsistent, discharging `p` via `impIntro`
into `∅ ⊢ p → q` (for ANY `q ≠ .bot`, including negated conclusions `q = .not r`!) is NEVER
`SequentNonVacuous`. -/
theorem not_nonVacuous_imp_of_inconsistent {sig : Sig} {active : List (StructDecl sig.nSorts)}
    {F : ModelFamily.{u} sig active} {env : List (Ty sig.nSorts)}
    {p q : RawNode sig.nSorts}
    (hne : q ≠ .bot)
    (hinc : AssumptionsInconsistent F env [p])
    (hleaf : (env, [p]) ∈ q.unpackShifted env [p]) :
    ¬ SequentNonVacuous F env [] (.imp p q) := by
  intro hnv
  have hmem : (env, [p]) ∈ (RawNode.imp p q).unpackShifted env [] := by
    cases q with
    | bot => exact absurd rfl hne
    | _ => exact hleaf
  exact (not_assumptionsWitnessed_iff_inconsistent F env [p] hinc.1).mpr hinc (hnv (env, [p]) hmem)

end OpenTheory.Generative

