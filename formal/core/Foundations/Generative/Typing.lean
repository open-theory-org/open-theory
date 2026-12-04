import Foundations.Generative.Syntax

/-! # Decidable extrinsic typing (`checkNode`) proved equivalent to inductive `NodeWF`

Using a single `TypingGoal`-indexed inductive `NodeWF` eliminates `mutual ... end` blocks and
GADT dependent casts (`HEq`/`Eq.rec`) while supporting set comprehension `{x : τ | φ}` (`sep`),
sort-indexed structural capability guards (`reqStructs`), and syntactic isolation theorems.
-/

namespace OpenTheory.Generative

/-- Typing goal distinguishing terms of type `τ`, argument spines of type list `ts`, and formulas. -/
inductive TypingGoal (nSorts : Nat) where
  | term (τ : Ty nSorts)
  | args (ts : List (Ty nSorts))
  | form
  deriving DecidableEq, Repr

/-- Lift a typing goal along `h : n₀ ≤ n₁`. -/
def TypingGoal.lift {n₀ n₁ : Nat} (h : n₀ ≤ n₁) : TypingGoal n₀ → TypingGoal n₁
  | .term τ => .term (τ.lift h)
  | .args ts => .args (ts.map (Ty.lift h))
  | .form => .form

/-- Inductive well-formedness & typing judgment for `RawNode` under signature `sig`, active
structural capabilities `active`, and de Bruijn type environment `env` (`B ++ Γ.freeTys`). -/
inductive NodeWF (sig : Sig) (active : List (StructDecl sig.nSorts)) :
    List (Ty sig.nSorts) → TypingGoal sig.nSorts → RawNode sig.nSorts → Prop where
  | var {env idx τ} (h : env[idx]? = some τ) :
      NodeWF sig active env (.term τ) (.var idx)
  | op {env opIdx d args}
      (hd : sig.ops[opIdx]? = some d)
      (hreq : ∀ s ∈ d.reqStructs, s ∈ active)
      (hargs : NodeWF sig active env (.args d.argTys) args) :
      NodeWF sig active env (.term d.retTy) (.op opIdx args)
  | sep {env elemTy body}
      (hsep : elemTy ∈ sig.sepTys)
      (hbody : NodeWF sig active (elemTy :: env) .form body) :
      NodeWF sig active env (.term (.set elemTy)) (.sep elemTy body)
  | argNil {env} :
      NodeWF sig active env (.args []) .argNil
  | argCons {env τ ts hd tl}
      (hhd : NodeWF sig active env (.term τ) hd)
      (htl : NodeWF sig active env (.args ts) tl) :
      NodeWF sig active env (.args (τ :: ts)) (.argCons hd tl)
  | eq {env τ l r}
      (heq : τ ∈ sig.eqTys)
      (hl : NodeWF sig active env (.term τ) l)
      (hr : NodeWF sig active env (.term τ) r) :
      NodeWF sig active env .form (.eq τ l r)
  | pred {env predIdx d args}
      (hd : sig.preds[predIdx]? = some d)
      (hreq : ∀ s ∈ d.reqStructs, s ∈ active)
      (hargs : NodeWF sig active env (.args d.argTys) args) :
      NodeWF sig active env .form (.pred predIdx args)
  | top {env} : NodeWF sig active env .form .top
  | bot {env} : NodeWF sig active env .form .bot
  | not {env φ} (hφ : NodeWF sig active env .form φ) :
      NodeWF sig active env .form (.not φ)
  | and {env φ ψ} (hφ : NodeWF sig active env .form φ) (hψ : NodeWF sig active env .form ψ) :
      NodeWF sig active env .form (.and φ ψ)
  | or {env φ ψ} (hφ : NodeWF sig active env .form φ) (hψ : NodeWF sig active env .form ψ) :
      NodeWF sig active env .form (.or φ ψ)
  | imp {env φ ψ} (hφ : NodeWF sig active env .form φ) (hψ : NodeWF sig active env .form ψ) :
      NodeWF sig active env .form (.imp φ ψ)
  | iff {env φ ψ} (hφ : NodeWF sig active env .form φ) (hψ : NodeWF sig active env .form ψ) :
      NodeWF sig active env .form (.iff φ ψ)
  | all {env τ body}
      (hq : τ ∈ sig.quantTys)
      (hbody : NodeWF sig active (τ :: env) .form body) :
      NodeWF sig active env .form (.all τ body)
  | ex {env τ body}
      (hq : τ ∈ sig.quantTys)
      (hbody : NodeWF sig active (τ :: env) .form body) :
      NodeWF sig active env .form (.ex τ body)

abbrev HasType (sig : Sig) (active : List (StructDecl sig.nSorts)) (env : List (Ty sig.nSorts))
    (t : RawNode sig.nSorts) (τ : Ty sig.nSorts) : Prop :=
  NodeWF sig active env (.term τ) t

abbrev ArgsHaveType (sig : Sig) (active : List (StructDecl sig.nSorts)) (env : List (Ty sig.nSorts))
    (a : RawNode sig.nSorts) (ts : List (Ty sig.nSorts)) : Prop :=
  NodeWF sig active env (.args ts) a

abbrev FormWF (sig : Sig) (active : List (StructDecl sig.nSorts)) (env : List (Ty sig.nSorts))
    (φ : RawNode sig.nSorts) : Prop :=
  NodeWF sig active env .form φ

/-- Computable structural typing checker for `RawNode`. -/
def checkNode (sig : Sig) (active : List (StructDecl sig.nSorts)) :
    List (Ty sig.nSorts) → TypingGoal sig.nSorts → RawNode sig.nSorts → Bool
  | env, .term τ, .var idx => env[idx]? == some τ
  | env, .term τ, .op opIdx args =>
      match sig.ops[opIdx]? with
      | some d =>
          decide (d.retTy = τ) && structsSatisfied d.reqStructs active &&
            checkNode sig active env (.args d.argTys) args
      | none => false
  | env, .term (.set τ), .sep elemTy body =>
      decide (elemTy = τ) && sig.sepTys.contains elemTy &&
        checkNode sig active (elemTy :: env) .form body
  | _, .args [], .argNil => true
  | env, .args (τ :: ts), .argCons hd tl =>
      checkNode sig active env (.term τ) hd && checkNode sig active env (.args ts) tl
  | env, .form, .eq τ l r =>
      sig.eqTys.contains τ && checkNode sig active env (.term τ) l &&
        checkNode sig active env (.term τ) r
  | env, .form, .pred predIdx args =>
      match sig.preds[predIdx]? with
      | some d =>
          structsSatisfied d.reqStructs active &&
            checkNode sig active env (.args d.argTys) args
      | none => false
  | _, .form, .top => true
  | _, .form, .bot => true
  | env, .form, .not φ => checkNode sig active env .form φ
  | env, .form, .and φ ψ => checkNode sig active env .form φ && checkNode sig active env .form ψ
  | env, .form, .or φ ψ => checkNode sig active env .form φ && checkNode sig active env .form ψ
  | env, .form, .imp φ ψ => checkNode sig active env .form φ && checkNode sig active env .form ψ
  | env, .form, .iff φ ψ => checkNode sig active env .form φ && checkNode sig active env .form ψ
  | env, .form, .all τ body =>
      sig.quantTys.contains τ && checkNode sig active (τ :: env) .form body
  | env, .form, .ex τ body =>
      sig.quantTys.contains τ && checkNode sig active (τ :: env) .form body
  | _, _, _ => false

def checkTerm (sig : Sig) (active : List (StructDecl sig.nSorts)) (env : List (Ty sig.nSorts))
    (t : RawNode sig.nSorts) (τ : Ty sig.nSorts) : Bool :=
  checkNode sig active env (.term τ) t

def checkArgs (sig : Sig) (active : List (StructDecl sig.nSorts)) (env : List (Ty sig.nSorts))
    (a : RawNode sig.nSorts) (ts : List (Ty sig.nSorts)) : Bool :=
  checkNode sig active env (.args ts) a

def checkForm (sig : Sig) (active : List (StructDecl sig.nSorts)) (env : List (Ty sig.nSorts))
    (φ : RawNode sig.nSorts) : Bool :=
  checkNode sig active env .form φ

/-- Soundness and completeness of the computable typechecker `checkNode`. -/
theorem checkNode_eq_true_iff (sig : Sig) (active : List (StructDecl sig.nSorts))
    (env : List (Ty sig.nSorts)) (g : TypingGoal sig.nSorts) (e : RawNode sig.nSorts) :
    checkNode sig active env g e = true ↔ NodeWF sig active env g e := by
  induction e generalizing env g with
  | var idx =>
    cases g with
    | term τ =>
      constructor
      · intro h
        simp [checkNode] at h
        exact NodeWF.var h
      · intro h
        cases h with
        | var hv => simp [checkNode, hv]
    | args ts =>
      constructor
      · intro h; cases ts <;> simp [checkNode] at h
      · intro h; cases h
    | form =>
      constructor
      · intro h; simp [checkNode] at h
      · intro h; cases h
  | op opIdx args ih =>
    cases g with
    | term τ =>
      constructor
      · intro h
        simp only [checkNode] at h
        cases hop : sig.ops[opIdx]? with
        | none => simp [hop] at h
        | some d =>
          simp only [hop, Bool.and_eq_true, decide_eq_true_eq] at h
          rcases h with ⟨⟨hret, hreq⟩, hargs⟩
          subst hret
          rw [structsSatisfied_eq_true_iff] at hreq
          exact NodeWF.op hop hreq ((ih env (.args d.argTys)).mp hargs)
      · intro h
        cases h with
        | op hd hreq hargs =>
          simp only [checkNode, hd, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨trivial, (structsSatisfied_eq_true_iff _ _).mpr hreq⟩, ?_⟩
          exact (ih env (.args _)).mpr hargs
    | args ts =>
      constructor
      · intro h; cases ts <;> simp [checkNode] at h
      · intro h; cases h
    | form =>
      constructor
      · intro h; simp [checkNode] at h
      · intro h; cases h
  | sep elemTy body ih =>
    cases g with
    | term τ =>
      constructor
      · intro h
        cases τ with
        | set τ' =>
          simp only [checkNode, Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem] at h
          rcases h with ⟨⟨heq, hsep⟩, hbody⟩
          subst heq
          exact NodeWF.sep hsep ((ih (elemTy :: env) .form).mp hbody)
        | base _ | prod _ _ | arrow _ _ =>
          simp [checkNode] at h
      · intro h
        cases h with
        | sep hsep hbody =>
          simp only [checkNode, Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem]
          exact ⟨⟨trivial, hsep⟩, (ih (elemTy :: env) .form).mpr hbody⟩
    | args ts =>
      constructor
      · intro h; cases ts <;> simp [checkNode] at h
      · intro h; cases h
    | form =>
      constructor
      · intro h; simp [checkNode] at h
      · intro h; cases h
  | argNil =>
    cases g with
    | args ts =>
      cases ts with
      | nil =>
        constructor
        · intro _; exact NodeWF.argNil
        · intro _; rfl
      | cons _ _ =>
        constructor
        · intro h; simp [checkNode] at h
        · intro h; cases h
    | term τ =>
      constructor
      · intro h; cases τ <;> simp [checkNode] at h
      · intro h; cases h
    | form =>
      constructor
      · intro h; simp [checkNode] at h
      · intro h; cases h
  | argCons hd tl ih1 ih2 =>
    cases g with
    | args ts =>
      cases ts with
      | nil =>
        constructor
        · intro h; simp [checkNode] at h
        · intro h; cases h
      | cons τ rest =>
        constructor
        · intro h
          simp only [checkNode, Bool.and_eq_true] at h
          exact NodeWF.argCons ((ih1 env (.term τ)).mp h.1) ((ih2 env (.args rest)).mp h.2)
        · intro h
          cases h with
          | argCons h1 h2 =>
            simp only [checkNode, Bool.and_eq_true]
            exact ⟨(ih1 env (.term τ)).mpr h1, (ih2 env (.args rest)).mpr h2⟩
    | term τ =>
      constructor
      · intro h; cases τ <;> simp [checkNode] at h
      · intro h; cases h
    | form =>
      constructor
      · intro h; simp [checkNode] at h
      · intro h; cases h
  | eq τ l r ihl ihr =>
    cases g with
    | form =>
      constructor
      · intro h
        simp only [checkNode, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
        exact NodeWF.eq h.1.1 ((ihl env (.term τ)).mp h.1.2) ((ihr env (.term τ)).mp h.2)
      · intro h
        cases h with
        | eq heq hl hr =>
          simp only [checkNode, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq]
          exact ⟨⟨heq, (ihl env (.term τ)).mpr hl⟩, (ihr env (.term τ)).mpr hr⟩
    | term τ' =>
      constructor
      · intro h; cases τ' <;> simp [checkNode] at h
      · intro h; cases h
    | args ts =>
      cases ts <;> constructor <;> intro h <;> (try simp [checkNode] at h) <;> cases h
  | pred predIdx args ih =>
    cases g with
    | form =>
      constructor
      · intro h
        simp only [checkNode] at h
        cases hp : sig.preds[predIdx]? with
        | none => simp [hp] at h
        | some d =>
          simp only [hp, Bool.and_eq_true] at h
          rw [structsSatisfied_eq_true_iff] at h
          exact NodeWF.pred hp h.1 ((ih env (.args d.argTys)).mp h.2)
      · intro h
        cases h with
        | pred hd hreq hargs =>
          simp only [checkNode, hd, Bool.and_eq_true]
          exact ⟨(structsSatisfied_eq_true_iff _ _).mpr hreq, (ih env (.args _)).mpr hargs⟩
    | term τ' =>
      constructor
      · intro h; cases τ' <;> simp [checkNode] at h
      · intro h; cases h
    | args ts =>
      cases ts <;> constructor <;> intro h <;> (try simp [checkNode] at h) <;> cases h
  | top =>
    cases g with
    | form =>
      constructor
      · intro _; exact NodeWF.top
      · intro _; rfl
    | term τ' =>
      constructor
      · intro h; cases τ' <;> simp [checkNode] at h
      · intro h; cases h
    | args ts =>
      cases ts <;> constructor <;> intro h <;> (try simp [checkNode] at h) <;> cases h
  | bot =>
    cases g with
    | form =>
      constructor
      · intro _; exact NodeWF.bot
      · intro _; rfl
    | term τ' =>
      constructor
      · intro h; cases τ' <;> simp [checkNode] at h
      · intro h; cases h
    | args ts =>
      cases ts <;> constructor <;> intro h <;> (try simp [checkNode] at h) <;> cases h
  | not φ ih =>
    cases g with
    | form =>
      constructor
      · intro h; exact NodeWF.not ((ih env .form).mp h)
      · intro h; cases h with | not hφ => exact (ih env .form).mpr hφ
    | term τ' =>
      constructor
      · intro h; cases τ' <;> simp [checkNode] at h
      · intro h; cases h
    | args ts =>
      cases ts <;> constructor <;> intro h <;> (try simp [checkNode] at h) <;> cases h
  | and φ ψ ih1 ih2 =>
    cases g with
    | form =>
      constructor
      · intro h
        simp only [checkNode, Bool.and_eq_true] at h
        exact NodeWF.and ((ih1 env .form).mp h.1) ((ih2 env .form).mp h.2)
      · intro h
        cases h with
        | and h1 h2 =>
          simp only [checkNode, Bool.and_eq_true]
          exact ⟨(ih1 env .form).mpr h1, (ih2 env .form).mpr h2⟩
    | term τ' =>
      constructor
      · intro h; cases τ' <;> simp [checkNode] at h
      · intro h; cases h
    | args ts =>
      cases ts <;> constructor <;> intro h <;> (try simp [checkNode] at h) <;> cases h
  | or φ ψ ih1 ih2 =>
    cases g with
    | form =>
      constructor
      · intro h
        simp only [checkNode, Bool.and_eq_true] at h
        exact NodeWF.or ((ih1 env .form).mp h.1) ((ih2 env .form).mp h.2)
      · intro h
        cases h with
        | or h1 h2 =>
          simp only [checkNode, Bool.and_eq_true]
          exact ⟨(ih1 env .form).mpr h1, (ih2 env .form).mpr h2⟩
    | term τ' =>
      constructor
      · intro h; cases τ' <;> simp [checkNode] at h
      · intro h; cases h
    | args ts =>
      cases ts <;> constructor <;> intro h <;> (try simp [checkNode] at h) <;> cases h
  | imp φ ψ ih1 ih2 =>
    cases g with
    | form =>
      constructor
      · intro h
        simp only [checkNode, Bool.and_eq_true] at h
        exact NodeWF.imp ((ih1 env .form).mp h.1) ((ih2 env .form).mp h.2)
      · intro h
        cases h with
        | imp h1 h2 =>
          simp only [checkNode, Bool.and_eq_true]
          exact ⟨(ih1 env .form).mpr h1, (ih2 env .form).mpr h2⟩
    | term τ' =>
      constructor
      · intro h; cases τ' <;> simp [checkNode] at h
      · intro h; cases h
    | args ts =>
      cases ts <;> constructor <;> intro h <;> (try simp [checkNode] at h) <;> cases h
  | iff φ ψ ih1 ih2 =>
    cases g with
    | form =>
      constructor
      · intro h
        simp only [checkNode, Bool.and_eq_true] at h
        exact NodeWF.iff ((ih1 env .form).mp h.1) ((ih2 env .form).mp h.2)
      · intro h
        cases h with
        | iff h1 h2 =>
          simp only [checkNode, Bool.and_eq_true]
          exact ⟨(ih1 env .form).mpr h1, (ih2 env .form).mpr h2⟩
    | term τ' =>
      constructor
      · intro h; cases τ' <;> simp [checkNode] at h
      · intro h; cases h
    | args ts =>
      cases ts <;> constructor <;> intro h <;> (try simp [checkNode] at h) <;> cases h
  | all τ body ih =>
    cases g with
    | form =>
      constructor
      · intro h
        simp only [checkNode, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
        exact NodeWF.all h.1 ((ih (τ :: env) .form).mp h.2)
      · intro h
        cases h with
        | all hq hb =>
          simp only [checkNode, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq]
          exact ⟨hq, (ih (τ :: env) .form).mpr hb⟩
    | term τ' =>
      constructor
      · intro h; cases τ' <;> simp [checkNode] at h
      · intro h; cases h
    | args ts =>
      cases ts <;> constructor <;> intro h <;> (try simp [checkNode] at h) <;> cases h
  | ex τ body ih =>
    cases g with
    | form =>
      constructor
      · intro h
        simp only [checkNode, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
        exact NodeWF.ex h.1 ((ih (τ :: env) .form).mp h.2)
      · intro h
        cases h with
        | ex hq hb =>
          simp only [checkNode, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq]
          exact ⟨hq, (ih (τ :: env) .form).mpr hb⟩
    | term τ' =>
      constructor
      · intro h; cases τ' <;> simp [checkNode] at h
      · intro h; cases h
    | args ts =>
      cases ts <;> constructor <;> intro h <;> (try simp [checkNode] at h) <;> cases h

theorem checkForm_eq_true_iff (sig : Sig) (active : List (StructDecl sig.nSorts))
    (env : List (Ty sig.nSorts)) (φ : RawNode sig.nSorts) :
    checkForm sig active env φ = true ↔ FormWF sig active env φ :=
  checkNode_eq_true_iff sig active env .form φ

/-- Every well-formed term or formula has strictly positive `nodeSize ≥ 1`. -/
theorem NodeWF.size_pos {sig : Sig} {active : List (StructDecl sig.nSorts)}
    {env : List (Ty sig.nSorts)} {g : TypingGoal sig.nSorts} {e : RawNode sig.nSorts}
    (h : NodeWF sig active env g e) :
    match g with
    | .term _ => 1 ≤ nodeSize sig e
    | .form => 1 ≤ nodeSize sig e
    | .args ts => ts.length ≤ nodeSize sig e := by
  induction h with
  | var _ => simp [nodeSize]
  | op hd _ _ =>
    dsimp [nodeSize]
    rw [hd]
    exact Nat.le_trans (OpDecl.cost_pos _) (Nat.le_add_right _ _)
  | sep _ _ => simp [nodeSize]
  | argNil => simp [nodeSize]
  | argCons _ _ ih1 ih2 =>
    simp only [nodeSize, List.length_cons]
    omega
  | eq _ _ _ => simp [nodeSize]; omega
  | pred hd _ _ =>
    dsimp [nodeSize]
    rw [hd]
    exact Nat.le_trans (PredDecl.cost_pos _) (Nat.le_add_right _ _)
  | top => simp [nodeSize]
  | bot => simp [nodeSize]
  | not _ => simp [nodeSize]
  | and _ _ => simp [nodeSize]; omega
  | or _ _ => simp [nodeSize]; omega
  | imp _ _ => simp [nodeSize]; omega
  | iff _ _ => simp [nodeSize]; omega
  | all _ _ => simp [nodeSize]
  | ex _ _ => simp [nodeSize]

/-- Structural-extension monotonicity (right-appending free variables & adding structures)
preserves `NodeWF` on the exact same AST with zero de Bruijn index shifts (`ML-10`). -/
theorem NodeWF.weaken_free {sig : Sig} {active₁ active₂ : List (StructDecl sig.nSorts)}
    (hact : ∀ s ∈ active₁, s ∈ active₂) (Δ_free : List (Ty sig.nSorts))
    {env : List (Ty sig.nSorts)} {g : TypingGoal sig.nSorts} {e : RawNode sig.nSorts}
    (h : NodeWF sig active₁ env g e) :
    NodeWF sig active₂ (env ++ Δ_free) g e := by
  induction h with
  | var hv =>
    exact NodeWF.var (by simpa using env_lookup_append_free _ [] Δ_free (by simpa using hv))
  | op hd hreq _ ih =>
    exact NodeWF.op hd (fun s hs => hact s (hreq s hs)) ih
  | sep hsep _ ih =>
    exact NodeWF.sep hsep (by simpa [List.cons_append] using ih)
  | argNil => exact NodeWF.argNil
  | argCons _ _ ih1 ih2 => exact NodeWF.argCons ih1 ih2
  | eq heq _ _ ih1 ih2 => exact NodeWF.eq heq ih1 ih2
  | pred hd hreq _ ih =>
    exact NodeWF.pred hd (fun s hs => hact s (hreq s hs)) ih
  | top => exact NodeWF.top
  | bot => exact NodeWF.bot
  | not _ ih => exact NodeWF.not ih
  | and _ _ ih1 ih2 => exact NodeWF.and ih1 ih2
  | or _ _ ih1 ih2 => exact NodeWF.or ih1 ih2
  | imp _ _ ih1 ih2 => exact NodeWF.imp ih1 ih2
  | iff _ _ ih1 ih2 => exact NodeWF.iff ih1 ih2
  | all hq _ ih => exact NodeWF.all hq (by simpa [List.cons_append] using ih)
  | ex hq _ ih => exact NodeWF.ex hq (by simpa [List.cons_append] using ih)

/-- Signature-extension monotonicity: lifting along `SubSig sig₀ sig₁` preserves `NodeWF`
and exact `nodeSize`. -/
theorem NodeWF.lift {sig₀ sig₁ : Sig} (hsub : SubSig sig₀ sig₁)
    {active : List (StructDecl sig₀.nSorts)} {env : List (Ty sig₀.nSorts)}
    {g : TypingGoal sig₀.nSorts} {e : RawNode sig₀.nSorts}
    (h : NodeWF sig₀ active env g e) :
    NodeWF sig₁ (active.map (StructDecl.lift hsub.nSorts_le))
      (env.map (Ty.lift hsub.nSorts_le)) (g.lift hsub.nSorts_le) (e.lift hsub.nSorts_le) := by
  induction h with
  | var hv =>
    refine NodeWF.var ?_
    rw [List.getElem?_map, hv]
    rfl
  | op hd hreq _ ih =>
    refine NodeWF.op (hsub.op_getElem? hd) ?_ ih
    intro s hs
    simp only [OpDecl.lift, List.mem_map] at hs
    rcases hs with ⟨s₀, hs₀, rfl⟩
    exact List.mem_map.mpr ⟨s₀, hreq s₀ hs₀, rfl⟩
  | sep hsep _ ih =>
    exact NodeWF.sep (hsub.sep_sub _ hsep) (by simpa [List.map_cons, TypingGoal.lift] using ih)
  | argNil => exact NodeWF.argNil
  | argCons _ _ ih1 ih2 => exact NodeWF.argCons ih1 ih2
  | eq heq _ _ ih1 ih2 => exact NodeWF.eq (hsub.eq_sub _ heq) ih1 ih2
  | pred hd hreq _ ih =>
    refine NodeWF.pred (hsub.pred_getElem? hd) ?_ ih
    intro s hs
    simp only [PredDecl.lift, List.mem_map] at hs
    rcases hs with ⟨s₀, hs₀, rfl⟩
    exact List.mem_map.mpr ⟨s₀, hreq s₀ hs₀, rfl⟩
  | top => exact NodeWF.top
  | bot => exact NodeWF.bot
  | not _ ih => exact NodeWF.not ih
  | and _ _ ih1 ih2 => exact NodeWF.and ih1 ih2
  | or _ _ ih1 ih2 => exact NodeWF.or ih1 ih2
  | imp _ _ ih1 ih2 => exact NodeWF.imp ih1 ih2
  | iff _ _ ih1 ih2 => exact NodeWF.iff ih1 ih2
  | all hq _ ih => exact NodeWF.all (hsub.quant_sub _ hq) (by simpa [List.map_cons, TypingGoal.lift] using ih)
  | ex hq _ ih => exact NodeWF.ex (hsub.quant_sub _ hq) (by simpa [List.map_cons, TypingGoal.lift] using ih)

theorem NodeWF.lift_size {sig₀ sig₁ : Sig} (hsub : SubSig sig₀ sig₁)
    {active : List (StructDecl sig₀.nSorts)} {env : List (Ty sig₀.nSorts)}
    {g : TypingGoal sig₀.nSorts} {e : RawNode sig₀.nSorts}
    (h : NodeWF sig₀ active env g e) :
    nodeSize sig₁ (e.lift hsub.nSorts_le) = nodeSize sig₀ e := by
  induction h with
  | var _ => rfl
  | op hd _ _ ih =>
    simp [RawNode.lift, nodeSize, hd, hsub.op_getElem? hd, OpDecl.lift, OpDecl.cost, ih]
  | sep _ _ ih => simp [RawNode.lift, nodeSize, ih]
  | argNil => rfl
  | argCons _ _ ih1 ih2 => simp [RawNode.lift, nodeSize, ih1, ih2]
  | eq _ _ _ ih1 ih2 => simp [RawNode.lift, nodeSize, ih1, ih2]
  | pred hd _ _ ih =>
    simp [RawNode.lift, nodeSize, hd, hsub.pred_getElem? hd, PredDecl.lift, PredDecl.cost, ih]
  | top => rfl
  | bot => rfl
  | not _ ih => simp [RawNode.lift, nodeSize, ih]
  | and _ _ ih1 ih2 => simp [RawNode.lift, nodeSize, ih1, ih2]
  | or _ _ ih1 ih2 => simp [RawNode.lift, nodeSize, ih1, ih2]
  | imp _ _ ih1 ih2 => simp [RawNode.lift, nodeSize, ih1, ih2]
  | iff _ _ ih1 ih2 => simp [RawNode.lift, nodeSize, ih1, ih2]
  | all _ _ ih => simp [RawNode.lift, nodeSize, ih]
  | ex _ _ ih => simp [RawNode.lift, nodeSize, ih]

/-- Syntactic Isolation Theorem (operators): an operator whose `reqStructs` are not all present in
`active` can NEVER be well-formed in `NodeWF`. -/
theorem not_hasType_op_of_missing_struct {sig : Sig} {active : List (StructDecl sig.nSorts)}
    {env : List (Ty sig.nSorts)} {opIdx : Nat} {d : OpDecl sig.nSorts} {args : RawNode sig.nSorts}
    {τ : Ty sig.nSorts} (hd : sig.ops[opIdx]? = some d)
    (hmiss : ∃ s ∈ d.reqStructs, s ∉ active) :
    ¬ HasType sig active env (.op opIdx args) τ := by
  intro hwf
  cases hwf with
  | op hd' hreq _ =>
    rw [hd] at hd'
    injection hd' with hEq
    subst hEq
    rcases hmiss with ⟨s, hs, hna⟩
    exact hna (hreq s hs)

/-- Syntactic Isolation Theorem (predicates): a predicate whose `reqStructs` are not all present in
`active` can NEVER be well-formed in `FormWF`. -/
theorem not_formWF_pred_of_missing_struct {sig : Sig} {active : List (StructDecl sig.nSorts)}
    {env : List (Ty sig.nSorts)} {predIdx : Nat} {d : PredDecl sig.nSorts}
    {args : RawNode sig.nSorts} (hd : sig.preds[predIdx]? = some d)
    (hmiss : ∃ s ∈ d.reqStructs, s ∉ active) :
    ¬ FormWF sig active env (.pred predIdx args) := by
  intro hwf
  cases hwf with
  | pred hd' hreq _ =>
    rw [hd] at hd'
    injection hd' with hEq
    subst hEq
    rcases hmiss with ⟨s, hs, hna⟩
    exact hna (hreq s hs)

end OpenTheory.Generative

