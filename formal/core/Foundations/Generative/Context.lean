import Foundations.Generative.Signature

/-! # Ordered two-sided de Bruijn contexts and the structural extension DAG

Free variables (`freeVars`) grow on the **right** (`Γ.freeVars ++ Δ.addedVars`), while local
bound variables (`B`) grow on the **left** (`τ :: B`), with combined index lookup in `B ++ Γ.freeTys`.
Consequently, extending a context along `Γ ◁ Δ` or joining two contexts in the structural DAG
preserves every existing de Bruijn index without shifting.
-/

namespace OpenTheory.Generative

/-- An explicit formal context over `sig`: ordered free-variable telescope, active sort-indexed
structural capabilities, and DAG parent IDs. -/
structure Ctx (sig : Sig) where
  id : String
  freeVars : List (String × Ty sig.nSorts)
  activeStructs : List (StructDecl sig.nSorts)
  parentIds : List String
  deriving DecidableEq, Repr

/-- The type telescope of free variables (oldest variable at index 0; grows on the right). -/
def Ctx.freeTys {sig : Sig} (Γ : Ctx sig) : List (Ty sig.nSorts) :=
  Γ.freeVars.map Prod.snd

/-- An explicit structural extension `Δ` adding variables and sort-indexed capabilities. -/
structure CtxExtension (sig : Sig) where
  reqStructs : List (StructDecl sig.nSorts)
  addedVars : List (String × Ty sig.nSorts)
  addedStructs : List (StructDecl sig.nSorts)
  deriving DecidableEq, Repr

/-- Applicability judgment: every prerequisite structure of `Δ` is already active in `Γ`. -/
def CtxExtension.Applicable {sig : Sig} (Γ : Ctx sig) (Δ : CtxExtension sig) : Prop :=
  ∀ s ∈ Δ.reqStructs, s ∈ Γ.activeStructs

/-- Extend `Γ` along `Δ`, appending new free variables on the right to preserve all indices. -/
def Ctx.extend {sig : Sig} (Γ : Ctx sig) (newId : String) (Δ : CtxExtension sig) : Ctx sig :=
  { id := newId
    freeVars := Γ.freeVars ++ Δ.addedVars
    activeStructs := Γ.activeStructs ++ Δ.addedStructs
    parentIds := [Γ.id] }

/-- Explicit DAG compatibility join of two contexts, merging free variables without dropping
distinct variables from `Γ₂` and deduplicating `activeStructs`, while adding compatibility
mixins (such as `borel` joining `metric` and `measurable`). -/
def Ctx.join {sig : Sig} (Γ₁ Γ₂ : Ctx sig) (newId : String)
    (extraVars : List (String × Ty sig.nSorts))
    (compatStructs : List (StructDecl sig.nSorts)) : Ctx sig :=
  let mergedVars :=
    Γ₁.freeVars ++ (Γ₂.freeVars.filter fun v => !Γ₁.freeVars.contains v) ++ extraVars
  let baseStructs :=
    Γ₁.activeStructs ++ (Γ₂.activeStructs.filter fun s => !Γ₁.activeStructs.contains s)
  let mergedStructs :=
    baseStructs ++ (compatStructs.filter fun s => !baseStructs.contains s)
  { id := newId
    freeVars := mergedVars
    activeStructs := mergedStructs
    parentIds := [Γ₁.id, Γ₂.id] }

/-- Decidable check that every required structure is active in the context. -/
def structsSatisfied {nSorts : Nat} (req active : List (StructDecl nSorts)) : Bool :=
  req.all (fun s => active.contains s)

theorem structsSatisfied_eq_true_iff {nSorts : Nat} (req active : List (StructDecl nSorts)) :
    structsSatisfied req active = true ↔ ∀ s ∈ req, s ∈ active := by
  simp [structsSatisfied, List.all_eq_true]

theorem structsSatisfied_mono {nSorts : Nat} {req active₁ active₂ : List (StructDecl nSorts)}
    (hsub : ∀ s ∈ active₁, s ∈ active₂) (h : structsSatisfied req active₁ = true) :
    structsSatisfied req active₂ = true := by
  rw [structsSatisfied_eq_true_iff] at h ⊢
  intro s hs
  exact hsub s (h s hs)

/-- Key two-sided de Bruijn index-invariance theorem: appending new free variables on the right
preserves every variable lookup under arbitrary bound-variable stacks `B`. -/
theorem env_lookup_append_free {nSorts : Nat} (B Γ_free Δ_free : List (Ty nSorts))
    {i : Nat} {τ : Ty nSorts} (h : (B ++ Γ_free)[i]? = some τ) :
    (B ++ (Γ_free ++ Δ_free))[i]? = some τ := by
  rw [← List.append_assoc]
  have hlt : i < (B ++ Γ_free).length := by
    by_contra hge
    have hge' : (B ++ Γ_free).length ≤ i := Nat.le_of_not_lt hge
    simp [List.getElem?_eq_none hge'] at h
  rw [List.getElem?_append_left hlt]
  exact h

theorem Ctx.extend_freeTys {sig : Sig} (Γ : Ctx sig) (newId : String) (Δ : CtxExtension sig) :
    (Γ.extend newId Δ).freeTys = Γ.freeTys ++ Δ.addedVars.map Prod.snd := by
  simp [Ctx.extend, Ctx.freeTys]

theorem Ctx.extend_structs_sub {sig : Sig} (Γ : Ctx sig) (newId : String) (Δ : CtxExtension sig) :
    ∀ s ∈ Γ.activeStructs, s ∈ (Γ.extend newId Δ).activeStructs := by
  intro s hs
  exact List.mem_append_left Δ.addedStructs hs

end OpenTheory.Generative

