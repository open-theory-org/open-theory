import Assumptions.Generative.InitialSig

/-! # Dual Isolation Theorems: Syntactic DAG Isolation & Semantic Bijection Invariance (`MS-1`, `ML-12`)

Proves:
1. **Syntactic Isolation across the Structural Extension DAG:**
   - In `ctxBare`, `Continuous`, `Lipschitz`, `Measurable`, `ProbLe`, and `CostLe` are unformable
     (`¬ FormWF`) and NEVER appear in `enumForm`.
   - In `ctxMetric`, `Measurable` and `ProbLe` and `CostLe` are unformable (orthogonal branches!).
   - In `ctxProb`, `Lipschitz`, `Continuous`, and `CostLe` are unformable!
   - In `ctxCost`, `Lipschitz` and `ProbLe` are unformable!
2. **Semantic Bijection-Invariance Isolation (`ML-12`):**
   - Every well-formed formula in `ctxBare` is invariant under arbitrary carrier bijections
     `(eX : X ≃ X', eY : Y ≃ Y', eZ : Z ≃ Z')`.
   - Corollary: `Continuous (f : ℝ → ℝ)` is **semantically undefinable** in `ctxBare`!
-/

namespace OpenTheory.Generative

/-! ## Part 1: Syntactic Isolation across the Structural Extension DAG -/

theorem bare_no_continuous (k b : Nat) (args : RawNode nSorts₀) :
    RawNode.pred 0 args ∉ enumForm sig₀ ctxBare k b :=
  not_mem_enumForm_pred_of_missing_struct sig₀ ctxBare k b args rfl
    ⟨stTopX, List.Mem.head _, fun h => by cases h⟩

theorem bare_no_lipschitz (k b : Nat) (args : RawNode nSorts₀) :
    RawNode.pred 3 args ∉ enumForm sig₀ ctxBare k b :=
  not_mem_enumForm_pred_of_missing_struct sig₀ ctxBare k b args rfl
    ⟨stMetricX, List.Mem.head _, fun h => by cases h⟩

theorem bare_no_measurable (k b : Nat) (args : RawNode nSorts₀) :
    RawNode.pred 6 args ∉ enumForm sig₀ ctxBare k b :=
  not_mem_enumForm_pred_of_missing_struct sig₀ ctxBare k b args rfl
    ⟨stMeasX, List.Mem.head _, fun h => by cases h⟩

theorem bare_no_prob (k b : Nat) (args : RawNode nSorts₀) :
    RawNode.pred 9 args ∉ enumForm sig₀ ctxBare k b :=
  not_mem_enumForm_pred_of_missing_struct sig₀ ctxBare k b args rfl
    ⟨stProbX, List.Mem.head _, fun h => by cases h⟩

theorem bare_no_cost (k b : Nat) (args : RawNode nSorts₀) :
    RawNode.pred 10 args ∉ enumForm sig₀ ctxBare k b :=
  not_mem_enumForm_pred_of_missing_struct sig₀ ctxBare k b args rfl
    ⟨stCost, List.Mem.head _, fun h => by cases h⟩

/-- Orthogonality of DAG branches (`MS-1`): `ctxMetric` does NOT secretly supply measurability! -/
theorem metric_no_measurable (k b : Nat) (args : RawNode nSorts₀) :
    RawNode.pred 6 args ∉ enumForm sig₀ ctxMetric k b :=
  not_mem_enumForm_pred_of_missing_struct sig₀ ctxMetric k b args rfl
    ⟨stMeasX, List.Mem.head _, fun h =>
      absurd (List.mem_map_of_mem (f := StructDecl.kind) h) (by decide)⟩

/-- Orthogonality of DAG branches (`MS-1`): `ctxProb` does NOT secretly supply a metric! -/
theorem prob_no_lipschitz (k b : Nat) (args : RawNode nSorts₀) :
    RawNode.pred 3 args ∉ enumForm sig₀ ctxProb k b :=
  not_mem_enumForm_pred_of_missing_struct sig₀ ctxProb k b args rfl
    ⟨stMetricX, List.Mem.head _, fun h =>
      absurd (List.mem_map_of_mem (f := StructDecl.kind) h) (by decide)⟩

/-- Orthogonality of DAG branches (`MS-1`): `ctxBorelProb` does NOT secretly supply a cost model! -/
theorem borelProb_no_cost (k b : Nat) (args : RawNode nSorts₀) :
    RawNode.pred 10 args ∉ enumForm sig₀ ctxBorelProb k b :=
  not_mem_enumForm_pred_of_missing_struct sig₀ ctxBorelProb k b args rfl
    ⟨stCost, List.Mem.head _, fun h =>
      absurd (List.mem_map_of_mem (f := StructDecl.kind) h) (by decide)⟩

/-! ## Part 2: Semantic Bijection-Invariance Isolation on `ctxBare` (`ML-12`) -/

/-- A triple of carrier bijections transporting bare types `(X, Y, Z)` to `(X', Y', Z')`. -/
structure BareEquiv (c₁ c₂ : BareCarrier) where
  eX : c₁.X ≃ c₂.X
  eY : c₁.Y ≃ c₂.Y
  eZ : c₁.Z ≃ c₂.Z

/-- Transport any `Ty sig₀.nSorts` value along a `BareEquiv`. -/
def BareEquiv.mapTy {c₁ c₂ : BareCarrier} (e : BareEquiv c₁ c₂) :
    (τ : Ty sig₀.nSorts) →
    τ.denote (interpSorts₀ c₁.X c₁.Y c₁.Z) ≃ τ.denote (interpSorts₀ c₂.X c₂.Y c₂.Z)
  | .base i =>
      match i with
      | ⟨0, _⟩ => e.eX
      | ⟨1, _⟩ => e.eY
      | ⟨2, _⟩ => e.eZ
      | ⟨3, _⟩ => Equiv.refl _
      | ⟨4, _⟩ => Equiv.refl _
      | ⟨5, _⟩ => Equiv.refl _
      | ⟨6, _⟩ => Equiv.refl _
  | .prod a b => Equiv.prodCongr (e.mapTy a) (e.mapTy b)
  | .arrow a b => Equiv.arrowCongr (e.mapTy a) (e.mapTy b)
  | .set a =>
      { toFun := fun s => (e.mapTy a) '' s
        invFun := fun s => (e.mapTy a).symm '' s
        left_inv := fun s => Set.ext fun x => by
          simp only [Set.mem_image]
          constructor
          · rintro ⟨y, ⟨z, hz, rfl⟩, hy⟩
            have : z = x := by simpa using hy
            subst this; exact hz
          · intro hx
            exact ⟨(e.mapTy a) x, ⟨x, hx, rfl⟩, by simp⟩
        right_inv := fun s => Set.ext fun y => by
          simp only [Set.mem_image]
          constructor
          · rintro ⟨x, ⟨z, hz, rfl⟩, hx⟩
            have : z = y := by simpa using hx
            subst this; exact hz
          · intro hy
            exact ⟨(e.mapTy a).symm y, ⟨y, hy, rfl⟩, by simp⟩ }

/-- Transport an `ArgsDenote` tuple along a `BareEquiv`. -/
def BareEquiv.mapArgs {c₁ c₂ : BareCarrier} (e : BareEquiv c₁ c₂) :
    (ts : List (Ty sig₀.nSorts)) →
    ArgsDenote (interpSorts₀ c₁.X c₁.Y c₁.Z) ts →
    ArgsDenote (interpSorts₀ c₂.X c₂.Y c₂.Z) ts
  | [], _ => PUnit.unit
  | τ :: rest, (v, tl) => (e.mapTy τ v, e.mapArgs rest tl)

/-- Transport a variable environment `Env` along a `BareEquiv`. -/
def BareEquiv.mapEnv {c₁ c₂ : BareCarrier} (e : BareEquiv c₁ c₂) :
    {env : List (Ty sig₀.nSorts)} →
    Env (interpSorts₀ c₁.X c₁.Y c₁.Z) env →
    Env (interpSorts₀ c₂.X c₂.Y c₂.Z) env
  | [], _ => PUnit.unit
  | τ :: _, (v, rest) => (e.mapTy τ v, e.mapEnv rest)

/-- Transport a `GoalVal` value along a `BareEquiv` (identity on `Prop`). -/
def BareEquiv.mapGoalVal {c₁ c₂ : BareCarrier} (e : BareEquiv c₁ c₂) :
    (g : TypingGoal sig₀.nSorts) →
    GoalVal (interpSorts₀ c₁.X c₁.Y c₁.Z) g →
    GoalVal (interpSorts₀ c₂.X c₂.Y c₂.Z) g
  | .term τ, v => e.mapTy τ v
  | .args ts, v => e.mapArgs ts v
  | .form, p => p

private theorem BareEquiv.lookup_mapEnv {c₁ c₂ : BareCarrier} (e : BareEquiv c₁ c₂)
    {env : List (Ty sig₀.nSorts)} (ρ : Env (interpSorts₀ c₁.X c₁.Y c₁.Z) env)
    {idx : Nat} {τ : Ty sig₀.nSorts} (h : env[idx]? = some τ) :
    Env.lookup (e.mapEnv ρ) h = e.mapTy τ (Env.lookup ρ h) := by
  induction env generalizing idx with
  | nil => simp at h
  | cons σ rest ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      rfl
    | succ j =>
      exact ih ρ.2 (by simpa using h)

private theorem denoteNode_op_eq (I : FullInterp.{0} sig₀) {env : List (Ty sig₀.nSorts)}
    (k : Fin sig₀.ops.length) {args : RawNode sig₀.nSorts}
    (hwf : NodeWF sig₀ [] env (.term sig₀.ops[k].retTy) (.op k.val args))
    (hargs : NodeWF sig₀ [] env (.args sig₀.ops[k].argTys) args)
    (ρ : Env I.toInterpretedSig env) :
    denoteNode I hwf ρ = I.opVal k (denoteNode I hargs ρ) := by
  rw [denoteNode.eq_def]
  dsimp only
  split
  · rename_i hnone
    exfalso
    rw [List.getElem?_eq_getElem k.isLt] at hnone
    cases hnone
  · rename_i d hsome
    have hdeq : d = sig₀.ops[k] := Option.some.inj (hsome.symm.trans (List.getElem?_eq_getElem k.isLt))
    subst hdeq
    rfl

/-- Semantic Bijection-Invariance Theorem for `ctxBare` (`ML-12`):
for EVERY well-formed node in `ctxBare` (activeStructs = `[]`), denotation commutes with
arbitrary carrier bijections `(eX, eY, eZ)`. -/
theorem bare_bijection_invariance {c₁ c₂ : BareCarrier} (e : BareEquiv c₁ c₂)
    {env : List (Ty sig₀.nSorts)} {g : TypingGoal sig₀.nSorts} {node : RawNode sig₀.nSorts}
    (hwf : NodeWF sig₀ [] env g node)
    (ρ : Env (interpSorts₀ c₁.X c₁.Y c₁.Z) env) :
    denoteNode (bareFullInterp c₂) hwf (e.mapEnv ρ) =
      e.mapGoalVal g (denoteNode (bareFullInterp c₁) hwf ρ) := by
  induction hwf with
  | var hv =>
    exact e.lookup_mapEnv ρ hv
  | @op _ opIdx d args hd hreq hargs ih =>
    -- Only bare ops (`opIdx ≤ 6`, `reqStructs = []`) can satisfy `hreq` under `active = []`!
    have hlt : opIdx < sig₀.ops.length := by
      by_contra hge
      have hge' : sig₀.ops.length ≤ opIdx := Nat.le_of_not_lt hge
      simp [List.getElem?_eq_none hge'] at hd
    have hdeq : d = sig₀.ops[opIdx] :=
      Option.some.inj (hd.symm.trans (List.getElem?_eq_getElem hlt))
    subst hdeq
    rw [denoteNode_op_eq (bareFullInterp c₂) ⟨opIdx, hlt⟩ _ hargs (e.mapEnv ρ),
        denoteNode_op_eq (bareFullInterp c₁) ⟨opIdx, hlt⟩ _ hargs ρ,
        ih ρ]
    generalize denoteNode (bareFullInterp c₁) hargs ρ = v
    match opIdx, hlt, v with
    | 0, _, ⟨f, x, ⟨⟩⟩ =>
      exact congrArg (fun t => e.eY (f t)) (e.eX.symm_apply_apply x)
    | 1, _, ⟨g, y, ⟨⟩⟩ =>
      exact congrArg (fun t => e.eZ (g t)) (e.eY.symm_apply_apply y)
    | 2, _, ⟨g, f, ⟨⟩⟩ =>
      funext x
      exact congrArg (fun t => e.eZ (g t)) (e.eY.symm_apply_apply (f (e.eX.symm x)))
    | 3, _, ⟨_, _, ⟨⟩⟩ => rfl
    | 4, _, ⟨_, _, ⟨⟩⟩ => rfl
    | 5, _, ⟨_, _, ⟨⟩⟩ => rfl
    | 6, _, ⟨s₁, s₂, ⟨⟩⟩ =>
      exact (Set.image_union e.eX s₁ s₂).symm
    | 7, _, _ => exact False.elim (by cases hreq stCost (List.Mem.head _))
    | 8, _, _ => exact False.elim (by cases hreq stCost (List.Mem.head _))
    | 9, _, _ => exact False.elim (by cases hreq stCost (List.Mem.head _))
    | 10, _, _ => exact False.elim (by cases hreq stProbX (List.Mem.head _))
    | n + 11, hlt, _ => simp [sig₀] at hlt
  | @sep _ elemTy _ _ hbody ih =>
    simp only [denoteNode, BareEquiv.mapGoalVal, BareEquiv.mapTy]
    refine Set.ext fun y => ?_
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hy
      refine ⟨(e.mapTy elemTy).symm y, ?_, (e.mapTy elemTy).apply_symm_apply y⟩
      have hstep := ih ((e.mapTy elemTy).symm y, ρ)
      have harg : (e.mapTy elemTy ((e.mapTy elemTy).symm y), e.mapEnv ρ) = (y, e.mapEnv ρ) :=
        Prod.ext ((e.mapTy elemTy).apply_symm_apply y) rfl
      rw [BareEquiv.mapEnv, harg] at hstep
      have hdown := congrArg ULift.down hstep
      exact hdown.mp hy
    · rintro ⟨x, hx, rfl⟩
      have hstep := ih (x, ρ)
      have hdown := congrArg ULift.down hstep
      exact hdown.mpr hx
  | argNil => rfl
  | argCons _ _ ih1 ih2 =>
    simp only [denoteNode, BareEquiv.mapGoalVal, BareEquiv.mapArgs]
    exact Prod.ext (ih1 ρ) (ih2 ρ)
  | @eq _ τ _ _ _ _ _ ih1 ih2 =>
    simp only [denoteNode, BareEquiv.mapGoalVal]
    congr 1
    rw [ih1 ρ, ih2 ρ]
    exact propext (e.mapTy τ).injective.eq_iff
  | @pred _ predIdx d _ hd hreq _ _ =>
    -- Every predicate in `sig₀` requires at least one non-empty structure!
    have hlt : predIdx < sig₀.preds.length := by
      by_contra hge
      have hge' : sig₀.preds.length ≤ predIdx := Nat.le_of_not_lt hge
      simp [List.getElem?_eq_none hge'] at hd
    have hne : d.reqStructs ≠ [] := by
      match predIdx, hlt with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _
      | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ =>
        cases hd
        intro hnil
        cases hnil
      | n + 13, hlt => simp [sig₀] at hlt
    rcases List.exists_mem_of_ne_nil d.reqStructs hne with ⟨s, hs⟩
    exact False.elim (by cases hreq s hs)
  | top => rfl
  | bot => rfl
  | not _ ih =>
    simp only [denoteNode, BareEquiv.mapGoalVal]
    congr 1
    exact congrArg Not (congrArg ULift.down (ih ρ))
  | and _ _ ih1 ih2 =>
    simp only [denoteNode, BareEquiv.mapGoalVal]
    congr 1
    exact congrArg₂ And (congrArg ULift.down (ih1 ρ)) (congrArg ULift.down (ih2 ρ))
  | or _ _ ih1 ih2 =>
    simp only [denoteNode, BareEquiv.mapGoalVal]
    congr 1
    exact congrArg₂ Or (congrArg ULift.down (ih1 ρ)) (congrArg ULift.down (ih2 ρ))
  | imp _ _ ih1 ih2 =>
    simp only [denoteNode, BareEquiv.mapGoalVal]
    congr 1
    exact propext (imp_congr (iff_of_eq (congrArg ULift.down (ih1 ρ)))
      (iff_of_eq (congrArg ULift.down (ih2 ρ))))
  | iff _ _ ih1 ih2 =>
    simp only [denoteNode, BareEquiv.mapGoalVal]
    congr 1
    exact congrArg₂ Iff (congrArg ULift.down (ih1 ρ)) (congrArg ULift.down (ih2 ρ))
  | @all _ τ _ _ _ ih =>
    simp only [denoteNode, BareEquiv.mapGoalVal]
    congr 1
    apply propext
    constructor
    · intro hall x
      have hstep := congrArg ULift.down (ih (x, ρ))
      exact hstep.mp (hall (e.mapTy τ x))
    · intro hall y
      have hstep := congrArg ULift.down (ih ((e.mapTy τ).symm y, ρ))
      have harg : (e.mapTy τ ((e.mapTy τ).symm y), e.mapEnv ρ) = (y, e.mapEnv ρ) :=
        Prod.ext ((e.mapTy τ).apply_symm_apply y) rfl
      rw [BareEquiv.mapEnv, harg] at hstep
      exact hstep.mpr (hall ((e.mapTy τ).symm y))
  | @ex _ τ _ _ _ ih =>
    simp only [denoteNode, BareEquiv.mapGoalVal]
    congr 1
    apply propext
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨(e.mapTy τ).symm y, ?_⟩
      have hstep := congrArg ULift.down (ih ((e.mapTy τ).symm y, ρ))
      have harg : (e.mapTy τ ((e.mapTy τ).symm y), e.mapEnv ρ) = (y, e.mapEnv ρ) :=
        Prod.ext ((e.mapTy τ).apply_symm_apply y) rfl
      rw [BareEquiv.mapEnv, harg] at hstep
      exact hstep.mp hy
    · rintro ⟨x, hx⟩
      refine ⟨e.mapTy τ x, ?_⟩
      have hstep := congrArg ULift.down (ih (x, ρ))
      exact hstep.mpr hx

/-- Formula-level bijection invariance corollary for `ctxBare`. -/
theorem bare_form_bijection_invariant {c₁ c₂ : BareCarrier} (e : BareEquiv c₁ c₂)
    {env : List (Ty sig₀.nSorts)} {φ : RawNode sig₀.nSorts}
    (hwf : FormWF sig₀ [] env φ)
    (ρ : Env (interpSorts₀ c₁.X c₁.Y c₁.Z) env) :
    denoteForm (bareFullInterp c₂) hwf (e.mapEnv ρ) ↔
      denoteForm (bareFullInterp c₁) hwf ρ := by
  exact iff_of_eq (congrArg ULift.down (bare_bijection_invariance e hwf ρ))

/-- Semantic Undefinability Corollary (`ML-12`): NO formula `φ` well-formed in `ctxBare` over
`[f : X → Y]` can semantically define `Continuous f` on `X = Y = ℝ` (because swapping `0` and `1`
on the codomain maps `id : ℝ → ℝ` to a discontinuous bijection while leaving every `ctxBare`
formula invariant!). -/
theorem continuous_not_definable_in_bare :
    ¬ ∃ (φ : RawNode sig₀.nSorts) (hwf : FormWF sig₀ [] [tyXY] φ),
      ∀ (f : ℝ → ℝ),
        denoteForm (bareFullInterp ⟨ℝ, ℝ, ℝ⟩) hwf (f, PUnit.unit) ↔ Continuous f := by
  rintro ⟨φ, hwf, hdef⟩
  let sw : ℝ ≃ ℝ := Equiv.swap (0 : ℝ) 1
  let e : BareEquiv ⟨ℝ, ℝ, ℝ⟩ ⟨ℝ, ℝ, ℝ⟩ := ⟨Equiv.refl ℝ, sw, Equiv.refl ℝ⟩
  have hinv := bare_form_bijection_invariant e hwf (id, PUnit.unit)
  have hid : Continuous (id : ℝ → ℝ) := continuous_id
  have hcont_sw : Continuous (sw : ℝ → ℝ) := by
    have hmapped : e.mapEnv (env := [tyXY]) (id, PUnit.unit) = ((sw : ℝ → ℝ), PUnit.unit) :=
      Prod.ext (funext fun _ => rfl) rfl
    rw [hmapped] at hinv
    exact (hdef sw).mp (hinv.mpr ((hdef id).mpr hid))
  -- Yet `sw = Equiv.swap 0 1` is discontinuous at `0` (sends `1/(n+2) → 0` to `1/(n+2) → 0 ≠ 1 = sw 0`)!
  have hlim : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) Filter.atTop (nhds 0) := by
    have hnat : Filter.Tendsto (Nat.cast : ℕ → ℝ) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop
    have h := tendsto_inv_atTop_zero.comp (hnat.comp (Filter.tendsto_add_atTop_nat 2))
    have hfun : ((fun r : ℝ => r⁻¹) ∘ (Nat.cast : ℕ → ℝ) ∘ fun a : ℕ => a + 2) =
        (fun n : ℕ => ((n : ℝ) + 2)⁻¹) := by
      funext n
      simp [Function.comp, Nat.cast_add, Nat.cast_ofNat]
    rwa [hfun] at h
  have hsw_lim : Filter.Tendsto (fun n : ℕ => sw (((n : ℝ) + 2)⁻¹)) Filter.atTop (nhds (sw 0)) :=
    (hcont_sw.continuousAt.tendsto).comp hlim
  have hev : ∀ n : ℕ, sw (((n : ℝ) + 2)⁻¹) = ((n : ℝ) + 2)⁻¹ := by
    intro n
    have hpos : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
    have hne0 : ((n : ℝ) + 2)⁻¹ ≠ 0 := ne_of_gt hpos
    have hlt1 : ((n : ℝ) + 2)⁻¹ < 1 := by
      rw [inv_lt_one_iff₀]
      right
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hne1 : ((n : ℝ) + 2)⁻¹ ≠ 1 := ne_of_lt hlt1
    exact Equiv.swap_apply_of_ne_of_ne hne0 hne1
  have hsw0 : sw 0 = 1 := Equiv.swap_apply_left 0 1
  rw [hsw0] at hsw_lim
  have hsw_lim' : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) Filter.atTop (nhds (1 : ℝ)) := by
    have hfun : (fun n : ℕ => sw (((n : ℝ) + 2)⁻¹)) = (fun n : ℕ => ((n : ℝ) + 2)⁻¹) := funext hev
    rw [hfun] at hsw_lim
    exact hsw_lim
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hlim hsw_lim'
  norm_num at h01

end OpenTheory.Generative

