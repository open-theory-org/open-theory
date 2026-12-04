import Foundations.Generative.Subst

/-! # Exact-size well-founded bounded enumerators (`enumNodeExact`, `enumForm`)

Enumerates `RawNode` ASTs by **exact** `(nodeSize = s, boolDepth = b)` using well-founded
lexicographic recursion on `(s, goalRank g)`, then builds cumulative enumerators via disjoint
`flatMap` over `List.range (k + 1)` and `List.range (b + 1)` (`LT-4`, `ML-4`, `DL-1`).

Also provides exact-cardinality premise-combination enumeration `sublistsLenLE` for $\mathcal{C}_{k,b,m}$.
-/

namespace OpenTheory.Generative

/-- All ordered pairs `(a, b)` with `a + b = m`, listed without duplicates. -/
def addPairs (m : Nat) : List (Nat × Nat) :=
  (List.range (m + 1)).map (fun a => (a, m - a))

theorem mem_addPairs_iff (m a b : Nat) :
    (a, b) ∈ addPairs m ↔ a + b = m := by
  simp only [addPairs, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨x, hx, rfl, rfl⟩
    omega
  · intro h
    exact ⟨a, by omega, rfl, by omega⟩

theorem addPairs_nodup (m : Nat) : (addPairs m).Nodup := by
  refine List.Nodup.map ?_ List.nodup_range
  intro x y hxy
  exact (Prod.mk.inj hxy).1

/-- All ordered pairs `(a, b)` with `max a b = m`, listed without duplicates. -/
def maxPairs (m : Nat) : List (Nat × Nat) :=
  (List.range m).map (fun a => (a, m)) ++ (List.range (m + 1)).map (fun b => (m, b))

theorem mem_maxPairs_iff (m a b : Nat) :
    (a, b) ∈ maxPairs m ↔ max a b = m := by
  simp only [maxPairs, List.mem_append, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro (⟨x, hx, rfl, rfl⟩ | ⟨y, hy, rfl, rfl⟩) <;> omega
  · intro h
    by_cases hlt : a < m
    · left
      exact ⟨a, hlt, rfl, by omega⟩
    · right
      exact ⟨b, by omega, by omega, rfl⟩

theorem maxPairs_nodup (m : Nat) : (maxPairs m).Nodup := by
  refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
  · refine List.Nodup.map ?_ List.nodup_range
    intro x y hxy
    exact (Prod.mk.inj hxy).1
  · refine List.Nodup.map ?_ List.nodup_range
    intro x y hxy
    exact (Prod.mk.inj hxy).2
  · intro p hp1 q hp2 hpq
    subst hpq
    simp only [List.mem_map, List.mem_range] at hp1 hp2
    rcases hp1 with ⟨a, ha, h1⟩
    rcases hp2 with ⟨b, _, h2⟩
    have hEq : (a, m) = (m, b) := h1.trans h2.symm
    have : a = m := (Prod.mk.inj hEq).1
    omega

/-- Secondary lexicographic rank ensuring strict termination of `enumNodeExact` on `(s, goalRank g)`:
`term` (0) < `form` (1) ≤ `args ts` (`ts.length + 1`). -/
def goalRank {nSorts : Nat} : TypingGoal nSorts → Nat
  | .term _ => 0
  | .form => 1
  | .args ts => ts.length + 1

/-- Helper for lexicographic termination on `(s, goalRank g)`. -/
private theorem lex_lt_of_le_and_lt {a b c d : Nat} (h : a < c ∨ (a = c ∧ b < d)) :
    Prod.Lex (· < ·) (· < ·) (a, b) (c, d) := by
  rcases h with hlt | ⟨rfl, hlt⟩
  · exact Prod.Lex.left _ _ hlt
  · exact Prod.Lex.right _ hlt

/-- Enumerate all well-formed `RawNode` ASTs matching typing goal `g` with **exact** `nodeSize = s`
and **exact** `boolDepth = b`. Well-founded recursion terminates on `(s, goalRank g)`. -/
def enumNodeExact (sig : Sig) (active : List (StructDecl sig.nSorts)) :
    List (Ty sig.nSorts) → (g : TypingGoal sig.nSorts) → (s b : Nat) → List (RawNode sig.nSorts)
  | env, .term τ, s, b =>
      let vars : List (RawNode sig.nSorts) :=
        if s == 1 && b == 0 then
          (List.range env.length).filterMap fun i =>
            if env[i]? == some τ then some (.var i) else none
        else []
      let ops : List (RawNode sig.nSorts) :=
        (List.finRange sig.ops.length).flatMap fun i =>
          let d : OpDecl sig.nSorts := sig.ops[i]
          if hcost : d.retTy = τ ∧ structsSatisfied d.reqStructs active = true ∧ d.cost ≤ s then
            have _ : s - d.cost < s := by
              have hcp := d.cost_pos
              omega
            (enumNodeExact sig active env (.args d.argTys) (s - d.cost) b).map (RawNode.op i.val)
          else []
      let seps : List (RawNode sig.nSorts) :=
        match τ with
        | .set elemTy =>
            if hsep : elemTy ∈ sig.sepTys ∧ 1 ≤ s then
              have _ : s - 1 < s := by omega
              (enumNodeExact sig active (elemTy :: env) .form (s - 1) b).map (RawNode.sep elemTy)
            else []
        | .base _ => []
        | .prod _ _ => []
        | .arrow _ _ => []
      vars ++ ops ++ seps
  | _, .args [], s, b =>
      if s == 0 && b == 0 then [.argNil] else []
  | env, .args (τ :: rest), s, b =>
      (addPairs s).attach.flatMap fun ⟨(s₁, s₂), hs⟩ =>
        if hs1 : 1 ≤ s₁ then
          have _ : s₁ ≤ s := by
            have := (mem_addPairs_iff s s₁ s₂).mp hs
            omega
          have _ : s₂ < s := by
            have := (mem_addPairs_iff s s₁ s₂).mp hs
            omega
          (maxPairs b).flatMap fun (b₁, b₂) =>
            let hds := enumNodeExact sig active env (.term τ) s₁ b₁
            let tls := enumNodeExact sig active env (.args rest) s₂ b₂
            hds.flatMap fun hd => tls.map (RawNode.argCons hd)
        else []
  | env, .form, s, b =>
      let eqs : List (RawNode sig.nSorts) :=
        if hs : 1 ≤ s then
          sig.eqTys.flatMap fun τ =>
            (addPairs (s - 1)).attach.flatMap fun ⟨(s₁, s₂), hsp⟩ =>
              have _ : s₁ < s := by
                have := (mem_addPairs_iff (s - 1) s₁ s₂).mp hsp
                omega
              have _ : s₂ < s := by
                have := (mem_addPairs_iff (s - 1) s₁ s₂).mp hsp
                omega
              (maxPairs b).flatMap fun (b₁, b₂) =>
                let ls := enumNodeExact sig active env (.term τ) s₁ b₁
                let rs := enumNodeExact sig active env (.term τ) s₂ b₂
                ls.flatMap fun l => rs.map (RawNode.eq τ l)
        else []
      let preds : List (RawNode sig.nSorts) :=
        (List.finRange sig.preds.length).flatMap fun i =>
          let d : PredDecl sig.nSorts := sig.preds[i]
          if hcost : structsSatisfied d.reqStructs active = true ∧ d.cost ≤ s then
            have _ : s - d.cost < s := by
              have hcp := d.cost_pos
              omega
            (enumNodeExact sig active env (.args d.argTys) (s - d.cost) b).map (RawNode.pred i.val)
          else []
      let consts : List (RawNode sig.nSorts) :=
        if s == 1 && b == 1 then [.top, .bot] else []
      let nots : List (RawNode sig.nSorts) :=
        if hsb : 1 ≤ s ∧ 1 ≤ b then
          have _ : s - 1 < s := by omega
          (enumNodeExact sig active env .form (s - 1) (b - 1)).map RawNode.not
        else []
      let bins : List (RawNode sig.nSorts) :=
        if hsb : 1 ≤ s ∧ 1 ≤ b then
          let pairs :=
            (addPairs (s - 1)).attach.flatMap fun ⟨(s₁, s₂), hsp⟩ =>
              have _ : s₁ < s := by
                have := (mem_addPairs_iff (s - 1) s₁ s₂).mp hsp
                omega
              have _ : s₂ < s := by
                have := (mem_addPairs_iff (s - 1) s₁ s₂).mp hsp
                omega
              (maxPairs (b - 1)).flatMap fun (b₁, b₂) =>
                let φs := enumNodeExact sig active env .form s₁ b₁
                let ψs := enumNodeExact sig active env .form s₂ b₂
                φs.flatMap fun φ => ψs.map fun ψ => (φ, ψ)
          pairs.map (fun p => RawNode.and p.1 p.2) ++
          pairs.map (fun p => RawNode.or p.1 p.2) ++
          pairs.map (fun p => RawNode.imp p.1 p.2) ++
          pairs.map (fun p => RawNode.iff p.1 p.2)
        else []
      let quants : List (RawNode sig.nSorts) :=
        if hsb : 1 ≤ s ∧ 1 ≤ b then
          have _ : s - 1 < s := by omega
          let alls := sig.quantTys.flatMap fun τ =>
            (enumNodeExact sig active (τ :: env) .form (s - 1) (b - 1)).map (RawNode.all τ)
          let exs := sig.quantTys.flatMap fun τ =>
            (enumNodeExact sig active (τ :: env) .form (s - 1) (b - 1)).map (RawNode.ex τ)
          alls ++ exs
        else []
      eqs ++ preds ++ consts ++ nots ++ bins ++ quants
termination_by _ g s _ => (s, goalRank g)
decreasing_by
  all_goals
    simp_wf
    first
    | exact Prod.Lex.left _ _ (by assumption)
    | exact lex_lt_of_le_and_lt (by simp only [goalRank]; omega)

/-- Cumulative bounded enumerator for any typing goal up to `(nodeSize ≤ k, boolDepth ≤ b)`,
built from disjoint exact-size buckets (`LT-4`, `ML-4`). -/
def enumNode (sig : Sig) (active : List (StructDecl sig.nSorts)) (env : List (Ty sig.nSorts))
    (g : TypingGoal sig.nSorts) (k b : Nat) : List (RawNode sig.nSorts) :=
  (List.range (k + 1)).flatMap fun s =>
    (List.range (b + 1)).flatMap fun d =>
      enumNodeExact sig active env g s d

/-- Cumulative bounded term enumerator `G^term_{k,b}(Σ, Γ, τ)`. -/
def enumTerm (sig : Sig) (Γ : Ctx sig) (τ : Ty sig.nSorts) (k b : Nat) : List (RawNode sig.nSorts) :=
  enumNode sig Γ.activeStructs Γ.freeTys (.term τ) k b

/-- Cumulative bounded proposition enumerator `G_{k,b}(Σ, Γ)` (`b = 0` gives pure atomic/relational
propositions; `b ≥ 1` includes bounded boolean/quantifier formulas). -/
def enumForm (sig : Sig) (Γ : Ctx sig) (k b : Nat) : List (RawNode sig.nSorts) :=
  enumNode sig Γ.activeStructs Γ.freeTys .form k b

/-- Enumerate all ordered sublists of `xs` with length at most `m` (bounded premise combinations
for $\mathcal{C}_{k,b,m}$). -/
def sublistsLenLE {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => [[]]
  | m + 1, x :: xs =>
      sublistsLenLE (m + 1) xs ++ (sublistsLenLE m xs).map (x :: ·)

theorem mem_sublistsLenLE_iff {α : Type} (m : Nat) (xs ys : List α) :
    ys ∈ sublistsLenLE m xs ↔ ys.Sublist xs ∧ ys.length ≤ m := by
  induction m generalizing xs ys with
  | zero =>
    simp only [sublistsLenLE, List.mem_singleton, Nat.le_zero, List.length_eq_zero_iff]
    constructor
    · rintro rfl
      exact ⟨List.nil_sublist xs, rfl⟩
    · rintro ⟨_, hlen⟩
      exact hlen
  | succ m ihm =>
    induction xs generalizing ys with
    | nil =>
      simp only [sublistsLenLE, List.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨List.Sublist.refl [], Nat.zero_le _⟩
      · rintro ⟨hsub, _⟩
        exact List.eq_nil_of_sublist_nil hsub
    | cons x xs ihxs =>
      simp only [sublistsLenLE, List.mem_append, List.mem_map]
      constructor
      · rintro (h | ⟨zs, hzs, rfl⟩)
        · rcases (ihxs ys).mp h with ⟨hsub, hlen⟩
          exact ⟨List.Sublist.cons x hsub, hlen⟩
        · rcases (ihm xs zs).mp hzs with ⟨hsub, hlen⟩
          exact ⟨List.Sublist.cons_cons x hsub, Nat.succ_le_succ hlen⟩
      · rintro ⟨hsub, hlen⟩
        cases hsub with
        | cons _ hsub' =>
          left
          exact (ihxs ys).mpr ⟨hsub', hlen⟩
        | cons_cons _ hsub' =>
          right
          refine ⟨_, (ihm xs _).mpr ⟨hsub', Nat.le_of_succ_le_succ hlen⟩, rfl⟩

end OpenTheory.Generative

