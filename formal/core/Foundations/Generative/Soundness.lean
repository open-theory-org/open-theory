import Foundations.Generative.Enumerate

/-! # Kernel-checked enumeration soundness, completeness (`G_{k,b} = P_{k,b}`), `Nodup`, and monotonicity

Proves the five formal enumeration obligations of `SPEC.md §2.6`:
1. `enumNodeExact_mem_iff` / `enumForm_mem_iff` (both soundness `→` and completeness `←`)
2. `enumNodeExact_nodup` / `enumForm_nodup` (canonical duplicate-freedom)
3. `enumForm_prefix_mono` (prefix-preserving budget monotonicity `<+:`)
4. `enumForm_weaken_free` (context-extension preservation with zero index shift)
5. `enumForm_lift_subsig` (nested-signature monotonicity along `SubSig`)
-/

namespace OpenTheory.Generative

private theorem prodLex_wf : WellFounded (Prod.Lex (α := Nat) (β := Nat) (· < ·) (· < ·)) :=
  (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf

/-- Exact-size soundness and completeness: `e ∈ enumNodeExact sig active env g s b` iff
`NodeWF sig active env g e ∧ nodeSize sig e = s ∧ boolDepth e = b`. -/
theorem enumNodeExact_mem_iff (sig : Sig) (active : List (StructDecl sig.nSorts))
    (env : List (Ty sig.nSorts)) (g : TypingGoal sig.nSorts) (s b : Nat)
    (e : RawNode sig.nSorts) :
    e ∈ enumNodeExact sig active env g s b ↔
      NodeWF sig active env g e ∧ nodeSize sig e = s ∧ boolDepth e = b := by
  -- Strong well-founded induction on `(s, goalRank g)`
  have key :
      ∀ p : Nat × Nat,
      ∀ (env : List (Ty sig.nSorts)) (g : TypingGoal sig.nSorts) (s b : Nat) (e : RawNode sig.nSorts),
        (s, goalRank g) = p →
        (e ∈ enumNodeExact sig active env g s b ↔
          NodeWF sig active env g e ∧ nodeSize sig e = s ∧ boolDepth e = b) := by
    intro p
    induction p using prodLex_wf.induction with
    | h p ih =>
      intro env g s b e hp
      subst hp
      cases g with
      | term τ =>
        rw [enumNodeExact.eq_def]
        dsimp only
        simp only [List.mem_append]
        constructor
        · rintro ((hvar | hop) | hsep)
          · -- var
            by_cases hsb : s == 1 && b == 0
            · simp only [hsb, ↓reduceIte, List.mem_filterMap, List.mem_range] at hvar
              rcases hvar with ⟨i, _, hi⟩
              by_cases hty : env[i]? == some τ
              · simp only [hty, ↓reduceIte, Option.some.injEq] at hi
                subst hi
                simp only [Bool.and_eq_true, beq_iff_eq] at hsb hty
                exact ⟨NodeWF.var hty, by simp [nodeSize, hsb.1], by simp [boolDepth, hsb.2]⟩
              · simp [hty] at hi
            · simp [hsb] at hvar
          · -- op
            simp only [List.mem_flatMap, List.mem_finRange, true_and] at hop
            rcases hop with ⟨i, hi⟩
            split_ifs at hi with hcond
            · simp only [List.mem_map] at hi
              rcases hi with ⟨args, hargs, rfl⟩
              have hlt : Prod.Lex (· < ·) (· < ·) (s - sig.ops[i].cost, goalRank (.args sig.ops[i].argTys)) (s, goalRank (.term τ)) := by
                have hcp := sig.ops[i].cost_pos
                exact Prod.Lex.left _ _ (by omega)
              rcases (ih _ hlt env (.args sig.ops[i].argTys) (s - sig.ops[i].cost) b args rfl).mp hargs with ⟨hwf, hsize, hbd⟩
              have hget : sig.ops[i.val]? = some sig.ops[i] := List.getElem?_eq_getElem i.isLt
              refine ⟨?_, ?_, ?_⟩
              · rw [← hcond.1]
                exact NodeWF.op hget ((structsSatisfied_eq_true_iff _ _).mp hcond.2.1) hwf
              · simp only [nodeSize, hget]
                omega
              · simpa [boolDepth] using hbd
            · simp at hi
          · -- sep
            cases τ with
            | set elemTy =>
              dsimp only at hsep
              split_ifs at hsep with hcond
              · simp only [List.mem_map] at hsep
                rcases hsep with ⟨body, hbody, rfl⟩
                have hlt : Prod.Lex (· < ·) (· < ·) (s - 1, goalRank (.form (nSorts := sig.nSorts))) (s, goalRank (.term (.set elemTy))) :=
                  Prod.Lex.left _ _ (by omega)
                rcases (ih _ hlt (elemTy :: env) .form (s - 1) b body rfl).mp hbody with ⟨hwf, hsize, hbd⟩
                exact ⟨NodeWF.sep hcond.1 hwf, by simp [nodeSize]; omega, by simpa [boolDepth] using hbd⟩
              · simp at hsep
            | base _ => simp at hsep
            | prod _ _ => simp at hsep
            | arrow _ _ => simp at hsep
        · rintro ⟨hwf, hsize, hbd⟩
          cases hwf with
          | var hv =>
            left; left
            rename_i idx
            have hs : s = 1 := by simpa [nodeSize] using hsize.symm
            have hb : b = 0 := by simpa [boolDepth] using hbd.symm
            have hlt : idx < env.length := by
              by_contra hge
              have hge' : env.length ≤ idx := Nat.le_of_not_lt hge
              simp [List.getElem?_eq_none hge'] at hv
            simp only [hs, hb, beq_self_eq_true, Bool.and_self, ↓reduceIte, List.mem_filterMap, List.mem_range]
            exact ⟨idx, hlt, by simp [hv]⟩
          | op hd hreq hargs =>
            left; right
            rename_i opIdx d args
            have hlt_op : opIdx < sig.ops.length := by
              by_contra hge
              have hge' : sig.ops.length ≤ opIdx := Nat.le_of_not_lt hge
              simp [List.getElem?_eq_none hge'] at hd
            let fi : Fin sig.ops.length := ⟨opIdx, hlt_op⟩
            have hd_eq : sig.ops[fi] = d := by
              have h1 : sig.ops[opIdx]? = some sig.ops[fi] := List.getElem?_eq_getElem hlt_op
              rw [h1] at hd
              exact Option.some.inj hd
            have hcost_le : sig.ops[fi].cost ≤ s := by
              simp only [nodeSize, hd] at hsize
              rw [hd_eq]
              omega
            have hlt_lex : Prod.Lex (· < ·) (· < ·) (s - d.cost, goalRank (.args d.argTys)) (s, goalRank (.term d.retTy)) := by
              have hcp := d.cost_pos
              exact Prod.Lex.left _ _ (by simp only [nodeSize, hd] at hsize; omega)
            have hmem_args : args ∈ enumNodeExact sig active env (.args d.argTys) (s - d.cost) b := by
              refine (ih _ hlt_lex env (.args d.argTys) (s - d.cost) b args rfl).mpr ⟨hargs, ?_, ?_⟩
              · simp only [nodeSize, hd] at hsize; omega
              · simpa [boolDepth] using hbd
            simp only [List.mem_flatMap, List.mem_finRange, true_and]
            refine ⟨fi, ?_⟩
            have hcond : sig.ops[fi].retTy = d.retTy ∧
                structsSatisfied sig.ops[fi].reqStructs active = true ∧
                sig.ops[fi].cost ≤ s := by
              refine ⟨by rw [hd_eq], ?_, hcost_le⟩
              rw [structsSatisfied_eq_true_iff, hd_eq]
              exact hreq
            rw [dite_eq_left_of_eq_true (eq_true hcond), List.mem_map]
            exact ⟨args, by simpa [hd_eq] using hmem_args, rfl⟩
          | sep hsep hbody =>
            right
            rename_i elemTy body
            have hs1 : 1 ≤ s := by simp only [nodeSize] at hsize; omega
            have hlt_lex : Prod.Lex (· < ·) (· < ·) (s - 1, goalRank (.form (nSorts := sig.nSorts))) (s, goalRank (.term (.set elemTy))) :=
              Prod.Lex.left _ _ (by omega)
            have hmem : body ∈ enumNodeExact sig active (elemTy :: env) .form (s - 1) b :=
              (ih _ hlt_lex (elemTy :: env) .form (s - 1) b body rfl).mpr
                ⟨hbody, by simp only [nodeSize] at hsize; omega, by simpa [boolDepth] using hbd⟩
            have hcond : elemTy ∈ sig.sepTys ∧ 1 ≤ s := ⟨hsep, hs1⟩
            dsimp only
            rw [dite_eq_left_of_eq_true (eq_true hcond), List.mem_map]
            exact ⟨body, hmem, rfl⟩
      | args ts =>
        cases ts with
        | nil =>
          rw [enumNodeExact]
          constructor
          · intro h
            by_cases hsb : s == 0 && b == 0
            · simp only [hsb, ↓reduceIte, List.mem_singleton] at h
              subst h
              simp only [Bool.and_eq_true, beq_iff_eq] at hsb
              exact ⟨NodeWF.argNil, by simp [nodeSize, hsb.1], by simp [boolDepth, hsb.2]⟩
            · simp [hsb] at h
          · rintro ⟨hwf, hsize, hbd⟩
            cases hwf with
            | argNil =>
              have hs : s = 0 := by simpa [nodeSize] using hsize.symm
              have hb : b = 0 := by simpa [boolDepth] using hbd.symm
              simp [hs, hb]
        | cons τ rest =>
          rw [enumNodeExact]
          constructor
          · intro h
            simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at h
            rcases h with ⟨⟨s₁, s₂⟩, hs_mem, hrest⟩
            by_cases hs1 : 1 ≤ s₁
            · simp only [hs1, ↓reduceDIte, List.mem_flatMap, List.mem_map] at hrest
              rcases hrest with ⟨⟨b₁, b₂⟩, hb_mem, hd, hhd, tl, htl, rfl⟩
              have hs_eq : s₁ + s₂ = s := (mem_addPairs_iff s s₁ s₂).mp hs_mem
              have hb_eq : max b₁ b₂ = b := (mem_maxPairs_iff b b₁ b₂).mp hb_mem
              have hlt1 : Prod.Lex (· < ·) (· < ·) (s₁, goalRank (.term τ)) (s, goalRank (.args (τ :: rest))) := by
                by_cases hlt : s₁ < s
                · exact Prod.Lex.left _ _ hlt
                · have : s₁ = s := by omega
                  subst this
                  exact Prod.Lex.right _ (by simp [goalRank])
              have hlt2 : Prod.Lex (· < ·) (· < ·) (s₂, goalRank (.args rest)) (s, goalRank (.args (τ :: rest))) :=
                Prod.Lex.left _ _ (by omega)
              rcases (ih _ hlt1 env (.term τ) s₁ b₁ hd rfl).mp hhd with ⟨hwf1, hs1_eq, hb1_eq⟩
              rcases (ih _ hlt2 env (.args rest) s₂ b₂ tl rfl).mp htl with ⟨hwf2, hs2_eq, hb2_eq⟩
              exact ⟨NodeWF.argCons hwf1 hwf2, by simp [nodeSize, hs1_eq, hs2_eq, hs_eq],
                     by simp [boolDepth, hb1_eq, hb2_eq, hb_eq]⟩
            · simp [hs1] at hrest
          · rintro ⟨hwf, hsize, hbd⟩
            cases hwf with
            | argCons hhd htl =>
              rename_i hd tl
              have hs1_pos : 1 ≤ nodeSize sig hd := hhd.size_pos
              have hs_eq : nodeSize sig hd + nodeSize sig tl = s := by simpa [nodeSize] using hsize
              have hb_eq : max (boolDepth hd) (boolDepth tl) = b := by simpa [boolDepth] using hbd
              have hs_mem : (nodeSize sig hd, nodeSize sig tl) ∈ addPairs s :=
                (mem_addPairs_iff s _ _).mpr hs_eq
              have hb_mem : (boolDepth hd, boolDepth tl) ∈ maxPairs b :=
                (mem_maxPairs_iff b _ _).mpr hb_eq
              have hlt1 : Prod.Lex (· < ·) (· < ·) (nodeSize sig hd, goalRank (.term τ)) (s, goalRank (.args (τ :: rest))) := by
                by_cases hlt : nodeSize sig hd < s
                · exact Prod.Lex.left _ _ hlt
                · have : nodeSize sig hd = s := by omega
                  rw [this]
                  exact Prod.Lex.right _ (by simp [goalRank])
              have hlt2 : Prod.Lex (· < ·) (· < ·) (nodeSize sig tl, goalRank (.args rest)) (s, goalRank (.args (τ :: rest))) :=
                Prod.Lex.left _ _ (by omega)
              have hmem1 := (ih _ hlt1 env (.term τ) (nodeSize sig hd) (boolDepth hd) hd rfl).mpr ⟨hhd, rfl, rfl⟩
              have hmem2 := (ih _ hlt2 env (.args rest) (nodeSize sig tl) (boolDepth tl) tl rfl).mpr ⟨htl, rfl, rfl⟩
              simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
              refine ⟨(nodeSize sig hd, nodeSize sig tl), hs_mem, ?_⟩
              simp only [hs1_pos, ↓reduceDIte, List.mem_flatMap, List.mem_map]
              exact ⟨(boolDepth hd, boolDepth tl), hb_mem, hd, hmem1, tl, hmem2, rfl⟩
      | form =>
        rw [enumNodeExact]
        simp only [List.mem_append]
        constructor
        · rintro (((((heq | hpred) | hconst) | hnot) | hbin) | hquant)
          · -- eq
            by_cases hs : 1 ≤ s
            · simp only [hs, ↓reduceDIte, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, List.mem_map] at heq
              rcases heq with ⟨τ, hτ, ⟨s₁, s₂⟩, hsp, ⟨b₁, b₂⟩, hbp, l, hl, r, hr, rfl⟩
              have hs_eq := (mem_addPairs_iff (s - 1) s₁ s₂).mp hsp
              have hb_eq := (mem_maxPairs_iff b b₁ b₂).mp hbp
              have hlt1 : Prod.Lex (· < ·) (· < ·) (s₁, goalRank (.term τ)) (s, goalRank (.form (nSorts := sig.nSorts))) :=
                Prod.Lex.left _ _ (by omega)
              have hlt2 : Prod.Lex (· < ·) (· < ·) (s₂, goalRank (.term τ)) (s, goalRank (.form (nSorts := sig.nSorts))) :=
                Prod.Lex.left _ _ (by omega)
              rcases (ih _ hlt1 env (.term τ) s₁ b₁ l rfl).mp hl with ⟨hwfl, hsl, hbl⟩
              rcases (ih _ hlt2 env (.term τ) s₂ b₂ r rfl).mp hr with ⟨hwfr, hsr, hbr⟩
              exact ⟨NodeWF.eq hτ hwfl hwfr, by simp [nodeSize, hsl, hsr]; omega,
                     by simp [boolDepth, hbl, hbr, hb_eq]⟩
            · simp [hs] at heq
          · -- pred
            simp only [List.mem_flatMap, List.mem_finRange, true_and] at hpred
            rcases hpred with ⟨i, hi⟩
            split_ifs at hi with hcond
            · simp only [List.mem_map] at hi
              rcases hi with ⟨args, hargs, rfl⟩
              have hlt : Prod.Lex (· < ·) (· < ·) (s - sig.preds[i].cost, goalRank (.args sig.preds[i].argTys)) (s, goalRank (.form (nSorts := sig.nSorts))) := by
                have hcp := sig.preds[i].cost_pos
                exact Prod.Lex.left _ _ (by omega)
              rcases (ih _ hlt env (.args sig.preds[i].argTys) (s - sig.preds[i].cost) b args rfl).mp hargs with ⟨hwf, hsize, hbd⟩
              have hget : sig.preds[i.val]? = some sig.preds[i] := List.getElem?_eq_getElem i.isLt
              exact ⟨NodeWF.pred hget ((structsSatisfied_eq_true_iff _ _).mp hcond.1) hwf,
                     by simp only [nodeSize, hget]; omega, by simpa [boolDepth] using hbd⟩
            · simp at hi
          · -- top / bot
            by_cases hsb : s == 1 && b == 1
            · simp only [hsb, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hconst
              simp only [Bool.and_eq_true, beq_iff_eq] at hsb
              rcases hconst with rfl | rfl
              · exact ⟨NodeWF.top, by simp [nodeSize, hsb.1], by simp [boolDepth, hsb.2]⟩
              · exact ⟨NodeWF.bot, by simp [nodeSize, hsb.1], by simp [boolDepth, hsb.2]⟩
            · simp [hsb] at hconst
          · -- not
            split_ifs at hnot with hsb
            · simp only [List.mem_map] at hnot
              rcases hnot with ⟨φ, hφ, rfl⟩
              have hlt : Prod.Lex (· < ·) (· < ·) (s - 1, goalRank (.form (nSorts := sig.nSorts))) (s, goalRank (.form (nSorts := sig.nSorts))) :=
                Prod.Lex.left _ _ (by omega)
              rcases (ih _ hlt env .form (s - 1) (b - 1) φ rfl).mp hφ with ⟨hwf, hsize, hbd⟩
              exact ⟨NodeWF.not hwf, by simp [nodeSize]; omega, by simp [boolDepth]; omega⟩
            · simp at hnot
          · -- and / or / imp / iff
            split_ifs at hbin with hsb
            · simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at hbin
              rcases hbin with (((⟨⟨φ, ψ⟩, ⟨⟨s₁, s₂⟩, hsp, ⟨b₁, b₂⟩, hbp, φ', hφ', ψ', hψ', hpair⟩, rfl⟩ |
                                 ⟨⟨φ, ψ⟩, ⟨⟨s₁, s₂⟩, hsp, ⟨b₁, b₂⟩, hbp, φ', hφ', ψ', hψ', hpair⟩, rfl⟩) |
                                ⟨⟨φ, ψ⟩, ⟨⟨s₁, s₂⟩, hsp, ⟨b₁, b₂⟩, hbp, φ', hφ', ψ', hψ', hpair⟩, rfl⟩) |
                               ⟨⟨φ, ψ⟩, ⟨⟨s₁, s₂⟩, hsp, ⟨b₁, b₂⟩, hbp, φ', hφ', ψ', hψ', hpair⟩, rfl⟩)
              all_goals
                cases hpair
                have hs_eq := (mem_addPairs_iff (s - 1) s₁ s₂).mp hsp
                have hb_eq := (mem_maxPairs_iff (b - 1) b₁ b₂).mp hbp
                have hlt1 : Prod.Lex (· < ·) (· < ·) (s₁, goalRank (.form (nSorts := sig.nSorts))) (s, goalRank (.form (nSorts := sig.nSorts))) :=
                  Prod.Lex.left _ _ (by omega)
                have hlt2 : Prod.Lex (· < ·) (· < ·) (s₂, goalRank (.form (nSorts := sig.nSorts))) (s, goalRank (.form (nSorts := sig.nSorts))) :=
                  Prod.Lex.left _ _ (by omega)
                rcases (ih _ hlt1 env .form s₁ b₁ φ rfl).mp hφ' with ⟨hwf1, hs1, hb1⟩
                rcases (ih _ hlt2 env .form s₂ b₂ ψ rfl).mp hψ' with ⟨hwf2, hs2, hb2⟩
              · exact ⟨NodeWF.and hwf1 hwf2, by simp [nodeSize, hs1, hs2]; omega, by simp [boolDepth, hb1, hb2]; omega⟩
              · exact ⟨NodeWF.or hwf1 hwf2, by simp [nodeSize, hs1, hs2]; omega, by simp [boolDepth, hb1, hb2]; omega⟩
              · exact ⟨NodeWF.imp hwf1 hwf2, by simp [nodeSize, hs1, hs2]; omega, by simp [boolDepth, hb1, hb2]; omega⟩
              · exact ⟨NodeWF.iff hwf1 hwf2, by simp [nodeSize, hs1, hs2]; omega, by simp [boolDepth, hb1, hb2]; omega⟩
            · simp at hbin
          · -- all / ex
            split_ifs at hquant with hsb
            · simp only [List.mem_append, List.mem_flatMap, List.mem_map] at hquant
              rcases hquant with ⟨τ, hτ, body, hbody, rfl⟩ | ⟨τ, hτ, body, hbody, rfl⟩
              all_goals
                have hlt : Prod.Lex (· < ·) (· < ·) (s - 1, goalRank (.form (nSorts := sig.nSorts))) (s, goalRank (.form (nSorts := sig.nSorts))) :=
                  Prod.Lex.left _ _ (by omega)
                rcases (ih _ hlt (τ :: env) .form (s - 1) (b - 1) body rfl).mp hbody with ⟨hwf, hsize, hbd⟩
              · exact ⟨NodeWF.all hτ hwf, by simp [nodeSize]; omega, by simp [boolDepth]; omega⟩
              · exact ⟨NodeWF.ex hτ hwf, by simp [nodeSize]; omega, by simp [boolDepth]; omega⟩
            · simp at hquant
        · rintro ⟨hwf, hsize, hbd⟩
          cases hwf with
          | eq heq hl hr =>
            left; left; left; left; left
            rename_i τ l r
            have hs1 : 1 ≤ s := by simp only [nodeSize] at hsize; omega
            have hs_eq : nodeSize sig l + nodeSize sig r = s - 1 := by simp only [nodeSize] at hsize; omega
            have hb_eq : max (boolDepth l) (boolDepth r) = b := by simpa [boolDepth] using hbd
            have hlt1 : Prod.Lex (· < ·) (· < ·) (nodeSize sig l, goalRank (.term τ)) (s, goalRank (.form (nSorts := sig.nSorts))) :=
              Prod.Lex.left _ _ (by omega)
            have hlt2 : Prod.Lex (· < ·) (· < ·) (nodeSize sig r, goalRank (.term τ)) (s, goalRank (.form (nSorts := sig.nSorts))) :=
              Prod.Lex.left _ _ (by omega)
            have hml := (ih _ hlt1 env (.term τ) (nodeSize sig l) (boolDepth l) l rfl).mpr ⟨hl, rfl, rfl⟩
            have hmr := (ih _ hlt2 env (.term τ) (nodeSize sig r) (boolDepth r) r rfl).mpr ⟨hr, rfl, rfl⟩
            simp only [hs1, ↓reduceDIte, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, List.mem_map]
            exact ⟨τ, heq, (nodeSize sig l, nodeSize sig r), (mem_addPairs_iff _ _ _).mpr hs_eq,
                   (boolDepth l, boolDepth r), (mem_maxPairs_iff _ _ _).mpr hb_eq, l, hml, r, hmr, rfl⟩
          | pred hd hreq hargs =>
            left; left; left; left; right
            rename_i predIdx d args
            have hlt_p : predIdx < sig.preds.length := by
              by_contra hge
              have hge' : sig.preds.length ≤ predIdx := Nat.le_of_not_lt hge
              simp [List.getElem?_eq_none hge'] at hd
            let fi : Fin sig.preds.length := ⟨predIdx, hlt_p⟩
            have hd_eq : sig.preds[fi] = d := by
              have h1 : sig.preds[predIdx]? = some sig.preds[fi] := List.getElem?_eq_getElem hlt_p
              rw [h1] at hd
              exact Option.some.inj hd
            have hcost_le : sig.preds[fi].cost ≤ s := by
              simp only [nodeSize, hd] at hsize
              rw [hd_eq]
              omega
            have hlt_lex : Prod.Lex (· < ·) (· < ·) (s - d.cost, goalRank (.args d.argTys)) (s, goalRank (.form (nSorts := sig.nSorts))) := by
              have hcp := d.cost_pos
              exact Prod.Lex.left _ _ (by simp only [nodeSize, hd] at hsize; omega)
            have hmem_args := (ih _ hlt_lex env (.args d.argTys) (s - d.cost) b args rfl).mpr
              ⟨hargs, by simp only [nodeSize, hd] at hsize; omega, by simpa [boolDepth] using hbd⟩
            simp only [List.mem_flatMap, List.mem_finRange, true_and]
            refine ⟨fi, ?_⟩
            have hcond : structsSatisfied sig.preds[fi].reqStructs active = true ∧
                sig.preds[fi].cost ≤ s := by
              refine ⟨?_, hcost_le⟩
              rw [structsSatisfied_eq_true_iff, hd_eq]
              exact hreq
            rw [dite_eq_left_of_eq_true (eq_true hcond), List.mem_map]
            exact ⟨args, by simpa [hd_eq] using hmem_args, rfl⟩
          | top =>
            left; left; left; right
            have hs : s = 1 := by simpa [nodeSize] using hsize.symm
            have hb : b = 1 := by simpa [boolDepth] using hbd.symm
            simp [hs, hb]
          | bot =>
            left; left; left; right
            have hs : s = 1 := by simpa [nodeSize] using hsize.symm
            have hb : b = 1 := by simpa [boolDepth] using hbd.symm
            simp [hs, hb]
          | not hφ =>
            left; left; right
            rename_i φ
            have hsb : 1 ≤ s ∧ 1 ≤ b := by
              simp only [nodeSize] at hsize
              simp only [boolDepth] at hbd
              omega
            have hlt : Prod.Lex (· < ·) (· < ·) (s - 1, goalRank (.form (nSorts := sig.nSorts))) (s, goalRank (.form (nSorts := sig.nSorts))) :=
              Prod.Lex.left _ _ (by omega)
            have hm := (ih _ hlt env .form (s - 1) (b - 1) φ rfl).mpr
              ⟨hφ, by simp only [nodeSize] at hsize; omega, by simp only [boolDepth] at hbd; omega⟩
            rw [dite_eq_left_of_eq_true (eq_true hsb), List.mem_map]
            exact ⟨φ, hm, rfl⟩
          | and hφ hψ =>
            left; right
            rename_i φ ψ
            have hsb : 1 ≤ s ∧ 1 ≤ b := by
              simp only [nodeSize] at hsize; simp only [boolDepth] at hbd; omega
            have hs_eq : nodeSize sig φ + nodeSize sig ψ = s - 1 := by simp only [nodeSize] at hsize; omega
            have hb_eq : max (boolDepth φ) (boolDepth ψ) = b - 1 := by simp only [boolDepth] at hbd; omega
            have hlt1 : Prod.Lex (· < ·) (· < ·) (nodeSize sig φ, goalRank (.form (nSorts := sig.nSorts))) (s, goalRank (.form (nSorts := sig.nSorts))) :=
              Prod.Lex.left _ _ (by omega)
            have hlt2 : Prod.Lex (· < ·) (· < ·) (nodeSize sig ψ, goalRank (.form (nSorts := sig.nSorts))) (s, goalRank (.form (nSorts := sig.nSorts))) :=
              Prod.Lex.left _ _ (by omega)
            have hm1 := (ih _ hlt1 env .form (nodeSize sig φ) (boolDepth φ) φ rfl).mpr ⟨hφ, rfl, rfl⟩
            have hm2 := (ih _ hlt2 env .form (nodeSize sig ψ) (boolDepth ψ) ψ rfl).mpr ⟨hψ, rfl, rfl⟩
            rw [dite_eq_left_of_eq_true (eq_true hsb)]
            simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
            left; left; left
            exact ⟨(φ, ψ), ⟨(nodeSize sig φ, nodeSize sig ψ), (mem_addPairs_iff _ _ _).mpr hs_eq,
              (boolDepth φ, boolDepth ψ), (mem_maxPairs_iff _ _ _).mpr hb_eq, φ, hm1, ψ, hm2, rfl⟩, rfl⟩
          | or hφ hψ =>
            left; right
            rename_i φ ψ
            have hsb : 1 ≤ s ∧ 1 ≤ b := by
              simp only [nodeSize] at hsize; simp only [boolDepth] at hbd; omega
            have hs_eq : nodeSize sig φ + nodeSize sig ψ = s - 1 := by simp only [nodeSize] at hsize; omega
            have hb_eq : max (boolDepth φ) (boolDepth ψ) = b - 1 := by simp only [boolDepth] at hbd; omega
            have hlt1 : Prod.Lex (· < ·) (· < ·) (nodeSize sig φ, goalRank (.form (nSorts := sig.nSorts))) (s, goalRank (.form (nSorts := sig.nSorts))) :=
              Prod.Lex.left _ _ (by omega)
            have hlt2 : Prod.Lex (· < ·) (· < ·) (nodeSize sig ψ, goalRank (.form (nSorts := sig.nSorts))) (s, goalRank (.form (nSorts := sig.nSorts))) :=
              Prod.Lex.left _ _ (by omega)
            have hm1 := (ih _ hlt1 env .form (nodeSize sig φ) (boolDepth φ) φ rfl).mpr ⟨hφ, rfl, rfl⟩
            have hm2 := (ih _ hlt2 env .form (nodeSize sig ψ) (boolDepth ψ) ψ rfl).mpr ⟨hψ, rfl, rfl⟩
            rw [dite_eq_left_of_eq_true (eq_true hsb)]
            simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
            left; left; right
            exact ⟨(φ, ψ), ⟨(nodeSize sig φ, nodeSize sig ψ), (mem_addPairs_iff _ _ _).mpr hs_eq,
              (boolDepth φ, boolDepth ψ), (mem_maxPairs_iff _ _ _).mpr hb_eq, φ, hm1, ψ, hm2, rfl⟩, rfl⟩
          | imp hφ hψ =>
            left; right
            rename_i φ ψ
            have hsb : 1 ≤ s ∧ 1 ≤ b := by
              simp only [nodeSize] at hsize; simp only [boolDepth] at hbd; omega
            have hs_eq : nodeSize sig φ + nodeSize sig ψ = s - 1 := by simp only [nodeSize] at hsize; omega
            have hb_eq : max (boolDepth φ) (boolDepth ψ) = b - 1 := by simp only [boolDepth] at hbd; omega
            have hlt1 : Prod.Lex (· < ·) (· < ·) (nodeSize sig φ, goalRank (.form (nSorts := sig.nSorts))) (s, goalRank (.form (nSorts := sig.nSorts))) :=
              Prod.Lex.left _ _ (by omega)
            have hlt2 : Prod.Lex (· < ·) (· < ·) (nodeSize sig ψ, goalRank (.form (nSorts := sig.nSorts))) (s, goalRank (.form (nSorts := sig.nSorts))) :=
              Prod.Lex.left _ _ (by omega)
            have hm1 := (ih _ hlt1 env .form (nodeSize sig φ) (boolDepth φ) φ rfl).mpr ⟨hφ, rfl, rfl⟩
            have hm2 := (ih _ hlt2 env .form (nodeSize sig ψ) (boolDepth ψ) ψ rfl).mpr ⟨hψ, rfl, rfl⟩
            rw [dite_eq_left_of_eq_true (eq_true hsb)]
            simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
            left; right
            exact ⟨(φ, ψ), ⟨(nodeSize sig φ, nodeSize sig ψ), (mem_addPairs_iff _ _ _).mpr hs_eq,
              (boolDepth φ, boolDepth ψ), (mem_maxPairs_iff _ _ _).mpr hb_eq, φ, hm1, ψ, hm2, rfl⟩, rfl⟩
          | iff hφ hψ =>
            left; right
            rename_i φ ψ
            have hsb : 1 ≤ s ∧ 1 ≤ b := by
              simp only [nodeSize] at hsize; simp only [boolDepth] at hbd; omega
            have hs_eq : nodeSize sig φ + nodeSize sig ψ = s - 1 := by simp only [nodeSize] at hsize; omega
            have hb_eq : max (boolDepth φ) (boolDepth ψ) = b - 1 := by simp only [boolDepth] at hbd; omega
            have hlt1 : Prod.Lex (· < ·) (· < ·) (nodeSize sig φ, goalRank (.form (nSorts := sig.nSorts))) (s, goalRank (.form (nSorts := sig.nSorts))) :=
              Prod.Lex.left _ _ (by omega)
            have hlt2 : Prod.Lex (· < ·) (· < ·) (nodeSize sig ψ, goalRank (.form (nSorts := sig.nSorts))) (s, goalRank (.form (nSorts := sig.nSorts))) :=
              Prod.Lex.left _ _ (by omega)
            have hm1 := (ih _ hlt1 env .form (nodeSize sig φ) (boolDepth φ) φ rfl).mpr ⟨hφ, rfl, rfl⟩
            have hm2 := (ih _ hlt2 env .form (nodeSize sig ψ) (boolDepth ψ) ψ rfl).mpr ⟨hψ, rfl, rfl⟩
            rw [dite_eq_left_of_eq_true (eq_true hsb)]
            simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
            right
            exact ⟨(φ, ψ), ⟨(nodeSize sig φ, nodeSize sig ψ), (mem_addPairs_iff _ _ _).mpr hs_eq,
              (boolDepth φ, boolDepth ψ), (mem_maxPairs_iff _ _ _).mpr hb_eq, φ, hm1, ψ, hm2, rfl⟩, rfl⟩
          | all hq hbody =>
            right
            rename_i τ body
            have hsb : 1 ≤ s ∧ 1 ≤ b := by
              simp only [nodeSize] at hsize; simp only [boolDepth] at hbd; omega
            have hlt : Prod.Lex (· < ·) (· < ·) (s - 1, goalRank (.form (nSorts := sig.nSorts))) (s, goalRank (.form (nSorts := sig.nSorts))) :=
              Prod.Lex.left _ _ (by omega)
            have hm := (ih _ hlt (τ :: env) .form (s - 1) (b - 1) body rfl).mpr
              ⟨hbody, by simp only [nodeSize] at hsize; omega, by simp only [boolDepth] at hbd; omega⟩
            rw [dite_eq_left_of_eq_true (eq_true hsb)]
            simp only [List.mem_append, List.mem_flatMap, List.mem_map]
            left
            exact ⟨τ, hq, body, hm, rfl⟩
          | ex hq hbody =>
            right
            rename_i τ body
            have hsb : 1 ≤ s ∧ 1 ≤ b := by
              simp only [nodeSize] at hsize; simp only [boolDepth] at hbd; omega
            have hlt : Prod.Lex (· < ·) (· < ·) (s - 1, goalRank (.form (nSorts := sig.nSorts))) (s, goalRank (.form (nSorts := sig.nSorts))) :=
              Prod.Lex.left _ _ (by omega)
            have hm := (ih _ hlt (τ :: env) .form (s - 1) (b - 1) body rfl).mpr
              ⟨hbody, by simp only [nodeSize] at hsize; omega, by simp only [boolDepth] at hbd; omega⟩
            rw [dite_eq_left_of_eq_true (eq_true hsb)]
            simp only [List.mem_append, List.mem_flatMap, List.mem_map]
            right
            exact ⟨τ, hq, body, hm, rfl⟩
  exact key (s, goalRank g) env g s b e rfl

/-- Helper: `Nodup` for a Cartesian-product `flatMap`/`map` of two duplicate-free lists under an
injective constructor `f`. -/
private theorem nodup_product_map {α β γ : Type} {xs : List α} {ys : List β} {f : α → β → γ}
    (hx : xs.Nodup) (hy : ys.Nodup) (hf : ∀ a₁ a₂ b₁ b₂, f a₁ b₁ = f a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂) :
    (xs.flatMap fun a => ys.map (f a)).Nodup := by
  refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
  · intro a _
    exact List.Nodup.map (fun b₁ b₂ h => (hf a a b₁ b₂ h).2) hy
  · refine List.Pairwise.imp_of_mem ?_ hx
    intro a₁ a₂ _ _ hne
    dsimp only [Function.onFun]
    rw [List.disjoint_left]
    intro c hc1 hc2
    simp only [List.mem_map] at hc1 hc2
    rcases hc1 with ⟨b₁, _, rfl⟩
    rcases hc2 with ⟨b₂, _, hEq⟩
    exact hne (hf a₁ a₂ b₁ b₂ hEq.symm).1

/-- Helper: `Nodup` for `flatMap` over disjoint `(s₁, s₂)` and `(b₁, b₂)` exact-size buckets. -/
private theorem nodup_exact_binary_buckets {sig : Sig} {active : List (StructDecl sig.nSorts)}
    {env : List (Ty sig.nSorts)} {g₁ g₂ : TypingGoal sig.nSorts} {γ : Type}
    {mS mB : Nat} {f : RawNode sig.nSorts → RawNode sig.nSorts → γ}
    (hf : ∀ a₁ a₂ b₁ b₂, f a₁ b₁ = f a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂)
    (hguard : Nat → Prop) [DecidablePred hguard]
    (hnd1 : ∀ s₁ s₂ b₁, (s₁, s₂) ∈ addPairs mS → hguard s₁ → (enumNodeExact sig active env g₁ s₁ b₁).Nodup)
    (hnd2 : ∀ s₁ s₂ b₂, (s₁, s₂) ∈ addPairs mS → hguard s₁ → (enumNodeExact sig active env g₂ s₂ b₂).Nodup) :
    ((addPairs mS).attach.flatMap fun ⟨(s₁, s₂), _⟩ =>
      if hguard s₁ then
        (maxPairs mB).flatMap fun (b₁, b₂) =>
          (enumNodeExact sig active env g₁ s₁ b₁).flatMap fun x =>
            (enumNodeExact sig active env g₂ s₂ b₂).map (f x)
      else []).Nodup := by
  refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
  · rintro ⟨⟨s₁, s₂⟩, hs⟩ _
    by_cases hg : hguard s₁
    · simp only [hg, ↓reduceIte]
      refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
      · rintro ⟨b₁, b₂⟩ _
        exact nodup_product_map (hnd1 s₁ s₂ b₁ hs hg) (hnd2 s₁ s₂ b₂ hs hg) hf
      · refine List.Pairwise.imp_of_mem ?_ (maxPairs_nodup mB)
        rintro ⟨b₁, b₂⟩ ⟨b₁', b₂'⟩ _ _ hne
        dsimp only [Function.onFun]
        rw [List.disjoint_left]
        intro c hc1 hc2
        simp only [List.mem_flatMap, List.mem_map] at hc1 hc2
        rcases hc1 with ⟨x₁, hx₁, y₁, hy₁, rfl⟩
        rcases hc2 with ⟨x₂, hx₂, y₂, hy₂, hEq⟩
        obtain ⟨rfl, rfl⟩ := hf x₁ x₂ y₁ y₂ hEq.symm
        have hb1 := ((enumNodeExact_mem_iff sig active env g₁ s₁ b₁ x₁).mp hx₁).2.2
        have hb1' := ((enumNodeExact_mem_iff sig active env g₁ s₁ b₁' x₁).mp hx₂).2.2
        have hb2 := ((enumNodeExact_mem_iff sig active env g₂ s₂ b₂ y₁).mp hy₁).2.2
        have hb2' := ((enumNodeExact_mem_iff sig active env g₂ s₂ b₂' y₁).mp hy₂).2.2
        exact hne (Prod.ext (hb1.symm.trans hb1') (hb2.symm.trans hb2'))
    · simp [hg]
  · have hattach : (addPairs mS).attach.Nodup := List.nodup_attach.mpr (addPairs_nodup mS)
    refine List.Pairwise.imp_of_mem ?_ hattach
    rintro ⟨⟨s₁, s₂⟩, hs⟩ ⟨⟨s₁', s₂'⟩, hs'⟩ _ _ hne
    dsimp only [Function.onFun]
    rw [List.disjoint_left]
    intro c hc1 hc2
    by_cases hg1 : hguard s₁
    · by_cases hg2 : hguard s₁'
      · simp only [hg1, ↓reduceIte, List.mem_flatMap, List.mem_map] at hc1
        simp only [hg2, ↓reduceIte, List.mem_flatMap, List.mem_map] at hc2
        rcases hc1 with ⟨⟨b₁, b₂⟩, _, x₁, hx₁, y₁, hy₁, rfl⟩
        rcases hc2 with ⟨⟨b₁', b₂'⟩, _, x₂, hx₂, y₂, hy₂, hEq⟩
        obtain ⟨rfl, rfl⟩ := hf x₁ x₂ y₁ y₂ hEq.symm
        have hs1_eq := ((enumNodeExact_mem_iff sig active env g₁ s₁ b₁ x₁).mp hx₁).2.1
        have hs1'_eq := ((enumNodeExact_mem_iff sig active env g₁ s₁' b₁' x₁).mp hx₂).2.1
        have hs2_eq := ((enumNodeExact_mem_iff sig active env g₂ s₂ b₂ y₁).mp hy₁).2.1
        have hs2'_eq := ((enumNodeExact_mem_iff sig active env g₂ s₂' b₂' y₁).mp hy₂).2.1
        exact hne (Subtype.ext (Prod.ext (hs1_eq.symm.trans hs1'_eq) (hs2_eq.symm.trans hs2'_eq)))
      · simp [hg2] at hc2
    · simp [hg1] at hc1

/-- Canonical duplicate-freedom of exact-size enumeration `enumNodeExact`. -/
theorem enumNodeExact_nodup (sig : Sig) (hWF : sig.WF) (active : List (StructDecl sig.nSorts))
    (env : List (Ty sig.nSorts)) (g : TypingGoal sig.nSorts) (s b : Nat) :
    (enumNodeExact sig active env g s b).Nodup := by
  have key :
      ∀ p : Nat × Nat,
      ∀ (env : List (Ty sig.nSorts)) (g : TypingGoal sig.nSorts) (s b : Nat),
        (s, goalRank g) = p →
        (enumNodeExact sig active env g s b).Nodup := by
    intro p
    induction p using prodLex_wf.induction with
    | h p ih =>
      intro env g s b hp
      subst hp
      cases g with
      | term τ =>
        rw [enumNodeExact.eq_def]
        dsimp only
        have hvars : (if s == 1 && b == 0 then
            (List.range env.length).filterMap fun i =>
              if env[i]? == some τ then some (RawNode.var (nSorts := sig.nSorts) i) else none else []).Nodup := by
          by_cases hsb : s == 1 && b == 0
          · simp only [hsb, ↓reduceIte]
            refine List.Nodup.filterMap ?_ List.nodup_range
            intro i j x hi hj
            by_cases h1 : env[i]? == some τ
            · by_cases h2 : env[j]? == some τ
              · simp only [h1, ↓reduceIte] at hi
                simp only [h2, ↓reduceIte] at hj
                have : RawNode.var (nSorts := sig.nSorts) i = RawNode.var j := Option.some.inj (hi.trans hj.symm)
                exact RawNode.var.inj this
              · simp [h2] at hj
            · simp [h1] at hi
          · simp [hsb]
        have hops : ((List.finRange sig.ops.length).flatMap fun i =>
            let d := sig.ops[i]
            if hcost : d.retTy = τ ∧ structsSatisfied d.reqStructs active = true ∧ d.cost ≤ s then
              (enumNodeExact sig active env (.args d.argTys) (s - d.cost) b).map (RawNode.op i.val)
            else []).Nodup := by
          refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
          · intro i _
            dsimp only
            split_ifs with hcond
            · have hlt : Prod.Lex (· < ·) (· < ·) (s - sig.ops[i].cost, goalRank (.args sig.ops[i].argTys)) (s, goalRank (.term τ)) := by
                have hcp := sig.ops[i].cost_pos; exact Prod.Lex.left _ _ (by omega)
              exact List.Nodup.map (fun a c h => (RawNode.op.inj h).2)
                (ih _ hlt env (.args sig.ops[i].argTys) (s - sig.ops[i].cost) b rfl)
            · simp
          · refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange sig.ops.length)
            intro i j _ _ hne
            dsimp only [Function.onFun]
            rw [List.disjoint_left]
            intro e he1 he2
            split_ifs at he1 with h1
            · split_ifs at he2 with h2
              · simp only [List.mem_map] at he1 he2
                rcases he1 with ⟨a₁, _, rfl⟩
                rcases he2 with ⟨a₂, _, hEq⟩
                exact hne (Fin.ext (RawNode.op.inj hEq).1.symm)
              · simp at he2
            · simp at he1
        have hseps : (match τ with
            | .set elemTy =>
                if hsep : elemTy ∈ sig.sepTys ∧ 1 ≤ s then
                  (enumNodeExact sig active (elemTy :: env) .form (s - 1) b).map (RawNode.sep elemTy)
                else []
            | .base _ => []
            | .prod _ _ => []
            | .arrow _ _ => []).Nodup := by
          cases τ with
          | set elemTy =>
            by_cases hcond : elemTy ∈ sig.sepTys ∧ 1 ≤ s
            · simp only [hcond]
              have hlt : Prod.Lex (· < ·) (· < ·) (s - 1, goalRank (.form (nSorts := sig.nSorts))) (s, goalRank (.term (.set elemTy))) :=
                Prod.Lex.left _ _ (by omega)
              exact List.Nodup.map (fun a c h => (RawNode.sep.inj h).2)
                (ih _ hlt (elemTy :: env) .form (s - 1) b rfl)
            · simp [hcond]
          | base _ => simp
          | prod _ _ => simp
          | arrow _ _ => simp
        refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hvars, hops, ?_⟩, hseps, ?_⟩
        · intro x hx1 y hx2 hxy
          subst hxy
          have hx1' : ∃ i, x = .var i := by
            by_cases hsb : s == 1 && b == 0
            · simp only [hsb, ↓reduceIte, List.mem_filterMap] at hx1
              rcases hx1 with ⟨i, _, hi⟩
              by_cases hty : env[i]? == some τ
              · simp only [hty, ↓reduceIte, Option.some.injEq] at hi
                exact ⟨i, hi.symm⟩
              · simp [hty] at hi
            · simp [hsb] at hx1
          rcases hx1' with ⟨i, rfl⟩
          simp only [List.mem_flatMap, List.mem_finRange, true_and] at hx2
          rcases hx2 with ⟨j, hj⟩
          split_ifs at hj with h2
          · simp only [List.mem_map] at hj
            rcases hj with ⟨_, _, hEq⟩
            cases hEq
          · simp at hj
        · intro x hx1 y hx2 hxy
          subst hxy
          cases τ with
          | set elemTy =>
            dsimp only at hx2
            split_ifs at hx2 with hcond
            · simp only [List.mem_map] at hx2
              rcases hx2 with ⟨body, _, rfl⟩
              simp only [List.mem_append] at hx1
              rcases hx1 with hv | ho
              · by_cases hsb : s == 1 && b == 0
                · simp only [hsb, ↓reduceIte, List.mem_filterMap] at hv
                  rcases hv with ⟨i, _, hi⟩
                  by_cases hty : env[i]? == some (.set elemTy)
                  · simp [hty] at hi
                  · simp [hty] at hi
                · simp [hsb] at hv
              · simp only [List.mem_flatMap, List.mem_finRange, true_and] at ho
                rcases ho with ⟨j, hj⟩
                split_ifs at hj with h2
                · simp only [List.mem_map] at hj
                  rcases hj with ⟨_, _, hEq⟩
                  cases hEq
                · simp at hj
            · simp at hx2
          | base _ => simp at hx2
          | prod _ _ => simp at hx2
          | arrow _ _ => simp at hx2
      | args ts =>
        cases ts with
        | nil =>
          rw [enumNodeExact]
          by_cases hsb : s == 0 && b == 0 <;> simp [hsb]
        | cons τ rest =>
          rw [enumNodeExact]
          have hgoal := nodup_exact_binary_buckets (sig := sig) (active := active) (env := env)
            (g₁ := .term τ) (g₂ := .args rest) (mS := s) (mB := b) (f := RawNode.argCons)
            (fun a₁ a₂ b₁ b₂ h => RawNode.argCons.inj h)
            (fun s₁ => 1 ≤ s₁)
            (fun s₁ s₂ b₁ hs hs1 => by
              have hsum := (mem_addPairs_iff s s₁ s₂).mp hs
              have hlt : Prod.Lex (· < ·) (· < ·) (s₁, goalRank (.term τ)) (s, goalRank (.args (τ :: rest))) := by
                by_cases h : s₁ < s
                · exact Prod.Lex.left _ _ h
                · have heq : s₁ = s := by omega
                  subst heq
                  exact Prod.Lex.right _ (by simp [goalRank])
              exact ih _ hlt env (.term τ) s₁ b₁ rfl)
            (fun s₁ s₂ b₂ hs hs1 => by
              have hsum := (mem_addPairs_iff s s₁ s₂).mp hs
              have hlt : Prod.Lex (· < ·) (· < ·) (s₂, goalRank (.args rest)) (s, goalRank (.args (τ :: rest))) :=
                Prod.Lex.left _ _ (by omega)
              exact ih _ hlt env (.args rest) s₂ b₂ rfl)
          simpa using hgoal
      | form =>
        rw [enumNodeExact]
        -- Each of the 6 form constructor families is Nodup and pairwise disjoint by outer constructor!
        have heqs : (if hs : 1 ≤ s then
            sig.eqTys.flatMap fun τ =>
              (addPairs (s - 1)).attach.flatMap fun ⟨(s₁, s₂), _⟩ =>
                (maxPairs b).flatMap fun (b₁, b₂) =>
                  (enumNodeExact sig active env (.term τ) s₁ b₁).flatMap fun l =>
                    (enumNodeExact sig active env (.term τ) s₂ b₂).map (RawNode.eq τ l)
            else []).Nodup := by
          by_cases hs : 1 ≤ s
          · simp only [hs, ↓reduceDIte]
            refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
            · intro τ _
              have hnd := nodup_exact_binary_buckets (sig := sig) (active := active) (env := env)
                (g₁ := .term τ) (g₂ := .term τ) (mS := s - 1) (mB := b) (f := RawNode.eq τ)
                (fun a₁ a₂ b₁ b₂ h => ⟨(RawNode.eq.inj h).2.1, (RawNode.eq.inj h).2.2⟩)
                (fun _ => True)
                (fun s₁ s₂ b₁ hsp _ => by
                  have hsum := (mem_addPairs_iff (s - 1) s₁ s₂).mp hsp
                  exact ih _ (Prod.Lex.left _ _ (by omega)) env (.term τ) s₁ b₁ rfl)
                (fun s₁ s₂ b₂ hsp _ => by
                  have hsum := (mem_addPairs_iff (s - 1) s₁ s₂).mp hsp
                  exact ih _ (Prod.Lex.left _ _ (by omega)) env (.term τ) s₂ b₂ rfl)
              simpa using hnd
            · refine List.Pairwise.imp_of_mem ?_ hWF.nodup_eq
              intro τ₁ τ₂ _ _ hne
              dsimp only [Function.onFun]
              rw [List.disjoint_left]
              intro e he1 he2
              simp only [List.mem_flatMap, List.mem_map] at he1 he2
              rcases he1 with ⟨_, _, _, _, _, _, _, _, rfl⟩
              rcases he2 with ⟨_, _, _, _, _, _, _, _, hEq⟩
              exact hne (RawNode.eq.inj hEq).1.symm
          · simp [hs]
        have hpreds : ((List.finRange sig.preds.length).flatMap fun i =>
            let d := sig.preds[i]
            if hcost : structsSatisfied d.reqStructs active = true ∧ d.cost ≤ s then
              (enumNodeExact sig active env (.args d.argTys) (s - d.cost) b).map (RawNode.pred i.val)
            else []).Nodup := by
          refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
          · intro i _
            dsimp only
            split_ifs with hcond
            · have hlt : Prod.Lex (· < ·) (· < ·) (s - sig.preds[i].cost, goalRank (.args sig.preds[i].argTys)) (s, goalRank (.form (nSorts := sig.nSorts))) := by
                have hcp := sig.preds[i].cost_pos; exact Prod.Lex.left _ _ (by omega)
              exact List.Nodup.map (fun a c h => (RawNode.pred.inj h).2)
                (ih _ hlt env (.args sig.preds[i].argTys) (s - sig.preds[i].cost) b rfl)
            · simp
          · refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange sig.preds.length)
            intro i j _ _ hne
            dsimp only [Function.onFun]
            rw [List.disjoint_left]
            intro e he1 he2
            split_ifs at he1 with h1
            · split_ifs at he2 with h2
              · simp only [List.mem_map] at he1 he2
                rcases he1 with ⟨_, _, rfl⟩
                rcases he2 with ⟨_, _, hEq⟩
                exact hne (Fin.ext (RawNode.pred.inj hEq).1.symm)
              · simp at he2
            · simp at he1
        have hconsts : (if s == 1 && b == 1 then [RawNode.top (nSorts := sig.nSorts), .bot] else []).Nodup := by
          by_cases hsb : s == 1 && b == 1 <;> simp [hsb]
        have hnots : (if hsb : 1 ≤ s ∧ 1 ≤ b then
            (enumNodeExact sig active env .form (s - 1) (b - 1)).map RawNode.not else []).Nodup := by
          by_cases hsb : 1 ≤ s ∧ 1 ≤ b
          · simp only [hsb]
            exact List.Nodup.map (fun a c h => RawNode.not.inj h)
              (ih _ (Prod.Lex.left _ _ (by omega)) env .form (s - 1) (b - 1) rfl)
          · simp [hsb]
        have hbins : (if hsb : 1 ≤ s ∧ 1 ≤ b then
            let pairs :=
              (addPairs (s - 1)).attach.flatMap fun ⟨(s₁, s₂), _⟩ =>
                (maxPairs (b - 1)).flatMap fun (b₁, b₂) =>
                  (enumNodeExact sig active env .form s₁ b₁).flatMap fun φ =>
                    (enumNodeExact sig active env .form s₂ b₂).map fun ψ => (φ, ψ)
            pairs.map (fun p => RawNode.and p.1 p.2) ++
            pairs.map (fun p => RawNode.or p.1 p.2) ++
            pairs.map (fun p => RawNode.imp p.1 p.2) ++
            pairs.map (fun p => RawNode.iff p.1 p.2)
            else []).Nodup := by
          by_cases hsb : 1 ≤ s ∧ 1 ≤ b
          · simp only [hsb]
            have hpairs : ((addPairs (s - 1)).attach.flatMap fun ⟨(s₁, s₂), _⟩ =>
                (maxPairs (b - 1)).flatMap fun (b₁, b₂) =>
                  (enumNodeExact sig active env .form s₁ b₁).flatMap fun φ =>
                    (enumNodeExact sig active env .form s₂ b₂).map fun ψ => (φ, ψ)).Nodup := by
              have hnd := nodup_exact_binary_buckets (sig := sig) (active := active) (env := env)
                (g₁ := .form) (g₂ := .form) (mS := s - 1) (mB := b - 1) (f := Prod.mk)
                (fun a₁ a₂ b₁ b₂ h => Prod.mk.inj h)
                (fun _ => True)
                (fun s₁ s₂ b₁ hsp _ => by
                  have hsum := (mem_addPairs_iff (s - 1) s₁ s₂).mp hsp
                  exact ih _ (Prod.Lex.left _ _ (by omega)) env .form s₁ b₁ rfl)
                (fun s₁ s₂ b₂ hsp _ => by
                  have hsum := (mem_addPairs_iff (s - 1) s₁ s₂).mp hsp
                  exact ih _ (Prod.Lex.left _ _ (by omega)) env .form s₂ b₂ rfl)
              simpa using hnd
            refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
            · exact List.Nodup.map (fun p q h => Prod.ext (RawNode.and.inj h).1 (RawNode.and.inj h).2) hpairs
            · exact List.Nodup.map (fun p q h => Prod.ext (RawNode.or.inj h).1 (RawNode.or.inj h).2) hpairs
            · intro x hx1 y hx2 hxy; subst hxy; simp only [List.mem_map] at hx1 hx2; rcases hx1 with ⟨_, _, rfl⟩; rcases hx2 with ⟨_, _, hEq⟩; cases hEq
            · exact List.Nodup.map (fun p q h => Prod.ext (RawNode.imp.inj h).1 (RawNode.imp.inj h).2) hpairs
            · intro x hx1 y hx2 hxy; subst hxy; simp only [List.mem_append, List.mem_map] at hx1 hx2; rcases hx2 with ⟨_, _, rfl⟩; rcases hx1 with ⟨_, _, hEq⟩ | ⟨_, _, hEq⟩ <;> cases hEq
            · exact List.Nodup.map (fun p q h => Prod.ext (RawNode.iff.inj h).1 (RawNode.iff.inj h).2) hpairs
            · intro x hx1 y hx2 hxy; subst hxy; simp only [List.mem_append, List.mem_map] at hx1 hx2; rcases hx2 with ⟨_, _, rfl⟩; rcases hx1 with (⟨_, _, hEq⟩ | ⟨_, _, hEq⟩) | ⟨_, _, hEq⟩ <;> cases hEq
          · simp [hsb]
        have hquants : (if hsb : 1 ≤ s ∧ 1 ≤ b then
            (sig.quantTys.flatMap fun τ => (enumNodeExact sig active (τ :: env) .form (s - 1) (b - 1)).map (RawNode.all τ)) ++
            (sig.quantTys.flatMap fun τ => (enumNodeExact sig active (τ :: env) .form (s - 1) (b - 1)).map (RawNode.ex τ))
            else []).Nodup := by
          by_cases hsb : 1 ≤ s ∧ 1 ≤ b
          · simp only [hsb]
            refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
            · refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
              · intro τ _
                exact List.Nodup.map (fun a c h => (RawNode.all.inj h).2)
                  (ih _ (Prod.Lex.left _ _ (by omega)) (τ :: env) .form (s - 1) (b - 1) rfl)
              · refine List.Pairwise.imp_of_mem ?_ hWF.nodup_quant
                intro τ₁ τ₂ _ _ hne; dsimp only [Function.onFun]; rw [List.disjoint_left]; intro e h1 h2
                simp only [List.mem_map] at h1 h2; rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, hEq⟩
                exact hne (RawNode.all.inj hEq).1.symm
            · refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
              · intro τ _
                exact List.Nodup.map (fun a c h => (RawNode.ex.inj h).2)
                  (ih _ (Prod.Lex.left _ _ (by omega)) (τ :: env) .form (s - 1) (b - 1) rfl)
              · refine List.Pairwise.imp_of_mem ?_ hWF.nodup_quant
                intro τ₁ τ₂ _ _ hne; dsimp only [Function.onFun]; rw [List.disjoint_left]; intro e h1 h2
                simp only [List.mem_map] at h1 h2; rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, hEq⟩
                exact hne (RawNode.ex.inj hEq).1.symm
            · intro x hx1 y hx2 hxy
              subst hxy
              simp only [List.mem_flatMap, List.mem_map] at hx1 hx2
              rcases hx1 with ⟨_, _, _, _, rfl⟩; rcases hx2 with ⟨_, _, _, _, hEq⟩; cases hEq
          · simp [hsb]
        -- Combine the 6 constructor-disjoint families
        refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨
          List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨heqs, hpreds, ?_⟩, hconsts, ?_⟩, hnots, ?_⟩, hbins, ?_⟩, hquants, ?_⟩
        · intro x h1 y h2 hxy
          subst hxy
          split_ifs at h1 with hs
          · simp only [List.mem_flatMap, List.mem_map] at h1
            rcases h1 with ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩
            simp only [List.mem_flatMap, List.mem_finRange, true_and] at h2
            rcases h2 with ⟨i, hi⟩
            split_ifs at hi with hc
            · simp only [List.mem_map] at hi; rcases hi with ⟨_, _, hEq⟩; cases hEq
            · simp at hi
          · simp at h1
        · intro x h1 y h2 hxy
          subst hxy
          by_cases hsb : s == 1 && b == 1
          · simp only [hsb, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at h2
            simp only [List.mem_append] at h1
            rcases h1 with he | hp
            · split_ifs at he with hs
              · simp only [List.mem_flatMap, List.mem_map] at he
                rcases he with ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩; rcases h2 with h2 | h2 <;> cases h2
              · simp at he
            · simp only [List.mem_flatMap, List.mem_finRange, true_and] at hp
              rcases hp with ⟨i, hi⟩
              split_ifs at hi with hc
              · simp only [List.mem_map] at hi
                rcases hi with ⟨_, _, rfl⟩; rcases h2 with h2 | h2 <;> cases h2
              · simp at hi
          · simp [hsb] at h2
        · intro x h1 y h2 hxy
          subst hxy
          split_ifs at h2 with hsb
          · simp only [List.mem_map] at h2
            rcases h2 with ⟨_, _, rfl⟩
            simp only [List.mem_append] at h1
            rcases h1 with (he | hp) | hc
            · split_ifs at he with hs
              · simp only [List.mem_flatMap, List.mem_map] at he
                rcases he with ⟨_, _, _, _, _, _, _, _, _, _, hEq⟩; cases hEq
              · simp at he
            · simp only [List.mem_flatMap, List.mem_finRange, true_and] at hp
              rcases hp with ⟨i, hi⟩
              split_ifs at hi with hci
              · simp only [List.mem_map] at hi; rcases hi with ⟨_, _, hEq⟩; cases hEq
              · simp at hi
            · by_cases hsc : s == 1 && b == 1 <;> simp [hsc] at hc
          · simp at h2
        · intro x h1 y h2 hxy
          subst hxy
          split_ifs at h2 with hsb
          · simp only [List.mem_append, List.mem_map] at h2
            have hx_bin : (∃ a c, x = .and a c) ∨ (∃ a c, x = .or a c) ∨ (∃ a c, x = .imp a c) ∨ (∃ a c, x = .iff a c) := by
              rcases h2 with ((⟨p, _, rfl⟩ | ⟨p, _, rfl⟩) | ⟨p, _, rfl⟩) | ⟨p, _, rfl⟩
              · exact Or.inl ⟨p.1, p.2, rfl⟩
              · exact Or.inr (Or.inl ⟨p.1, p.2, rfl⟩)
              · exact Or.inr (Or.inr (Or.inl ⟨p.1, p.2, rfl⟩))
              · exact Or.inr (Or.inr (Or.inr ⟨p.1, p.2, rfl⟩))
            simp only [List.mem_append] at h1
            rcases h1 with ((he | hp) | hc) | hn
            · split_ifs at he with hs
              · simp only [List.mem_flatMap, List.mem_map] at he
                rcases he with ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩
                rcases hx_bin with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
              · simp at he
            · simp only [List.mem_flatMap, List.mem_finRange, true_and] at hp
              rcases hp with ⟨i, hi⟩
              split_ifs at hi with hci
              · simp only [List.mem_map] at hi
                rcases hi with ⟨_, _, rfl⟩
                rcases hx_bin with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
              · simp at hi
            · by_cases hsc : s == 1 && b == 1
              · simp only [hsc, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hc
                rcases hc with rfl | rfl <;> (rcases hx_bin with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h)
              · simp [hsc] at hc
            · rw [dite_eq_left_of_eq_true (eq_true hsb)] at hn
              simp only [List.mem_map] at hn
              rcases hn with ⟨_, _, rfl⟩
              rcases hx_bin with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
          · simp at h2
        · intro x h1 y h2 hxy
          subst hxy
          split_ifs at h2 with hsb
          · simp only [List.mem_append, List.mem_flatMap, List.mem_map] at h2
            have hx_q : (∃ τ body, x = .all τ body) ∨ (∃ τ body, x = .ex τ body) := by
              rcases h2 with ⟨τ, _, body, _, rfl⟩ | ⟨τ, _, body, _, rfl⟩
              · exact Or.inl ⟨τ, body, rfl⟩
              · exact Or.inr ⟨τ, body, rfl⟩
            simp only [List.mem_append] at h1
            rcases h1 with (((he | hp) | hc) | hn) | hb
            · split_ifs at he with hs
              · simp only [List.mem_flatMap, List.mem_map] at he
                rcases he with ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩
                rcases hx_q with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
              · simp at he
            · simp only [List.mem_flatMap, List.mem_finRange, true_and] at hp
              rcases hp with ⟨i, hi⟩
              split_ifs at hi with hci
              · simp only [List.mem_map] at hi
                rcases hi with ⟨_, _, rfl⟩
                rcases hx_q with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
              · simp at hi
            · by_cases hsc : s == 1 && b == 1
              · simp only [hsc, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hc
                rcases hc with rfl | rfl <;> (rcases hx_q with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h)
              · simp [hsc] at hc
            · rw [dite_eq_left_of_eq_true (eq_true hsb)] at hn
              simp only [List.mem_map] at hn
              rcases hn with ⟨_, _, rfl⟩
              rcases hx_q with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
            · rw [dite_eq_left_of_eq_true (eq_true hsb)] at hb
              simp only [List.mem_append, List.mem_map] at hb
              rcases hb with ((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;>
                (rcases hx_q with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h)
          · simp at h2
  exact key (s, goalRank g) env g s b rfl

/-- Bounded cumulative soundness & completeness (`G_{k,b} = P_{k,b}`) for any typing goal. -/
theorem enumNode_mem_iff (sig : Sig) (active : List (StructDecl sig.nSorts))
    (env : List (Ty sig.nSorts)) (g : TypingGoal sig.nSorts) (k b : Nat) (e : RawNode sig.nSorts) :
    e ∈ enumNode sig active env g k b ↔
      NodeWF sig active env g e ∧ nodeSize sig e ≤ k ∧ boolDepth e ≤ b := by
  simp only [enumNode, List.mem_flatMap, List.mem_range, enumNodeExact_mem_iff]
  constructor
  · rintro ⟨s, hs, d, hd, hwf, rfl, rfl⟩
    exact ⟨hwf, Nat.lt_succ_iff.mp hs, Nat.lt_succ_iff.mp hd⟩
  · rintro ⟨hwf, hs, hd⟩
    exact ⟨nodeSize sig e, Nat.lt_succ_of_le hs, boolDepth e, Nat.lt_succ_of_le hd, hwf, rfl, rfl⟩

/-- Main Milestone 1 bounded completeness theorem (`G_{k,b}(Σ, Γ) = P_{k,b}(Σ, Γ)`). -/
theorem enumForm_mem_iff (sig : Sig) (Γ : Ctx sig) (k b : Nat) (φ : RawNode sig.nSorts) :
    φ ∈ enumForm sig Γ k b ↔
      FormWF sig Γ.activeStructs Γ.freeTys φ ∧ nodeSize sig φ ≤ k ∧ boolDepth φ ≤ b :=
  enumNode_mem_iff sig Γ.activeStructs Γ.freeTys .form k b φ

/-- Bounded term completeness theorem. -/
theorem enumTerm_mem_iff (sig : Sig) (Γ : Ctx sig) (τ : Ty sig.nSorts) (k b : Nat)
    (t : RawNode sig.nSorts) :
    t ∈ enumTerm sig Γ τ k b ↔
      HasType sig Γ.activeStructs Γ.freeTys t τ ∧ nodeSize sig t ≤ k ∧ boolDepth t ≤ b :=
  enumNode_mem_iff sig Γ.activeStructs Γ.freeTys (.term τ) k b t

/-- Canonical duplicate-freedom of cumulative bounded enumeration `enumNode`. -/
theorem enumNode_nodup (sig : Sig) (hWF : sig.WF) (active : List (StructDecl sig.nSorts))
    (env : List (Ty sig.nSorts)) (g : TypingGoal sig.nSorts) (k b : Nat) :
    (enumNode sig active env g k b).Nodup := by
  simp only [enumNode]
  refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
  · intro s _
    refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
    · intro d _
      exact enumNodeExact_nodup sig hWF active env g s d
    · refine List.Pairwise.imp_of_mem ?_ List.nodup_range
      intro d₁ d₂ _ _ hne
      dsimp only [Function.onFun]
      rw [List.disjoint_left]
      intro e he1 he2
      have h1 := ((enumNodeExact_mem_iff sig active env g s d₁ e).mp he1).2.2
      have h2 := ((enumNodeExact_mem_iff sig active env g s d₂ e).mp he2).2.2
      exact hne (h1.symm.trans h2)
  · refine List.Pairwise.imp_of_mem ?_ List.nodup_range
    intro s₁ s₂ _ _ hne
    dsimp only [Function.onFun]
    rw [List.disjoint_left]
    intro e he1 he2
    simp only [List.mem_flatMap] at he1 he2
    rcases he1 with ⟨d₁, _, h1⟩
    rcases he2 with ⟨d₂, _, h2⟩
    have hs1 := ((enumNodeExact_mem_iff sig active env g s₁ d₁ e).mp h1).2.1
    have hs2 := ((enumNodeExact_mem_iff sig active env g s₂ d₂ e).mp h2).2.1
    exact hne (hs1.symm.trans hs2)

theorem enumForm_nodup (sig : Sig) (hWF : sig.WF) (Γ : Ctx sig) (k b : Nat) :
    (enumForm sig Γ k b).Nodup :=
  enumNode_nodup sig hWF Γ.activeStructs Γ.freeTys .form k b

theorem enumTerm_nodup (sig : Sig) (hWF : sig.WF) (Γ : Ctx sig) (τ : Ty sig.nSorts) (k b : Nat) :
    (enumTerm sig Γ τ k b).Nodup :=
  enumNode_nodup sig hWF Γ.activeStructs Γ.freeTys (.term τ) k b

/-- Prefix-preserving budget monotonicity (`k₁ ≤ k₂ → enumForm k₁ <+: enumForm k₂`), giving both
subset monotonicity AND a `k`-stable canonical list order for bounded premise combinations (`LT-4`). -/
theorem enumForm_prefix_mono (sig : Sig) (Γ : Ctx sig) {k₁ k₂ b : Nat} (hk : k₁ ≤ k₂) :
    enumForm sig Γ k₁ b <+: enumForm sig Γ k₂ b := by
  simp only [enumForm, enumNode]
  have hrange : List.range (k₁ + 1) <+: List.range (k₂ + 1) := by
    have heq : k₂ + 1 = (k₁ + 1) + (k₂ - k₁) := by omega
    rw [heq, List.range_add (n := k₁ + 1) (m := k₂ - k₁)]
    exact List.prefix_append _ _
  rcases hrange with ⟨rest, hrest⟩
  rw [← hrest, List.flatMap_append]
  exact List.prefix_append _ _

theorem enumForm_mono (sig : Sig) (Γ : Ctx sig) {k₁ k₂ b : Nat} (hk : k₁ ≤ k₂) :
    ∀ φ ∈ enumForm sig Γ k₁ b, φ ∈ enumForm sig Γ k₂ b :=
  fun _ hφ => (enumForm_prefix_mono sig Γ hk).subset hφ

/-- Context-extension preservation: every proposition enumerated in `Γ` remains enumerated in
`Γ.extend newId Δ` at the exact same `(k, b)` with zero index shifts (`ML-10`). -/
theorem enumForm_extend_sub (sig : Sig) (Γ : Ctx sig) (newId : String) (Δ : CtxExtension sig)
    (k b : Nat) (φ : RawNode sig.nSorts) (hφ : φ ∈ enumForm sig Γ k b) :
    φ ∈ enumForm sig (Γ.extend newId Δ) k b := by
  rw [enumForm_mem_iff] at hφ ⊢
  refine ⟨?_, hφ.2.1, hφ.2.2⟩
  rw [Ctx.extend_freeTys]
  exact hφ.1.weaken_free (Γ.extend_structs_sub newId Δ) (Δ.addedVars.map Prod.snd)

/-- Signature-extension preservation: lifting along `SubSig sig₀ sig₁` preserves membership in
`enumNode` at the exact same `(k, b)` (`ML-10`). -/
theorem enumNode_lift_subsig {sig₀ sig₁ : Sig} (hsub : SubSig sig₀ sig₁)
    (active : List (StructDecl sig₀.nSorts)) (env : List (Ty sig₀.nSorts))
    (g : TypingGoal sig₀.nSorts) (k b : Nat) (e : RawNode sig₀.nSorts)
    (he : e ∈ enumNode sig₀ active env g k b) :
    e.lift hsub.nSorts_le ∈
      enumNode sig₁ (active.map (StructDecl.lift hsub.nSorts_le))
        (env.map (Ty.lift hsub.nSorts_le)) (g.lift hsub.nSorts_le) k b := by
  rw [enumNode_mem_iff] at he ⊢
  refine ⟨he.1.lift hsub, ?_, ?_⟩
  · rw [he.1.lift_size hsub]; exact he.2.1
  · rw [RawNode.lift_boolDepth]; exact he.2.2

/-- Syntactic Isolation Corollary on `enumForm`: a predicate requiring an undeclared structure
never appears in `enumForm sig Γ k b`. -/
theorem not_mem_enumForm_pred_of_missing_struct (sig : Sig) (Γ : Ctx sig) (k b : Nat)
    {predIdx : Nat} {d : PredDecl sig.nSorts} (args : RawNode sig.nSorts)
    (hd : sig.preds[predIdx]? = some d)
    (hmiss : ∃ s ∈ d.reqStructs, s ∉ Γ.activeStructs) :
    .pred predIdx args ∉ enumForm sig Γ k b := by
  intro hmem
  exact not_formWF_pred_of_missing_struct hd hmiss ((enumForm_mem_iff sig Γ k b _).mp hmem).1

end OpenTheory.Generative

