import Foundations.Generative.CheckDeriv
import Assumptions.Generative.Semantics

/-! # Kernel-checked soundness of the computable reflective checker (`checkDeriv_sound`)

Proves once and for all that if every registered Tier-2 rule in `rules` is semantically sound on
model family `F` and `checkDeriv sig active rules env hyps goal d = true`, then
`SequentValid F env hyps goal` holds across ALL models `m : F.Carrier` and ALL assignments `ρ`.
-/

namespace OpenTheory.Generative

universe u

/-- Soundness predicate for a registered Tier-2 rule `r : RuleSpec` on model family `F`. -/
def RuleSound {sig : Sig} {active : List (StructDecl sig.nSorts)}
    (F : ModelFamily.{u} sig active) (r : RuleSpec sig.nSorts) : Prop :=
  (∀ s ∈ r.reqStructs, s ∈ active) →
  SequentValid F r.envTys r.premises r.concl

private theorem checkDerivList_sound {sig : Sig} {active : List (StructDecl sig.nSorts)}
    (F : ModelFamily.{u} sig active) (rules : List (RuleSpec sig.nSorts))
    (env : List (Ty sig.nSorts)) (hyps : List (RawNode sig.nSorts))
    (m : F.Carrier) (ρ : Env (F.toModel m).interp.toInterpretedSig env)
    (hhyps : ∀ h ∈ hyps, denoteFormOrFalse (F.toModel m).interp active env h ρ)
    (ps : List (RawNode sig.nSorts)) (ds : List (Deriv sig.nSorts))
    (hih : ∀ d ∈ ds, ∀ (goal' : RawNode sig.nSorts),
      checkDeriv sig active rules env hyps goal' d = true → SequentValid F env hyps goal')
    (hl : checkDeriv.checkDerivList sig active rules env hyps ps ds = true) :
    ∀ p ∈ ps, denoteFormOrFalse (F.toModel m).interp active env p ρ := by
  induction ps generalizing ds with
  | nil => intro p hp; simp at hp
  | cons p ps ihps =>
    cases ds with
    | nil => simp [checkDeriv.checkDerivList] at hl
    | cons d ds =>
      simp only [checkDeriv.checkDerivList, Bool.and_eq_true] at hl
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact hih d (List.mem_cons_self ..) q hl.1 m ρ hhyps
      · exact ihps ds (fun d' hd' => hih d' (List.mem_cons_of_mem d hd')) hl.2 q hq'

/-- Soundness of `checkDeriv` for the entire Tier-1 classical many-sorted calculus (with explicit
`Nonempty` guards for possibly-empty domains) plus all registered sound Tier-2 rules (`LT-14`, `ML-8`). -/
theorem checkDeriv_sound {sig : Sig} {active : List (StructDecl sig.nSorts)}
    (F : ModelFamily.{u} sig active) (rules : List (RuleSpec sig.nSorts))
    (hrules : ∀ r ∈ rules, RuleSound F r)
    (env : List (Ty sig.nSorts)) (hyps : List (RawNode sig.nSorts))
    (goal : RawNode sig.nSorts) (d : Deriv sig.nSorts)
    (hchk : checkDeriv sig active rules env hyps goal d = true) :
    SequentValid F env hyps goal := by
  match d with
  | .hyp idx =>
    intro m ρ hhyps
    simp only [checkDeriv] at hchk
    cases hget : hyps[idx]? with
    | none => simp [hget] at hchk
    | some h =>
      simp only [hget, Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨rfl, _⟩
      exact hhyps h (List.mem_of_getElem? hget)
  | .weaken sub =>
    intro m ρ hhyps
    cases hyps with
    | nil => simp [checkDeriv] at hchk
    | cons h0 rest =>
      simp only [checkDeriv, Bool.and_eq_true] at hchk
      exact checkDeriv_sound F rules hrules env rest goal sub hchk.2 m ρ
        (fun h hm => hhyps h (List.mem_cons_of_mem h0 hm))
  | .cut lem dL dM =>
    intro m ρ hhyps
    simp only [checkDeriv, Bool.and_eq_true] at hchk
    have hlem := checkDeriv_sound F rules hrules env hyps lem dL hchk.1.2 m ρ hhyps
    refine checkDeriv_sound F rules hrules env (lem :: hyps) goal dM hchk.2 m ρ ?_
    intro h hm
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact hlem
    · exact hhyps h hm'
  | .topIntro =>
    cases goal with
    | top =>
      intro m ρ _
      exact ⟨NodeWF.top, trivial⟩
    | _ => simp [checkDeriv] at hchk
  | .botElim dBot =>
    intro m ρ hhyps
    simp only [checkDeriv, Bool.and_eq_true] at hchk
    rcases checkDeriv_sound F rules hrules env hyps .bot dBot hchk.2 m ρ hhyps with ⟨hwf, hbot⟩
    cases hwf
    exact False.elim hbot
  | .notIntro dFalse =>
    cases goal with
    | not p =>
      intro m ρ hhyps
      simp only [checkDeriv, Bool.and_eq_true] at hchk
      have hwfP : FormWF sig active env p := (checkForm_eq_true_iff sig active env p).mp hchk.1
      refine ⟨NodeWF.not hwfP, ?_⟩
      intro hp
      have hbot := checkDeriv_sound F rules hrules env (p :: hyps) .bot dFalse hchk.2 m ρ (fun h hm => by
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact ⟨hwfP, hp⟩
        · exact hhyps h hm')
      rcases hbot with ⟨hwfb, hf⟩
      cases hwfb
      exact hf
    | _ => simp [checkDeriv] at hchk
  | .notElim p dNot dP =>
    intro m ρ hhyps
    simp only [checkDeriv, Bool.and_eq_true] at hchk
    rcases checkDeriv_sound F rules hrules env hyps (.not p) dNot hchk.1.2 m ρ hhyps with ⟨hwfNot, hnot⟩
    rcases checkDeriv_sound F rules hrules env hyps p dP hchk.2 m ρ hhyps with ⟨hwfP, hp⟩
    cases hwfNot with
    | not hwfP' =>
      have hp' : denoteForm (F.toModel m).interp hwfP' ρ := by
        simpa [denoteForm, denoteNode_proof_irrel (F.toModel m).interp hwfP hwfP' ρ] using hp
      exact False.elim (hnot hp')
  | .andIntro dL dR =>
    cases goal with
    | and l r =>
      intro m ρ hhyps
      simp only [checkDeriv, Bool.and_eq_true] at hchk
      rcases checkDeriv_sound F rules hrules env hyps l dL hchk.1 m ρ hhyps with ⟨hwfL, hL⟩
      rcases checkDeriv_sound F rules hrules env hyps r dR hchk.2 m ρ hhyps with ⟨hwfR, hR⟩
      exact ⟨NodeWF.and hwfL hwfR, ⟨hL, hR⟩⟩
    | _ => simp [checkDeriv] at hchk
  | .andElimL r dAnd =>
    intro m ρ hhyps
    simp only [checkDeriv] at hchk
    rcases checkDeriv_sound F rules hrules env hyps (.and goal r) dAnd hchk m ρ hhyps with ⟨hwfA, hA⟩
    cases hwfA with
    | and hwfL _ => exact ⟨hwfL, hA.1⟩
  | .andElimR l dAnd =>
    intro m ρ hhyps
    simp only [checkDeriv] at hchk
    rcases checkDeriv_sound F rules hrules env hyps (.and l goal) dAnd hchk m ρ hhyps with ⟨hwfA, hA⟩
    cases hwfA with
    | and _ hwfR => exact ⟨hwfR, hA.2⟩
  | .orIntroL dL =>
    cases goal with
    | or l r =>
      intro m ρ hhyps
      simp only [checkDeriv, Bool.and_eq_true] at hchk
      have hwfR : FormWF sig active env r := (checkForm_eq_true_iff sig active env r).mp hchk.1
      rcases checkDeriv_sound F rules hrules env hyps l dL hchk.2 m ρ hhyps with ⟨hwfL, hL⟩
      exact ⟨NodeWF.or hwfL hwfR, Or.inl hL⟩
    | _ => simp [checkDeriv] at hchk
  | .orIntroR dR =>
    cases goal with
    | or l r =>
      intro m ρ hhyps
      simp only [checkDeriv, Bool.and_eq_true] at hchk
      have hwfL : FormWF sig active env l := (checkForm_eq_true_iff sig active env l).mp hchk.1
      rcases checkDeriv_sound F rules hrules env hyps r dR hchk.2 m ρ hhyps with ⟨hwfR, hR⟩
      exact ⟨NodeWF.or hwfL hwfR, Or.inr hR⟩
    | _ => simp [checkDeriv] at hchk
  | .orElim l r dOr dL dR =>
    intro m ρ hhyps
    simp only [checkDeriv, Bool.and_eq_true] at hchk
    rcases checkDeriv_sound F rules hrules env hyps (.or l r) dOr hchk.1.1 m ρ hhyps with ⟨hwfO, hO⟩
    cases hwfO with
    | or hwfL hwfR =>
      rcases hO with hL | hR
      · refine checkDeriv_sound F rules hrules env (l :: hyps) goal dL hchk.1.2 m ρ ?_
        intro h hm
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact ⟨hwfL, hL⟩
        · exact hhyps h hm'
      · refine checkDeriv_sound F rules hrules env (r :: hyps) goal dR hchk.2 m ρ ?_
        intro h hm
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact ⟨hwfR, hR⟩
        · exact hhyps h hm'
  | .impIntro dBody =>
    cases goal with
    | imp p q =>
      intro m ρ hhyps
      simp only [checkDeriv, Bool.and_eq_true] at hchk
      have hwfP : FormWF sig active env p := (checkForm_eq_true_iff sig active env p).mp hchk.1.1
      have hwfQ : FormWF sig active env q := (checkForm_eq_true_iff sig active env q).mp hchk.1.2
      refine ⟨NodeWF.imp hwfP hwfQ, ?_⟩
      intro hp
      rcases checkDeriv_sound F rules hrules env (p :: hyps) q dBody hchk.2 m ρ (fun h hm => by
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact ⟨hwfP, hp⟩
        · exact hhyps h hm') with ⟨hwfQ', hq⟩
      simpa [denoteForm, denoteNode_proof_irrel (F.toModel m).interp hwfQ' hwfQ ρ] using hq
    | _ => simp [checkDeriv] at hchk
  | .impElim p dImp dP =>
    intro m ρ hhyps
    simp only [checkDeriv, Bool.and_eq_true] at hchk
    rcases checkDeriv_sound F rules hrules env hyps (.imp p goal) dImp hchk.1 m ρ hhyps with ⟨hwfI, hI⟩
    rcases checkDeriv_sound F rules hrules env hyps p dP hchk.2 m ρ hhyps with ⟨hwfP, hP⟩
    cases hwfI with
    | imp hwfP' hwfG =>
      have hP' : denoteForm (F.toModel m).interp hwfP' ρ := by
        simpa [denoteForm, denoteNode_proof_irrel (F.toModel m).interp hwfP hwfP' ρ] using hP
      exact ⟨hwfG, hI hP'⟩
  | .iffIntro dLR dRL =>
    cases goal with
    | iff p q =>
      intro m ρ hhyps
      simp only [checkDeriv, Bool.and_eq_true] at hchk
      have hwfP := (checkForm_eq_true_iff sig active env p).mp hchk.1.1.1
      have hwfQ := (checkForm_eq_true_iff sig active env q).mp hchk.1.1.2
      refine ⟨NodeWF.iff hwfP hwfQ, ⟨?_, ?_⟩⟩
      · intro hp
        rcases checkDeriv_sound F rules hrules env (p :: hyps) q dLR hchk.1.2 m ρ (fun h hm => by
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact ⟨hwfP, hp⟩
          · exact hhyps h hm') with ⟨hwfQ', hq⟩
        simpa [denoteForm, denoteNode_proof_irrel (F.toModel m).interp hwfQ' hwfQ ρ] using hq
      · intro hq
        rcases checkDeriv_sound F rules hrules env (q :: hyps) p dRL hchk.2 m ρ (fun h hm => by
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact ⟨hwfQ, hq⟩
          · exact hhyps h hm') with ⟨hwfP', hp⟩
        simpa [denoteForm, denoteNode_proof_irrel (F.toModel m).interp hwfP' hwfP ρ] using hp
    | _ => simp [checkDeriv] at hchk
  | .iffElimL p dIff dP =>
    intro m ρ hhyps
    simp only [checkDeriv, Bool.and_eq_true] at hchk
    rcases checkDeriv_sound F rules hrules env hyps (.iff p goal) dIff hchk.1 m ρ hhyps with ⟨hwfI, hI⟩
    rcases checkDeriv_sound F rules hrules env hyps p dP hchk.2 m ρ hhyps with ⟨hwfP, hP⟩
    cases hwfI with
    | iff hwfP' hwfG =>
      have hP' : denoteForm (F.toModel m).interp hwfP' ρ := by
        simpa [denoteForm, denoteNode_proof_irrel (F.toModel m).interp hwfP hwfP' ρ] using hP
      exact ⟨hwfG, hI.mp hP'⟩
  | .iffElimR q dIff dQ =>
    intro m ρ hhyps
    simp only [checkDeriv, Bool.and_eq_true] at hchk
    rcases checkDeriv_sound F rules hrules env hyps (.iff goal q) dIff hchk.1 m ρ hhyps with ⟨hwfI, hI⟩
    rcases checkDeriv_sound F rules hrules env hyps q dQ hchk.2 m ρ hhyps with ⟨hwfQ, hQ⟩
    cases hwfI with
    | iff hwfG hwfQ' =>
      have hQ' : denoteForm (F.toModel m).interp hwfQ' ρ := by
        simpa [denoteForm, denoteNode_proof_irrel (F.toModel m).interp hwfQ hwfQ' ρ] using hQ
      exact ⟨hwfG, hI.mpr hQ'⟩
  | .byContra dFalse =>
    intro m ρ hhyps
    simp only [checkDeriv, Bool.and_eq_true] at hchk
    have hwfG := (checkForm_eq_true_iff sig active env goal).mp hchk.1
    refine ⟨hwfG, ?_⟩
    by_contra hng
    have hbot := checkDeriv_sound F rules hrules env (.not goal :: hyps) .bot dFalse hchk.2 m ρ (fun h hm => by
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact ⟨NodeWF.not hwfG, hng⟩
      · exact hhyps h hm')
    rcases hbot with ⟨hwfb, hf⟩
    cases hwfb
    exact hf
  | .eqRefl =>
    cases goal with
    | eq τ l r =>
      intro m ρ _
      simp only [checkDeriv, Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem] at hchk
      rcases hchk with ⟨⟨rfl, heq⟩, hl⟩
      have hwfL : HasType sig active env l τ := (checkNode_eq_true_iff sig active env (.term τ) l).mp hl
      exact ⟨NodeWF.eq heq hwfL hwfL, rfl⟩
    | _ => simp [checkDeriv] at hchk
  | .eqSymm dEq =>
    cases goal with
    | eq τ l r =>
      intro m ρ hhyps
      simp only [checkDeriv] at hchk
      rcases checkDeriv_sound F rules hrules env hyps (.eq τ r l) dEq hchk m ρ hhyps with ⟨hwfE, hE⟩
      cases hwfE with
      | eq heq hr hl => exact ⟨NodeWF.eq heq hl hr, hE.symm⟩
    | _ => simp [checkDeriv] at hchk
  | .eqTrans mid d1 d2 =>
    cases goal with
    | eq τ l r =>
      intro m ρ hhyps
      simp only [checkDeriv, Bool.and_eq_true] at hchk
      rcases checkDeriv_sound F rules hrules env hyps (.eq τ l mid) d1 hchk.1 m ρ hhyps with ⟨hwf1, h1⟩
      rcases checkDeriv_sound F rules hrules env hyps (.eq τ mid r) d2 hchk.2 m ρ hhyps with ⟨hwf2, h2⟩
      cases hwf1 with
      | eq heq hl hm1 =>
        cases hwf2 with
        | eq _ hm2 hr =>
          have hmEq : denoteNode (F.toModel m).interp hm1 ρ = denoteNode (F.toModel m).interp hm2 ρ :=
            denoteNode_proof_irrel (F.toModel m).interp hm1 hm2 ρ
          exact ⟨NodeWF.eq heq hl hr, h1.trans (hmEq.trans h2)⟩
    | _ => simp [checkDeriv] at hchk
  | .allIntro dBody =>
    cases goal with
    | all τ body =>
      intro m ρ hhyps
      simp only [checkDeriv, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hchk
      have hwfB : FormWF sig active (τ :: env) body :=
        (checkForm_eq_true_iff sig active (τ :: env) body).mp hchk.1.2
      refine ⟨NodeWF.all hchk.1.1 hwfB, ?_⟩
      intro x
      rcases checkDeriv_sound F rules hrules (τ :: env) (hyps.map RawNode.shift1) body dBody hchk.2 m (x, ρ)
        (fun h hm => by
          simp only [List.mem_map] at hm
          rcases hm with ⟨h0, hh0, rfl⟩
          rcases hhyps h0 hh0 with ⟨hwf0, hd0⟩
          refine ⟨hwf0.shift1, ?_⟩
          have hsh := denoteNode_shift1 (F.toModel m).interp hwf0 x ρ
          simpa [denoteForm, hsh] using hd0) with ⟨hwfB', hB⟩
      simpa [denoteForm, denoteNode_proof_irrel (F.toModel m).interp hwfB' hwfB (x, ρ)] using hB
    | _ => simp [checkDeriv] at hchk
  | .allElim τ body term dAll =>
    intro m ρ hhyps
    simp only [checkDeriv, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨rfl, hterm⟩, hall⟩
    have hwfT : HasType sig active env term τ := (checkNode_eq_true_iff sig active env (.term τ) term).mp hterm
    rcases checkDeriv_sound F rules hrules env hyps (.all τ body) dAll hall m ρ hhyps with ⟨hwfAll, hA⟩
    cases hwfAll with
    | all _ hwfBody =>
      refine ⟨hwfBody.subst0 hwfT, ?_⟩
      have hsub := denoteNode_subst0 (F.toModel m).interp hwfT hwfBody ρ
      have hinst := hA (denoteNode (F.toModel m).interp hwfT ρ)
      simpa [denoteForm, hsub] using hinst
  | .exIntro term dBody =>
    cases goal with
    | ex τ body =>
      intro m ρ hhyps
      simp only [checkDeriv, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨⟨hq, hterm⟩, hbody⟩, hsub⟩
      have hwfT : HasType sig active env term τ := (checkNode_eq_true_iff sig active env (.term τ) term).mp hterm
      have hwfB : FormWF sig active (τ :: env) body := (checkForm_eq_true_iff sig active (τ :: env) body).mp hbody
      rcases checkDeriv_sound F rules hrules env hyps (body.subst0 term) dBody hsub m ρ hhyps with ⟨hwfS, hS⟩
      refine ⟨NodeWF.ex hq hwfB, denoteNode (F.toModel m).interp hwfT ρ, ?_⟩
      have hsubEq := denoteNode_subst0 (F.toModel m).interp hwfT hwfB ρ
      have hS' : denoteForm (F.toModel m).interp (hwfB.subst0 hwfT) ρ := by
        simpa [denoteForm, denoteNode_proof_irrel (F.toModel m).interp hwfS (hwfB.subst0 hwfT) ρ] using hS
      simpa [denoteForm, hsubEq] using hS'
    | _ => simp [checkDeriv] at hchk
  | .exElim τ body dEx dCont =>
    intro m ρ hhyps
    simp only [checkDeriv, Bool.and_eq_true] at hchk
    have hwfG := (checkForm_eq_true_iff sig active env goal).mp hchk.1.1
    rcases checkDeriv_sound F rules hrules env hyps (.ex τ body) dEx hchk.1.2 m ρ hhyps with ⟨hwfEx, x, hx⟩
    cases hwfEx with
    | ex _ hwfBody =>
      have hcont := checkDeriv_sound F rules hrules (τ :: env) (body :: hyps.map RawNode.shift1)
        goal.shift1 dCont hchk.2 m (x, ρ) (fun h hm => by
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact ⟨hwfBody, hx⟩
          · simp only [List.mem_map] at hm'
            rcases hm' with ⟨h0, hh0, rfl⟩
            rcases hhyps h0 hh0 with ⟨hwf0, hd0⟩
            refine ⟨hwf0.shift1, ?_⟩
            have hsh := denoteNode_shift1 (F.toModel m).interp hwf0 x ρ
            simpa [denoteForm, hsh] using hd0)
      rcases hcont with ⟨hwfGs, hGs⟩
      refine ⟨hwfG, ?_⟩
      have hsh := denoteNode_shift1 (F.toModel m).interp hwfG x ρ
      have hGs' : denoteForm (F.toModel m).interp hwfG.shift1 (x, ρ) := by
        simpa [denoteForm, denoteNode_proof_irrel (F.toModel m).interp hwfGs hwfG.shift1 (x, ρ)] using hGs
      simpa [denoteForm, hsh] using hGs'
  | .allToEx dAll =>
    cases goal with
    | ex τ body =>
      intro m ρ hhyps
      simp only [checkDeriv, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hchk
      rcases checkDeriv_sound F rules hrules env hyps (.all τ body) dAll hchk.2 m ρ hhyps with ⟨hwfAll, hA⟩
      cases hwfAll with
      | all hq hwfBody =>
        have hne : Nonempty (τ.denote (F.toModel m).interp.toInterpretedSig) :=
          (F.toModel m).nonemptyInst τ hchk.1
        rcases hne with ⟨x⟩
        exact ⟨NodeWF.ex hq hwfBody, x, hA x⟩
    | _ => simp [checkDeriv] at hchk
  | .ruleApp ruleIdx subDerivs =>
    intro m ρ hhyps
    simp only [checkDeriv] at hchk
    cases hget : rules[ruleIdx]? with
    | none => simp [hget] at hchk
    | some r =>
      simp only [hget, Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨⟨⟨rfl, rfl⟩, hreq⟩, _⟩, hlist⟩
      have hrSound : RuleSound F r := hrules r (List.mem_of_getElem? hget)
      have hreq' : ∀ s ∈ r.reqStructs, s ∈ active := (structsSatisfied_eq_true_iff _ _).mp hreq
      refine hrSound hreq' m ρ ?_
      refine checkDerivList_sound F rules r.envTys hyps m ρ hhyps r.premises subDerivs ?_ hlist
      intro dSub hdSub goal' hchk'
      have _ : sizeOf dSub < sizeOf (Deriv.ruleApp ruleIdx subDerivs) := by
        have h1 := List.sizeOf_lt_of_mem hdSub
        simp only [Deriv.ruleApp.sizeOf_spec]
        omega
      exact checkDeriv_sound F rules hrules r.envTys hyps goal' dSub hchk'
termination_by sizeOf d

end OpenTheory.Generative
