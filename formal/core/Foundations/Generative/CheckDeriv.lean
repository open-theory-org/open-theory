import Foundations.Generative.Subst

/-! # Purely syntactic computable proof checker (`checkDeriv`) for reflective certification

Operates exclusively on `Nat`/`Fin`-indexed `Sig`, `RawNode`, and `RuleSpec` with ZERO `String`
comparisons in the hot path and ZERO dependence on `noncomputable Interp` (`LT-14`, `ML-8`).
Covers the complete Tier-1 classical many-sorted calculus over possibly-empty domains (explicit
`Nonempty` guards!) plus registered Tier-2 mathematical rules (`ruleApp`), verified by direct
kernel reduction (`Eq.refl true`) via `CertifyGraph.lean` and backed by `checkDeriv_sound`.
-/

namespace OpenTheory.Generative

/-- Syntactic specification of a registered Tier-2 mathematical rule `(reqStructs, env, premises ⊢ concl)`. -/
structure RuleSpec (nSorts : Nat) where
  reqStructs : List (StructDecl nSorts)
  envTys : List (Ty nSorts)
  premises : List (RawNode nSorts)
  concl : RawNode nSorts
  deriving DecidableEq, Repr

/-- Explicit derivation trees for the complete Tier-1 classical many-sorted calculus + Tier-2 rules. -/
inductive Deriv (nSorts : Nat) where
  | hyp (idx : Nat)
  | weaken (sub : Deriv nSorts)
  | cut (lemmaForm : RawNode nSorts) (dLemma dMain : Deriv nSorts)
  | topIntro
  | botElim (dBot : Deriv nSorts)
  | notIntro (dFalse : Deriv nSorts)
  | notElim (p : RawNode nSorts) (dNot dP : Deriv nSorts)
  | andIntro (dL dR : Deriv nSorts)
  | andElimL (r : RawNode nSorts) (dAnd : Deriv nSorts)
  | andElimR (l : RawNode nSorts) (dAnd : Deriv nSorts)
  | orIntroL (dL : Deriv nSorts)
  | orIntroR (dR : Deriv nSorts)
  | orElim (l r : RawNode nSorts) (dOr dL dR : Deriv nSorts)
  | impIntro (dBody : Deriv nSorts)
  | impElim (p : RawNode nSorts) (dImp dP : Deriv nSorts)
  | iffIntro (dLR dRL : Deriv nSorts)
  | iffElimL (p : RawNode nSorts) (dIff dP : Deriv nSorts)
  | iffElimR (q : RawNode nSorts) (dIff dQ : Deriv nSorts)
  | byContra (dFalse : Deriv nSorts)
  | eqRefl
  | eqSymm (dEq : Deriv nSorts)
  | eqTrans (mid : RawNode nSorts) (d1 d2 : Deriv nSorts)
  | allIntro (dBody : Deriv nSorts)
  | allElim (τ : Ty nSorts) (body term : RawNode nSorts) (dAll : Deriv nSorts)
  | exIntro (term : RawNode nSorts) (dBody : Deriv nSorts)
  | exElim (τ : Ty nSorts) (body : RawNode nSorts) (dEx dCont : Deriv nSorts)
  | allToEx (dAll : Deriv nSorts)
  | ruleApp (ruleIdx : Nat) (subDerivs : List (Deriv nSorts))
  deriving Repr

/-- Purely syntactic computable checker for `Deriv` (zero `noncomputable`, zero `String` checks).
For `allToEx` (`∀ x : τ, P x ⊢ ∃ x : τ, P x`), requires `StructDecl.mk .nonempty [τ] ∈ active`
to remain sound over possibly-empty domains (`ML-7`). -/
def checkDeriv (sig : Sig) (active : List (StructDecl sig.nSorts))
    (rules : List (RuleSpec sig.nSorts)) :
    List (Ty sig.nSorts) → List (RawNode sig.nSorts) → RawNode sig.nSorts →
    Deriv sig.nSorts → Bool
  | env, hyps, goal, .hyp idx =>
      match hyps[idx]? with
      | some h => decide (h = goal) && checkForm sig active env goal
      | none => false
  | env, hyps, goal, .weaken sub =>
      match hyps with
      | _ :: rest => checkForm sig active env goal && checkDeriv sig active rules env rest goal sub
      | [] => false
  | env, hyps, goal, .cut lem dL dM =>
      checkForm sig active env lem &&
      checkDeriv sig active rules env hyps lem dL &&
      checkDeriv sig active rules env (lem :: hyps) goal dM
  | _, _, .top, .topIntro => true
  | env, hyps, goal, .botElim dBot =>
      checkForm sig active env goal && checkDeriv sig active rules env hyps .bot dBot
  | env, hyps, .not p, .notIntro dFalse =>
      checkForm sig active env p && checkDeriv sig active rules env (p :: hyps) .bot dFalse
  | env, hyps, goal, .notElim p dNot dP =>
      checkForm sig active env goal &&
      checkDeriv sig active rules env hyps (.not p) dNot &&
      checkDeriv sig active rules env hyps p dP
  | env, hyps, .and l r, .andIntro dL dR =>
      checkDeriv sig active rules env hyps l dL && checkDeriv sig active rules env hyps r dR
  | env, hyps, l, .andElimL r dAnd =>
      checkDeriv sig active rules env hyps (.and l r) dAnd
  | env, hyps, r, .andElimR l dAnd =>
      checkDeriv sig active rules env hyps (.and l r) dAnd
  | env, hyps, .or l r, .orIntroL dL =>
      checkForm sig active env r && checkDeriv sig active rules env hyps l dL
  | env, hyps, .or l r, .orIntroR dR =>
      checkForm sig active env l && checkDeriv sig active rules env hyps r dR
  | env, hyps, goal, .orElim l r dOr dL dR =>
      checkDeriv sig active rules env hyps (.or l r) dOr &&
      checkDeriv sig active rules env (l :: hyps) goal dL &&
      checkDeriv sig active rules env (r :: hyps) goal dR
  | env, hyps, .imp p q, .impIntro dBody =>
      checkForm sig active env p && checkForm sig active env q &&
      checkDeriv sig active rules env (p :: hyps) q dBody
  | env, hyps, goal, .impElim p dImp dP =>
      checkDeriv sig active rules env hyps (.imp p goal) dImp &&
      checkDeriv sig active rules env hyps p dP
  | env, hyps, .iff p q, .iffIntro dLR dRL =>
      checkForm sig active env p && checkForm sig active env q &&
      checkDeriv sig active rules env (p :: hyps) q dLR &&
      checkDeriv sig active rules env (q :: hyps) p dRL
  | env, hyps, goal, .iffElimL p dIff dP =>
      checkDeriv sig active rules env hyps (.iff p goal) dIff &&
      checkDeriv sig active rules env hyps p dP
  | env, hyps, goal, .iffElimR q dIff dQ =>
      checkDeriv sig active rules env hyps (.iff goal q) dIff &&
      checkDeriv sig active rules env hyps q dQ
  | env, hyps, goal, .byContra dFalse =>
      checkForm sig active env goal &&
      checkDeriv sig active rules env (.not goal :: hyps) .bot dFalse
  | env, _, .eq τ l r, .eqRefl =>
      decide (l = r) && sig.eqTys.contains τ && checkTerm sig active env l τ
  | env, hyps, .eq τ l r, .eqSymm dEq =>
      checkDeriv sig active rules env hyps (.eq τ r l) dEq
  | env, hyps, .eq τ l r, .eqTrans mid d1 d2 =>
      checkDeriv sig active rules env hyps (.eq τ l mid) d1 &&
      checkDeriv sig active rules env hyps (.eq τ mid r) d2
  | env, hyps, .all τ body, .allIntro dBody =>
      sig.quantTys.contains τ &&
      checkForm sig active (τ :: env) body &&
      checkDeriv sig active rules (τ :: env) (hyps.map RawNode.shift1) body dBody
  | env, hyps, goal, .allElim τ body term dAll =>
      decide (body.subst0 term = goal) &&
      checkTerm sig active env term τ &&
      checkDeriv sig active rules env hyps (.all τ body) dAll
  | env, hyps, .ex τ body, .exIntro term dBody =>
      sig.quantTys.contains τ &&
      checkTerm sig active env term τ &&
      checkForm sig active (τ :: env) body &&
      checkDeriv sig active rules env hyps (body.subst0 term) dBody
  | env, hyps, goal, .exElim τ body dEx dCont =>
      checkForm sig active env goal &&
      checkDeriv sig active rules env hyps (.ex τ body) dEx &&
      checkDeriv sig active rules (τ :: env) (body :: hyps.map RawNode.shift1) goal.shift1 dCont
  | env, hyps, .ex τ body, .allToEx dAll =>
      active.contains { kind := .nonempty, targetSorts := [τ] } &&
      checkDeriv sig active rules env hyps (.all τ body) dAll
  | env, hyps, goal, .ruleApp ruleIdx subDerivs =>
      match rules[ruleIdx]? with
      | none => false
      | some r =>
          decide (r.envTys = env) &&
          decide (r.concl = goal) &&
          structsSatisfied r.reqStructs active &&
          decide (r.premises.length = subDerivs.length) &&
          checkDerivList sig active rules env hyps r.premises subDerivs
  | _, _, _, _ => false
where
  checkDerivList (sig : Sig) (active : List (StructDecl sig.nSorts))
      (rules : List (RuleSpec sig.nSorts)) (env : List (Ty sig.nSorts))
      (hyps : List (RawNode sig.nSorts)) :
      List (RawNode sig.nSorts) → List (Deriv sig.nSorts) → Bool
    | [], [] => true
    | p :: ps, d :: ds =>
        checkDeriv sig active rules env hyps p d &&
        checkDerivList sig active rules env hyps ps ds
    | _, _ => false

/-- Check whether a derivation uses at least one Tier-2 mathematical rule (`ruleApp`), enabling
honest `tier1-logical` vs `tier2-substantive` leverage accounting (`DL-1`). -/
def Deriv.usesMathRule {nSorts : Nat} : Deriv nSorts → Bool
  | .ruleApp _ _ => true
  | .weaken d | .botElim d | .notIntro d | .andElimL _ d | .andElimR _ d
  | .orIntroL d | .orIntroR d | .impIntro d | .byContra d | .eqSymm d
  | .allIntro d | .allElim _ _ _ d | .exIntro _ d | .allToEx d => d.usesMathRule
  | .cut _ d1 d2 | .notElim _ d1 d2 | .andIntro d1 d2 | .impElim _ d1 d2
  | .iffIntro d1 d2 | .iffElimL _ d1 d2 | .iffElimR _ d1 d2 | .eqTrans _ d1 d2
  | .exElim _ _ d1 d2 => d1.usesMathRule || d2.usesMathRule
  | .orElim _ _ d1 d2 d3 => d1.usesMathRule || d2.usesMathRule || d3.usesMathRule
  | .hyp _ | .topIntro | .eqRefl => false

end OpenTheory.Generative
