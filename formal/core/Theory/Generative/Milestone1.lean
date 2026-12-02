import Theory.Generative.Rules
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-! # Milestone 1 Certified Demonstrations (`Theory/Generative/Milestone1.lean`)

Kernel-checked demonstrations of all Milestone 1 acceptance criteria (`SPEC.md §8`):
1. Reflective proof checking (`checkDeriv` + `Eq.refl true` + `checkDeriv_sound` + `m1Rules_sound`)
   for a shared canonical proposition chain:
   - `[formLipF, formLipG] ⊢ formLipGF` (`tier2-substantive`)
   - `[formLipGF] ⊢ formContGF` (`formLipGF` reused as assumption!)
   - `[formContGF] ⊢ formMeasGF` (crossing the `[BorelSpace]` join!)
   - `[formLipF, formLipG] ⊢ formMeasGF` (composed via `Deriv.cut`!)
   - `[formProbE1, formProbE2] ⊢ formProbUnion` and `[formCostF, formCostG] ⊢ formCostGF`
2. Hereditary non-vacuity (`AssumptionsWitnessed`, `SequentNonVacuous`) on a non-degenerate
   real Mathlib model `stdRealCarrier`.
3. Inconsistency (`AssumptionsInconsistent`) and vacuity-laundering prevention
   (`¬ SequentNonVacuous` on `∅ ⊢ (formLipF ∧ ¬ formLipF) → formContGF`).
4. Polymorphic countermodels (`SequentDisproved`) including `formContF ⊬ formLipF` (`x ↦ x^2`)
   and drop-premise countermodels certifying permanent `proved_subset_minimal = true` on
   `ruleLipComp`, `ruleProbUnion`, and `ruleCostComp`.
-/

namespace OpenTheory.Generative

open MeasureTheory
open scoped ENNReal NNReal

/-! ## 1. Reflective Derivations & Soundness Corollaries (`Eq.refl true` — zero `native_decide`!) -/

def derivLipComp : Deriv nSorts₀ :=
  .ruleApp 0 [.hyp 0, .hyp 1]

def derivLipContF : Deriv nSorts₀ :=
  .ruleApp 1 [.hyp 0]

def derivLipContGF : Deriv nSorts₀ :=
  .ruleApp 2 [.hyp 0]

def derivContComp : Deriv nSorts₀ :=
  .ruleApp 3 [.hyp 0, .hyp 1]

def derivContMeasF : Deriv nSorts₀ :=
  .ruleApp 4 [.hyp 0]

def derivContMeasGF : Deriv nSorts₀ :=
  .ruleApp 5 [.hyp 0]

def derivProbUnion : Deriv nSorts₀ :=
  .ruleApp 6 [.hyp 0, .hyp 1]

def derivCostComp : Deriv nSorts₀ :=
  .ruleApp 7 [.hyp 0, .hyp 1]

/-- Composed 3-step derivation chaining `formLipF, formLipG ⊢ formLipGF ⊢ formContGF ⊢ formMeasGF`
via `Deriv.cut`, demonstrating shared canonical proposition reuse across branches and `[BorelSpace]`. -/
def derivLipToMeasGF : Deriv nSorts₀ :=
  .cut formLipGF derivLipComp
    (.cut formContGF (.ruleApp 2 [.hyp 0])
      (.ruleApp 5 [.hyp 0]))

/-- Tier-1 derivation proving `[] ⊢ (formLipF ∧ ¬ formLipF) → formContGF` (antecedent-vacuous!). -/
def derivVacuousImp : Deriv nSorts₀ :=
  .impIntro (.notElim formLipF (.andElimR formLipF (.hyp 0)) (.andElimL (.not formLipF) (.hyp 0)))

/-- Tier-1 derivation proving `[.bot] ⊢ formContGF` (premise-vacuous!). -/
def derivVacuousBot : Deriv nSorts₀ :=
  .botElim (.hyp 0)

theorem check_derivLipComp :
    checkDeriv sig₀ ctxFull.activeStructs m1Rules ctxFull.freeTys
      [formLipF, formLipG] formLipGF derivLipComp = true := rfl

theorem check_derivLipContF :
    checkDeriv sig₀ ctxFull.activeStructs m1Rules ctxFull.freeTys
      [formLipF] formContF derivLipContF = true := rfl

theorem check_derivLipContGF :
    checkDeriv sig₀ ctxFull.activeStructs m1Rules ctxFull.freeTys
      [formLipGF] formContGF derivLipContGF = true := rfl

theorem check_derivContComp :
    checkDeriv sig₀ ctxFull.activeStructs m1Rules ctxFull.freeTys
      [formContF, formContG] formContGF derivContComp = true := rfl

theorem check_derivContMeasF :
    checkDeriv sig₀ ctxFull.activeStructs m1Rules ctxFull.freeTys
      [formContF] formMeasF derivContMeasF = true := rfl

theorem check_derivContMeasGF :
    checkDeriv sig₀ ctxFull.activeStructs m1Rules ctxFull.freeTys
      [formContGF] formMeasGF derivContMeasGF = true := rfl

theorem check_derivProbUnion :
    checkDeriv sig₀ ctxFull.activeStructs m1Rules ctxFull.freeTys
      [formProbE1, formProbE2] formProbUnion derivProbUnion = true := rfl

theorem check_derivCostComp :
    checkDeriv sig₀ ctxFull.activeStructs m1Rules ctxFull.freeTys
      [formCostF, formCostG] formCostGF derivCostComp = true := rfl

theorem check_derivLipToMeasGF :
    checkDeriv sig₀ ctxFull.activeStructs m1Rules ctxFull.freeTys
      [formLipF, formLipG] formMeasGF derivLipToMeasGF = true := rfl

theorem check_derivVacuousImp :
    checkDeriv sig₀ ctxFull.activeStructs m1Rules ctxFull.freeTys
      [] (.imp (.and formLipF (.not formLipF)) formContGF) derivVacuousImp = true := rfl

theorem check_derivVacuousBot :
    checkDeriv sig₀ ctxFull.activeStructs m1Rules ctxFull.freeTys
      [.bot] formContGF derivVacuousBot = true := rfl

theorem valid_lipComp :
    SequentValid fullModelFamily ctxFull.freeTys [formLipF, formLipG] formLipGF :=
  checkDeriv_sound fullModelFamily m1Rules m1Rules_sound _ _ _ _ check_derivLipComp

theorem valid_lipContF :
    SequentValid fullModelFamily ctxFull.freeTys [formLipF] formContF :=
  checkDeriv_sound fullModelFamily m1Rules m1Rules_sound _ _ _ _ check_derivLipContF

theorem valid_lipContGF :
    SequentValid fullModelFamily ctxFull.freeTys [formLipGF] formContGF :=
  checkDeriv_sound fullModelFamily m1Rules m1Rules_sound _ _ _ _ check_derivLipContGF

theorem valid_contComp :
    SequentValid fullModelFamily ctxFull.freeTys [formContF, formContG] formContGF :=
  checkDeriv_sound fullModelFamily m1Rules m1Rules_sound _ _ _ _ check_derivContComp

theorem valid_contMeasF :
    SequentValid fullModelFamily ctxFull.freeTys [formContF] formMeasF :=
  checkDeriv_sound fullModelFamily m1Rules m1Rules_sound _ _ _ _ check_derivContMeasF

theorem valid_contMeasGF :
    SequentValid fullModelFamily ctxFull.freeTys [formContGF] formMeasGF :=
  checkDeriv_sound fullModelFamily m1Rules m1Rules_sound _ _ _ _ check_derivContMeasGF

theorem valid_probUnion :
    SequentValid fullModelFamily ctxFull.freeTys [formProbE1, formProbE2] formProbUnion :=
  checkDeriv_sound fullModelFamily m1Rules m1Rules_sound _ _ _ _ check_derivProbUnion

theorem valid_costComp :
    SequentValid fullModelFamily ctxFull.freeTys [formCostF, formCostG] formCostGF :=
  checkDeriv_sound fullModelFamily m1Rules m1Rules_sound _ _ _ _ check_derivCostComp

theorem valid_lipToMeasGF :
    SequentValid fullModelFamily ctxFull.freeTys [formLipF, formLipG] formMeasGF :=
  checkDeriv_sound fullModelFamily m1Rules m1Rules_sound _ _ _ _ check_derivLipToMeasGF

theorem valid_vacuousImp :
    SequentValid fullModelFamily ctxFull.freeTys [] (.imp (.and formLipF (.not formLipF)) formContGF) :=
  checkDeriv_sound fullModelFamily m1Rules m1Rules_sound _ _ _ _ check_derivVacuousImp

theorem valid_vacuousBot :
    SequentValid fullModelFamily ctxFull.freeTys [.bot] formContGF :=
  checkDeriv_sound fullModelFamily m1Rules m1Rules_sound _ _ _ _ check_derivVacuousBot

/-! ## 2. Non-Degenerate Real Witness Model (`stdRealCarrier`) & Hereditary Non-Vacuity -/

/-- Non-degenerate real Mathlib model for `ctxFull`: `X = Y = Z = ℝ`, standard metric and Borel
spaces, probability measure `Measure.dirac (0 : ℝ)`, and nontrivial subadditive cost `(1, 1, 2)`. -/
noncomputable abbrev stdRealCarrier : FullCarrier where
  X := ℝ
  Y := ℝ
  Z := ℝ
  instMetricX := inferInstance
  instMetricY := inferInstance
  instMetricZ := inferInstance
  instMeasX := inferInstance
  instMeasY := inferInstance
  instMeasZ := inferInstance
  instBorelX := inferInstance
  instBorelY := inferInstance
  instBorelZ := inferInstance
  μ := Measure.dirac (0 : ℝ)
  instProb := inferInstance
  cost :=
    { costXY := fun _ => 1
      costYZ := fun _ => 1
      costXZ := fun _ => 2
      subadd := fun _ _ => Nat.le_refl 2 }

/-- Canonical non-degenerate witness assignment on `stdRealCarrier`: `f = id`, `g = id`,
`x = 0`, `L₁ = 1`, `L₂ = 1`, `B₁ = 1`, `B₂ = 1`, `δ₁ = 1`, `δ₂ = 1`, `E₁ = ∅`, `E₂ = ∅`. -/
noncomputable def stdWitnessEnv : Env (fullInterp stdRealCarrier).toInterpretedSig ctxFull.freeTys :=
  mkEnvFull stdRealCarrier id id (0 : ℝ) 1 1 1 1 1 1 ∅ ∅

theorem witness_empty :
    AssumptionsWitnessed fullModelFamily ctxFull.freeTys [] :=
  ⟨stdRealCarrier, stdWitnessEnv, fun _ h => by cases h⟩

theorem witness_lipF_lipG :
    AssumptionsWitnessed fullModelFamily ctxFull.freeTys [formLipF, formLipG] := by
  refine ⟨stdRealCarrier, stdWitnessEnv, ?_⟩
  intro h hm
  cases hm with
  | head => exact (denote_formLipF stdRealCarrier id id 0 1 1 1 1 1 1 ∅ ∅).mpr LipschitzWith.id
  | tail _ hm =>
    cases hm with
    | head => exact (denote_formLipG stdRealCarrier id id 0 1 1 1 1 1 1 ∅ ∅).mpr LipschitzWith.id
    | tail _ hm => cases hm

theorem witness_lipF :
    AssumptionsWitnessed fullModelFamily ctxFull.freeTys [formLipF] := by
  rcases witness_lipF_lipG with ⟨m, ρ, h⟩
  exact ⟨m, ρ, fun φ hφ => by
    cases hφ with
    | head => exact h formLipF (List.Mem.head _)
    | tail _ hφ => cases hφ⟩

theorem witness_lipGF :
    AssumptionsWitnessed fullModelFamily ctxFull.freeTys [formLipGF] := by
  refine ⟨stdRealCarrier, stdWitnessEnv, ?_⟩
  intro h hm
  cases hm with
  | head =>
    refine (denote_formLipGF stdRealCarrier id id 0 1 1 1 1 1 1 ∅ ∅).mpr ?_
    simpa using (LipschitzWith.id (α := ℝ)).comp (LipschitzWith.id (α := ℝ))
  | tail _ hm => cases hm

theorem witness_contF_contG :
    AssumptionsWitnessed fullModelFamily ctxFull.freeTys [formContF, formContG] := by
  refine ⟨stdRealCarrier, stdWitnessEnv, ?_⟩
  intro h hm
  cases hm with
  | head => exact (denote_formContF stdRealCarrier id id 0 1 1 1 1 1 1 ∅ ∅).mpr continuous_id
  | tail _ hm =>
    cases hm with
    | head => exact (denote_formContG stdRealCarrier id id 0 1 1 1 1 1 1 ∅ ∅).mpr continuous_id
    | tail _ hm => cases hm

theorem witness_contF :
    AssumptionsWitnessed fullModelFamily ctxFull.freeTys [formContF] := by
  rcases witness_contF_contG with ⟨m, ρ, h⟩
  exact ⟨m, ρ, fun φ hφ => by
    cases hφ with
    | head => exact h formContF (List.Mem.head _)
    | tail _ hφ => cases hφ⟩

theorem witness_measF :
    AssumptionsWitnessed fullModelFamily ctxFull.freeTys [formMeasF] :=
  AssumptionsWitnessed.of_valid witness_contF valid_contMeasF

theorem witness_contGF :
    AssumptionsWitnessed fullModelFamily ctxFull.freeTys [formContGF] := by
  refine ⟨stdRealCarrier, stdWitnessEnv, ?_⟩
  intro h hm
  cases hm with
  | head => exact (denote_formContGF stdRealCarrier id id 0 1 1 1 1 1 1 ∅ ∅).mpr continuous_id
  | tail _ hm => cases hm

theorem witness_probE1_probE2 :
    AssumptionsWitnessed fullModelFamily ctxFull.freeTys [formProbE1, formProbE2] := by
  refine ⟨stdRealCarrier, stdWitnessEnv, ?_⟩
  intro h hm
  cases hm with
  | head => exact (denote_formProbE1 stdRealCarrier id id 0 1 1 1 1 1 1 ∅ ∅).mpr (by simp)
  | tail _ hm =>
    cases hm with
    | head => exact (denote_formProbE2 stdRealCarrier id id 0 1 1 1 1 1 1 ∅ ∅).mpr (by simp)
    | tail _ hm => cases hm

theorem witness_costF_costG :
    AssumptionsWitnessed fullModelFamily ctxFull.freeTys [formCostF, formCostG] := by
  refine ⟨stdRealCarrier, stdWitnessEnv, ?_⟩
  intro h hm
  cases hm with
  | head => exact (denote_formCostF stdRealCarrier id id 0 1 1 1 1 1 1 ∅ ∅).mpr (Nat.le_refl 1)
  | tail _ hm =>
    cases hm with
    | head => exact (denote_formCostG stdRealCarrier id id 0 1 1 1 1 1 1 ∅ ∅).mpr (Nat.le_refl 1)
    | tail _ hm => cases hm

theorem nonVacuous_lipComp :
    SequentNonVacuous fullModelFamily ctxFull.freeTys [formLipF, formLipG] formLipGF := by
  intro br hbr
  simp only [formLipGF, RawNode.unpackShifted, List.mem_singleton] at hbr
  subst hbr
  exact witness_lipF_lipG

theorem nonVacuous_lipContF :
    SequentNonVacuous fullModelFamily ctxFull.freeTys [formLipF] formContF := by
  intro br hbr
  simp only [formContF, RawNode.unpackShifted, List.mem_singleton] at hbr
  subst hbr
  exact witness_lipF

theorem nonVacuous_lipContGF :
    SequentNonVacuous fullModelFamily ctxFull.freeTys [formLipGF] formContGF := by
  intro br hbr
  simp only [formContGF, RawNode.unpackShifted, List.mem_singleton] at hbr
  subst hbr
  exact witness_lipGF

theorem nonVacuous_contComp :
    SequentNonVacuous fullModelFamily ctxFull.freeTys [formContF, formContG] formContGF := by
  intro br hbr
  simp only [formContGF, RawNode.unpackShifted, List.mem_singleton] at hbr
  subst hbr
  exact witness_contF_contG

theorem nonVacuous_contMeasF :
    SequentNonVacuous fullModelFamily ctxFull.freeTys [formContF] formMeasF := by
  intro br hbr
  simp only [formMeasF, RawNode.unpackShifted, List.mem_singleton] at hbr
  subst hbr
  exact witness_contF

theorem nonVacuous_contMeasGF :
    SequentNonVacuous fullModelFamily ctxFull.freeTys [formContGF] formMeasGF := by
  intro br hbr
  simp only [formMeasGF, RawNode.unpackShifted, List.mem_singleton] at hbr
  subst hbr
  exact witness_contGF

theorem nonVacuous_lipToMeasGF :
    SequentNonVacuous fullModelFamily ctxFull.freeTys [formLipF, formLipG] formMeasGF := by
  intro br hbr
  simp only [formMeasGF, RawNode.unpackShifted, List.mem_singleton] at hbr
  subst hbr
  exact witness_lipF_lipG

theorem nonVacuous_probUnion :
    SequentNonVacuous fullModelFamily ctxFull.freeTys [formProbE1, formProbE2] formProbUnion := by
  intro br hbr
  simp only [formProbUnion, RawNode.unpackShifted, List.mem_singleton] at hbr
  subst hbr
  exact witness_probE1_probE2

theorem nonVacuous_costComp :
    SequentNonVacuous fullModelFamily ctxFull.freeTys [formCostF, formCostG] formCostGF := by
  intro br hbr
  simp only [formCostGF, RawNode.unpackShifted, List.mem_singleton] at hbr
  subst hbr
  exact witness_costF_costG

/-! ## 3. Formal Inconsistency & Vacuity-Laundering Prevention (`ML-2`) -/

private theorem wf_singleton {φ : RawNode sig₀.nSorts}
    (hφ : FormWF sig₀ ctxFull.activeStructs ctxFull.freeTys φ) :
    ∀ h ∈ [φ], FormWF sig₀ ctxFull.activeStructs ctxFull.freeTys h := by
  intro h hm
  cases hm with
  | head => exact hφ
  | tail _ hm => cases hm

theorem inconsistent_bot :
    AssumptionsInconsistent fullModelFamily ctxFull.freeTys [.bot] := by
  refine ⟨wf_singleton NodeWF.bot, ?_⟩
  intro c ρ hhyps
  rcases hhyps .bot (List.Mem.head _) with ⟨hwf, hbot⟩
  cases hwf
  exact hbot

theorem inconsistent_lip_contra :
    AssumptionsInconsistent fullModelFamily ctxFull.freeTys [formLipF, .not formLipF] := by
  refine ⟨fun h hm => ?_, ?_⟩
  · cases hm with
    | head => exact hwf_formLipF
    | tail _ hm =>
      cases hm with
      | head => exact NodeWF.not hwf_formLipF
      | tail _ hm => cases hm
  · intro c ρ hhyps
    rcases hhyps formLipF (List.Mem.head _) with ⟨hwf1, h1⟩
    rcases hhyps (.not formLipF) (List.Mem.tail _ (List.Mem.head _)) with ⟨hwf2, h2⟩
    cases hwf2 with
    | not hwf1' =>
      have h1' : denoteForm (fullModelFamily.toModel c).interp hwf1' ρ := by
        simpa [denoteForm, denoteNode_proof_irrel (fullModelFamily.toModel c).interp hwf1 hwf1' ρ] using h1
      exact h2 h1'

theorem inconsistent_and_contra :
    AssumptionsInconsistent fullModelFamily ctxFull.freeTys [.and formLipF (.not formLipF)] := by
  refine ⟨wf_singleton (NodeWF.and hwf_formLipF (NodeWF.not hwf_formLipF)), ?_⟩
  intro c ρ hhyps
  rcases hhyps (.and formLipF (.not formLipF)) (List.Mem.head _) with ⟨hwf, hL, hR⟩
  cases hwf with
  | and hwf1 hwf2 =>
    cases hwf2 with
    | not hwf1' =>
      have hL' : denoteForm (fullModelFamily.toModel c).interp hwf1' ρ := by
        simpa [denoteForm, denoteNode_proof_irrel (fullModelFamily.toModel c).interp hwf1 hwf1' ρ] using hL
      exact hR hL'

/-- Vacuity-laundering block (`ML-2`): `[] ⊢ (formLipF ∧ ¬ formLipF) → formContGF` is valid
(`valid_vacuousImp`), yet formally NOT `SequentNonVacuous`! -/
theorem not_nonVacuous_vacuousImp :
    ¬ SequentNonVacuous fullModelFamily ctxFull.freeTys []
      (.imp (.and formLipF (.not formLipF)) formContGF) :=
  not_nonVacuous_imp_of_inconsistent (hne := by intro h; cases h) inconsistent_and_contra (List.Mem.head _)

/-- Strengthened vacuity-laundering block (H2): even with a negated conclusion `¬ formContGF`,
`[] ⊢ (formLipF ∧ ¬ formLipF) → ¬ formContGF` is formally NOT `SequentNonVacuous`! -/
theorem not_nonVacuous_vacuousImp_neg :
    ¬ SequentNonVacuous fullModelFamily ctxFull.freeTys []
      (.imp (.and formLipF (.not formLipF)) (.not formContGF)) :=
  not_nonVacuous_imp_of_inconsistent (hne := by intro h; cases h) inconsistent_and_contra (List.Mem.head _)

/-! ## 4. Polymorphic Countermodels (`SequentDisproved`) & Permanent Minimality -/

private theorem sq_not_one_lipschitz : ¬ LipschitzWith (1 : ℝ≥0) (fun x : ℝ => x ^ 2) := by
  intro hlip
  have h := hlip.dist_le_mul (2 : ℝ) (0 : ℝ)
  norm_num [Real.dist_eq] at h

/-- Continuous does NOT imply `L`-Lipschitz: `x ↦ x^2` on `ℝ` is continuous, not `1`-Lipschitz. -/
theorem disproved_contF_imp_lipF :
    SequentDisproved fullModelFamily ctxFull.freeTys [formContF] formLipF := by
  refine ⟨wf_singleton hwf_formContF, hwf_formLipF,
    stdRealCarrier, mkEnvFull stdRealCarrier (fun x : ℝ => x ^ 2) id 0 1 1 1 1 1 1 ∅ ∅, ?_, ?_⟩
  · intro h hm
    cases hm with
    | head =>
      exact (denote_formContF stdRealCarrier (fun x : ℝ => x ^ 2) id 0 1 1 1 1 1 1 ∅ ∅).mpr
        (continuous_pow 2)
    | tail _ hm => cases hm
  · intro hlip
    exact sq_not_one_lipschitz
      ((denote_formLipF stdRealCarrier (fun x : ℝ => x ^ 2) id 0 1 1 1 1 1 1 ∅ ∅).mp hlip)

/-- Permanent minimality countermodel 1 for `ruleLipComp`: dropping `formLipF` is disproved. -/
theorem disproved_lipComp_drop_f :
    SequentDisproved fullModelFamily ctxFull.freeTys [formLipG] formLipGF := by
  refine ⟨wf_singleton hwf_formLipG, hwf_formLipGF,
    stdRealCarrier, mkEnvFull stdRealCarrier (fun x : ℝ => x ^ 2) id 0 1 1 1 1 1 1 ∅ ∅, ?_, ?_⟩
  · intro h hm
    cases hm with
    | head =>
      exact (denote_formLipG stdRealCarrier (fun x : ℝ => x ^ 2) id 0 1 1 1 1 1 1 ∅ ∅).mpr
        LipschitzWith.id
    | tail _ hm => cases hm
  · intro hlip
    have h := (denote_formLipGF stdRealCarrier (fun x : ℝ => x ^ 2) id 0 1 1 1 1 1 1 ∅ ∅).mp hlip
    simpa using sq_not_one_lipschitz (by simpa using h)

/-- Permanent minimality countermodel 2 for `ruleLipComp`: dropping `formLipG` is disproved. -/
theorem disproved_lipComp_drop_g :
    SequentDisproved fullModelFamily ctxFull.freeTys [formLipF] formLipGF := by
  refine ⟨wf_singleton hwf_formLipF, hwf_formLipGF,
    stdRealCarrier, mkEnvFull stdRealCarrier id (fun y : ℝ => y ^ 2) 0 1 1 1 1 1 1 ∅ ∅, ?_, ?_⟩
  · intro h hm
    cases hm with
    | head =>
      exact (denote_formLipF stdRealCarrier id (fun y : ℝ => y ^ 2) 0 1 1 1 1 1 1 ∅ ∅).mpr
        LipschitzWith.id
    | tail _ hm => cases hm
  · intro hlip
    have h := (denote_formLipGF stdRealCarrier id (fun y : ℝ => y ^ 2) 0 1 1 1 1 1 1 ∅ ∅).mp hlip
    simpa using sq_not_one_lipschitz (by simpa using h)

/-- Permanent minimality countermodel 1 for `ruleProbUnion`: dropping `formProbE1` is disproved. -/
theorem disproved_probUnion_drop_e1 :
    SequentDisproved fullModelFamily ctxFull.freeTys [formProbE2] formProbUnion := by
  refine ⟨wf_singleton hwf_formProbE2, hwf_formProbUnion,
    stdRealCarrier, mkEnvFull stdRealCarrier id id 0 1 1 1 1 0 0 {0} ∅, ?_, ?_⟩
  · intro h hm
    cases hm with
    | head =>
      exact (denote_formProbE2 stdRealCarrier id id 0 1 1 1 1 0 0 {0} ∅).mpr (by simp)
    | tail _ hm => cases hm
  · intro hu
    have h := (denote_formProbUnion stdRealCarrier id id 0 1 1 1 1 0 0 {0} ∅).mp hu
    simp at h

/-- Permanent minimality countermodel 2 for `ruleProbUnion`: dropping `formProbE2` is disproved. -/
theorem disproved_probUnion_drop_e2 :
    SequentDisproved fullModelFamily ctxFull.freeTys [formProbE1] formProbUnion := by
  refine ⟨wf_singleton hwf_formProbE1, hwf_formProbUnion,
    stdRealCarrier, mkEnvFull stdRealCarrier id id 0 1 1 1 1 0 0 ∅ {0}, ?_, ?_⟩
  · intro h hm
    cases hm with
    | head =>
      exact (denote_formProbE1 stdRealCarrier id id 0 1 1 1 1 0 0 ∅ {0}).mpr (by simp)
    | tail _ hm => cases hm
  · intro hu
    have h := (denote_formProbUnion stdRealCarrier id id 0 1 1 1 1 0 0 ∅ {0}).mp hu
    simp at h

/-- Permanent minimality countermodel 1 for `ruleCostComp`: dropping `formCostF` is disproved. -/
theorem disproved_costComp_drop_f :
    SequentDisproved fullModelFamily ctxFull.freeTys [formCostG] formCostGF := by
  refine ⟨wf_singleton hwf_formCostG, hwf_formCostGF,
    stdRealCarrier, mkEnvFull stdRealCarrier id id 0 1 1 0 1 1 1 ∅ ∅, ?_, ?_⟩
  · intro h hm
    cases hm with
    | head =>
      exact (denote_formCostG stdRealCarrier id id 0 1 1 0 1 1 1 ∅ ∅).mpr (Nat.le_refl 1)
    | tail _ hm => cases hm
  · intro hc
    have h := (denote_formCostGF stdRealCarrier id id 0 1 1 0 1 1 1 ∅ ∅).mp hc
    change 2 ≤ 1 + 0 at h
    omega

/-- Permanent minimality countermodel 2 for `ruleCostComp`: dropping `formCostG` is disproved. -/
theorem disproved_costComp_drop_g :
    SequentDisproved fullModelFamily ctxFull.freeTys [formCostF] formCostGF := by
  refine ⟨wf_singleton hwf_formCostF, hwf_formCostGF,
    stdRealCarrier, mkEnvFull stdRealCarrier id id 0 1 1 1 0 1 1 ∅ ∅, ?_, ?_⟩
  · intro h hm
    cases hm with
    | head =>
      exact (denote_formCostF stdRealCarrier id id 0 1 1 1 0 1 1 ∅ ∅).mpr (Nat.le_refl 1)
    | tail _ hm => cases hm
  · intro hc
    have h := (denote_formCostGF stdRealCarrier id id 0 1 1 1 0 1 1 ∅ ∅).mp hc
    change 2 ≤ 0 + 1 at h
    omega

/-- Exact `AssumptionsWitnessed` derivations from countermodels (`ML-13` sound propagation),
enabling direct kernel type verification for every witnessed assumption set. -/
theorem witness_lipG :
    AssumptionsWitnessed fullModelFamily ctxFull.freeTys [formLipG] :=
  AssumptionsWitnessed.of_disproved disproved_lipComp_drop_f

theorem witness_probE1 :
    AssumptionsWitnessed fullModelFamily ctxFull.freeTys [formProbE1] :=
  AssumptionsWitnessed.of_disproved disproved_probUnion_drop_e2

theorem witness_probE2 :
    AssumptionsWitnessed fullModelFamily ctxFull.freeTys [formProbE2] :=
  AssumptionsWitnessed.of_disproved disproved_probUnion_drop_e1

theorem witness_costF :
    AssumptionsWitnessed fullModelFamily ctxFull.freeTys [formCostF] :=
  AssumptionsWitnessed.of_disproved disproved_costComp_drop_g

theorem witness_costG :
    AssumptionsWitnessed fullModelFamily ctxFull.freeTys [formCostG] :=
  AssumptionsWitnessed.of_disproved disproved_costComp_drop_f

end OpenTheory.Generative

