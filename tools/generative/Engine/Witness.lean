import Lean
import Engine.Types
import Engine.KernelCert
import Engine.Canonicalize

/-! # Strict Kernel Non-Vacuity Engine (`tools/generative/Engine/Witness.lean`)

100% task-agnostic hereditary non-vacuity verifier (`#20` #2 + `#21` #2):
1. Recursively unpacks outer positive Horn branches (`unpackPositiveBranches`), stopping at
   `False` or `¬ R` so `imp_intro` can never launder vacuity.
2. **Tier A (`kernel-instantiated`) is the SOLE path permitted to set `kernelCertified = true`
   (`status = "proved-nonvacuous"`, `proof.nonvacuity_kernel_certified = true`)**:
   - Destructs candidate witness `W` (`Exists`/`And`/1-hop `Prop`-structure fields) in `MetaM`
     using genuine Lean proof terms (`Exists.elim`, `And.left`, `And.right`, `.proj`),
   - Unifies against all theorem binders and unpacked premises (`isDefEq`, `synthInstance?`,
     kernel `rfl`/`le_rfl`/`zero_lt_one`/`of_decide_eq_true`),
   - Builds a real closed proof term proving `∃ ..., ⋀ Aᵢ` (or concrete instantiation of `T`),
   - Verifies it directly via `KernelCert.kernelVerifyWitnessExpr` (`env.addDeclCore` + full
     Tarjan SCC axiom audit on `value ∪ type`).
   - Contradictory premises (`0 < x ∧ x < 0`, `p.Prime ∧ p % 2 = 0 ∧ 3 ≤ p`) can NEVER pass!
3. Any theorem without a Tier-A kernel proof stays honestly `proved-unwitnessed`
   (`nonvacuity_kernel_certified = false`) and enters `missing_witness_queue[]` with unmet
   carriers, domain predicates, and numeric bounds.
-/

namespace OpenTheory.Generative.Engine

open Lean Meta

/-! ## 1. Witness Fact Unpacking (`Exists.elim` + `And` + 1-Hop `Prop`-Structures) -/

/-- A witness fact `(proofTerm, propType)` extracted inside `MetaM` from a proved witness theorem. -/
structure WitnessFact where
  proof : Expr
  prop : Expr

/-- Recursively split conjunctions and 1-hop `Prop`-valued structures (like `WellPosedSetting`)
into sound proof terms `(proof, prop)`. -/
partial def splitWitnessFact (env : Environment) (prf : Expr) (prop : Expr) (depth : Nat := 0) :
    MetaM (Array WitnessFact) := do
  if depth > 12 then return #[{ proof := prf, prop := prop }]
  let prop ← instantiateMVars prop
  let propC := peelMDataAndLetHead prop
  let mut out : Array WitnessFact := #[{ proof := prf, prop := prop }]
  match propC.getAppFn, propC.getAppArgs with
  | .const ``And _, #[p1, p2] =>
      let lPrf := mkAppN (mkConst ``And.left) #[p1, p2, prf]
      let rPrf := mkAppN (mkConst ``And.right) #[p1, p2, prf]
      out := out ++ (← splitWitnessFact env lPrf p1 (depth + 1))
      out := out ++ (← splitWitnessFact env rPrf p2 (depth + 1))
  | .const sName _, _ =>
      if Lean.isStructure env sName && depth < 3 then
        let fields := Lean.getStructureFields env sName
        for i in [0:fields.size] do
          try
            let projExpr := Expr.proj sName i prf
            let projTy ← instantiateMVars (← inferType projExpr)
            if ← isProp projTy then
              out := out.push { proof := projExpr, prop := projTy }
          catch _ => pure ()
  | _, _ => pure ()
  return out

/-- Recursively peel outer `Exists` binders from a witness theorem `wProof : wType` via
`Exists.elim`, invoking continuation `k` with all introduced witness value fvars and unpacked
`WitnessFact`s, and wrapping the continuation's proof of `goal` back in `Exists.elim`! -/
partial def withUnpackedWitness (env : Environment) (wProof wType : Expr) (depth : Nat := 0)
    (valsAcc : Array Expr := #[])
    (k : Array Expr → Array WitnessFact → MetaM (Option (Expr × Expr))) :
    MetaM (Option (Expr × Expr)) := do
  if depth > 16 then
    let facts ← splitWitnessFact env wProof wType
    return ← k valsAcc facts
  let wTypeW ← try whnf wType catch _ => pure wType
  match wTypeW.getAppFn, wTypeW.getAppArgs with
  | .const ``Exists lvls, #[α, pred] =>
      let bodyName := match pred with | .lam n _ _ _ => n | _ => `w
      withLocalDeclD bodyName α fun x => do
        let px := (pred.beta #[x]).consumeMData
        withLocalDeclD `hw px fun hw => do
          let resOpt ← withUnpackedWitness env hw px (depth + 1) (valsAcc.push x) k
          match resOpt with
          | none => return none
          | some (goalTy, bodyPrf) =>
              -- Ensure `goalTy` does not depend on local `x`/`hw` (it is a closed existential!)
              if goalTy.containsFVar x.fvarId! || goalTy.containsFVar hw.fvarId! then
                return none
              let elimLam ← mkLambdaFVars #[x, hw] bodyPrf
              let wrapped := mkAppN (mkConst ``Exists.elim lvls) #[α, pred, goalTy, wProof, elimLam]
              return some (goalTy, wrapped)
  | _, _ =>
      let facts ← splitWitnessFact env wProof wType
      k valsAcc facts

/-! ## 2. Ground Guard Solver & Canonical Inhabitants -/

/-- Try to discharge a fully-ground `Prop` side-condition (`1 ≤ 1`, `0 < (1 : ℝ)`, `Nat.Prime 2`,
`a = a`, etc.) using ONLY pure kernel-checkable proof terms! -/
def trySolveGroundGuard (goal : Expr) : MetaM (Option Expr) := do
  let goal ← instantiateMVars goal
  if goal.hasMVar then return none
  -- 1. Try `Eq.refl` for reflexivity goals
  let goalC := peelMDataAndLetHead goal
  match goalC.getAppFn, goalC.getAppArgs with
  | .const ``Eq lvls, #[α, lhs, rhs] =>
      if ← withoutModifyingState (isDefEq lhs rhs) then
        let prf := mkAppN (mkConst ``Eq.refl lvls) #[α, lhs]
        if (← try Meta.check prf; pure true catch _ => pure false) then
          return some prf
  | .const ``LE.le _, #[_, _, lhs, rhs] =>
      if ← withoutModifyingState (isDefEq lhs rhs) then
        try
          let prf ← mkAppM `le_refl #[lhs]
          Meta.check prf
          return some prf
        catch _ => pure ()
  | _, _ => pure ()
  -- 2. Try `of_decide_eq_true (Eq.refl true)` for decidable ground guards (e.g. `1 ≤ 5`, `Nat.Prime 2`)
  try
    let decGoal ← mkAppM ``Decidable #[goal]
    if let some decInst ← synthInstance? decGoal then
      let decExpr ← mkAppOptM ``decide #[some goal, some decInst]
      let trueExpr := mkConst ``Bool.true
      if ← withoutModifyingState (isDefEq decExpr trueExpr) then
        let reflPrf := mkAppN (mkConst ``Eq.refl [Level.one]) #[mkConst ``Bool, trueExpr]
        let prf ← mkAppOptM ``of_decide_eq_true #[some goal, some decInst, some reflPrf]
        Meta.check prf
        return some prf
  catch _ => pure ()
  -- 3. Try `zero_lt_one` / `zero_le_one` for standard ordered semiring positivity guards (`0 < (1 : ℝ)`)
  for cName in [`zero_lt_one, `zero_le_one, ``Nat.zero_lt_one, `le_rfl] do
    try
      let prf ← mkConstWithFreshMVarLevels cName
      let (mvs, _, ty) ← forallMetaTelescope (← inferType prf)
      if ← withoutModifyingState (isDefEq ty goal) then
        let _ ← isDefEq ty goal
        for mv in mvs do
          if (← instantiateMVars mv).isMVar then
            let mvTy ← instantiateMVars (← inferType mv)
            if (← isClass? mvTy).isSome then
              if let some inst ← synthInstance? mvTy then
                let _ ← isDefEq mv inst
        let cand ← instantiateMVars (mkAppN prf mvs)
        if !cand.hasMVar then
          Meta.check cand
          return some cand
    catch _ => pure ()
  return none

/-- Try synthesizing a canonical non-degenerate ground inhabitant for an unconstrained binder type
(used ONLY when a theorem has unconstrained extra parameters like `{ε : ℝ}` or `{n : ℕ}` alongside
matched witness carriers; ALWAYS verified afterwards by `env.addDeclCore`!). -/
partial def tryCanonicalInhabitant (ty : Expr) (wVals : Array Expr) (depth : Nat := 0) :
    MetaM (Option Expr) := do
  if depth > 4 then return none
  let ty ← instantiateMVars ty
  -- 1. Prefer an existing concrete value extracted from the witness!
  for v in wVals do
    let vTy ← instantiateMVars (← inferType v)
    if ← withoutModifyingState (isDefEq vTy ty) then
      return some v
  -- 2. Try `Inhabited.default` / canonical positive constants for scalar numeric types
  match (peelMDataAndLetHead ty).getAppFn with
  | .const ``Nat _ => return some (mkNatLit 1)
  | .const ``Bool _ => return some (mkConst ``Bool.true)
  | .const ``Unit _ => return some (mkConst ``Unit.unit)
  | .const ``PUnit lvls => return some (mkConst ``PUnit.unit lvls)
  | .const `Real _ =>
      try
        let oneR ← mkAppOptM ``OfNat.ofNat #[some (mkConst `Real), some (mkNatLit 1), none]
        Meta.check oneR
        return some oneR
      catch _ => return none
  | .const `NNReal _ =>
      try
        let oneNN ← mkAppOptM ``OfNat.ofNat #[some (mkConst `NNReal), some (mkNatLit 1), none]
        Meta.check oneNN
        return some oneNN
      catch _ => return none
  | .const `ENNReal _ =>
      try
        let oneENN ← mkAppOptM ``OfNat.ofNat #[some (mkConst `ENNReal), some (mkNatLit 1), none]
        Meta.check oneENN
        return some oneENN
      catch _ => return none
  | .sort u =>
      if !u.isZero then
        -- Unconstrained type parameter `α : Type` -> instantiate with `Bool` (nonempty, finite, measurable!)
        if ← withoutModifyingState (isDefEq (mkSort Level.one) ty) then
          return some (mkConst ``Bool)
      return none
  | _ =>
      -- Try constant function `fun _ => default` if arrow type
      match ty with
      | .forallE nm dom body _ =>
          if !body.hasLooseBVars then
            if let some ret ← tryCanonicalInhabitant body wVals (depth + 1) then
              let lam := Expr.lam nm dom ret .default
              if ← try Meta.check lam; pure true catch _ => pure false then
                return some lam
      | _ => pure ()
      return none

/-! ## 3. Tier-A Kernel Instantiation Synthesis (`env.addDeclCore` Verified!) -/

/-- Attempt to prove hereditary non-vacuity of theorem `(thmLevelParams, thmTy, thmVal)` using
concrete witness `wDecl` in `MetaM`. Instantiates `thmLevelParams` with fresh level metavariables
BEFORE `forallMetaTelescope`, supplies concrete carriers/typeclasses/premise proofs, builds the
real concrete application `tApp` (or `And.intro tApp (⋀ Aᵢ)` for >0 premises — NEVER falling back
to `True.intro : True`), and returns `(levelParams, closedGoalType, closedProofValue)` ready for
`KernelCert.kernelVerifyWitnessExpr`! -/
def synthesizeTierAWitnessMeta (env : Environment) (thmLevelParams : List Name)
    (thmTy : Expr) (thmVal : Expr) (wDecl : Name) :
    MetaM (Option (List Name × Expr × Expr)) := do
  let some wci := env.find? wDecl | return none
  let wLvls ← wci.levelParams.mapM fun _ => mkFreshLevelMVar
  let wProof := mkConst wDecl wLvls
  let wType := wci.type.instantiateLevelParams wci.levelParams wLvls

  let resOpt ← withUnpackedWitness env wProof wType 0 #[] fun wVals wFacts => do
    -- Instantiate target theorem universe parameters with fresh level mvars BEFORE opening telescope
    let tLvls ← thmLevelParams.mapM fun _ => mkFreshLevelMVar
    let instThmTy := thmTy.instantiateLevelParams thmLevelParams tLvls
    let instThmVal := thmVal.instantiateLevelParams thmLevelParams tLvls
    let (mvs, bis, _conclTy) ← forallMetaTelescope instThmTy
    -- Partition metavariables into Prop premises, typeclasses, and value/type binders
    let mut propIdx : Array Nat := #[]
    let mut tcIdx : Array Nat := #[]
    let mut valIdx : Array Nat := #[]
    for h : i in [0:mvs.size] do
      let mv := mvs[i]
      let mvTy ← instantiateMVars (← inferType mv)
      if ← isProp mvTy then
        propIdx := propIdx.push i
      else if bis[i]!.isInstImplicit || (← isClass? mvTy).isSome then
        tcIdx := tcIdx.push i
      else
        valIdx := valIdx.push i

    -- Pass 1: Match each `Prop` premise against unpacked `wFacts` (resolving carrier/value mvars!)
    for pass in [0:3] do
      let _ := pass
      for i in propIdx do
        let mv := mvs[i]!
        if !(← instantiateMVars mv).isMVar then continue
        let mvTy ← instantiateMVars (← inferType mv)
        -- 1a. Try direct unification with every unpacked witness fact
        let mut matched := false
        for wf in wFacts do
          let ok ← withoutModifyingState do
            if ← isDefEq mvTy wf.prop then
              isDefEq mv wf.proof
            else
              pure false
          if ok then
            let _ ← isDefEq mvTy wf.prop
            let _ ← isDefEq mv wf.proof
            matched := true
            break
        -- 1b. If `Prop`-valued typeclass (`IsProbabilityMeasure`, `IsFiniteMeasure`, `IsMarkovKernel`, `Nonempty`, `Finite`):
        if !matched && (bis[i]!.isInstImplicit || (← isClass? mvTy).isSome) then
          let mvTy' ← instantiateMVars mvTy
          if !mvTy'.hasMVar then
            try
              if let some inst ← synthInstance? mvTy' then
                if ← isDefEq mv inst then matched := true
            catch _ => pure ()
        -- 1c. Ground decidable / order guard
        if !matched then
          let mvTy' ← instantiateMVars mvTy
          if !mvTy'.hasMVar then
            if let some gPrf ← trySolveGroundGuard mvTy' then
              let _ ← isDefEq mv gPrf

      -- Resolve typeclass mvars once carriers are unified
      for i in tcIdx do
        let mv := mvs[i]!
        if (← instantiateMVars mv).isMVar then
          let mvTy ← instantiateMVars (← inferType mv)
          if !mvTy.hasMVar then
            try
              if let some inst ← synthInstance? mvTy then
                let _ ← isDefEq mv inst
            catch _ => pure ()

    -- Pass 2: Fill remaining unconstrained value/type binders with concrete inhabitants & re-try guards
    for i in valIdx do
      let mv := mvs[i]!
      if (← instantiateMVars mv).isMVar then
        let mvTy ← instantiateMVars (← inferType mv)
        if !mvTy.hasMVar then
          if let some inh ← tryCanonicalInhabitant mvTy wVals then
            let _ ← isDefEq mv inh

    for _ in [0:2] do
      for i in tcIdx do
        let mv := mvs[i]!
        if (← instantiateMVars mv).isMVar then
          let mvTy ← instantiateMVars (← inferType mv)
          if !mvTy.hasMVar then
            try
              if let some inst ← synthInstance? mvTy then
                let _ ← isDefEq mv inst
            catch _ => pure ()
      for i in propIdx do
        let mv := mvs[i]!
        if (← instantiateMVars mv).isMVar then
          let mvTy ← instantiateMVars (← inferType mv)
          if !mvTy.hasMVar then
            let mut matched := false
            for wf in wFacts do
              if ← withoutModifyingState (isDefEq mvTy wf.prop) then
                if ← isDefEq mv wf.proof then matched := true; break
            if !matched && (bis[i]!.isInstImplicit || (← isClass? mvTy).isSome) then
              try
                if let some inst ← synthInstance? mvTy then
                  if ← isDefEq mv inst then matched := true
              catch _ => pure ()
            if !matched then
              if let some gPrf ← trySolveGroundGuard mvTy then
                let _ ← isDefEq mv gPrf

    -- Verify EVERY metavariable (all carriers, typeclasses, and ALL Prop premises!) is resolved!
    for mv in mvs do
      if (← instantiateMVars mv).isMVar then
        return none

    -- Default any remaining unconstrained universe level metavariables to `Level.zero`
    for lvl in tLvls ++ wLvls do
      let lvl' ← instantiateLevelMVars lvl
      if lvl'.isMVar then
        let _ ← isLevelDefEq lvl' Level.zero

    -- Build real concrete application `tApp : C[mvs]` so ALL carriers & typeclasses (including
    -- conclusion-only carriers/instances) are genuinely kernel-checked by `env.addDeclCore`!
    -- NEVER fall back to `True.intro : True`!
    let tApp ← instantiateMVars (mkAppN instThmVal mvs)
    let tAppTy ← instantiateMVars (← inferType tApp)
    if tApp.hasMVar || tAppTy.hasMVar || tApp.hasLevelMVar || tAppTy.hasLevelMVar then
      return none
    unless ← isProp tAppTy do
      return none

    let mut instPrems : Array (Expr × Expr) := #[]
    for i in propIdx do
      let pPrf ← instantiateMVars mvs[i]!
      let pTy ← instantiateMVars (← inferType pPrf)
      if pPrf.hasMVar || pTy.hasMVar then
        return none
      instPrems := instPrems.push (pPrf, pTy)

    let mut witnessBodyPrf : Expr := tApp
    let mut witnessBodyTy : Expr := tAppTy
    if !instPrems.isEmpty then
      -- Bundle `C[mvs] ∧ (A₁ ∧ ... ∧ Aₘ)` so both concrete application AND every premise are verified!
      let last := instPrems.back!
      let mut conjPrf := last.1
      let mut conjTy := last.2
      let mut j := instPrems.size - 1
      while j > 0 do
        j := j - 1
        let (pPrf, pTy) := instPrems[j]!
        conjPrf := mkAppN (mkConst ``And.intro) #[pTy, conjTy, pPrf, conjPrf]
        conjTy := mkAppN (mkConst ``And) #[pTy, conjTy]
      witnessBodyPrf := mkAppN (mkConst ``And.intro) #[tAppTy, conjTy, tApp, conjPrf]
      witnessBodyTy := mkAppN (mkConst ``And) #[tAppTy, conjTy]

    -- Abstract any witness local fvars introduced by `Exists.elim` into existential `∃ w₁ .., body`
    -- so `goalTy` is CLOSED (no free variables from `Exists.elim`)!
    let mut closedTy := witnessBodyTy
    let mut closedPrf := witnessBodyPrf
    let mut k := wVals.size
    while k > 0 do
      k := k - 1
      let wv := wVals[k]!
      if closedTy.containsFVar wv.fvarId! || closedPrf.containsFVar wv.fvarId! then
        let wvTy ← instantiateMVars (← inferType wv)
        let pred ← mkLambdaFVars #[wv] closedTy
        let u ← getLevel wvTy
        closedPrf := mkAppN (mkConst ``Exists.intro [u]) #[wvTy, pred, wv, closedPrf]
        closedTy := mkAppN (mkConst ``Exists [u]) #[wvTy, pred]

    return some (closedTy, closedPrf)

  match resOpt with
  | none => return none
  | some (goalTy, finalPrf) =>
      let val ← instantiateMVars finalPrf
      let ty ← instantiateMVars goalTy
      if val.hasMVar || ty.hasMVar || val.hasLevelMVar || ty.hasLevelMVar then return none
      try
        Meta.check val
        Meta.check ty
        let okEq ← isDefEq (← inferType val) ty
        if !okEq then return none
        return some ([], ty, val)
      catch _ =>
        return none

/-! ## 4. Unmet Requirements Diagnostics & Missing Witness Queue -/

def extractUnmetDiagnostics (thm : DiscoveredTheorem) :
    List String × List String × List String := Id.run do
  let mut carriers : List String := []
  let mut preds : List String := []
  let mut natBounds : List String := []
  for tc in thm.reqTypeclasses do
    unless carriers.contains tc do carriers := carriers ++ [tc]
  for p in thm.premises do
    if p.headConst == "LE.le" || p.headConst == "LT.lt" || p.headConst == "GE.ge" ||
       p.headConst == "GT.gt" || p.headConst == "Nat.Prime" || p.headConst == "NeZero" then
      unless natBounds.contains p.pretty do natBounds := natBounds ++ [p.pretty]
    else if !isGenericGlueConst p.headConst then
      unless preds.contains p.headConst do preds := preds ++ [p.headConst]
  return (dedupSorted carriers, dedupSorted preds, dedupSorted natBounds)

/-- Run strict Tier-A kernel non-vacuity verification for a theorem against candidate witnesses.
NEVER returns `kernelCertified = true` without `env.addDeclCore` + Tarjan SCC approval! -/
def checkTheoremNonVacuity (env : Environment) (thm : DiscoveredTheorem)
    (witnesses : List WitnessCandidate) : CertM WitnessCheckResult := do
  -- Order candidates: (1) explicit targetDecl match, (2) same contextId, (3) general core witnesses
  let prioritized :=
    (witnesses.filter fun w => w.targetDecls.contains thm.leanDecl.toString) ++
    (witnesses.filter fun w => !w.targetDecls.contains thm.leanDecl.toString && w.contextId == thm.contextId) ++
    (witnesses.filter fun w => !w.targetDecls.contains thm.leanDecl.toString && w.contextId != thm.contextId)
  let mut seen : Std.HashSet Name := {}
  let some ci := env.find? thm.leanDecl
    | return { kernelCertified := false }
  let thmVal := mkConst thm.leanDecl (ci.levelParams.map Level.param)
  -- Bound candidate attempts per theorem to stay fast while prioritizing best matches
  let mut tried : Nat := 0
  for w in prioritized do
    if seen.contains w.declName || tried >= 14 then continue
    seen := seen.insert w.declName
    tried := tried + 1
    let synthOpt := (← runMetaIOBudget env 400000 (synthesizeTierAWitnessMeta env ci.levelParams ci.type thmVal w.declName)).join
    if let some (lvls, wTy, wVal) := synthOpt then
      if let some axs ← kernelVerifyWitnessExpr env lvls wTy wVal s!"tierA:{thm.leanDecl}:{w.declName}" then
        let mergedAxs := dedupSorted (axs ++ w.axioms)
        return {
          kernelCertified := true
          witnessDecl := some w.declName
          witnessAxioms := mergedAxs
        }
  -- Unwitnessed: return honest diagnostic record for `missing_witness_queue[]`
  let (carriers, preds, natBounds) := extractUnmetDiagnostics thm
  let advisory := (prioritized.head?).map fun w => w.declName.toString
  return {
    kernelCertified := false
    witnessDecl := none
    witnessAxioms := []
    advisoryHint := advisory
    unmetCarriers := carriers
    unmetDomainPreds := preds
    unmetNatBounds := natBounds
  }

/-- Tier-A non-vacuity check directly on a synthesized `(levelParams, type, value)`
(for `ComposeDAG.lean` proposals!). -/
def checkSynthesizedNonVacuity (env : Environment) (label : String) (ctxId : String)
    (scLevelParams : List Name) (scType : Expr) (scValue : Expr)
    (witnesses : List WitnessCandidate) : CertM WitnessCheckResult := do
  let prioritized :=
    (witnesses.filter fun w => w.contextId == ctxId) ++
    (witnesses.filter fun w => w.contextId != ctxId)
  let mut seen : Std.HashSet Name := {}
  let mut tried : Nat := 0
  for w in prioritized do
    if seen.contains w.declName || tried >= 14 then continue
    seen := seen.insert w.declName
    tried := tried + 1
    let synthOpt := (← runMetaIOBudget env 400000 (synthesizeTierAWitnessMeta env scLevelParams scType scValue w.declName)).join
    if let some (lvls, wTy, wVal) := synthOpt then
      if let some axs ← kernelVerifyWitnessExpr env lvls wTy wVal s!"tierA_prop:{label}:{w.declName}" then
        return {
          kernelCertified := true
          witnessDecl := some w.declName
          witnessAxioms := dedupSorted (axs ++ w.axioms)
        }
  return { kernelCertified := false }

end OpenTheory.Generative.Engine
