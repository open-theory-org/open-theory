import Lean
import Engine.Types
import Engine.KernelCert
import Engine.Canonicalize
import Engine.Witness

/-! # Multi-Premise `MetaM` DAG Proof-Term Synthesizer (`tools/generative/Engine/ComposeDAG.lean`)

Zero-Python-TCB certification of `--proposals` from `tools/generative/deduce.py`:
1. Parses ONLY untrusted `(id, contextId, steps)` hints from `--proposals` JSON (ignoring any
   `certified_by_lean`, `axioms`, `tier`, `status`, or `tags` fields in Python output).
2. Generic `Expr`-shape step filter (ZERO hardcoded task names): rejects internal/aux decls,
   trivial logical combinators (`OpenTheory.Assumptions.Holds.*`), and reflexive/symmetric/transitive
   equivalence lemmas by inspecting their Lean `Expr` shape.
3. Synthesizes closed multi-premise DAG proof terms via `forallMetaTelescope`, `isDefEq`,
   `synthInstance?`, `Meta.abstractMVars`, and `Meta.check`.
4. Submits every synthesized theorem directly to `KernelCert.kernelVerifySynthesized`
   (`env.addDeclCore` + full Tarjan SCC audit of ALL constants in `sc.value ∪ sc.type`!).
5. Enforces BOTH `step_req_tc ⊆ ctx.active_structs` AND `sc_req_tc ⊆ ctx.active_structs`,
   rejects reflexive tautologies (`conclPropId ∈ premIds`), and requires Tier-A `env.addDeclCore`
   non-vacuity certification (`Witness.checkSynthesizedNonVacuity`) for `proved-nonvacuous`.
-/

namespace OpenTheory.Generative.Engine

open Lean Meta

structure SynthesizedChain where
  levelParams : List Name
  type : Expr
  value : Expr

structure CertifiedProposal where
  proposalId : String
  contextId : String
  steps : List Name
  stepDetails : List (Name × List String × List String × List String) -- (decl, premIds, sideCondIds, reqTCs)
  premises : List ExtractedPremise
  distinctNonDefEqPremiseCount : Nat
  sideConditionIds : List String
  reqTypeclasses : List String
  conclPropId : String
  conclMinCtx : String
  conclHead : String
  conclTargetHead : String
  conclCanonicalAst : String
  conclPretty : String
  conclReqTypeclasses : List String
  claimTemplate : String
  axioms : List String
  usedLibDecls : List String
  usedLibDeclCount : Nat := 0
  witnessDecl : Name
  deriving Inhabited

/-- Parse untrusted `(id, context_id, steps)` hints from `--proposals` JSON (0% Python TCB). -/
def parseProposalsFile (path : String) : IO (List ProposalEntry) := do
  let raw ← IO.FS.readFile path
  let j ← match Json.parse raw with
    | .ok v => pure v
    | .error err => throw (IO.userError s!"[FATAL] Invalid proposals JSON in {path}: {err}")
  let arr : Array Json :=
    match j.getObjVal? "proposals" with
    | .ok (.arr a) => a
    | _ =>
      match j with
      | .arr a => a
      | _ => #[]
  let mut out : List ProposalEntry := []
  for item in arr do
    let id :=
      match item.getObjVal? "id" with
      | .ok (.str s) => s
      | _ =>
        match item.getObjVal? "proposal_id" with
        | .ok (.str s) => s
        | _ => ""
    let ctxId := match item.getObjVal? "context_id" with | .ok (.str s) => s | _ => "ctx_setting_iid"
    let steps : List Name :=
      match item.getObjVal? "steps" with
      | .ok (.arr sa) =>
          sa.toList.filterMap fun x =>
            match x with
            | .str s => some s.toName
            | _ =>
              match x.getObjVal? "lean_decl" with
              | .ok (.str s) => some s.toName
              | _ => none
      | _ => []
    if !id.isEmpty && steps.length >= 2 then
      out := out ++ [{ id, contextId := ctxId, steps }]
  return out

/-- Pure `Expr`-shape step cleanliness check (ZERO hardcoded task names!).
Rejects trivial logical combinators, `OpenTheory.Assumptions.Holds.*`, reflexive/symmetric/transitive
equivalence lemmas, internal/aux declarations, and non-theorems. -/
def isProposalStepCleanMeta (env : Environment) (n : Name) : MetaM Bool := do
  let s := n.toString
  let trivialLogical : List String := [
    "And.left", "And.right", "id", "Iff.mp", "Iff.mpr",
    "Or.inl", "Or.inr", "Eq.refl", "Eq.symm", "Eq.trans",
    "Not.elim", "False.elim", "False.rec", "True.intro", "absurd"
  ]
  if trivialLogical.contains s || s.startsWith "OpenTheory.Assumptions.Holds." then
    return false
  if n.isInternalDetail || n.isInternal || env.isProjectionFn n || Lean.isAuxRecursor env n then
    return false
  let some (.thmInfo ti) := env.find? n | return false
  withCleanTelescope ti.type fun xs body => do
    let tier ← classifyTheoremTier n xs body [] ""
    return tier == "tier2-substantive"

/-- Reconstruct a multi-step, multi-premise native Lean DAG `[d₁, ..., dₖ]` in `MetaM` into a
closed, dependency-ordered Lean proof term ready for direct `env.addDeclCore` verification. -/
def synthesizeNativeChainMeta (env : Environment) (steps : List Name) :
    MetaM (Option SynthesizedChain) := do
  if steps.length < 2 then return none
  let mut pool : Array (Expr × Expr) := #[]
  let mut consumed : Array Bool := #[]
  for stepName in steps do
    let some ci := env.find? stepName | return none
    let lvls ← ci.levelParams.mapM fun _ => mkFreshLevelMVar
    let stepTy := ci.type.instantiateLevelParams ci.levelParams lvls
    let (mvars, bis, nextTy) ← forallMetaTelescope stepTy
    let mut usedInThisStep : Std.HashSet Nat := {}
    for h : i in [0:mvars.size] do
      let mv := mvars[i]
      if !(← instantiateMVars mv).isMVar then continue
      let mvTy ← instantiateMVars (← inferType mv)
      if ← isProp mvTy then
        let mut matchedIdx : Option Nat := none
        -- Pass 1: prefer unconsumed pool nodes (newest to oldest)
        let mut idx := pool.size
        while idx > 0 && matchedIdx.isNone do
          idx := idx - 1
          if !consumed[idx]! && !usedInThisStep.contains idx then
            let (candPrf, candTyRaw) := pool[idx]!
            let candTy ← instantiateMVars candTyRaw
            let ok ← withoutModifyingState do
              if ← isDefEq mvTy candTy then isDefEq mv candPrf else pure false
            if ok then
              let _ ← isDefEq mvTy candTy
              let _ ← isDefEq mv candPrf
              matchedIdx := some idx
        -- Pass 2: allow diamond reuse of already-consumed pool nodes (never twice in one step)
        if matchedIdx.isNone then
          let mut idx2 := pool.size
          while idx2 > 0 && matchedIdx.isNone do
            idx2 := idx2 - 1
            if consumed[idx2]! && !usedInThisStep.contains idx2 then
              let (candPrf, candTyRaw) := pool[idx2]!
              let candTy ← instantiateMVars candTyRaw
              let ok ← withoutModifyingState do
                if ← isDefEq mvTy candTy then isDefEq mv candPrf else pure false
              if ok then
                let _ ← isDefEq mvTy candTy
                let _ ← isDefEq mv candPrf
                matchedIdx := some idx2
        if let some midx := matchedIdx then
          consumed := consumed.set! midx true
          usedInThisStep := usedInThisStep.insert midx
    -- Opportunistically resolve fully-ground instance mvars via typeclass synthesis
    for h : i in [0:mvars.size] do
      let mv := mvars[i]
      if (← instantiateMVars mv).isMVar then
        let mvTy ← instantiateMVars (← inferType mv)
        if (bis[i]!.isInstImplicit || (← isClass? mvTy).isSome) && !mvTy.hasMVar then
          try
            if let some inst ← synthInstance? mvTy then
              let _ ← isDefEq mv inst
          catch _ => pure ()
    let stepPrf ← instantiateMVars (mkAppN (mkConst stepName lvls) mvars)
    let stepOutTy ← instantiateMVars nextTy
    pool := pool.push (stepPrf, stepOutTy)
    consumed := consumed.push false
  -- Verify strict DAG connectivity: every non-final step MUST be consumed downstream
  for i in [0:pool.size - 1] do
    unless consumed[i]! do return none
  let (finalPrfRaw, _) := pool.back!
  let finalPrf ← instantiateMVars finalPrfRaw
  let abs ← Meta.abstractMVars finalPrf (levels := true)
  let val ← instantiateMVars abs.expr
  if val.hasMVar then return none
  let finalTy ← instantiateMVars (← inferType val)
  if finalTy.hasMVar then return none
  let isPropFinal ← forallTelescope finalTy fun _ b => isProp b
  unless isPropFinal do return none
  try
    Meta.check val
    Meta.check finalTy
  catch _ =>
    return none
  return some { levelParams := abs.paramNames.toList, type := finalTy, value := val }

/-- Extract canonical premises/conclusion/typeclasses from a synthesized `Expr` using `Canonicalize`. -/
def inspectSynthesizedExprMeta (env : Environment) (ty : Expr) (ctxId : String)
    (finalDecl : Name) (templates : List ClaimTemplateSpec) :
    MetaM (List ExtractedPremise × Nat × List String × List String ×
           String × String × String × String × String × String × List String × String) := do
  withCleanTelescope ty fun xs body => do
    let mut rawPropPrems : Array (String × Expr × Bool) := #[]
    for x in xs do
      let d ← x.fvarId!.getDecl
      let xTy ← instantiateMVars d.type
      let head := exprHeadConst xTy
      if d.binderInfo.isInstImplicit then
        if isPropTypeclassPremiseHead head then
          rawPropPrems := rawPropPrems.push (d.userName.toString, xTy, true)
      else
        if ← isProp xTy then
          rawPropPrems := rawPropPrems.push (d.userName.toString, xTy, false)

    let propExprs := (rawPropPrems.map fun (_, e, _) => e).push body
    let distinctNonDefEq ← countDistinctNonDefEqExprs (rawPropPrems.map fun (_, e, _) => e)
    let (alphaInit, canonLCtx) ← initSequentAlpha xs propExprs

    withLCtx canonLCtx (← getLocalInstances) do
      let mut reqTCs : List String := []
      for x in xs do
        let d ← x.fvarId!.getDecl
        if d.binderInfo.isInstImplicit then
          let s ← ppStr (← instantiateMVars d.type)
          unless reqTCs.contains s do reqTCs := reqTCs ++ [s]
      let mut alphaSt := alphaInit
      let mut prems : List ExtractedPremise := []
      let mut sideIds : List String := []
      for (pName, pExpr, fromTC) in rawPropPrems do
        let pHead := exprHeadConst pExpr
        let pTarget := extractTargetHead env pExpr
        let pPretty ← ppStr pExpr
        let (pMinCtx, pCanon, _, pReqTCs, alphaSt') ←
          canonicalAtomInfoWithStateMeta env ctxId alphaSt xs pExpr pHead pPretty
        alphaSt := alphaSt'
        let pid := mkNativePropId pMinCtx pCanon
        let isSide := fromTC || isSideConditionHead pHead
        if isSide then
          unless sideIds.contains pid do sideIds := sideIds ++ [pid]
        prems := prems ++ [{
          name := pName, propId := pid, minCtx := pMinCtx, headConst := pHead,
          targetHead := pTarget, canonicalAst := pCanon, pretty := pPretty,
          reqTypeclasses := pReqTCs, isSideCondition := isSide, fromTypeclass := fromTC
        }]
      let cHead := exprHeadConst body
      let cTarget ← extractTargetHeadForDecl env finalDecl xs body
      let cPretty ← ppStr body
      let (cMinCtx, cCanon, _, cReqTCs, _) ←
        canonicalAtomInfoWithStateMeta env ctxId alphaSt xs body cHead cPretty
      let cPropId := mkNativePropId cMinCtx cCanon
      let tmpl := inferClaimTemplate templates finalDecl.toString cHead cPretty
      return (prems, distinctNonDefEq, dedupSorted sideIds, dedupSorted reqTCs,
              cPropId, cMinCtx, cHead, cTarget, cCanon, cPretty, cReqTCs, tmpl)

/-- Run a built-in kernel self-test of multi-premise DAG synthesis on universal core rules. -/
def runDagSelfTest (env : Environment) : CertM Bool := do
  let testSteps : List Name := [
    `OpenTheory.Assumptions.Population.Uniform.probability,
    `OpenTheory.Assumptions.Task.Deterministic.isMarkovKernel,
    `OpenTheory.Regions.isProbabilityMeasure_law
  ]
  if !(testSteps.all fun n => (env.find? n).isSome) then return false
  let synthOpt ← runMetaIO env (synthesizeNativeChainMeta env testSteps)
  match synthOpt with
  | none => return false
  | some sc =>
      let axsOpt ← kernelVerifySynthesized env sc.levelParams sc.type sc.value "dag_self_test"
      return axsOpt.isSome

/-- Certify a list of untrusted proposals from `deduce.py`, returning `(accepted, rejectedCount)`. -/
def certifyProposals (env : Environment) (proposals : List ProposalEntry)
    (ctxMap : Std.HashMap String ContextNode) (thmByDecl : Std.HashMap Name DiscoveredTheorem)
    (templates : List ClaimTemplateSpec) (witnesses : List WitnessCandidate) :
    CertM (List CertifiedProposal × Nat) := do
  let mut accepted : List CertifiedProposal := []
  let mut rejected : Nat := 0
  let mut seenStepKeys : Std.HashSet String := {}
  for prop in proposals do
    -- Reject duplicate step lists or duplicate steps inside one proposal
    let dedupSteps := prop.steps.eraseDups
    if dedupSteps.length != prop.steps.length || prop.steps.length < 2 then
      rejected := rejected + 1
      continue
    let stepKey := s!"{prop.contextId}|" ++ (",".intercalate (prop.steps.map toString))
    if seenStepKeys.contains stepKey then
      rejected := rejected + 1
      continue
    let some ctxNode := ctxMap.get? prop.contextId
      | do rejected := rejected + 1; continue
    -- Verify every step exists, is clean (pure Expr shape), and has req_typeclasses ⊆ ctx.activeStructs
    let mut stepsOk := true
    let mut stepDetails : List (Name × List String × List String × List String) := []
    let mut allStepReqTCs : List String := []
    for sn in prop.steps do
      let clean ← runMetaIO env (isProposalStepCleanMeta env sn)
      if !clean then stepsOk := false; break
      match thmByDecl.get? sn with
      | some dt =>
          let pIds := dedupSorted (dt.premises.map (·.propId))
          let missingTC := dt.reqTypeclasses.filter fun tc => !ctxNode.activeStructs.contains tc
          if !missingTC.isEmpty then stepsOk := false; break
          allStepReqTCs := allStepReqTCs ++ dt.reqTypeclasses
          stepDetails := stepDetails ++ [(sn, pIds, dt.sideConditionIds, dt.reqTypeclasses)]
      | none =>
          -- Step not in discovered theorems map: strictly audit + extract real MetaM typeclasses!
          let auditOk ← try
            let _ ← auditDecl env sn
            if let some (.thmInfo _) := env.find? sn then
              kernelVerifyIsTheorem env sn
            pure true
          catch _ => pure false
          if !auditOk then stepsOk := false; break
          let snReqTCs ← runMetaIO env do
            let some ci := env.find? sn | return ([] : List String)
            withCleanTelescope ci.type fun xs body => do
              let mut rawPrems : Array Expr := #[]
              for x in xs do
                let d ← x.fvarId!.getDecl
                let xTy ← instantiateMVars d.type
                if d.binderInfo.isInstImplicit then
                  if isPropTypeclassPremiseHead (exprHeadConst xTy) then
                    rawPrems := rawPrems.push xTy
                else if ← isProp xTy then
                  rawPrems := rawPrems.push xTy
              let (_, canonLCtx) ← initSequentAlpha xs (rawPrems.push body)
              withLCtx canonLCtx (← getLocalInstances) do
                let mut tcs : List String := []
                for x in xs do
                  let d ← x.fvarId!.getDecl
                  if d.binderInfo.isInstImplicit then
                    let s ← ppStr (← instantiateMVars d.type)
                    unless tcs.contains s do tcs := tcs ++ [s]
                return dedupSorted tcs
          let missingTC := snReqTCs.filter fun tc => !ctxNode.activeStructs.contains tc
          if !missingTC.isEmpty then stepsOk := false; break
          allStepReqTCs := allStepReqTCs ++ snReqTCs
          stepDetails := stepDetails ++ [(sn, [], [], snReqTCs)]
    if !stepsOk then
      rejected := rejected + 1
      continue

    -- Synthesize closed proof term in MetaM (bounded heartbeat budget; timeout cleanly rejects proposal)
    let synthOpt := (← runMetaIOBudget env 400000 (synthesizeNativeChainMeta env prop.steps)).join
    let some sc := synthOpt
      | do rejected := rejected + 1; continue

    -- Submit directly to Lean kernel (`env.addDeclCore`) + Tarjan-audit ALL constants in `sc.value ∪ sc.type`!
    let axsOpt ← kernelVerifySynthesized env sc.levelParams sc.type sc.value s!"proposal:{prop.id}"
    let some synthAxs := axsOpt
      | do rejected := rejected + 1; continue

    let finalDecl := prop.steps.getLast!
    let some (prems, distNonDefEq, sideIds, scReqTCs, cPropId, cMinCtx, cHead, cTarget,
         cCanon, cPretty, cReqTCs, tmpl) ←
      runMetaIOBudget env 400000 (inspectSynthesizedExprMeta env sc.type prop.contextId finalDecl templates)
      | do rejected := rejected + 1; continue

    -- Enforce `#20` #3: `sc_req_tc ∪ step_req_tc ⊆ ctx.active_structs`, no reflexive tautology,
    -- and no spurious premise collapse (`premIds.length == distNonDefEq`)!
    let combinedReqTCs := dedupSorted (scReqTCs ++ allStepReqTCs)
    let missingScTC := combinedReqTCs.filter fun tc => !ctxNode.activeStructs.contains tc
    let premIds := dedupSorted (prems.map (·.propId))
    if !missingScTC.isEmpty || premIds.contains cPropId || premIds.length != distNonDefEq then
      rejected := rejected + 1
      continue

    -- Require strict Tier-A `env.addDeclCore` non-vacuity verification on full `(levelParams, type, value)`!
    let witRes ← checkSynthesizedNonVacuity env prop.id prop.contextId sc.levelParams sc.type sc.value witnesses
    if !witRes.kernelCertified then
      rejected := rejected + 1
      continue
    let some wDecl := witRes.witnessDecl
      | do rejected := rejected + 1; continue

    seenStepKeys := seenStepKeys.insert stepKey
    let allAxs := dedupSorted (synthAxs ++ witRes.witnessAxioms)
    let (libDecls, libDeclCnt) := collectLibraryDeclsWithCount env prop.steps
    accepted := accepted ++ [{
      proposalId := prop.id
      contextId := prop.contextId
      steps := prop.steps
      stepDetails := stepDetails
      premises := prems
      distinctNonDefEqPremiseCount := distNonDefEq
      sideConditionIds := sideIds
      reqTypeclasses := combinedReqTCs
      conclPropId := cPropId
      conclMinCtx := cMinCtx
      conclHead := cHead
      conclTargetHead := cTarget
      conclCanonicalAst := cCanon
      conclPretty := cPretty
      conclReqTypeclasses := cReqTCs
      claimTemplate := tmpl
      axioms := allAxs
      usedLibDecls := libDecls
      usedLibDeclCount := libDeclCnt
      witnessDecl := wDecl
    }]
  return (accepted, rejected)

end OpenTheory.Generative.Engine
