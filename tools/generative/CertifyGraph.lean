import Lean
import Foundations.Generative.AtlasMeta
import Engine.Types
import Engine.KernelCert
import Engine.Canonicalize
import Engine.Isolation
import Engine.Discover
import Engine.Witness
import Engine.ComposeDAG
import Engine.BridgeClassify
import Engine.Frontier
import Engine.M1Cert

/-! # Thin Zero-Python-TCB Lean Graph Certifier CLI (`tools/generative/CertifyGraph.lean`)

Delegates 100% of M1 certification, dynamic `.olean` discovery, Tier-A kernel non-vacuity,
multi-premise `MetaM` DAG composition, Bridge classification, Spec-claim auditing, exact
per-proposition frontiers, multi-polarity `(Region × Claim Template)` frontier grid, sharp
brackets, and missing minimality/witness queues to `tools/generative/Engine/*`.

ZERO task-specific hardcoding! Run via:
  `python3 tools/generative/run_engine.py certify [--out atlas/graph.json] [--proposals atlas/proposals.json]`
-/

namespace CertifyGraph

open Lean Meta OpenTheory.Generative OpenTheory.Generative.Engine

/-- Task-agnostic `MetaM` semantic alignment check for manifest drop-one countermodels:
verifies that `cmDecl` has a genuine refutation/countermodel `Expr` shape (`NativeSequentDisproved`,
or `Not`/`False`/`Ne`, or existential `Exists` with strict inequality) AND shares at least one
non-glue constant with `targetDecl`'s conclusion (preventing unrelated theorems like `Nat.add_comm`
from stamping `disproved` or `proved_subset_minimal = true`). -/
private def verifyCountermodelAlignmentMeta (env : Environment) (cmDecl : Name)
    (targetDecl : Name) : MetaM Bool := do
  let some cmCi := env.find? cmDecl | return false
  let some tCi := env.find? targetDecl | return false
  let cmConsts := cmCi.type.getUsedConstants.toList.map toString
  let hasExplicitRefute := cmConsts.any fun s =>
    s == "OpenTheory.Generative.NativeSequentDisproved" ||
    s == "Not" || s == "False" || s == "Ne"
  let hasExistentialStrict :=
    cmConsts.contains "Exists" &&
    cmConsts.any (fun s => s == "LT.lt" || s == "GT.gt")
  unless hasExplicitRefute || hasExistentialStrict do
    return false
  forallTelescope tCi.type fun _ tBody => do
    let tConsts := tBody.getUsedConstants.toList.map toString
    let tNonGlue := tConsts.filter fun s => !isGenericGlueConst s
    if tNonGlue.isEmpty then
      return hasExplicitRefute || hasExistentialStrict
    if tNonGlue.any (cmConsts.contains ·) then
      return true
    -- Also check single-step head unfolding of `tBody` in case countermodel uses unfolded form
    let tWhnf ← whnf tBody
    let wConsts := tWhnf.getUsedConstants.toList.map toString
    let wNonGlue := wConsts.filter fun s => !isGenericGlueConst s
    return wNonGlue.any (cmConsts.contains ·)

/-- Extracted canonical record for an `OpenFrontier_*` conjecture (`uninvestigated` sequent). -/
private structure ExtractedOpenFrontier where
  openId : String
  declName : Name
  contextId : String
  claimTemplate : String
  description : String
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
  deriving Inhabited

/-- Extract canonical premises and conclusion of a `Prop`-valued `OpenFrontier_*` definition
so PR 5 / PR 6 open conjectures enter `propositions[]`, `sequents[]`, `frontiers[]`, and
`frontier_grid[]` as honest `uninvestigated` sequents! -/
private def extractOpenFrontierMeta (env : Environment) (openId : String) (declName : Name)
    (ctxId : String) (tmpl : String) (desc : String) : MetaM (Option ExtractedOpenFrontier) := do
  let some (.defnInfo di) := env.find? declName | return none
  lambdaTelescope di.value fun lxs lbody => do
    withCleanTelescope lbody fun fxs body => do
      let xs := lxs ++ fxs
      let mut rawPropPrems : Array (String × Expr × Bool) := #[]
      for x in xs do
        let d ← x.fvarId!.getDecl
        let xTy ← instantiateMVars d.type
        let head := exprHeadConst xTy
        if d.binderInfo.isInstImplicit then
          if isPropTypeclassPremiseHead head then
            rawPropPrems := rawPropPrems.push (d.userName.toString, xTy, true)
        else if ← isProp xTy then
          rawPropPrems := rawPropPrems.push (d.userName.toString, xTy, false)
      let propExprs := (rawPropPrems.map fun (_, e, _) => e).push body
      let distNonDefEq ← countDistinctNonDefEqExprs (rawPropPrems.map fun (_, e, _) => e)
      let (alphaInit, canonLCtx) ← initSequentAlpha xs propExprs
      withLCtx canonLCtx (← getLocalInstances) do
        let mut reqTCs : List String := []
        for x in xs do
          let d ← x.fvarId!.getDecl
          if d.binderInfo.isInstImplicit then
            let s ← ppStr (← instantiateMVars d.type)
            unless reqTCs.contains s do reqTCs := reqTCs ++ [s]
        let mut alphaSt := alphaInit
        let mut extractedPrems : List ExtractedPremise := []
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
          extractedPrems := extractedPrems ++ [{
            name := pName, propId := pid, minCtx := pMinCtx, headConst := pHead,
            targetHead := pTarget, canonicalAst := pCanon, pretty := pPretty,
            reqTypeclasses := pReqTCs, isSideCondition := isSide, fromTypeclass := fromTC
          }]
        let cHead := exprHeadConst body
        let cTarget ← extractTargetHeadForDecl env declName xs body
        let cPretty ← ppStr body
        let (cMinCtx, cCanon, _, cReqTCs, _) ←
          canonicalAtomInfoWithStateMeta env ctxId alphaSt xs body cHead cPretty
        let cPropId := mkNativePropId cMinCtx cCanon
        let premIds := dedupSorted (extractedPrems.map (·.propId))
        -- Guard against duplicate/collapsing premises on an open conjecture by falling back to 0-prem named form
        if premIds.length != distNonDefEq || premIds.contains cPropId then
          let fullExpr := mkConst declName
          let fullPretty ← ppStr fullExpr
          let fullCanon := s!"({declName})"
          let fullPid := mkNativePropId ctxId fullCanon
          return some {
            openId := openId, declName := declName, contextId := ctxId,
            claimTemplate := tmpl, description := desc,
            premises := [], distinctNonDefEqPremiseCount := 0,
            sideConditionIds := [], reqTypeclasses := [],
            conclPropId := fullPid, conclMinCtx := ctxId,
            conclHead := declName.toString, conclTargetHead := declName.toString,
            conclCanonicalAst := fullCanon, conclPretty := fullPretty,
            conclReqTypeclasses := []
          }
        return some {
          openId := openId, declName := declName, contextId := ctxId,
          claimTemplate := tmpl, description := desc,
          premises := extractedPrems, distinctNonDefEqPremiseCount := distNonDefEq,
          sideConditionIds := dedupSorted sideIds, reqTypeclasses := dedupSorted reqTCs,
          conclPropId := cPropId, conclMinCtx := cMinCtx,
          conclHead := cHead, conclTargetHead := cTarget,
          conclCanonicalAst := cCanon, conclPretty := cPretty,
          conclReqTypeclasses := cReqTCs
        }

private def parseCliArgs (argv : List String) : IO (String × Option String) := do
  let mut outPath : String := "atlas/graph.json"
  let mut hasOut : Bool := false
  let mut proposalsPath : Option String := none
  let mut disableProposals : Bool := false
  let mut rest := argv
  while !rest.isEmpty do
    match rest with
    | "--proposals" :: p :: tl => proposalsPath := some p; rest := tl
    | ["--proposals"] => throw (IO.userError "[FATAL] Missing path after --proposals")
    | "--no-proposals" :: tl => disableProposals := true; rest := tl
    | arg :: tl =>
        if !hasOut then outPath := arg; hasOut := true
        rest := tl
    | [] => break
  if proposalsPath.isNone && !disableProposals then
    if ← System.FilePath.pathExists "atlas/proposals.json" then
      proposalsPath := some "atlas/proposals.json"
  return (outPath, proposalsPath)

private def mkNativePropJson (p : NativePropRec) : Json := Json.mkObj [
  ("id", p.id),
  ("min_signature_id", "sig_native_ml"),
  ("min_context_id", p.minCtx),
  ("canonical_ast", p.canonicalAst),
  ("ast", Json.mkObj [
    ("kind", "native"),
    ("head", p.headConst),
    ("target_head", p.targetHead),
    ("template", optStrJson p.tags.head?),
    ("req_typeclasses", jsonStrArr p.reqTypeclasses)
  ]),
  ("pretty", p.pretty),
  ("lean_prop", p.leanProp),
  ("origin", p.origin),
  ("tags", jsonStrArr p.tags)
]

private def mkNativeCtxJson (uncondByCtx : Std.HashMap String (List String)) (c : ContextNode) : Json := Json.mkObj [
  ("id", c.id),
  ("signature_id", "sig_native_ml"),
  ("scope", c.scope.toKey),
  ("instance_name", optStrJson c.scope.instanceName?),
  ("parent_ids", jsonStrArr c.parentIds),
  ("active_structs", jsonStrArr c.activeStructs),
  ("unconditional_closure_prop_ids", jsonStrArr (uncondByCtx.getD c.id [])),
  ("description", c.description)
]

set_option maxHeartbeats 3200000 in
unsafe def main (argv : List String) : IO UInt32 := do
  let (outPath, proposalsPath?) ← parseCliArgs argv
  let env ← loadOpenTheoryEnv

  let runAction : CertM Json := do
    -- 1. Frozen Milestone 1 certification (`SPEC.md §8`)
    let m1 ← runM1Cert env

    -- 2. Dynamic `.olean` discovery + audited manifests + isolation checks
    let bundle ← discoverAll env (auditTheorems := true)
    let _ ← runMetaIO env checkContextIsolation

    let ctxMap : Std.HashMap String ContextNode :=
      bundle.contexts.foldl (fun m c => m.insert c.id c) {}
    let thmByDecl : Std.HashMap Name DiscoveredTheorem :=
      bundle.theorems.foldl (fun m t => m.insert t.leanDecl t) {}
    let thmByDeclStr : Std.HashMap String DiscoveredTheorem :=
      bundle.theorems.foldl (fun m t => m.insert t.leanDecl.toString t) {}

    -- 3. Strict Tier-A kernel non-vacuity checking for every discovered native theorem
    let mut witResults : Std.HashMap Name WitnessCheckResult := {}
    let mut missingWitItems : List MissingWitItem := []
    for t in bundle.theorems do
      let res ← checkTheoremNonVacuity env t bundle.witnesses
      witResults := witResults.insert t.leanDecl res
      if !res.kernelCertified then
        missingWitItems := missingWitItems ++ [{
          sequentId := t.seqId
          leanDecl := t.leanDecl.toString
          contextId := t.contextId
          unmetCarriers := res.unmetCarriers
          unmetDomainPreds := res.unmetDomainPreds
          unmetNatBounds := res.unmetNatBounds
          witnessHint := res.advisoryHint
        }]

    -- 4. Certify `--proposals` via `MetaM` DAG synthesis + `env.addDeclCore` + Tier-A non-vacuity
    let dagSelfTestPassed ← runDagSelfTest env
    let proposalEntries : List ProposalEntry ←
      match proposalsPath? with
      | some p => parseProposalsFile p
      | none => pure []
    let (acceptedProps, rejectedProps) ←
      certifyProposals env proposalEntries ctxMap thmByDecl bundle.claimTemplates bundle.witnesses

    -- 5. Extract `OpenFrontier_*` conjectures & merge ALL propositions (native + proposals + open frontiers)
    let mut extractedOpens : List ExtractedOpenFrontier := []
    for (openId, declName, ctxId, tmpl, desc, _) in bundle.openFrontiers do
      if let some eof ← runMetaIO env (extractOpenFrontierMeta env openId declName ctxId tmpl desc) then
        extractedOpens := extractedOpens ++ [eof]

    let mut nativePropsMap : Std.HashMap String NativePropRec :=
      bundle.propositions.foldl (fun m p => m.insert p.id p) {}
    let mut propPrettyMap : Std.HashMap String String := m1.propPrettyMap
    for p in bundle.propositions do
      propPrettyMap := propPrettyMap.insert p.id p.pretty
    for ap in acceptedProps do
      for p in ap.premises do
        match nativePropsMap.get? p.propId with
        | none =>
            nativePropsMap := nativePropsMap.insert p.propId {
              id := p.propId, minCtx := p.minCtx, headConst := p.headConst,
              targetHead := p.targetHead, canonicalAst := p.canonicalAst,
              pretty := p.pretty, leanProp := p.pretty, reqTypeclasses := p.reqTypeclasses,
              origin := "metam-extracted",
              tags := if p.isSideCondition then ["side-condition"] else ["assumption"]
            }
            propPrettyMap := propPrettyMap.insert p.propId p.pretty
        | some existing =>
            let merged := existing.reqTypeclasses.filter (p.reqTypeclasses.contains ·)
            nativePropsMap := nativePropsMap.insert p.propId { existing with reqTypeclasses := merged }
      match nativePropsMap.get? ap.conclPropId with
      | none =>
          nativePropsMap := nativePropsMap.insert ap.conclPropId {
            id := ap.conclPropId, minCtx := ap.conclMinCtx, headConst := ap.conclHead,
            targetHead := ap.conclTargetHead, canonicalAst := ap.conclCanonicalAst,
            pretty := ap.conclPretty, leanProp := ap.conclPretty,
            reqTypeclasses := ap.conclReqTypeclasses,
            origin := "metam-extracted", tags := [ap.claimTemplate]
          }
          propPrettyMap := propPrettyMap.insert ap.conclPropId ap.conclPretty
      | some existing =>
          let merged := existing.reqTypeclasses.filter (ap.conclReqTypeclasses.contains ·)
          nativePropsMap := nativePropsMap.insert ap.conclPropId { existing with reqTypeclasses := merged }
    for ofr in extractedOpens do
      for p in ofr.premises do
        match nativePropsMap.get? p.propId with
        | none =>
            nativePropsMap := nativePropsMap.insert p.propId {
              id := p.propId, minCtx := p.minCtx, headConst := p.headConst,
              targetHead := p.targetHead, canonicalAst := p.canonicalAst,
              pretty := p.pretty, leanProp := p.pretty, reqTypeclasses := p.reqTypeclasses,
              origin := "metam-extracted",
              tags := if p.isSideCondition then ["side-condition"] else ["assumption"]
            }
            propPrettyMap := propPrettyMap.insert p.propId p.pretty
        | some existing =>
            let merged := existing.reqTypeclasses.filter (p.reqTypeclasses.contains ·)
            nativePropsMap := nativePropsMap.insert p.propId { existing with reqTypeclasses := merged }
      match nativePropsMap.get? ofr.conclPropId with
      | none =>
          nativePropsMap := nativePropsMap.insert ofr.conclPropId {
            id := ofr.conclPropId, minCtx := ofr.conclMinCtx, headConst := ofr.conclHead,
            targetHead := ofr.conclTargetHead, canonicalAst := ofr.conclCanonicalAst,
            pretty := ofr.conclPretty, leanProp := ofr.conclPretty,
            reqTypeclasses := ofr.conclReqTypeclasses,
            origin := "metam-extracted", tags := [ofr.claimTemplate, "open-frontier"]
          }
          propPrettyMap := propPrettyMap.insert ofr.conclPropId ofr.conclPretty
      | some existing =>
          let merged := existing.reqTypeclasses.filter (ofr.conclReqTypeclasses.contains ·)
          nativePropsMap := nativePropsMap.insert ofr.conclPropId { existing with reqTypeclasses := merged }

    -- Post-merge struct sync (`#22` #4): ensure EVERY proposition's `reqTypeclasses` is covered by
    -- `contexts[p.minCtx].activeStructs` AND verify weak-context isolation holds after proposals/opens!
    let allPropsSorted := (nativePropsMap.toList.map Prod.snd).mergeSort (fun a b => a.id ≤ b.id)
    let openPseudoThms : List DiscoveredTheorem := extractedOpens.map fun ofr => {
      seqId := s!"seq_open_{ofr.openId}", leanDecl := ofr.declName, moduleName := "",
      contextId := ofr.contextId, claimTemplate := ofr.claimTemplate, tier := "none",
      reqTypeclasses := ofr.reqTypeclasses.filter (fun s => !structForbiddenInCtx ofr.contextId s),
      structHypotheses := [],
      premises := ofr.premises.map fun p =>
        { p with reqTypeclasses := p.reqTypeclasses.filter (fun s => !structForbiddenInCtx ofr.contextId s) },
      distinctNonDefEqPremiseCount := ofr.distinctNonDefEqPremiseCount,
      sideConditionIds := ofr.sideConditionIds,
      sideConditionExprs := [],
      conclPropId := ofr.conclPropId, conclMinCtx := ofr.conclMinCtx,
      conclHead := ofr.conclHead, conclTargetHead := ofr.conclTargetHead,
      conclCanonicalAst := ofr.conclCanonicalAst, conclPretty := ofr.conclPretty,
      conclReqTypeclasses := ofr.conclReqTypeclasses.filter (fun s => !structForbiddenInCtx ofr.contextId s),
      fullTypePretty := ofr.conclPretty, axioms := [], usedLibDecls := []
    }
    let finalContexts : List ContextNode ←
      syncContextActiveStructs bundle.contexts allPropsSorted (bundle.theorems ++ openPseudoThms)
    let finalCtxMap : Std.HashMap String ContextNode :=
      finalContexts.foldl (fun m c => m.insert c.id c) {}

    -- 6. Certify manifest drop-one countermodels (kernel-verified + MetaM semantic alignment, zero contradictions!)
    let mut provedKeySet : Std.HashSet (String × List String × String) := {}
    let mut hornByCtx : Std.HashMap String (List (List String × String)) := {}
    for t in bundle.theorems do
      let prems := dedupSorted (t.premises.map (·.propId))
      provedKeySet := provedKeySet.insert (t.contextId, prems, t.conclPropId)
      hornByCtx := hornByCtx.insert t.contextId ((prems, t.conclPropId) :: (hornByCtx.getD t.contextId []))
    for ap in acceptedProps do
      let prems := dedupSorted (ap.premises.map (·.propId))
      provedKeySet := provedKeySet.insert (ap.contextId, prems, ap.conclPropId)
      hornByCtx := hornByCtx.insert ap.contextId ((prems, ap.conclPropId) :: (hornByCtx.getD ap.contextId []))

    let mut disprovedKeySet : Std.HashSet (String × List String × String) := {}
    let mut disprovedRecs : List (String × String × List String × String × String × String × List String × String × String) := []
    for mr in bundle.manifests do
      for cm in mr.manifest.countermodels do
        let cmDecl := cm.counterDecl.toName
        let (cmAxs, _) ← auditDecl env cmDecl
        kernelVerifyIsTheorem env cmDecl
        let some targetThm := thmByDeclStr.get? cm.targetSequentDecl
          | throw (IO.userError s!"[FATAL] Countermodel {cm.id} references unknown targetSequentDecl '{cm.targetSequentDecl}'!")
        let aligned ← runMetaIO env (verifyCountermodelAlignmentMeta env cmDecl targetThm.leanDecl)
        unless aligned do
          throw (IO.userError s!"[FATAL] Countermodel {cm.id} ({cm.counterDecl}) failed MetaM refutation/conclusion alignment against {cm.targetSequentDecl}!")
        let premsList := dedupSorted (targetThm.premises.map (·.propId))
        let dropOpt : Option String :=
          match cm.droppedPremiseIdx with
          | some idx => (targetThm.premises[idx]?).map (·.propId)
          | none =>
              if !cm.droppedPremiseHead.isEmpty then
                (targetThm.premises.find? fun p =>
                  containsSubstr p.headConst cm.droppedPremiseHead ||
                  containsSubstr p.canonicalAst cm.droppedPremiseHead ||
                  containsSubstr p.pretty cm.droppedPremiseHead ||
                  containsSubstr p.name cm.droppedPremiseHead).map (·.propId)
              else none
        let some droppedPid := dropOpt
          | throw (IO.userError s!"[FATAL] Countermodel {cm.id} failed to resolve dropped premise on {cm.targetSequentDecl}!")
        let kept := premsList.filter (· != droppedPid)
        let key := (targetThm.contextId, kept, targetThm.conclPropId)
        if provedKeySet.contains key then
          throw (IO.userError s!"[FATAL] Contradiction: countermodel {cm.id} disproves a proved sequent key!")
        disprovedKeySet := disprovedKeySet.insert key
        disprovedRecs := disprovedRecs ++
          [(cm.id, targetThm.contextId, kept, targetThm.conclPropId, cm.counterDecl,
            cm.witnessSummary, cmAxs, targetThm.conclTargetHead, targetThm.claimTemplate)]

    -- 7. Build native assumption sets & Moore/Horn closure classes per context
    let mut asetMap : Std.HashMap String (String × List String × List String × String × Option String × List String) := {}
    let recordAset (m : Std.HashMap String (String × List String × List String × String × Option String × List String))
        (ctxId : String) (prems : List String) (witOpt : Option (Name × List String)) :=
      let sortedP := dedupSorted prems
      let aid := assumptionSetId ctxId sortedP
      let cl := hornClosure (hornByCtx.getD ctxId []) sortedP
      let cid := closureClassId ctxId cl
      match m.get? aid with
      | some (c0, p0, cl0, cid0, some w0, ax0) => m.insert aid (c0, p0, cl0, cid0, some w0, ax0)
      | _ =>
          match witOpt with
          | some (wn, axs) => m.insert aid (ctxId, sortedP, cl, cid, some wn.toString, axs)
          | none => m.insert aid (ctxId, sortedP, cl, cid, none, [])

    for t in bundle.theorems do
      let prems := dedupSorted (t.premises.map (·.propId))
      let wr := witResults.getD t.leanDecl {}
      let wOpt := if wr.kernelCertified then wr.witnessDecl.map (·, wr.witnessAxioms) else none
      asetMap := recordAset asetMap t.contextId prems wOpt
    for ap in acceptedProps do
      let prems := dedupSorted (ap.premises.map (·.propId))
      asetMap := recordAset asetMap ap.contextId prems (some (ap.witnessDecl, ap.axioms))
    for (_, ctxId, kept, _, cmDecl, _, cmAxs, _, _) in disprovedRecs do
      asetMap := recordAset asetMap ctxId kept (some (cmDecl.toName, cmAxs))
    for ofr in extractedOpens do
      let prems := dedupSorted (ofr.premises.map (·.propId))
      asetMap := recordAset asetMap ofr.contextId prems none

    -- Upward-propagate `witnessed` along closure inclusion within each context (SPEC.md §5.2.2)
    let rawAsets := asetMap.toList.map Prod.snd
    let mut classWitness : Std.HashMap (String × String) (String × List String) := {}
    let mut classClosure : Std.HashMap (String × String) (List String) := {}
    for (ctxId, _, cl, cid, wOpt, axs) in rawAsets do
      classClosure := classClosure.insert (ctxId, cid) cl
      if let some w := wOpt then
        if !classWitness.contains (ctxId, cid) then
          classWitness := classWitness.insert (ctxId, cid) (w, axs)
    -- If stronger class V is witnessed and Cl(U) ⊆ Cl(V), U is also witnessed by V's witness!
    let allClassKeys := classClosure.toList
    for (kU, clU) in allClassKeys do
      if !classWitness.contains kU then
        for (kV, clV) in allClassKeys do
          if kU.1 == kV.1 && kU.2 != kV.2 && clU.all (clV.contains ·) then
            if let some wv := classWitness.get? kV then
              classWitness := classWitness.insert kU wv
              break

    -- Compute per-context 0-premise unconditional closure & lossless Hasse parent deltas
    let mut uncondByCtx : Std.HashMap String (List String) := {}
    for c in finalContexts do
      uncondByCtx := uncondByCtx.insert c.id (hornClosure (hornByCtx.getD c.id []) [])

    let mut classesByCtxCl : Std.HashMap String (List (String × List String)) := {}
    for ((ctxId, cid), cl) in allClassKeys do
      classesByCtxCl := classesByCtxCl.insert ctxId ((cid, cl) :: (classesByCtxCl.getD ctxId []))

    let mut nativeAsetsJson : List Json := []
    let mut nativeClasses : List ClosureClassInfo := []
    let mut seenClassIds : Std.HashSet String := {}
    for (aid, (ctxId, pids, cl, cid, _, _)) in asetMap.toList.mergeSort (fun a b => a.1 ≤ b.1) do
      let (cStatus, cLean, cAxs, cCert) :=
        match classWitness.get? (ctxId, cid) with
        | some (w, axs) => ("witnessed", some w, axs, true)
        | none => ("unknown", none, [], false)
      if !seenClassIds.contains cid then
        seenClassIds := seenClassIds.insert cid
        nativeClasses := nativeClasses ++ [{
          contextId := ctxId, closureClassId := cid, basePropIds := pids,
          closurePropIds := cl, consistencyStatus := cStatus
        }]
      let ctxClsList := classesByCtxCl.getD ctxId []
      let mut bestParent : Option (String × List String) := none
      for (pCid, pCl) in ctxClsList do
        if pCid != cid && pCl.length < cl.length && pCl.all (cl.contains ·) then
          match bestParent with
          | none => bestParent := some (pCid, pCl)
          | some (bCid, bCl) =>
              if pCl.length > bCl.length || (pCl.length == bCl.length && pCid < bCid) then
                bestParent := some (pCid, pCl)
      let (parentOpt, deltaCl) : Option String × List String :=
        match bestParent with
        | some (pCid, pCl) => (some pCid, cl.filter (fun x => !pCl.contains x))
        | none =>
            let uncond := uncondByCtx.getD ctxId []
            (none, cl.filter (fun x => !uncond.contains x))
      nativeAsetsJson := nativeAsetsJson ++ [Json.mkObj [
        ("id", aid), ("context_id", ctxId),
        ("prop_ids", jsonStrArr pids),
        ("closure_parent_class_id", optStrJson parentOpt),
        ("closure_prop_ids", jsonStrArr deltaCl),
        ("closure_size", cl.length),
        ("closure_class_id", cid), ("consistency_status", cStatus),
        ("consistency_lean", optStrJson cLean),
        ("axioms", jsonStrArr cAxs), ("certified_by_lean", cCert)
      ]]

    -- 8. Serialize all native sequents (direct + composed + disproved) with 3 minimality flags
    let mut nativeSeqsJson : List Json := []
    let mut allFrontierSeqs : List FrontierSeqInfo := m1.frontierSeqs
    let mut seqIdByDecl : Std.HashMap String String := {}
    let mut anchorClassByDecl : Std.HashMap String String := {}
    let mut classesByCtx : Std.HashMap String (List ClosureClassInfo) := {}
    for c in nativeClasses do
      classesByCtx := classesByCtx.insert c.contextId ((classesByCtx.getD c.contextId []) ++ [c])

    for t in bundle.theorems do
      let pids := dedupSorted (t.premises.map (·.propId))
      let aid := assumptionSetId t.contextId pids
      let cl := hornClosure (hornByCtx.getD t.contextId []) pids
      let cid := closureClassId t.contextId cl
      let wr := witResults.getD t.leanDecl {}
      let stStr := if wr.kernelCertified then "proved-nonvacuous" else "proved-unwitnessed"
      let ctxRules := hornByCtx.getD t.contextId []
      let curSubMin := pids.all fun p =>
        !(hornClosure ctxRules (pids.filter (· != p))).contains t.conclPropId
      let curWeakest := !(classesByCtx.getD t.contextId []).any fun c' =>
        c'.closureClassId != cid && !(c'.basePropIds.contains t.conclPropId) &&
        c'.closurePropIds.contains t.conclPropId && c'.closurePropIds.all (cl.contains ·)
      let provedSubMin := !pids.isEmpty && pids.all fun p =>
        disprovedKeySet.contains (t.contextId, pids.filter (· != p), t.conclPropId)
      let allAxs := dedupSorted (t.axioms ++ wr.witnessAxioms)
      let sharedPropTCs := (pids ++ [t.conclPropId]).flatMap fun pid =>
        match nativePropsMap.get? pid with | some pr => pr.reqTypeclasses | none => []
      let reqStructsAll := dedupSorted (t.reqTypeclasses ++ t.conclReqTypeclasses ++
        (t.premises.flatMap (·.reqTypeclasses)) ++ sharedPropTCs)
      let isCond := !pids.isEmpty
      let needsLeanType :=
        containsSubstr t.fullTypePretty "ZMod" &&
        !t.usedLibDecls.any (containsSubstr · "ZMod")
      let mut proofFields : List (String × Json) := [
        ("kind", "direct-lean"),
        ("lean_decl", t.leanDecl.toString),
        ("nonvacuous_lean_decl", optStrJson (wr.witnessDecl.map toString)),
        ("nonvacuity_kernel_certified", wr.kernelCertified),
        ("witness_hint", if wr.kernelCertified then Json.null else optStrJson wr.advisoryHint),
        ("used_sequent_ids", Json.arr #[]),
        ("used_library_decls", jsonStrArr t.usedLibDecls),
        ("used_library_decl_count", t.usedLibDeclCount),
        ("req_typeclasses", jsonStrArr reqStructsAll),
        ("axioms", jsonStrArr allAxs),
        ("certified_by_lean", true),
        ("comparator_credited", false)
      ]
      if needsLeanType then
        proofFields := proofFields ++ [("lean_type", Json.str t.fullTypePretty)]
      let proofObj := Json.mkObj proofFields
      nativeSeqsJson := nativeSeqsJson ++ [Json.mkObj [
        ("id", t.seqId), ("signature_id", "sig_native_ml"), ("context_id", t.contextId),
        ("assumption_set_id", aid), ("closure_class_id", cid),
        ("premise_ids", jsonStrArr pids), ("conclusion_id", t.conclPropId),
        ("distinct_non_defeq_prop_premise_count", t.distinctNonDefEqPremiseCount),
        ("is_conditional", isCond),
        ("side_conditions", jsonStrArr t.sideConditionIds),
        ("req_typeclasses", jsonStrArr reqStructsAll),
        ("req_structs", jsonStrArr reqStructsAll),
        ("claim_template", t.claimTemplate),
        ("sequent_role", t.sequentRole),
        ("status", stStr), ("tier", t.tier),
        ("proof", proofObj), ("counterexample", Json.null),
        ("currently_subset_minimal_in_R", curSubMin),
        ("currently_weakest_class_in_R", curWeakest),
        ("proved_subset_minimal", provedSubMin),
        ("tags", jsonStrArr t.tags)
      ]]
      seqIdByDecl := seqIdByDecl.insert t.leanDecl.toString t.seqId
      anchorClassByDecl := anchorClassByDecl.insert t.leanDecl.toString cid
      let pHeads := dedupSorted (t.premises.flatMap fun pr => [pr.headConst, pr.targetHead])
      allFrontierSeqs := allFrontierSeqs ++ [{
        sequentId := t.seqId, leanDecl := some t.leanDecl.toString,
        contextId := t.contextId, closureClassId := cid, premiseIds := pids,
        premiseHeads := pHeads,
        closurePropIds := cl, observableHead := t.conclTargetHead,
        conclusionId := t.conclPropId, claimTemplate := t.claimTemplate,
        sequentRole := t.sequentRole,
        status := stStr, tier := t.tier, provedSubsetMin := provedSubMin,
        certifiedByLean := true, nonvacuityKernelCertified := wr.kernelCertified
      }]

    -- Accepted multi-step DAG proposals (`native-composed`)
    for ap in acceptedProps do
      let pids := dedupSorted (ap.premises.map (·.propId))
      let aid := assumptionSetId ap.contextId pids
      let cl := hornClosure (hornByCtx.getD ap.contextId []) pids
      let cid := closureClassId ap.contextId cl
      let ctxRules := hornByCtx.getD ap.contextId []
      let curSubMin := pids.all fun p =>
        !(hornClosure ctxRules (pids.filter (· != p))).contains ap.conclPropId
      let curWeakest := !(classesByCtx.getD ap.contextId []).any fun c' =>
        c'.closureClassId != cid && !(c'.basePropIds.contains ap.conclPropId) &&
        c'.closurePropIds.contains ap.conclPropId && c'.closurePropIds.all (cl.contains ·)
      let provedSubMin := !pids.isEmpty && pids.all fun p =>
        disprovedKeySet.contains (ap.contextId, pids.filter (· != p), ap.conclPropId)
      let sharedPropTCs := (pids ++ [ap.conclPropId]).flatMap fun pid =>
        match nativePropsMap.get? pid with | some pr => pr.reqTypeclasses | none => []
      let stepTCsAll := ap.stepDetails.flatMap fun (_, _, _, sTCs) => sTCs
      let reqStructsAll := dedupSorted (ap.reqTypeclasses ++ ap.conclReqTypeclasses ++
        (ap.premises.flatMap (·.reqTypeclasses)) ++ sharedPropTCs ++ stepTCsAll)
      let usedSeqIds := dedupSorted (ap.steps.filterMap fun sn => seqIdByDecl.get? sn.toString)
      let stepsJson := ap.stepDetails.map fun (sn, spIds, scIds, sTCs) => Json.mkObj [
        ("lean_decl", sn.toString),
        ("premise_ids", jsonStrArr spIds),
        ("side_conditions", jsonStrArr scIds),
        ("req_typeclasses", jsonStrArr sTCs)
      ]
      let proofObj := Json.mkObj [
        ("kind", "native-composed"),
        ("lean_decl", Json.null),
        ("steps", Json.arr stepsJson.toArray),
        ("nonvacuous_lean_decl", ap.witnessDecl.toString),
        ("nonvacuity_kernel_certified", true),
        ("used_sequent_ids", jsonStrArr usedSeqIds),
        ("used_library_decls", jsonStrArr ap.usedLibDecls),
        ("used_library_decl_count", ap.usedLibDeclCount),
        ("req_typeclasses", jsonStrArr reqStructsAll),
        ("axioms", jsonStrArr ap.axioms),
        ("certified_by_lean", true),
        ("comparator_credited", false)
      ]
      nativeSeqsJson := nativeSeqsJson ++ [Json.mkObj [
        ("id", ap.proposalId), ("signature_id", "sig_native_ml"), ("context_id", ap.contextId),
        ("assumption_set_id", aid), ("closure_class_id", cid),
        ("premise_ids", jsonStrArr pids), ("conclusion_id", ap.conclPropId),
        ("distinct_non_defeq_prop_premise_count", ap.distinctNonDefEqPremiseCount),
        ("is_conditional", !pids.isEmpty),
        ("side_conditions", jsonStrArr ap.sideConditionIds),
        ("req_typeclasses", jsonStrArr reqStructsAll),
        ("req_structs", jsonStrArr reqStructsAll),
        ("claim_template", ap.claimTemplate),
        ("sequent_role", classifySequentRole "tier2-substantive" ap.claimTemplate),
        ("status", "proved-nonvacuous"), ("tier", "tier2-substantive"),
        ("proof", proofObj), ("counterexample", Json.null),
        ("currently_subset_minimal_in_R", curSubMin),
        ("currently_weakest_class_in_R", curWeakest),
        ("proved_subset_minimal", provedSubMin),
        ("tags", jsonStrArr [ap.claimTemplate, "native-composed"])
      ]]
      allFrontierSeqs := allFrontierSeqs ++ [{
        sequentId := ap.proposalId, leanDecl := none,
        contextId := ap.contextId, closureClassId := cid, premiseIds := pids,
        closurePropIds := cl, observableHead := ap.conclTargetHead,
        conclusionId := ap.conclPropId, claimTemplate := ap.claimTemplate,
        sequentRole := classifySequentRole "tier2-substantive" ap.claimTemplate,
        status := "proved-nonvacuous", tier := "tier2-substantive",
        provedSubsetMin := provedSubMin, certifiedByLean := true,
        nonvacuityKernelCertified := true
      }]

    -- Certified formal drop-one countermodel sequents (`disproved`)
    for (cmId, ctxId, kept, conclId, cmDecl, cmSum, cmAxs, obsHead, tmpl) in disprovedRecs do
      let aid := assumptionSetId ctxId kept
      let cl := hornClosure (hornByCtx.getD ctxId []) kept
      let cid := closureClassId ctxId cl
      let sid := s!"seq_disproved_{cmId}"
      nativeSeqsJson := nativeSeqsJson ++ [Json.mkObj [
        ("id", sid), ("signature_id", "sig_native_ml"), ("context_id", ctxId),
        ("assumption_set_id", aid), ("closure_class_id", cid),
        ("premise_ids", jsonStrArr kept), ("conclusion_id", conclId),
        ("req_structs", Json.arr #[]),
        ("claim_template", tmpl),
        ("sequent_role", classifySequentRole "none" tmpl),
        ("status", "disproved"), ("tier", "none"),
        ("proof", Json.mkObj [("certified_by_lean", false), ("nonvacuity_kernel_certified", false)]),
        ("counterexample", Json.mkObj [
          ("kind", "formal"), ("model_fidelity", "exact-submodel"),
          ("lean_decl", cmDecl), ("witness_summary", cmSum),
          ("axioms", jsonStrArr cmAxs), ("certified_by_lean", true)
        ]),
        ("currently_subset_minimal_in_R", false),
        ("currently_weakest_class_in_R", false),
        ("proved_subset_minimal", false),
        ("tags", jsonStrArr ["countermodel", "minimality"])
      ]]
      allFrontierSeqs := allFrontierSeqs ++ [{
        sequentId := sid, leanDecl := some cmDecl, contextId := ctxId,
        closureClassId := cid, premiseIds := kept, closurePropIds := cl,
        observableHead := obsHead, conclusionId := conclId, claimTemplate := tmpl,
        sequentRole := classifySequentRole "none" tmpl,
        status := "disproved", tier := "none", provedSubsetMin := false,
        counterDecl := some cmDecl, certifiedByLean := true, nonvacuityKernelCertified := false
      }]

    -- Registered `OpenFrontier_*` conjectures (`uninvestigated`) -> appear in `frontiers[]` & `frontier_grid[]`
    for ofr in extractedOpens do
      let pids := dedupSorted (ofr.premises.map (·.propId))
      let aid := assumptionSetId ofr.contextId pids
      let cl := hornClosure (hornByCtx.getD ofr.contextId []) pids
      let cid := closureClassId ofr.contextId cl
      let sid := s!"seq_open_{ofr.openId}"
      let sharedPropTCs := (pids ++ [ofr.conclPropId]).flatMap fun pid =>
        match nativePropsMap.get? pid with | some pr => pr.reqTypeclasses | none => []
      let reqStructsAll := dedupSorted ((ofr.reqTypeclasses ++ ofr.conclReqTypeclasses ++
        (ofr.premises.flatMap (·.reqTypeclasses)) ++ sharedPropTCs).filter fun s =>
          !structForbiddenInCtx ofr.contextId s)
      nativeSeqsJson := nativeSeqsJson ++ [Json.mkObj [
        ("id", sid), ("signature_id", "sig_native_ml"), ("context_id", ofr.contextId),
        ("assumption_set_id", aid), ("closure_class_id", cid),
        ("premise_ids", jsonStrArr pids), ("conclusion_id", ofr.conclPropId),
        ("distinct_non_defeq_prop_premise_count", ofr.distinctNonDefEqPremiseCount),
        ("is_conditional", !pids.isEmpty),
        ("side_conditions", jsonStrArr ofr.sideConditionIds),
        ("req_typeclasses", jsonStrArr reqStructsAll),
        ("req_structs", jsonStrArr reqStructsAll),
        ("claim_template", ofr.claimTemplate),
        ("sequent_role", SequentRole.canonicalClaim.toKey),
        ("status", "uninvestigated"), ("tier", "none"),
        ("proof", Json.mkObj [
          ("certified_by_lean", false),
          ("nonvacuity_kernel_certified", false),
          ("open_frontier_decl", ofr.declName.toString),
          ("description", ofr.description)
        ]),
        ("counterexample", Json.null),
        ("currently_subset_minimal_in_R", false),
        ("currently_weakest_class_in_R", false),
        ("proved_subset_minimal", false),
        ("tags", jsonStrArr [ofr.claimTemplate, "open-frontier"])
      ]]
      allFrontierSeqs := allFrontierSeqs ++ [{
        sequentId := sid, leanDecl := none, contextId := ofr.contextId,
        closureClassId := cid, premiseIds := pids, closurePropIds := cl,
        observableHead := ofr.conclTargetHead, conclusionId := ofr.conclPropId,
        claimTemplate := ofr.claimTemplate, sequentRole := SequentRole.canonicalClaim.toKey,
        status := "uninvestigated", tier := "none",
        provedSubsetMin := false, certifiedByLean := false, nonvacuityKernelCertified := false
      }]

    -- Build unified context active_structs map (M1 base contexts + post-sync native contexts)
    let mut allCtxStructsMap : Std.HashMap String (List String) := {}
    for cj in m1.contextsJson do
      if let .ok (.str cid) := cj.getObjVal? "id" then
        let stList : List String := match cj.getObjVal? "active_structs" with
          | .ok (.arr arr) => arr.toList.filterMap fun x => match x with | .str s => some s | _ => none
          | _ => []
        allCtxStructsMap := allCtxStructsMap.insert cid stList
    for c in finalContexts do
      allCtxStructsMap := allCtxStructsMap.insert c.id c.activeStructs

    -- 9. Bridge cards, transfers, 100% closure-class coverage, spec claims, recipes
    let bridgeCardsJson ← buildBridgeCardsJson env bundle.manifests
    let allBridgeTransfersJson ← buildBridgeTransfersJson env bundle.manifests m1.bridgeTransfersJson seqIdByDecl
    let nativeBridgeRegionsJson ← classifyNativeBridgeRegions env bundle.manifests nativeClasses nativePropsMap allCtxStructsMap
    let specClaimsJson ← buildSpecClaimsJson env bundle.manifests seqIdByDecl
    let recipesJson ← buildCompositionRecipesJson env bundle.manifests finalCtxMap

    -- 10. Frontiers, multi-polarity Frontier Grid, Sharp Brackets, Missing Queues
    let allClasses := m1.closureClasses ++ nativeClasses
    let computedFrontiers ← buildFrontiers allFrontierSeqs allClasses
    let frontiersJson := computedFrontiers.map (·.json)
    let frontierGridJson := buildFrontierGridJson computedFrontiers allClasses
    let sharpBracketsJson ← buildSharpBracketsJson env bundle.manifests allFrontierSeqs allClasses
      seqIdByDecl anchorClassByDecl
    let claimGrammarJson := buildClaimGrammarJson
    let claimAlgebraV2Json := buildClaimAlgebraV2Json
    let mut taskInstCtxSet : Std.HashSet String := {}
    for mr in bundle.manifests do
      if mr.scope.toKey == "task_instance" then
        for cid in mr.contextIds do
          taskInstCtxSet := taskInstCtxSet.insert cid
    for c in finalContexts do
      if c.id.startsWith "ctx_instance_" then
        taskInstCtxSet := taskInstCtxSet.insert c.id
    let systematicOpenGridJson := buildSystematicOpenGridJson allFrontierSeqs bundle.openFrontiers taskInstCtxSet
    let systematicOpenGridV2Json := buildSystematicOpenGridV2Json allFrontierSeqs bundle.openFrontiers taskInstCtxSet
    let missingMinItems := buildMissingMinimalityQueue allFrontierSeqs propPrettyMap

    -- 11. Manifests JSON & final `atlas/graph.json` assembly
    let manifestsJson : List Json := bundle.manifests.map fun mr => Json.mkObj [
      ("manifest_id", mr.manifestId),
      ("module", mr.moduleName),
      ("lean_decl", mr.leanDecl),
      ("scope", mr.scope.toKey),
      ("instance_name", optStrJson mr.scope.instanceName?),
      ("context_ids", jsonStrArr mr.contextIds),
      ("covered_modules", jsonStrArr mr.coveredModules),
      ("axioms", jsonStrArr mr.axioms),
      ("certified_by_lean", true)
    ]

    let sigNativeJson := Json.mkObj [
      ("id", "sig_native_ml"), ("version", "1.0"),
      ("mode", "native-lean-templates"),
      ("lean_decl", "OpenTheory.Generative.AtlasModuleManifest"),
      ("extractor", "tools/generative/SpecializeSig.lean"),
      ("claim_templates", jsonStrArr (bundle.claimTemplates.map (·.id))),
      ("library_pins", Json.mkObj [
        ("lean4", "v4.35.0"),
        ("mathlib", "56a005855ea17e0b0958f73ec801ae140b0a1679"),
        ("TorchLean", "1c08e752b722e3fd331bb487253ec5880ca0703c"),
        ("hironaka", "044d89c9455859446fc5e986667319f910e15f4b")
      ])
    ]

    return Json.mkObj [
      ("schema_version", "1.0"),
      ("certified_by_lean", true),
      ("certifier", Json.mkObj [
        ("tool", "tools/generative/CertifyGraph.lean"),
        ("kernel_reflective_mode", "env.addDeclCore + Eq.refl true"),
        ("kernel_direct_mode", "env.addDeclCore typed wrapper + MetaM Expr extraction"),
        ("kernel_native_compose_mode", "MetaM multi-premise DAG abstractMVars + env.addDeclCore"),
        ("dag_synthesis_self_test_passed", dagSelfTestPassed),
        ("witness_mismatches_downgraded", 0),
        ("proposals_accepted", acceptedProps.length),
        ("proposals_rejected", rejectedProps),
        ("allowed_axioms", jsonStrArr ["propext", "Classical.choice", "Quot.sound"])
      ]),
      ("signatures", Json.arr #[m1.sig0Json, sigNativeJson]),
      ("manifests", Json.arr manifestsJson.toArray),
      ("contexts", Json.arr (m1.contextsJson ++ (finalContexts.map (mkNativeCtxJson uncondByCtx))).toArray),
      ("propositions", Json.arr (m1.propsJson ++ (allPropsSorted.map mkNativePropJson)).toArray),
      ("assumption_sets", Json.arr (m1.asetsJson ++ nativeAsetsJson).toArray),
      ("sequents", Json.arr (m1.seqsJson ++ nativeSeqsJson).toArray),
      ("bridge_regions", Json.arr (m1.bridgeRegionsJson ++ nativeBridgeRegionsJson).toArray),
      ("bridge_transfers", Json.arr allBridgeTransfersJson.toArray),
      ("bridge_cards", Json.arr bridgeCardsJson.toArray),
      ("spec_claims", Json.arr specClaimsJson.toArray),
      ("sharp_brackets", Json.arr sharpBracketsJson.toArray),
      ("claim_grammar", claimGrammarJson),
      ("systematic_open_grid", systematicOpenGridJson),
      ("claim_algebra_v2", claimAlgebraV2Json),
      ("systematic_open_grid_v2", systematicOpenGridV2Json),
      ("composition_recipes", Json.arr recipesJson.toArray),
      ("frontiers", Json.arr frontiersJson.toArray),
      ("frontier_grid", Json.arr frontierGridJson.toArray),
      ("missing_minimality_queue", missingMinQueueToJson missingMinItems),
      ("missing_witness_queue", missingWitQueueToJson missingWitItems),
      ("isolation_theorems", Json.arr m1.isoTheoremsJson.toArray),
      ("enumeration_theorems", Json.arr m1.enumTheoremsJson.toArray)
    ]

  let (graphJson, finalState) ← runAction.run {}
  IO.FS.writeFile outPath (graphJson.compress ++ "\n")
  IO.println s!"[CERTIFIED] Wrote Lean-kernel-verified {outPath} ({finalState.tag} kernel addDeclCore checks passed)."
  return 0

end CertifyGraph

unsafe def main (argv : List String) : IO UInt32 :=
  CertifyGraph.main argv
