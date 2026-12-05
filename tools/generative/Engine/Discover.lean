import Lean
import Foundations.Generative.AtlasMeta
import Engine.Types
import Engine.KernelCert
import Engine.Canonicalize
import Engine.Isolation

/-! # Dynamic `.olean` Discovery Engine (`tools/generative/Engine/Discover.lean`)

Zero compile-time imports of `Theory/*`, `Bridge/*`, `Specs/*`, or any task instance!
1. Loads `OpenTheory` once via `importModules #[{ module := `OpenTheory }] {} (loadExts := true)`.
2. Auto-discovers every `AtlasModuleManifest` definition in `env.constants.map₁`, runs
   `KernelCert.auditManifestDecl` BEFORE `env.evalConstCheck`, and collects all decentralized
   manifest hints in deterministic `(moduleName, declName)` order.
3. Uncapped scan of ALL public clean `.thmInfo` across OpenTheory Core layers (excluding
   `Assumptions.Generated.*` and frozen M1 `Theory.Generative.{Rules,Milestone1}`) plus pinned
   Mathlib KL/TV anchors.
4. Builds the unified acyclic context DAG (universal Layer 1 + manifest/auto-discovered instance
   contexts), synchronizes `active_structs` safely without violating weak-context isolation
   (`#22` #4), and discovers witnesses, countermodels, and `OpenFrontier_*` conjectures.
-/

namespace OpenTheory.Generative.Engine

open Lean Meta OpenTheory.Generative

/-- Load Lake 5.0 `importArts` from `.lake/build/ir/OpenTheory.setup.json` (when present) and
dynamically import `OpenTheory` once with `loadExts := true`. Handles artifact-cached dependencies
such as `hironaka` cleanly under `lake env lean --run`. -/
unsafe def loadOpenTheoryEnv : IO Environment := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let mut arts : NameMap ImportArtifacts := {}
  let setupPath : System.FilePath := ".lake/build/ir/OpenTheory.setup.json"
  if ← setupPath.pathExists then
    let setup ← ModuleSetup.load setupPath
    for (modName, modArts) in setup.importArts do
      arts := arts.insert modName modArts
  importModules #[{ module := `OpenTheory }] {} (loadExts := true) (arts := arts)

/-! ## 1. Dynamic Module & Declaration Filters -/

def isCoreScanModule (modName : String) : Bool :=
  if modName.startsWith "Assumptions.Generated." then false
  else if modName == "Theory.Generative.Rules" || modName == "Theory.Generative.Milestone1" then false
  else if modName == "Foundations.Generative.AtlasMeta" then false
  else if modName.startsWith "Foundations.Generative." then false
  else if modName == "Assumptions.Generative.Semantics" ||
          modName == "Assumptions.Generative.Isolation" ||
          modName == "Assumptions.Generative.Tier1Sound" ||
          modName == "Assumptions.Generative.InitialSig" then false
  else
    modName.startsWith "Foundations.Probability." ||
    modName == "Models.Grammar.Properties" ||
    modName.startsWith "Assumptions." ||
    modName.startsWith "Properties." ||
    modName.startsWith "Theory." ||
    modName.startsWith "Bridge." ||
    modName.startsWith "Scopes." ||
    modName.startsWith "Specs."

def mathlibAnchorDecls : List (Name × List String) :=
  [ (`InformationTheory.klDiv_nonneg, ["mathlib", "kl-divergence"]),
    (`InformationTheory.klDiv_self, ["mathlib", "kl-divergence"]),
    (`InformationTheory.klDiv_map_le, ["mathlib", "kl-divergence", "dpi"]),
    (`InformationTheory.klDiv_comp_right_le, ["mathlib", "kl-divergence", "dpi"]),
    (`MeasureTheory.tvDist_nonneg, ["mathlib", "tv-distance"]),
    (`MeasureTheory.tvDist_self, ["mathlib", "tv-distance"]),
    (`MeasureTheory.tvDist_symm, ["mathlib", "tv-distance"]),
    (`MeasureTheory.tvDist_triangle, ["mathlib", "tv-distance"]) ]

def isStructFieldProj (env : Environment) (n : Name) : Bool :=
  match n with
  | .str parent field =>
      if Lean.isStructure env parent then
        (Lean.getStructureFieldsFlattened env parent (includeSubobjectFields := true)).contains
          (Name.mkSimple field)
      else false
  | _ => false

def isCompilerAuxComponent (s : String) : Bool :=
  s.startsWith "match_" || s.startsWith "proof_" || s.startsWith "eq_" ||
  s.startsWith "_" || s.startsWith "inst" ||
  s == "rec" || s == "recOn" || s == "casesOn" || s == "noConfusion" ||
  s == "noConfusionType" || s == "congr_simp" || s == "inj" || s == "injEq" ||
  s == "inj_iff" || s == "sizeOf_spec" || s == "below" || s == "brecOn" ||
  s == "binductionOn" || s == "ctorIdx" || s == "ofNat_ctorIdx" ||
  s == "eq_def" || s == "eq_unfold" || s == "mk"

def isPublicCleanDecl (env : Environment) (n : Name) : Bool :=
  !n.isInternalDetail && !n.isInternal &&
  !env.isProjectionFn n && !Lean.isAuxRecursor env n &&
  !isStructFieldProj env n &&
  !(n.components.any fun c => match c with | .str _ comp => isCompilerAuxComponent comp | _ => true)

def isWitnessNameOrHead (declName : Name) (headConst : String) : Bool :=
  let ds := declName.toString
  headConst == "OpenTheory.Generative.NativeRegionWitnessed" ||
  headConst == "OpenTheory.Generative.NativeSequentNonVacuous" ||
  containsSubstr ds "Witness" || containsSubstr ds "witness_" ||
  containsSubstr ds "_witness" || containsSubstr ds "nonvacuous_" ||
  containsSubstr ds "nonVacuous_"

def isCountermodelNameOrHead (declName : Name) (headConst : String) : Bool :=
  let ds := declName.toString
  let last := match declName.componentsRev.head? with | some (.str _ s) => s | _ => ds
  headConst == "OpenTheory.Generative.NativeSequentDisproved" ||
  last.startsWith "cm_" || last.startsWith "disproved_" || last.startsWith "countermodel_"

/-- Skip cross-module `_root_.` helper extensions declared outside their module's namespace
(which `check_lean_decls.py`'s regex scanner does not strip `_root_.` from). -/
def isCrossModuleRootHelper (modName : String) (n : Name) : Bool :=
  modName == "Specs.HeldOut" && !n.toString.startsWith "OpenTheory.HeldOut."

def isOpenFrontierName (declName : Name) : Bool :=
  let last := match declName.componentsRev.head? with | some (.str _ s) => s | _ => declName.toString
  last.startsWith "OpenFrontier_"

/-! ## 2. Audited Manifest Discovery (`auditManifestDecl` BEFORE `evalConstCheck`!) -/

/-- Discover and audit every `OpenTheory.Generative.AtlasModuleManifest` definition in `env`.
Audits computability, empty `levelParams`, and standard axioms BEFORE invoking `evalConstCheck`! -/
unsafe def discoverManifests (env : Environment) : CertM (List ManifestRecord) := do
  let targetTy := mkConst ``OpenTheory.Generative.AtlasModuleManifest
  let mut candidates : Array (String × Name) := #[]
  for (n, ci) in env.constants.map₁.toList do
    match ci with
    | .defnInfo di =>
        if isPublicCleanDecl env n && di.type == targetTy then
          candidates := candidates.push (moduleOf env n, n)
    | _ => pure ()
  let sorted := candidates.qsort fun a b =>
    if a.1 != b.1 then a.1 < b.1 else a.2.toString < b.2.toString
  let mut out : List ManifestRecord := []
  for (modName, n) in sorted do
    -- MANDATORY TCB AUDIT BEFORE evalConstCheck (`#20` #3):
    let axs ← auditManifestDecl env n
    let tyOk ← runMetaIO env do
      let some ci := env.find? n | return false
      isDefEq ci.type targetTy
    unless tyOk do
      throw (IO.userError s!"[FATAL] Manifest {n} failed Meta.isDefEq AtlasModuleManifest check!")
    let val ← match env.evalConstCheck AtlasModuleManifest {} ``AtlasModuleManifest n with
      | .ok m => pure m
      | .error err =>
          throw (IO.userError s!"[FATAL] evalConstCheck failed for audited manifest {n}: {err}")
    out := out ++ [{
      manifestId := val.manifestId
      moduleName := modName
      leanDecl := n.toString
      scope := val.scope
      contextIds := val.contexts.map (·.id)
      coveredModules := val.coveredModules
      axioms := axs
      manifest := val
    }]
  return out

/-! ## 3. Context DAG Construction & Acyclicity Verification -/

def buildContextDag (manifests : List ManifestRecord) (discoveredMods : List String) :
    IO (List ContextNode) := do
  let mut ctxs : List ContextNode := universalBaseContexts
  let mut seen : Std.HashSet String := {}
  for c in ctxs do seen := seen.insert c.id

  -- Merge manifest-declared additive contexts (strictly deduplicated)
  for mr in manifests do
    for mc in mr.manifest.contexts do
      if !seen.contains mc.id then
        seen := seen.insert mc.id
        ctxs := ctxs ++ [{
          id := mc.id
          parentIds := mc.parentIds
          intrinsicStructs := mc.activeStructs
          intrinsicCarriers := mc.intrinsicCarriers
          activeStructs := mc.activeStructs
          scope := mc.scope
          description := mc.description
          dagDepth := 6
        }]

  -- Auto-generate instance contexts for any `*.Instances.<Task>.*` module lacking a manifest context
  for modName in discoveredMods do
    let parts := modName.splitOn "."
    if let some idx := parts.findIdx? (· == "Instances") then
      if idx + 1 < parts.length then
        let instRaw := parts[idx + 1]!
        let instLower := instRaw.toLower
        let hasExisting := ctxs.any fun c =>
          c.scope == .taskInstance instLower || containsSubstr c.id instLower
        let autoId := s!"ctx_instance_{instLower}"
        if !hasExisting && !seen.contains autoId then
          seen := seen.insert autoId
          ctxs := ctxs ++ [{
            id := autoId
            parentIds := ["ctx_setting_iid"]
            intrinsicStructs := ["WellPosedSetting[s]"]
            intrinsicCarriers := [instRaw]
            activeStructs := ["WellPosedSetting[s]"]
            scope := .taskInstance instLower
            description := s!"Auto-discovered Layer 3 task instance context for {instRaw}"
            dagDepth := 6
          }]

  -- Verify DAG acyclicity via DFS
  let ctxMap : Std.HashMap String ContextNode :=
    ctxs.foldl (fun m c => m.insert c.id c) {}
  let m1Names : Std.HashSet String :=
    (["ctx_bare", "ctx_top", "ctx_metric", "ctx_meas", "ctx_prob",
      "ctx_cost", "ctx_borel_prob", "ctx_full"]).foldl (fun s k => s.insert k) {}
  for c in ctxs do
    -- Simple cycle detection via bounded parent walk
    let mut frontier : List String := c.parentIds
    let mut visited : Std.HashSet String := {}
    let mut steps := 0
    while !frontier.isEmpty && steps < 200 do
      steps := steps + 1
      match frontier with
      | [] => break
      | p :: rest =>
          frontier := rest
          if p == c.id then
            throw (IO.userError s!"[FATAL] Context DAG cycle detected involving {c.id}!")
          if !visited.contains p && !m1Names.contains p then
            visited := visited.insert p
            if let some pNode := ctxMap.get? p then
              frontier := pNode.parentIds ++ frontier
  return ctxs

/-! ## 4. Theorem Extraction & Isolation-Safe Struct Synchronization -/

/-- Extract a single theorem into a `DiscoveredTheorem` using shared-telescope `Canonicalize`. -/
def extractTheoremMeta (env : Environment) (declName : Name) (modName : String)
    (manifestCtxs : List ContextNode) (templates : List ClaimTemplateSpec)
    (axioms : List String) (usedLibDecls : List String) (usedLibDeclCount : Nat := 0) :
    MetaM (Option DiscoveredTheorem) := do
  let some ci := env.find? declName | return none
  withCleanTelescope ci.type fun xs body => do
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

    let propExprs : Array Expr := (rawPropPrems.map fun (_, e, _) => e).push body
    let distinctNonDefEq ← countDistinctNonDefEqExprs (rawPropPrems.map fun (_, e, _) => e)
    let (alphaInit, canonLCtx) ← initSequentAlpha xs propExprs

    withLCtx canonLCtx (← getLocalInstances) do
      let mut reqTCs : List String := []
      let mut structHyps : List String := []
      for x in xs do
        let d ← x.fvarId!.getDecl
        let xTy ← instantiateMVars d.type
        let head := exprHeadConst xTy
        if d.binderInfo.isInstImplicit then
          let s ← ppStr xTy
          unless reqTCs.contains s do reqTCs := reqTCs ++ [s]
        else
          if ← isProp xTy then
            if isStructHypHead head then
              let s ← ppStr xTy
              unless structHyps.contains s do structHyps := structHyps ++ [s]

      let ctxId := inferTheoremContext modName declName ci.type reqTCs manifestCtxs
      let mut alphaSt := alphaInit
      let mut extractedPrems : List ExtractedPremise := []
      let mut sideCondIds : List String := []
      let mut sideCondExprs : List String := []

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
          unless sideCondIds.contains pid do sideCondIds := sideCondIds ++ [pid]
          unless sideCondExprs.contains pPretty do sideCondExprs := sideCondExprs ++ [pPretty]
        extractedPrems := extractedPrems ++ [{
          name := pName
          propId := pid
          minCtx := pMinCtx
          headConst := pHead
          targetHead := pTarget
          canonicalAst := pCanon
          pretty := pPretty
          reqTypeclasses := pReqTCs
          isSideCondition := isSide
          fromTypeclass := fromTC
        }]

      let cHead := exprHeadConst body
      let cTarget ← extractTargetHeadForDecl env declName xs body
      let cPretty ← ppStr body
      let (cMinCtx, cCanon, _, cReqTCs, _) ←
        canonicalAtomInfoWithStateMeta env ctxId alphaSt xs body cHead cPretty
      let cPropId := mkNativePropId cMinCtx cCanon
      let premIds := dedupSorted (extractedPrems.map (·.propId))
      let tier ← classifyTheoremTier declName xs body premIds cPropId
      let tmpl := inferClaimTemplate templates declName.toString cHead cPretty
      let role := classifySequentRole tier tmpl
      let fullPretty ← ppStr ci.type

      return some {
        seqId := mkNativeSeqId declName
        leanDecl := declName
        moduleName := modName
        contextId := ctxId
        claimTemplate := tmpl
        sequentRole := role
        tier := tier
        reqTypeclasses := dedupSorted reqTCs
        structHypotheses := dedupSorted structHyps
        premises := extractedPrems
        distinctNonDefEqPremiseCount := distinctNonDefEq
        sideConditionIds := dedupSorted sideCondIds
        sideConditionExprs := sideCondExprs
        conclPropId := cPropId
        conclMinCtx := cMinCtx
        conclHead := cHead
        conclTargetHead := cTarget
        conclCanonicalAst := cCanon
        conclPretty := cPretty
        conclReqTypeclasses := cReqTCs
        fullTypePretty := fullPretty
        axioms := axioms
        usedLibDecls := usedLibDecls
        usedLibDeclCount := usedLibDeclCount
        tags := [tmpl]
      }

/-- Full discovery result returned by `discoverAll`. -/
structure DiscoveryBundle where
  manifests : List ManifestRecord
  claimTemplates : List ClaimTemplateSpec
  contexts : List ContextNode
  propositions : List NativePropRec
  theorems : List DiscoveredTheorem
  witnesses : List WitnessCandidate
  autoCountermodels : List (Name × String × List String)
  openFrontiers : List (String × Name × String × String × String × List String)
  deriving Inhabited

/-- Synchronize `active_structs` across contexts so every context covers its theorems,
propositions with `min_context_id = c`, and parent contexts — strictly preserving weak-context
isolation (`#22` #4) and verified by `verifyWeakContextStructsIsolated`! -/
def syncContextActiveStructs (ctxs : List ContextNode) (props : List NativePropRec)
    (thms : List DiscoveredTheorem) : IO (List ContextNode) := do
  let mut extra : Std.HashMap String (List String) := {}
  let addTCs (m : Std.HashMap String (List String)) (cid : String) (tcs : List String) :=
    let cur := m.getD cid []
    m.insert cid (dedupSorted (cur ++ tcs))
  for t in thms do
    extra := addTCs extra t.contextId t.reqTypeclasses
    for p in t.premises do
      extra := addTCs extra t.contextId p.reqTypeclasses
    extra := addTCs extra t.contextId t.conclReqTypeclasses
  for p in props do
    extra := addTCs extra p.minCtx p.reqTypeclasses
  let updated := ctxs.map fun c =>
    let merged := dedupSorted (c.activeStructs ++ extra.getD c.id [])
    { c with activeStructs := merged }
  -- Propagate parent structs downward to child contexts (never injecting forbidden weak structs!)
  let mut byId : Std.HashMap String ContextNode :=
    updated.foldl (fun m c => m.insert c.id c) {}
  for _ in [0:6] do
    for c in updated do
      let cur := byId.getD c.id c
      let mut st := cur.activeStructs
      for par in cur.parentIds do
        if let some pn := byId.get? par then
          for s in pn.activeStructs do
            if !structForbiddenInCtx cur.id s then
              st := s :: st
      byId := byId.insert cur.id { cur with activeStructs := dedupSorted st }
  let finalCtxs := updated.map fun c => byId.getD c.id c
  verifyWeakContextStructsIsolated finalCtxs
  return finalCtxs

/-- Single-pass dynamic `.olean` discovery orchestrator (`#17` §2 + `#21` §3). -/
unsafe def discoverAll (env : Environment) (auditTheorems : Bool := true) :
    CertM DiscoveryBundle := do
  let manifests ← discoverManifests env

  -- Merge claim templates (v2.0 defaults + manifest extensions)
  let mut templates := defaultClaimTemplates
  for mr in manifests do
    for ct in mr.manifest.claimTemplates do
      unless templates.any (·.id == ct.id) do
        templates := templates ++ [ct]

  -- Scan ALL public clean declarations in `env.constants.map₁`
  let mut thmCandidates : Array (String × Name) := #[]
  let mut discoveredModsSet : Std.HashSet String := {}
  let mut witnessCandidates : Array WitnessCandidate := #[]
  let mut seenWitness : Std.HashSet Name := {}
  let mut autoCMs : Array (Name × String) := #[]
  let mut seenCM : Std.HashSet Name := {}
  let mut autoOpens : Array (Name × String) := #[]
  let mut seenOpen : Std.HashSet Name := {}

  for (n, ci) in env.constants.map₁.toList do
    if !isPublicCleanDecl env n then continue
    let modName := moduleOf env n
    if isCoreScanModule modName then
      discoveredModsSet := discoveredModsSet.insert modName
      match ci with
      | .thmInfo ti =>
          let head := exprHeadConst ti.type
          if isWitnessNameOrHead n head then
            unless seenWitness.contains n do
              seenWitness := seenWitness.insert n
              witnessCandidates := witnessCandidates.push { declName := n, contextId := "" }
          else if isCountermodelNameOrHead n head then
            unless seenCM.contains n do
              seenCM := seenCM.insert n
              autoCMs := autoCMs.push (n, modName)
          else if !isCrossModuleRootHelper modName n then
            thmCandidates := thmCandidates.push (modName, n)
      | .defnInfo _ =>
          if isOpenFrontierName n then
            unless seenOpen.contains n do
              seenOpen := seenOpen.insert n
              autoOpens := autoOpens.push (n, modName)
      | _ => pure ()

  -- Add pinned Mathlib KL/TV anchors
  for (mn, _) in mathlibAnchorDecls do
    if (env.find? mn).isSome then
      thmCandidates := thmCandidates.push (moduleOf env mn, mn)

  -- Register manifest witnesses first (so explicit targetDecls/contextId hints take precedence)
  let mut allWitnesses : List WitnessCandidate := []
  let mut manifestWitSet : Std.HashSet Name := {}
  for mr in manifests do
    for wm in mr.manifest.witnesses do
      let wn := wm.witnessDecl.toName
      let (axs, _) ← auditDecl env wn
      kernelVerifyIsTheorem env wn
      manifestWitSet := manifestWitSet.insert wn
      allWitnesses := allWitnesses ++ [{
        declName := wn
        contextId := wm.contextId
        targetDecls := wm.targetDecls
        axioms := axs
      }]
  let sortedAutoWits := witnessCandidates.qsort fun a b => a.declName.toString < b.declName.toString
  for w in sortedAutoWits do
    unless manifestWitSet.contains w.declName do
      if let some (.thmInfo _) := env.find? w.declName then
        let (axs, _) ← auditDecl env w.declName
        allWitnesses := allWitnesses ++ [{ w with axioms := axs }]

  let contextsInit ← buildContextDag manifests (dedupSorted discoveredModsSet.toList)

  -- Deterministic sort of theorem candidates
  let sortedThms := thmCandidates.qsort fun a b =>
    if a.1 != b.1 then a.1 < b.1 else a.2.toString < b.2.toString

  -- Audit every discovered theorem via Tarjan SCC (fatal on sorryAx/unsafe/extern)
  let mut audited : Array (String × Name × List String × List String × Nat) := #[]
  let mut seenThm : Std.HashSet Name := {}
  for (modName, n) in sortedThms do
    if seenThm.contains n then continue
    seenThm := seenThm.insert n
    let (axs, libs, libCnt) ← auditDeclWithCount env n
    if auditTheorems then
      kernelVerifyIsTheorem env n
    audited := audited.push (modName, n, axs, libs, libCnt)

  -- Extract all theorems in a single MetaM pass (resetting heartbeats per theorem for scalability)
  let extractedArr : Array DiscoveredTheorem ← runMetaIO env do
    let mut out : Array DiscoveredTheorem := #[]
    for (modName, n, axs, libs, libCnt) in audited do
      if let some dt ← Core.withCurrHeartbeats (extractTheoremMeta env n modName contextsInit templates axs libs libCnt) then
        out := out.push dt
    return out
  let theorems := extractedArr.toList

  -- Deduplicate canonical propositions (guaranteeing consistent minCtx & reqTypeclasses)
  let mut propsMap : Std.HashMap String NativePropRec := {}
  for t in theorems do
    for p in t.premises do
      match propsMap.get? p.propId with
      | none =>
          propsMap := propsMap.insert p.propId {
            id := p.propId, minCtx := p.minCtx, headConst := p.headConst,
            targetHead := p.targetHead, canonicalAst := p.canonicalAst,
            pretty := p.pretty, leanProp := p.pretty, reqTypeclasses := p.reqTypeclasses,
            origin := "metam-extracted",
            tags := if p.isSideCondition then ["side-condition"] else ["assumption"]
          }
      | some existing =>
          let merged := existing.reqTypeclasses.filter (p.reqTypeclasses.contains ·)
          propsMap := propsMap.insert p.propId { existing with reqTypeclasses := merged }
    match propsMap.get? t.conclPropId with
    | none =>
        propsMap := propsMap.insert t.conclPropId {
          id := t.conclPropId, minCtx := t.conclMinCtx, headConst := t.conclHead,
          targetHead := t.conclTargetHead, canonicalAst := t.conclCanonicalAst,
          pretty := t.conclPretty, leanProp := t.conclPretty, reqTypeclasses := t.conclReqTypeclasses,
          origin := "metam-extracted", tags := [t.claimTemplate]
        }
    | some existing =>
        let merged := existing.reqTypeclasses.filter (t.conclReqTypeclasses.contains ·)
        propsMap := propsMap.insert t.conclPropId { existing with reqTypeclasses := merged }

  let props := (propsMap.toList.map Prod.snd).mergeSort (fun a b => a.id ≤ b.id)
  let contexts ← syncContextActiveStructs contextsInit props theorems

  -- Audit auto-discovered countermodels
  let mut auditedCMs : List (Name × String × List String) := []
  for (cn, modName) in autoCMs.qsort (fun a b => a.1.toString < b.1.toString) do
    let (axs, _) ← auditDecl env cn
    kernelVerifyIsTheorem env cn
    let ctxId := match env.find? cn with
      | some ci => inferTheoremContext modName cn ci.type [] contexts
      | none => "ctx_setting_iid"
    auditedCMs := auditedCMs ++ [(cn, ctxId, axs)]

  -- Audit manifest & auto-discovered OpenFrontier_* `Prop`-valued defs
  let mut auditedOpens : List (String × Name × String × String × String × List String) := []
  let mut seenOpenDecls : Std.HashSet Name := {}
  for mr in manifests do
    for ofm in mr.manifest.openFrontiers do
      let dn := ofm.propDecl.toName
      let (axs, _) ← auditDecl env dn
      let ok ← runMetaIO env do
        let some (.defnInfo di) := env.find? dn | return false
        forallTelescope di.type fun _ b => return (← whnf b).isProp
      unless ok do
        throw (IO.userError s!"[FATAL] OpenFrontier {dn} is not a Prop-valued definition!")
      seenOpenDecls := seenOpenDecls.insert dn
      auditedOpens := auditedOpens ++ [(ofm.id, dn, ofm.contextId, ofm.claimTemplate, ofm.description, axs)]
  for (on, modName) in autoOpens.qsort (fun a b => a.1.toString < b.1.toString) do
    unless seenOpenDecls.contains on do
      let (axs, _) ← auditDecl env on
      let ok ← runMetaIO env do
        let some (.defnInfo di) := env.find? on | return false
        forallTelescope di.type fun _ b => return (← whnf b).isProp
      if ok then
        let ctxId := match env.find? on with
          | some ci => inferTheoremContext modName on ci.type [] contexts
          | none => "ctx_setting_iid"
        let rawTmpl := inferClaimTemplate templates on.toString "" ""
        let tmpl := if rawTmpl == "supporting_lemma" then "risk_upper" else rawTmpl
        auditedOpens := auditedOpens ++ [(s!"open_{on.toString.replace "." "_"}", on, ctxId, tmpl, s!"Open frontier {on}", axs)]

  return {
    manifests := manifests
    claimTemplates := templates
    contexts := contexts
    propositions := props
    theorems := theorems
    witnesses := allWitnesses
    autoCountermodels := auditedCMs
    openFrontiers := auditedOpens
  }

end OpenTheory.Generative.Engine
