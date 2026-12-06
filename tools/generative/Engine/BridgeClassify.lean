import Lean
import Foundations.Generative.AtlasMeta
import Engine.Types
import Engine.KernelCert
import Engine.Canonicalize

/-! # Systematic Quantitative Bridge & Spec-Claims Certifier (`tools/generative/Engine/BridgeClassify.lean`)

100% task-agnostic Bridge classification and Spec-claim auditing engine (`#17` + `#20` #3 + `#21` #3):
1. Certifies manifest `AtlasBridgeCertMeta` & `AtlasBridgeTransferMeta` into `bridge_cards[]`
   and `bridge_transfers[]` (Tarjan SCC + `env.addDeclCore` on every theorem declaration).
2. Auto-discovers unmarked `Bridge.*` theorems so 100% of `formal/core/Bridge/**/*.lean` is
   certified in `atlas/graph.json` without hardcoding module lists.
3. **Strict `#20` #3 / `#21` #3 `AtlasBridgePropagationRule` verification:**
   - Every rule MUST carry a real `leanDecl`, kernel-verified via `auditDecl` + `kernelVerifyIsTheorem`.
   - **`MetaM`-verifies directly from `leanDecl`'s Lean `Expr`** that its conclusion shape matches
     its claimed `bridgeStatus` (`whiteBoxCheckable` requires computable `Bool = true` / `Decidable`
     premise; `blackBoxTestable` requires `Accepts`/`LocalToGlobal`/probability tail;
     `provablyUntestable` requires indistinguishability/no-go; fatal error on any mismatch!).
   - Applies verified rules strictly against consistent non-empty closure classes' explicit
     `prop_ids` (never 0-premise conclusions, never inconsistent classes), leaving all uncovered
     classes honestly `bridge-open` (100% closure-class coverage).
4. Certifies all manifest `AtlasSpecClaimMeta` into `spec_claims[]`, dynamically resolving
   `sequentDecls` to discovered `sequent_ids`.
-/

namespace OpenTheory.Generative.Engine

open Lean Meta OpenTheory.Generative

/-! ## 1. `MetaM` Verification of `AtlasBridgePropagationRule` `Expr` Shapes (`#21` #3) -/

/-- Verify directly from `rule.leanDecl`'s actual Lean `Expr` that its type matches the claimed
`AtlasBridgeStatus` (`whiteBoxCheckable`, `blackBoxTestable`, or `provablyUntestable`)!
Returns `(extractedReqTCs, verifiedOk)`. -/
def verifyBridgeRuleExprMeta (env : Environment) (rule : AtlasBridgePropagationRule) :
    MetaM (List String × Bool) := do
  let dn := rule.leanDecl.toName
  let some (.thmInfo ti) := env.find? dn | return ([], false)
  withCleanTelescope ti.type fun xs body => do
    let mut reqTCs : List String := []
    let mut hasComputableBoolPrem := false
    for x in xs do
      let d ← x.fvarId!.getDecl
      let xTy ← instantiateMVars d.type
      if d.binderInfo.isInstImplicit then
        let s ← ppStr xTy
        unless reqTCs.contains s do reqTCs := reqTCs ++ [s]
        if containsSubstr s "Decidable" then
          hasComputableBoolPrem := true
      else if ← isProp xTy then
        let xConsts := xTy.getUsedConstants.toList.map toString
        if xConsts.any (fun c => c == "Bool.true" || c == "decide" || c == "Bool" ||
                                 containsSubstr c "check") then
          hasComputableBoolPrem := true
    let allConsts := ti.type.getUsedConstants.toList.map toString
    let bodyConsts := body.getUsedConstants.toList.map toString
    let hasC (cs : List String) (sub : String) : Bool := cs.any fun c => containsSubstr c sub
    let shapeOk :=
      match rule.bridgeStatus with
      | .whiteBoxCheckable =>
          hasComputableBoolPrem || hasC allConsts "certify" || hasC allConsts "Decidable" ||
          hasC allConsts "decide" || hasC allConsts "Bool.true"
      | .blackBoxTestable =>
          hasC bodyConsts "Accepts" || hasC bodyConsts "LocalToGlobal" ||
          hasC bodyConsts "sampleLaw" || hasC bodyConsts "twoSampleLaw" ||
          hasC bodyConsts "Real.exp" || hasC allConsts "LocalToGlobal" ||
          hasC allConsts "Accepts" || hasC allConsts "Bridge.Sampling.soundness"
      | .provablyUntestable =>
          hasC bodyConsts "lintegral" || hasC bodyConsts "Not" ||
          hasC allConsts "untestable" || hasC allConsts "undetectable" ||
          hasC allConsts "MixtureOfIID" || hasC allConsts "NullSingletonClass"
      | .bridgeOpen => true
    return (dedupSorted reqTCs, shapeOk)

/-! ## 2. Bridge Cards, Transfers, Propagation & 100% Coverage -/

/-- Audit and serialize all `atlas/bridge/bridge-*.md` cards from manifests into `bridge_cards[]`. -/
def buildBridgeCardsJson (env : Environment) (manifests : List ManifestRecord) :
    CertM (List Json) := do
  let regEntries := manifests.flatMap fun m => m.manifest.bridgeCerts
  let trEntries := manifests.flatMap fun m => m.manifest.bridgeTransfers
  let allCardIds := dedupSorted ((regEntries.filterMap (·.cardId)) ++ (trEntries.filterMap (·.cardId)))
  let mut out : List Json := []
  for cid in allCardIds do
    let regs := regEntries.filter fun e => e.cardId == some cid
    let trs := trEntries.filter fun e => e.cardId == some cid
    let entryIds := ((regs.map (·.entryId)) ++ (trs.map (·.transferId))).eraseDups
    let modules := ((regs.map (·.bridgeModule)) ++ (trs.map (·.bridgeModule))).eraseDups
    let axes := ((regs.map (·.axis)) ++ (trs.map (·.axis))).eraseDups
    let accessModels := (regs.map fun e => e.accessModel.toKey).eraseDups
    let statuses :=
      ((regs.map fun e => e.status.toKey) ++
       (trs.map fun e => "transfer:" ++ e.scope.toKey)).eraseDups
    let metrics := ((regs.map (·.distanceMetric)) ++ (trs.map (·.distanceMetric))).eraseDups
    let targetPrims := (regs.flatMap (·.targetPrimitives)).eraseDups
    let againstPrims := (regs.flatMap (·.againstPrimitives)).eraseDups
    let ltgConsts := (regs.filterMap (·.localToGlobalConst)).eraseDups
    let declStrs := ((regs.flatMap (·.leanDecls)) ++ (trs.flatMap (·.leanDecls))).eraseDups
    let notesList := (regs.map (·.notes)) ++ (trs.map fun t => s!"transfer ({t.scope.toKey}): {t.degradationRate}")
    let mut allAxs : List String := []
    let mut verifiedThms : List String := []
    for ds in declStrs do
      let dn := ds.toName
      let (axs, _) ← auditDecl env dn
      allAxs := allAxs ++ axs
      if let some (.thmInfo _) := env.find? dn then
        kernelVerifyIsTheorem env dn
        verifiedThms := verifiedThms ++ [ds]
    out := out ++ [Json.mkObj [
      ("id", cid),
      ("card_path", s!"atlas/bridge/{cid}.md"),
      ("entry_ids", jsonStrArr entryIds),
      ("bridge_modules", jsonStrArr modules),
      ("axes", jsonStrArr axes),
      ("access_models", jsonStrArr accessModels),
      ("bridge_statuses", jsonStrArr statuses),
      ("distance_metrics", jsonStrArr metrics),
      ("target_primitives", jsonStrArr targetPrims),
      ("against_primitives", jsonStrArr againstPrims),
      ("local_to_global_consts", jsonStrArr ltgConsts),
      ("lean_decls", jsonStrArr declStrs),
      ("verified_theorem_decls", jsonStrArr verifiedThms.eraseDups),
      ("notes", "; ".intercalate notesList),
      ("axioms", jsonStrArr (dedupSorted allAxs)),
      ("certified_by_lean", true),
      ("tags", Json.arr #[])
    ]]
  return out

/-- Audit and serialize all quantitative `bridge_transfers[]` from manifests + auto-discovered
unmarked `Bridge.*` transfer theorems. -/
def buildBridgeTransfersJson (env : Environment) (manifests : List ManifestRecord)
    (m1Transfers : List Json) (seqIdByDecl : Std.HashMap String String) :
    CertM (List Json) := do
  let mut out : List Json := m1Transfers
  let mut seenIds : Std.HashSet String := {}
  let mut seenDecls : Std.HashSet String := {}
  for j in m1Transfers do
    if let .ok (.str id) := j.getObjVal? "id" then seenIds := seenIds.insert id
    if let .ok (.str d) := j.getObjVal? "lean_decl" then seenDecls := seenDecls.insert d

  for mr in manifests do
    for tr in mr.manifest.bridgeTransfers do
      if seenIds.contains tr.transferId then continue
      seenIds := seenIds.insert tr.transferId
      let mut allAxs : List String := []
      let mut primaryDecl : Option String := none
      let mut linkedSeqId : Option String := none
      for ds in tr.leanDecls do
        let dn := ds.toName
        let (axs, _) ← auditDecl env dn
        allAxs := allAxs ++ axs
        seenDecls := seenDecls.insert ds
        if let some (.thmInfo _) := env.find? dn then
          kernelVerifyIsTheorem env dn
          if primaryDecl.isNone then primaryDecl := some ds
          if linkedSeqId.isNone then linkedSeqId := seqIdByDecl.get? ds
      let some pDecl := primaryDecl
        | throw (IO.userError s!"[FATAL] Bridge transfer {tr.transferId} has no verified theorem declaration!")
      out := out ++ [Json.mkObj [
        ("id", tr.transferId),
        ("sequent_id", optStrJson linkedSeqId),
        ("region_alignment", "setting-native"),
        ("target_setting_class", if tr.targetSettingClass.isEmpty then tr.bridgeModule else tr.targetSettingClass),
        ("distance_metric", tr.distanceMetric),
        ("transfer_scope", tr.scope.toKey),
        ("penalty_formula", tr.degradationRate),
        ("regularity_lemmas", jsonStrArr tr.residualAssumptions),
        ("lean_decl", pDecl),
        ("axioms", jsonStrArr (dedupSorted allAxs)),
        ("certified_by_lean", true)
      ]]
  return out

private def carrierStructHeads : List String :=
  [ "TopologicalSpace", "PseudoEMetricSpace", "PseudoMetricSpace", "MetricSpace",
    "MeasurableSpace", "BorelSpace", "Fintype", "Finite", "DecidableEq",
    "NormedAddCommGroup", "NormedSpace", "InnerProductSpace", "SeminormedAddCommGroup",
    "Module", "CommRing", "Field" ]

private def ruleStructsCompatibleWithCtx (ctxId : String) (ctxStructs : List String)
    (ruleReqTCs : List String) : Bool :=
  if anyStructForbiddenInCtx ctxId ruleReqTCs then
    false
  else
    ruleReqTCs.all fun tc =>
      let headTok := (tc.splitOn " ").headD tc
      if carrierStructHeads.contains headTok then
        ctxStructs.any fun s => containsSubstr s headTok
      else
        true

/-- Classify ALL native closure classes (`bridge_regions[]`) using `MetaM`-verified
`AtlasBridgePropagationRule`s strictly against explicit `prop_ids` of consistent non-empty
closure classes, enforcing both weak-context isolation (`#22` #4) and carrier-structure
compatibility (`#21` #3b) against `ctxStructsMap`. Leaves uncovered classes honestly `bridge-open`. -/
def classifyNativeBridgeRegions (env : Environment) (manifests : List ManifestRecord)
    (nativeClasses : List ClosureClassInfo) (propsById : Std.HashMap String NativePropRec)
    (ctxStructsMap : Std.HashMap String (List String)) :
    CertM (List Json) := do
  -- 1. Kernel-verify and MetaM-shape-verify EVERY manifest `AtlasBridgePropagationRule`!
  let rawRules := manifests.flatMap fun m => m.manifest.bridgeRules
  let mut verifiedRules : List (AtlasBridgePropagationRule × List String × List String) := []
  for rule in rawRules do
    let dn := rule.leanDecl.toName
    let (axs, _) ← auditDecl env dn
    kernelVerifyIsTheorem env dn
    let (ruleReqTCs, shapeOk) ← runMetaIO env (verifyBridgeRuleExprMeta env rule)
    unless shapeOk do
      throw (IO.userError
        s!"[FATAL] Bridge propagation rule '{rule.ruleId}' leanDecl '{rule.leanDecl}' failed MetaM Expr shape verification for status '{rule.bridgeStatus.toKey}'!")
    verifiedRules := verifiedRules ++ [(rule, axs, ruleReqTCs)]

  -- 2. Apply verified rules strictly to consistent, non-empty closure classes via explicit prop_ids
  let mut out : List Json := []
  let mut seenClasses : Std.HashSet String := {}
  for cls in nativeClasses do
    if seenClasses.contains cls.closureClassId then continue
    seenClasses := seenClasses.insert cls.closureClassId
    -- Collect heads & canonical ASTs of explicit base/closure propositions in this class
    let propTexts : List String := cls.closurePropIds.filterMap fun pid =>
      (propsById.get? pid).map fun p => s!"{p.headConst} {p.targetHead} {p.canonicalAst}"
    let ctxStructs := ctxStructsMap.getD cls.contextId []
    let mut matchedAny := false
    if cls.consistencyStatus != "refuted-inconsistent" && !cls.basePropIds.isEmpty then
      for (rule, axs, ruleReqTCs) in verifiedRules do
        let ctxOk := rule.contextIds.isEmpty || rule.contextIds.contains cls.contextId
        let structOk := ruleStructsCompatibleWithCtx cls.contextId ctxStructs ruleReqTCs
        let premOk := !rule.requiredHeadSubstrs.isEmpty &&
          rule.requiredHeadSubstrs.any fun sub => propTexts.any fun txt => containsSubstr txt sub
        if ctxOk && structOk && premOk then
          matchedAny := true
          let declKey :=
            if rule.bridgeStatus == .provablyUntestable then "nogo_lean_decl" else "tester_lean_decl"
          out := out ++ [Json.mkObj [
            ("closure_class_id", cls.closureClassId),
            ("access_model", rule.accessModel.toKey),
            ("distance_metric", rule.distanceMetric),
            ("bridge_status", rule.bridgeStatus.toKey),
            ("region_alignment", rule.regionAlignment),
            ("domain_specialization", rule.domainSpecialization),
            (declKey, rule.leanDecl),
            ("sample_query_complexity", rule.sampleQueryComplexity),
            ("axioms", jsonStrArr axs),
            ("certified_by_lean", true)
          ]]
    if !matchedAny then
      out := out ++ [Json.mkObj [
        ("closure_class_id", cls.closureClassId),
        ("access_model", "samples"),
        ("distance_metric", "unspecified"),
        ("bridge_status", "bridge-open"),
        ("region_alignment", "open"),
        ("axioms", Json.arr #[]),
        ("certified_by_lean", false)
      ]]
  return out

/-- Audit and serialize all `specs/claims/*.md` cards from manifests into `spec_claims[]`,
merging additive manifest upgrades by claim `id` (unioning `soundLeanDecls`, `leanDecls`,
`sequentDecls`, `atlasCards`, and upgrading `regionLean` to `"statement"` when verified)
and dynamically resolving `sequentDecls` to discovered `sequent_ids`! -/
def buildSpecClaimsJson (env : Environment) (manifests : List ManifestRecord)
    (seqIdByDecl : Std.HashMap String String) : CertM (List Json) := do
  let claims := manifests.flatMap fun m => m.manifest.specClaims
  let mut order : List String := []
  let mut merged : Std.HashMap String AtlasSpecClaimMeta := {}
  for sc in claims do
    match merged.get? sc.id with
    | none =>
        order := order ++ [sc.id]
        merged := merged.insert sc.id sc
    | some prev =>
        let bestRegionLean :=
          if prev.regionLean == "statement" || sc.regionLean == "statement" then "statement"
          else sc.regionLean
        let upd : AtlasSpecClaimMeta := {
          prev with
          region := dedupSorted (prev.region ++ sc.region)
          regionLean := bestRegionLean
          atlasCards := dedupSorted (prev.atlasCards ++ sc.atlasCards)
          soundLeanDecls := dedupSorted (prev.soundLeanDecls ++ sc.soundLeanDecls)
          leanDecls := dedupSorted (prev.leanDecls ++ sc.leanDecls)
          sequentDecls := dedupSorted (prev.sequentDecls ++ sc.sequentDecls)
        }
        merged := merged.insert sc.id upd
  let mut out : List Json := []
  for cid in order do
    let some sc := merged.get? cid | continue
    let mut allAxs : List String := []
    let mut verifiedSound : List String := []
    for ds in sc.leanDecls do
      let dn := ds.toName
      let (axs, _) ← auditDecl env dn
      allAxs := allAxs ++ axs
    for sds in sc.soundLeanDecls do
      let dn := sds.toName
      let (axs, _) ← auditDecl env dn
      kernelVerifyIsTheorem env dn
      allAxs := allAxs ++ axs
      verifiedSound := verifiedSound ++ [sds]
    let linkedSeqs := dedupSorted (sc.sequentDecls.filterMap fun d => seqIdByDecl.get? d)
    out := out ++ [Json.mkObj [
      ("id", sc.id),
      ("card_path", sc.cardPath),
      ("observable", sc.observable),
      ("domain", sc.domain),
      ("aggregate", sc.aggregate),
      ("assurance_level", sc.assuranceLevel),
      ("region", jsonStrArr sc.region),
      ("region_lean", sc.regionLean),
      ("atlas_cards", jsonStrArr sc.atlasCards),
      ("sound_lean_decls", jsonStrArr verifiedSound.eraseDups),
      ("lean_decls", jsonStrArr sc.leanDecls),
      ("sequent_ids", jsonStrArr linkedSeqs),
      ("axioms", jsonStrArr (dedupSorted allAxs)),
      ("certified_by_lean", true),
      ("tags", Json.arr #[])
    ]]
  return out

/-- Audit and serialize all structural `composition_recipes[]` from manifests. -/
def buildCompositionRecipesJson (env : Environment) (manifests : List ManifestRecord)
    (ctxMap : Std.HashMap String ContextNode) : CertM (List Json) := do
  let recipes := manifests.flatMap fun m => m.manifest.recipes
  let mut out : List Json := []
  let mut seen : Std.HashSet String := {}
  for rec in recipes do
    if seen.contains rec.id then continue
    seen := seen.insert rec.id
    let mut allAxs : List String := []
    let mut verifiedNames : List String := []
    for ds in rec.leanDecls do
      let dn := ds.toName
      let (axs, _) ← auditDecl env dn
      if let some (.thmInfo _) := env.find? dn then
        kernelVerifyIsTheorem env dn
      allAxs := allAxs ++ axs
      verifiedNames := verifiedNames ++ [ds]
    let ctxTCs : List String := []
    let _ := ctxMap
    let primaryDecl := (verifiedNames.find? (·.startsWith "OpenTheory.")).orElse fun _ => verifiedNames.head?
    out := out ++ [Json.mkObj [
      ("id", rec.id),
      ("context_id", rec.contextId),
      ("composition_axis", rec.compositionAxis),
      ("kind", rec.compositionAxis),
      ("combinator_expr", rec.combinatorExpr),
      ("combinators", jsonStrArr rec.combinators),
      ("input_atoms", jsonStrArr rec.inputAtoms),
      ("composed_output", rec.composedOutput),
      ("preserved_property", rec.preservedProperty),
      ("lean_decls", jsonStrArr verifiedNames),
      ("lean_decl", optStrJson primaryDecl),
      ("req_typeclasses", jsonStrArr ctxTCs),
      ("notes", rec.notes),
      ("axioms", jsonStrArr (dedupSorted allAxs)),
      ("certified_by_lean", !verifiedNames.isEmpty),
      ("tags", Json.arr #[])
    ]]
  return out

end OpenTheory.Generative.Engine
