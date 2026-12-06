import Lean
import Foundations.Generative.AtlasMeta
import Foundations.Generative.ClaimGrammar
import Foundations.Generative.ClaimAlgebra
import Engine.Types
import Engine.KernelCert
import Engine.Canonicalize

/-! # Per-Proposition Frontiers, Multi-Polarity `(Region × Template)` Grid, `[L_R, U_R]` Brackets & Queues (`tools/generative/Engine/Frontier.lean`)

Implements `#17` §3, `#20` #1, `#21` #1, `#28` #4–#6, and `#36` #2–#3:
1. **Per-`conclusion_id` `frontiers[]`**: exact 5-way partition (`true_ceiling`, `inherited_true`,
   `false_floor`, `inherited_false`, `open_frontier`) with hard soundness assertions
   (`∀ u ∈ true_ceiling, v ∈ false_floor, Cl(u) ⊄ Cl(v)` and antichain discipline on both).
2. **Multi-Polarity `(Region × Claim Template)` `frontier_grid[]`**: aggregates per-`conclusion_id`
   frontiers within each `(context_id, closure_class_id, claim_template)` into honest
   multi-polarity statuses (`covered-proved`, `inherited-proved`, `covered-disproved`,
   `inherited-disproved`, `covered-mixed`, `open-frontier`) with valid `props_by_id` keys.
3. **Automatic `[L_R, U_R]` `sharp_brackets[]`** with monotone lattice propagation
   (`Cl(U) ⊂ Cl(V) ⇒ U.upper ⊆ V.upper ∧ V.lower ⊆ U.lower`) + manifest enrichment.
4. **Exact `missing_minimality_queue[]`** (treating both `proved-nonvacuous` and `proved-unwitnessed`
   as redundant so impossible countermodels are never queued!) and **`missing_witness_queue[]`**.
-/

namespace OpenTheory.Generative.Engine

open Lean OpenTheory.Generative

private def subList (a b : List String) : Bool :=
  a.all (b.contains ·)

private def strictSubList (a b : List String) : Bool :=
  a.length < b.length && a.all (b.contains ·)

private def mergeNamedDecls (base extra : List (String × Name)) : List (String × Name) := Id.run do
  let mut acc := base
  for item in extra do
    unless acc.any (fun x => x.1 == item.1) do
      acc := acc ++ [item]
  return acc

/-! ## 1. Per-`conclusion_id` Exact `frontiers[]` with Soundness Assertions -/

structure ComputedFrontier where
  contextId : String
  conclusionId : String
  observableHead : String
  claimTemplate : String
  trueCeiling : List String
  inheritedTrue : List (String × String)
  falseFloor : List String
  inheritedFalse : List (String × String)
  openFrontier : List String
  openDetails : List FrontierSeqInfo
  json : Json
  deriving Inhabited

/-- Build exact per-`conclusion_id` frontiers across all consistent closure classes, enforcing
antichain discipline and monotonic separation `Cl(u) ⊄ Cl(v)` before emit! -/
def buildFrontiers (allSeqs : List FrontierSeqInfo)
    (allClasses : List ClosureClassInfo) : IO (List ComputedFrontier) := do
  -- Map `(ctxId, closureClassId) -> ClosureClassInfo`
  let mut clsMap : Std.HashMap (String × String) ClosureClassInfo := {}
  let mut classesByCtx : Std.HashMap String (List ClosureClassInfo) := {}
  for c in allClasses do
    if !clsMap.contains (c.contextId, c.closureClassId) then
      clsMap := clsMap.insert (c.contextId, c.closureClassId) c
      classesByCtx := classesByCtx.insert c.contextId ((classesByCtx.getD c.contextId []) ++ [c])

  let mut groups : Std.HashMap (String × String) (List FrontierSeqInfo) := {}
  for fsi in allSeqs do
    let key := (fsi.contextId, fsi.conclusionId)
    groups := groups.insert key ((groups.getD key []) ++ [fsi])

  let keysSorted := (groups.toList.map Prod.fst).mergeSort fun a b =>
    if a.1 != b.1 then a.1 ≤ b.1 else a.2 ≤ b.2

  let mut results : List ComputedFrontier := []
  for (ctxId, conclId) in keysSorted do
    let entries := groups.getD (ctxId, conclId) []
    let obsHead : String := match entries.head? with | some h => h.observableHead | none => conclId
    let tmpl : String := match entries.head? with | some h => h.claimTemplate | none => "risk_upper"

    let isConsistent (cid : String) : Bool :=
      match clsMap.get? (ctxId, cid) with
      | some ci => ci.consistencyStatus != "refuted-inconsistent"
      | none => true
    let clOf (cid : String) (fallback : List String) : List String :=
      match clsMap.get? (ctxId, cid) with
      | some ci => ci.closurePropIds
      | none => fallback

    -- Strictly exclude vacuous sequents, tier1-logical helpers, and inconsistent classes from ceiling
    let provedEntries := entries.filter fun e =>
      (e.status == "proved-nonvacuous" || e.status == "proved-unwitnessed") &&
      e.tier != "tier1-logical" && isConsistent e.closureClassId
    let disprovedEntries := entries.filter fun e =>
      e.status == "disproved" && isConsistent e.closureClassId
    let openEntries := entries.filter fun e =>
      (e.status == "unresolved" || e.status == "uninvestigated") && isConsistent e.closureClassId

    let provedCids := dedupSorted (provedEntries.map (·.closureClassId))
    let provedItems := provedCids.map fun cid =>
      let mems := provedEntries.filter (·.closureClassId == cid)
      let cl := clOf cid (match mems.head? with | some h => h.closurePropIds | none => [])
      (cid, cl, mems)
    -- `true_ceiling` = inclusion-minimal antichain in `Cl`
    let trueCeilingList := provedItems.filter fun (cid, cl, _) =>
      !provedItems.any fun (cid', cl', _) => cid' != cid && strictSubList cl' cl
    let trueCeilingIds := trueCeilingList.map fun (cid, _, _) => cid

    let disprovedCids := dedupSorted (disprovedEntries.map (·.closureClassId))
    let disprovedItems := disprovedCids.map fun cid =>
      let mems := disprovedEntries.filter (·.closureClassId == cid)
      let cl := clOf cid (match mems.head? with | some h => h.closurePropIds | none => [])
      (cid, cl, mems)
    -- `false_floor` = inclusion-maximal antichain in `Cl`
    let falseFloorList := disprovedItems.filter fun (cid, cl, _) =>
      !disprovedItems.any fun (cid', cl', _) => cid' != cid && strictSubList cl cl'
    let falseFloorIds := falseFloorList.map fun (cid, _, _) => cid

    -- HARD SOUNDNESS ASSERTION (`#20` #1): ∀ u ∈ true_ceiling, v ∈ false_floor, Cl(u) ⊄ Cl(v)!
    for (uCid, uCl, _) in trueCeilingList do
      for (vCid, vCl, _) in falseFloorList do
        if subList uCl vCl then
          throw (IO.userError
            s!"[FATAL] Frontier soundness violation at ({ctxId}, {conclId}): true_ceiling {uCid} ⊆ false_floor {vCid}!")

    -- Compute `inherited_true` and `inherited_false` across consistent classes in `ctxId`
    let ctxClasses := (classesByCtx.getD ctxId []).filter fun c =>
      c.consistencyStatus != "refuted-inconsistent"
    let mut inhTrue : List (String × String) := []
    let mut inhFalse : List (String × String) := []
    for c in ctxClasses do
      let cid := c.closureClassId
      if !trueCeilingIds.contains cid then
        if let some (src, _, _) := trueCeilingList.find? fun (_, clT, _) => strictSubList clT c.closurePropIds then
          inhTrue := inhTrue ++ [(cid, src)]
      if !falseFloorIds.contains cid then
        if let some (src, _, _) := falseFloorList.find? fun (_, clF, _) => strictSubList c.closurePropIds clF then
          inhFalse := inhFalse ++ [(cid, src)]

    let inhTrueIds := inhTrue.map Prod.fst
    let inhFalseIds := inhFalse.map Prod.fst

    let filteredOpenEntries := openEntries.filter fun e =>
      !trueCeilingIds.contains e.closureClassId &&
      !inhTrueIds.contains e.closureClassId &&
      !falseFloorIds.contains e.closureClassId &&
      !inhFalseIds.contains e.closureClassId &&
      !trueCeilingList.any (fun (_, clT, _) => subList clT (clOf e.closureClassId e.closurePropIds)) &&
      !falseFloorList.any (fun (_, clF, _) => subList (clOf e.closureClassId e.closurePropIds) clF)
    let openFrontierIds := dedupSorted (filteredOpenEntries.map (·.closureClassId))

    if !trueCeilingList.isEmpty || !falseFloorList.isEmpty || !filteredOpenEntries.isEmpty then
      let trueCeilingSeqMap := Json.mkObj (trueCeilingList.map fun (cid, _, mems) =>
        (cid, jsonStrArr (dedupSorted (mems.map (·.sequentId)))))
      let trueCeilingsJson := trueCeilingList.map fun (cid, _, mems) => Json.mkObj [
        ("closure_class_id", cid),
        ("sequent_ids", jsonStrArr (dedupSorted (mems.map (·.sequentId)))),
        ("statuses", jsonStrArr (dedupSorted (mems.map (·.status)))),
        ("any_proved_subset_minimal", mems.any (·.provedSubsetMin)),
        ("certified_by_lean", mems.all (·.certifiedByLean))
      ]
      let falseFloorSeqMap := Json.mkObj (falseFloorList.map fun (cid, _, mems) =>
        (cid, jsonStrArr (dedupSorted (mems.map (·.sequentId)))))
      let falseFloorsJson := falseFloorList.map fun (cid, _, mems) => Json.mkObj [
        ("closure_class_id", cid),
        ("sequent_ids", jsonStrArr (dedupSorted (mems.map (·.sequentId)))),
        ("counterexample_decls", jsonStrArr (dedupSorted (mems.filterMap (·.counterDecl)))),
        ("certified_by_lean", mems.all (·.certifiedByLean))
      ]
      let inhFalseJson := inhFalse.map fun (cid, src) => Json.mkObj [
        ("closure_class_id", cid),
        ("inherited_from", src)
      ]
      let openClaimsJson := filteredOpenEntries.map fun e => Json.mkObj [
        ("sequent_id", e.sequentId),
        ("closure_class_id", e.closureClassId),
        ("conclusion_id", e.conclusionId),
        ("status", e.status),
        ("tier", e.tier)
      ]
      let fJson := Json.mkObj [
        ("id", s!"frontier:{ctxId}:{conclId}"),
        ("context_id", ctxId),
        ("conclusion_id", conclId),
        ("claim_template", tmpl),
        ("observable_head", obsHead),
        ("proved_count", provedEntries.length),
        ("disproved_count", disprovedEntries.length),
        ("open_count", filteredOpenEntries.length),
        ("inherited_true_count", inhTrue.length),
        ("inherited_false_count", inhFalse.length),
        ("true_ceiling", jsonStrArr trueCeilingIds),
        ("true_ceiling_sequents", trueCeilingSeqMap),
        ("true_ceiling_classes", Json.arr trueCeilingsJson.toArray),
        ("inherited_true", Json.arr #[]),
        ("false_floor", jsonStrArr falseFloorIds),
        ("false_floor_sequents", falseFloorSeqMap),
        ("false_floor_classes", Json.arr falseFloorsJson.toArray),
        ("inherited_false", Json.arr inhFalseJson.toArray),
        ("open_frontier", jsonStrArr openFrontierIds),
        ("open_frontier_details", Json.arr openClaimsJson.toArray),
        ("certified_by_lean", !(trueCeilingList.isEmpty && falseFloorList.isEmpty))
      ]
      results := results ++ [{
        contextId := ctxId, conclusionId := conclId, observableHead := obsHead,
        claimTemplate := tmpl, trueCeiling := trueCeilingIds, inheritedTrue := inhTrue,
        falseFloor := falseFloorIds, inheritedFalse := inhFalse,
        openFrontier := openFrontierIds, openDetails := filteredOpenEntries, json := fJson
      }]
  return results

/-! ## 2. Multi-Polarity `(Region R × Claim Template C)` `frontier_grid[]` (`#21` #1 + `#28` #4) -/

/-- Aggregate per-`conclusion_id` frontiers cleanly into `(context_id, closure_class_id, claim_template)`
multi-polarity cells. Every `prop_id` emitted is strictly a validated `conclusion_id`! -/
def buildFrontierGridJson (frontiers : List ComputedFrontier)
    (allClasses : List ClosureClassInfo) : List Json := Id.run do
  let mut clsByCtx : Std.HashMap String (List ClosureClassInfo) := {}
  let mut clsClosureMap : Std.HashMap (String × String) (List String) := {}
  for c in allClasses do
    if c.consistencyStatus != "refuted-inconsistent" then
      let prev := clsByCtx.getD c.contextId []
      unless prev.any (·.closureClassId == c.closureClassId) do
        clsByCtx := clsByCtx.insert c.contextId (prev ++ [c])
      clsClosureMap := clsClosureMap.insert (c.contextId, c.closureClassId) c.closurePropIds

  -- Collect templates active per context from frontiers
  let mut frontiersByCtxTmpl : Std.HashMap (String × String) (List ComputedFrontier) := {}
  for f in frontiers do
    let key := (f.contextId, f.claimTemplate)
    frontiersByCtxTmpl := frontiersByCtxTmpl.insert key ((frontiersByCtxTmpl.getD key []) ++ [f])

  let keysSorted := (frontiersByCtxTmpl.toList.map Prod.fst).mergeSort fun a b =>
    if a.1 != b.1 then a.1 ≤ b.1 else a.2 ≤ b.2

  let mut cells : List Json := []
  for (ctxId, tmpl) in keysSorted do
    let fList := frontiersByCtxTmpl.getD (ctxId, tmpl) []
    let classes := (clsByCtx.getD ctxId []).mergeSort fun a b => a.closureClassId ≤ b.closureClassId
    for c in classes do
      let cid := c.closureClassId
      let mut provedConcls : List String := []
      let mut inhTrueConcls : List String := []
      let mut disprovedConcls : List String := []
      let mut inhFalseConcls : List String := []
      let mut openConjs : List String := []
      let mut openProv : List String := []
      let mut obsHeadOpt : Option String := none

      for f in fList do
        let pid := f.conclusionId
        let isP := f.trueCeiling.contains cid
        let isIT := f.inheritedTrue.any (fun p => p.1 == cid)
        let isD := f.falseFloor.contains cid
        let isIF := f.inheritedFalse.any (fun p => p.1 == cid)
        let isO := f.openFrontier.contains cid
        if isP then
          provedConcls := pid :: provedConcls
          if obsHeadOpt.isNone then obsHeadOpt := some f.observableHead
        else if isIT then
          inhTrueConcls := pid :: inhTrueConcls
          if obsHeadOpt.isNone then obsHeadOpt := some f.observableHead
        if isD then
          disprovedConcls := pid :: disprovedConcls
          if obsHeadOpt.isNone then obsHeadOpt := some f.observableHead
        else if isIF then
          inhFalseConcls := pid :: inhFalseConcls
          if obsHeadOpt.isNone then obsHeadOpt := some f.observableHead
        if isO && !isP && !isIT && !isD && !isIF then
          openConjs := pid :: openConjs
          if obsHeadOpt.isNone then obsHeadOpt := some f.observableHead
          let cidCl := c.closurePropIds
          let hasStrFloor := f.falseFloor.any fun v =>
            match clsClosureMap.get? (ctxId, v) with
            | some vCl => strictSubList vCl cidCl
            | none => false
          let hasWeakCeil := f.trueCeiling.any fun u =>
            match clsClosureMap.get? (ctxId, u) with
            | some uCl => strictSubList cidCl uCl
            | none => false
          let provTag :=
            if hasStrFloor && hasWeakCeil then "between-floor-and-ceiling"
            else if hasWeakCeil then "weaker-than-ceiling"
            else if hasStrFloor then "stronger-than-floor"
            else "explicit-open-conjecture"
          openProv := provTag :: openProv

      let pU := dedupSorted provedConcls
      let itU := dedupSorted inhTrueConcls
      let dU := dedupSorted disprovedConcls
      let ifU := dedupSorted inhFalseConcls
      let oU := dedupSorted openConjs
      let provU := dedupSorted openProv

      if !pU.isEmpty || !itU.isEmpty || !dU.isEmpty || !ifU.isEmpty || !oU.isEmpty then
        let hasTrue := !pU.isEmpty || !itU.isEmpty
        let hasFalse := !dU.isEmpty || !ifU.isEmpty
        let cellStatus :=
          if hasTrue && hasFalse then "covered-mixed"
          else if !pU.isEmpty then "covered-proved"
          else if !itU.isEmpty then "inherited-proved"
          else if !dU.isEmpty then "covered-disproved"
          else if !ifU.isEmpty then "inherited-disproved"
          else "open-frontier"
        let cert := hasTrue || hasFalse
        let mut cellFields : List (String × Json) := [
          ("context_id", ctxId),
          ("closure_class_id", cid),
          ("claim_template", tmpl),
          ("observable_head", obsHeadOpt.getD s!"template:{tmpl}"),
          ("cell_status", cellStatus),
          ("inherited_true_count", itU.length),
          ("certified_by_lean", cert)
        ]
        if !pU.isEmpty then
          cellFields := cellFields ++ [("proved_conclusions", jsonStrArr pU)]
        if !dU.isEmpty then
          cellFields := cellFields ++ [("disproved_conclusions", jsonStrArr dU)]
        if !ifU.isEmpty then
          cellFields := cellFields ++ [("inherited_false_conclusions", jsonStrArr ifU)]
        if !oU.isEmpty then
          cellFields := cellFields ++ [("open_conjectures", jsonStrArr oU)]
        if !provU.isEmpty then
          cellFields := cellFields ++ [("open_provenance", jsonStrArr provU)]
        cells := cells ++ [Json.mkObj cellFields]
  return cells

/-! ## 3. Automatic `[L_R, U_R]` Sharp Brackets with Monotone Propagation -/

def buildSharpBracketsJson (env : Environment) (manifests : List ManifestRecord)
    (allSeqs : List FrontierSeqInfo) (allClasses : List ClosureClassInfo)
    (seqIdByDecl : Std.HashMap String String)
    (anchorClassByDecl : Std.HashMap String String) : CertM (List Json) := do
  let mut clsClosureMap : Std.HashMap (String × String) (List String) := {}
  let mut clsConsistent : Std.HashMap (String × String) Bool := {}
  for c in allClasses do
    clsClosureMap := clsClosureMap.insert (c.contextId, c.closureClassId) c.closurePropIds
    clsConsistent := clsConsistent.insert (c.contextId, c.closureClassId) (c.consistencyStatus != "refuted-inconsistent")

  -- Collect manifest-enriched brackets + auto-discovered brackets from quantitative proved sequents
  let mut rawSpecs : List (String × String × String × String × String × Option String ×
      List (String × Name) × List (String × Name) × String × String × String) := []
  let mut seenKeys : Std.HashSet (String × String × String) := {}

  -- 1. Manifest brackets
  for mr in manifests do
    for bm in mr.manifest.sharpBrackets do
      if let some cid := anchorClassByDecl.get? bm.anchorDecl then
        let upItems := bm.upperDecls.filterMap fun ds =>
          let sid := (seqIdByDecl.get? ds).getD (mkNativeSeqId ds.toName)
          if (env.find? ds.toName).isSome then some (sid, ds.toName) else none
        let loItems := bm.lowerDecls.filterMap fun ds =>
          let sid := (seqIdByDecl.get? ds).getD (mkNativeSeqId ds.toName)
          if (env.find? ds.toName).isSome then some (sid, ds.toName) else none
        seenKeys := seenKeys.insert (bm.contextId, cid, bm.observableHead)
        rawSpecs := rawSpecs ++ [(bm.id, bm.contextId, cid, bm.regionLabel, bm.observableHead,
          bm.sealedRate, upItems, loItems, bm.upperRate, bm.lowerRate, bm.gapNote)]

  -- 2. Auto-discovered quantitative brackets on `(ctxId, closureClassId, observableHead)`
  -- Strictly restrict to canonical-claim quantitative theorems (NEVER supporting lemmas or plumbing heads!)
  let mut autoGroups : Std.HashMap (String × String × String) (List FrontierSeqInfo) := {}
  for s in allSeqs do
    if (s.status == "proved-nonvacuous" || s.status == "proved-unwitnessed") &&
       s.tier == "tier2-substantive" &&
       s.sequentRole == SequentRole.canonicalClaim.toKey &&
       !isPlumbingObservableHead s.observableHead &&
       (clsConsistent.getD (s.contextId, s.closureClassId) true) &&
       (s.claimTemplate == "risk_upper" || s.claimTemplate == "gen_gap" ||
        s.claimTemplate == "minimax_lower" || s.claimTemplate == "sample_complexity" ||
        s.claimTemplate == "regret" || s.claimTemplate == "distribution_discrepancy" ||
        s.claimTemplate == "representation" || s.claimTemplate == "resource_tradeoff") then
      if let some _ := s.leanDecl then
        let key := (s.contextId, s.closureClassId, s.observableHead)
        if !seenKeys.contains key then
          autoGroups := autoGroups.insert key ((autoGroups.getD key []) ++ [s])

  let autoKeys := (autoGroups.toList.map Prod.fst).mergeSort fun a b =>
    if a.1 != b.1 then a.1 ≤ b.1 else if a.2.2 != b.2.2 then a.2.2 ≤ b.2.2 else a.2.1 ≤ b.2.1

  -- Keep auto-discovered brackets crisp (only observables with upper/lower quantitative bounds)
  for (ctxId, cid, obsHead) in autoKeys do
    let mems := autoGroups.getD (ctxId, cid, obsHead) []
    let mut upItems : List (String × Name) := []
    let mut loItems : List (String × Name) := []
    for m in mems do
      if let some ds := m.leanDecl then
        if (env.find? ds.toName).isSome then
          let isLower :=
            m.claimTemplate == "minimax_lower" ||
            ((m.claimTemplate == "regret" || m.claimTemplate == "representation") &&
              (containsSubstr ds "lower" || containsSubstr ds "minimax" || containsSubstr ds "anti_learner"))
          if isLower then
            loItems := mergeNamedDecls loItems [(m.sequentId, ds.toName)]
          else
            upItems := mergeNamedDecls upItems [(m.sequentId, ds.toName)]
    if !upItems.isEmpty || !loItems.isEmpty then
      let bid := s!"bracket_auto_{(sha256Hex s!"{ctxId}|{cid}|{obsHead}").take 12}"
      rawSpecs := rawSpecs ++ [(bid, ctxId, cid, s!"{ctxId} [{cid}]", obsHead, none,
        upItems, loItems,
        if upItems.isEmpty then "open" else "Lean-certified upper bound",
        if loItems.isEmpty then "open" else "Lean-certified lower bound",
        if !upItems.isEmpty && !loItems.isEmpty then "Both upper and lower bounds certified"
        else "Single-sided quantitative bound")]

  -- 3. Fixed-point monotone propagation across all brackets on same `(ctxId, observableHead)`:
  --    Cl(U) ⊂ Cl(V) => U.upper ⊆ V.upper (downward) and V.lower ⊆ U.lower (upward)!
  let mut specs := rawSpecs
  for _ in [0:4] do
    let snap := specs
    specs := snap.map fun cur => Id.run do
      let (bid, ctxId, cid, lbl, obs, sealedOpt, upI, loI, upR, loR, gNote) := cur
      let clCur := clsClosureMap.getD (ctxId, cid) []
      let mut newUp := upI
      let mut newLo := loI
      for other in snap do
        let (_, oCtx, oCid, _, oObs, _, oUp, oLo, _, _, _) := other
        if oCtx == ctxId && oObs == obs && oCid != cid then
          let clO := clsClosureMap.getD (oCtx, oCid) []
          if strictSubList clO clCur then newUp := mergeNamedDecls newUp oUp
          if strictSubList clCur clO then newLo := mergeNamedDecls newLo oLo
      return (bid, ctxId, cid, lbl, obs, sealedOpt, newUp, newLo, upR, loR, gNote)

  -- 4. Kernel-audit every bound declaration and emit JSON
  let mut out : List Json := []
  for (bid, ctxId, cid, _lbl, obs, sealedOpt, upItems, loItems, _upR, _loR, _gNote) in specs do
    let mut upNames : List String := []
    let mut loNames : List String := []
    let mut allAxs : List String := []
    for (_, dn) in upItems do
      let (axs, _) ← auditDecl env dn
      kernelVerifyIsTheorem env dn
      upNames := upNames ++ [dn.toString]
      allAxs := allAxs ++ axs
    for (_, dn) in loItems do
      let (axs, _) ← auditDecl env dn
      kernelVerifyIsTheorem env dn
      loNames := loNames ++ [dn.toString]
      allAxs := allAxs ++ axs
    let statusStr :=
      if sealedOpt.isSome && !upItems.isEmpty && !loItems.isEmpty then "sealed"
      else if !upItems.isEmpty && !loItems.isEmpty then "open-gap"
      else if !upItems.isEmpty then "upper-only"
      else if !loItems.isEmpty then "lower-only"
      else "open"
    let mut bFields : List (String × Json) := [
      ("id", bid),
      ("context_id", ctxId),
      ("closure_class_id", cid),
      ("observable_head", obs),
      ("bracket_status", statusStr),
      ("upper_decls", jsonStrArr upNames.eraseDups),
      ("lower_decls", jsonStrArr loNames.eraseDups),
      ("upper_bounds", jsonStrArr (upItems.map Prod.fst)),
      ("lower_bounds", jsonStrArr (loItems.map Prod.fst)),
      ("axioms", jsonStrArr (dedupSorted allAxs)),
      ("certified_by_lean", !(upItems.isEmpty && loItems.isEmpty))
    ]
    if statusStr == "sealed" then
      if let some sr := sealedOpt then
        bFields := bFields ++ [("sealed_rate", Json.str sr)]
    out := out ++ [Json.mkObj bFields]
  return out

/-! ## 4. Exact `missing_minimality_queue[]` & `missing_witness_queue[]` (`#28` #5–#6 + `#36` #2) -/

/-- Compute the EXACT `missing_minimality_queue[]` across ALL `proved-nonvacuous` `tier2-substantive`
sequents with `|A| >= 1`. Excludes BOTH formally `disproved` drop-one sequents AND proved-redundant
premises (counting both `proved-nonvacuous` and `proved-unwitnessed` in redundancy detection per `#36` #2!). -/
def buildMissingMinimalityQueue (allSeqs : List FrontierSeqInfo)
    (propPrettyById : Std.HashMap String String) : List MissingMinItem := Id.run do
  -- Index disproved keys `(ctxId, sortedPrems, conclId)` and Horn rules per context
  let mut disprovedSet : Std.HashSet (String × List String × String) := {}
  let mut hornByCtx : Std.HashMap String (List (List String × String)) := {}
  let mut provedExactSet : Std.HashSet (String × List String × String) := {}
  for s in allSeqs do
    let pSorted := dedupSorted s.premiseIds
    if s.status == "disproved" then
      disprovedSet := disprovedSet.insert (s.contextId, pSorted, s.conclusionId)
    else if s.status == "proved-nonvacuous" || s.status == "proved-unwitnessed" then
      provedExactSet := provedExactSet.insert (s.contextId, pSorted, s.conclusionId)
      let prev := hornByCtx.getD s.contextId []
      hornByCtx := hornByCtx.insert s.contextId ((pSorted, s.conclusionId) :: prev)

  let mut items : List MissingMinItem := []
  for s in allSeqs do
    if s.status == "proved-nonvacuous" && s.tier == "tier2-substantive" then
      let prems := dedupSorted s.premiseIds
      if prems.isEmpty then continue
      let ctxRules := hornByCtx.getD s.contextId []
      let mut unsealed : List (String × List String) := []
      for p in prems do
        let kept := prems.filter (· != p)
        let isDisproved := disprovedSet.contains (s.contextId, kept, s.conclusionId)
        -- Redundant if `kept ⊢ concl` is provable in `hornClosure` (including `proved-unwitnessed`!)
        let isRedundant :=
          provedExactSet.contains (s.contextId, kept, s.conclusionId) ||
          (hornClosure ctxRules kept).contains s.conclusionId
        if !isDisproved && !isRedundant then
          unsealed := unsealed ++ [(p, kept)]
      let rem := unsealed.length
      for (droppedPid, kept) in unsealed do
        items := items ++ [{
          sequentId := s.sequentId
          leanDecl := s.leanDecl.getD s.sequentId
          contextId := s.contextId
          droppedPremiseId := droppedPid
          droppedPremisePretty := propPrettyById.getD droppedPid droppedPid
          keptPremiseIds := kept
          conclusionId := s.conclusionId
          remainingToSeal := rem
        }]

  return items.mergeSort fun a b =>
    if a.remainingToSeal != b.remainingToSeal then a.remainingToSeal ≤ b.remainingToSeal
    else if a.contextId != b.contextId then a.contextId ≤ b.contextId
    else if a.sequentId != b.sequentId then a.sequentId ≤ b.sequentId
    else a.droppedPremiseId ≤ b.droppedPremiseId

def missingMinQueueToJson (items : List MissingMinItem) : Json :=
  Json.arr (items.map fun it => Json.mkObj [
    ("sequent_id", it.sequentId),
    ("lean_decl", it.leanDecl),
    ("context_id", it.contextId),
    ("dropped_premise_id", it.droppedPremiseId),
    ("dropped_premise_pretty", it.droppedPremisePretty),
    ("kept_premise_ids", jsonStrArr it.keptPremiseIds),
    ("conclusion_id", it.conclusionId),
    ("remaining_to_seal_minimality", it.remainingToSeal)
  ]).toArray

def missingWitQueueToJson (items : List MissingWitItem) : Json :=
  let sorted := items.mergeSort fun a b =>
    if a.contextId != b.contextId then a.contextId ≤ b.contextId else a.sequentId ≤ b.sequentId
  Json.arr (sorted.map fun it => Json.mkObj [
    ("sequent_id", it.sequentId),
    ("lean_decl", it.leanDecl),
    ("context_id", it.contextId),
    ("unmet_carriers", jsonStrArr it.unmetCarriers),
    ("unmet_domain_preds", jsonStrArr it.unmetDomainPreds),
    ("unmet_nat_bounds", jsonStrArr it.unmetNatBounds),
    ("witness_hint", optStrJson it.witnessHint)
  ]).toArray

/-! ## 5. Closed Algebraic `ClaimGrammar` & *A Priori* `systematic_open_grid[]` -/

/-- Serialize the closed algebraic `ClaimGrammar` (`6 × 13 × 6 = 468` cells, kernel-proved partition). -/
def buildClaimGrammarJson : Json :=
  let naRows := inadmissibleClaimForms.map fun f => Json.mkObj [
    ("id", f.id),
    ("setting", f.setting.toKey),
    ("observable", f.observable.toKey),
    ("modality", f.modality.toKey),
    ("na_reason", (ClaimForm.naReason f.setting f.observable f.modality).getD "")
  ]
  Json.mkObj [
    ("schema_version", "1.0"),
    ("lean_module", "Foundations.Generative.ClaimGrammar"),
    ("partition_theorem", "OpenTheory.Generative.claimForms_partition"),
    ("total_forms", allClaimForms.length),
    ("admissible_forms", admissibleClaimForms.length),
    ("inadmissible_forms", inadmissibleClaimForms.length),
    ("setting_kinds", jsonStrArr (allSettingKinds.map SettingKind.toKey)),
    ("observable_kinds", jsonStrArr (allObservableKinds.map ObservableKind.toKey)),
    ("modalities", jsonStrArr (allClaimModalities.map ClaimModality.toKey)),
    ("inadmissible_catalog", Json.arr naRows.toArray)
  ]

/-- Check whether a canonical sequent structurally matches a region's formal assumption/model tokens. -/
private def seqMatchesRegionTokens (reg : CanonicalRegionSpec) (declStr : String)
    (obsHead : String) (premHeads : List String) : Bool :=
  reg.structuralTokens.any fun tok =>
    containsSubstr declStr tok ||
    containsSubstr obsHead tok ||
    premHeads.any (fun h => containsSubstr h tok)

/-- Resolve which canonical regions a non-task-instance sequent genuinely belongs to:
  1. First match by formal structural assumption/model/context tokens (`structuralTokens`),
  2. Only when no structural token matches any region, fall back to disjoint `contextIds`.
This eliminates cross-region leakage from coarse shared contexts. -/
private def resolveCanonicalRegions (ctxId : String) (declStr : String)
    (obsHead : String) (premHeads : List String) : List String :=
  let tokHits := (canonicalRegionSpine.filter fun reg =>
    seqMatchesRegionTokens reg declStr obsHead premHeads).map (·.id)
  if !tokHits.isEmpty then tokHits
  else (canonicalRegionSpine.filter fun reg => reg.contextIds.contains ctxId).map (·.id)

/-- Mechanically enumerate the *a priori* `(CanonicalRegion × ObservableKind × ClaimModality)`
Open-Claim Grid across `canonicalRegionSpine` (13 regions × 13 observables × 6 modalities = 1,014 cells).
Every cell has an explicit status: `n/a`, `proved-direct`, `disproved`, `formal-open`, or
`unexplored-open` — grounded in structural Lean premise/declaration matching with zero context leakage. -/
def buildSystematicOpenGridJson (allSeqs : List FrontierSeqInfo)
    (openFrontiers : List (String × Name × String × String × String × List String))
    (taskInstanceCtxs : Std.HashSet String := {}) : Json := Id.run do
  -- Index canonical proved/disproved sequents and Lean OpenFrontier_* by `(regionId, obsKey, modKey)`
  let mut provedByKey : Std.HashMap (String × String × String) (List String) := {}
  let mut disprovedByKey : Std.HashMap (String × String × String) (List String) := {}
  let mut openByKey : Std.HashMap (String × String × String) (List String) := {}

  for s in allSeqs do
    if s.sequentRole == SequentRole.canonicalClaim.toKey &&
       !taskInstanceCtxs.contains s.contextId then
      let dStr := s.leanDecl.getD s.sequentId
      if let some cf := mapTemplateToClaimForm s.claimTemplate s.contextId s.status dStr then
        let regIds := resolveCanonicalRegions s.contextId dStr s.observableHead s.premiseHeads
        for rid in regIds do
          let k := (rid, cf.observable.toKey, cf.modality.toKey)
          if s.status == "proved-nonvacuous" || s.status == "proved-unwitnessed" then
            let prev := provedByKey.getD k []
            unless prev.contains s.sequentId do
              provedByKey := provedByKey.insert k (s.sequentId :: prev)
          else if s.status == "disproved" then
            let prev := disprovedByKey.getD k []
            unless prev.contains s.sequentId do
              disprovedByKey := disprovedByKey.insert k (s.sequentId :: prev)

  for (_, declName, ctxId, tmpl, _, _) in openFrontiers do
    if !taskInstanceCtxs.contains ctxId then
      let ds := declName.toString
      if let some cf := mapTemplateToClaimForm tmpl ctxId "uninvestigated" ds then
        let regIds := resolveCanonicalRegions ctxId ds "" []
        for rid in regIds do
          let k := (rid, cf.observable.toKey, cf.modality.toKey)
          let prev := openByKey.getD k []
          unless prev.contains ds do
            openByKey := openByKey.insert k (ds :: prev)

  let mut cells : List Json := []
  let mut nNA : Nat := 0
  let mut nProved : Nat := 0
  let mut nDisproved : Nat := 0
  let mut nFormalOpen : Nat := 0
  let mut nUnexplored : Nat := 0

  for reg in canonicalRegionSpine do
    for obs in allObservableKinds do
      for mod in allClaimModalities do
        let cf : ClaimForm := { setting := reg.settingKind, observable := obs, modality := mod }
        let obsK := obs.toKey
        let modK := mod.toKey
        match ClaimForm.naReason reg.settingKind obs mod with
        | some why =>
            nNA := nNA + 1
            cells := cells ++ [Json.mkObj [
              ("cell_id", s!"{reg.id}:{obsK}:{modK}"),
              ("region_id", reg.id),
              ("region_label", reg.label),
              ("setting_kind", reg.settingKind.toKey),
              ("axes_primitives", jsonStrArr reg.axesPrimitives),
              ("context_ids", jsonStrArr reg.contextIds),
              ("observable", obsK),
              ("modality", modK),
              ("claim_form_id", cf.id),
              ("status", "n/a"),
              ("na_reason", why),
              ("proved_sequents", Json.arr #[]),
              ("disproved_sequents", Json.arr #[]),
              ("formal_open_decls", Json.arr #[]),
              ("certified_by_lean", true)
            ]]
        | none =>
            let pU := dedupSorted (provedByKey.getD (reg.id, obsK, modK) [])
            let dU := dedupSorted (disprovedByKey.getD (reg.id, obsK, modK) [])
            let oU := dedupSorted (openByKey.getD (reg.id, obsK, modK) [])
            let st :=
              if !pU.isEmpty then "proved-direct"
              else if !dU.isEmpty then "disproved"
              else if !oU.isEmpty then "formal-open"
              else "unexplored-open"
            if st == "proved-direct" then nProved := nProved + 1
            else if st == "disproved" then nDisproved := nDisproved + 1
            else if st == "formal-open" then nFormalOpen := nFormalOpen + 1
            else nUnexplored := nUnexplored + 1
            cells := cells ++ [Json.mkObj [
              ("cell_id", s!"{reg.id}:{obsK}:{modK}"),
              ("region_id", reg.id),
              ("region_label", reg.label),
              ("setting_kind", reg.settingKind.toKey),
              ("axes_primitives", jsonStrArr reg.axesPrimitives),
              ("context_ids", jsonStrArr reg.contextIds),
              ("observable", obsK),
              ("modality", modK),
              ("claim_form_id", cf.id),
              ("status", st),
              ("proved_count", pU.length),
              ("proved_sequents", jsonStrArr (pU.take 25)),
              ("disproved_sequents", jsonStrArr (dU.take 10)),
              ("formal_open_decls", jsonStrArr oU),
              ("certified_by_lean", !pU.isEmpty || !dU.isEmpty)
            ]]

  let total := nNA + nProved + nDisproved + nFormalOpen + nUnexplored
  let admissible := total - nNA
  return Json.mkObj [
    ("schema_version", "1.0"),
    ("source", "lean-graph"),
    ("regions_count", canonicalRegionSpine.length),
    ("summary", Json.mkObj [
      ("total_cells", total),
      ("na_cells", nNA),
      ("admissible_cells", admissible),
      ("proved_direct", nProved),
      ("disproved", nDisproved),
      ("formal_open", nFormalOpen),
      ("unexplored_open", nUnexplored)
    ]),
    ("regions", Json.arr (canonicalRegionSpine.map fun r => Json.mkObj [
      ("id", r.id),
      ("label", r.label),
      ("setting_kind", r.settingKind.toKey),
      ("axes_primitives", jsonStrArr r.axesPrimitives),
      ("context_ids", jsonStrArr r.contextIds),
      ("description", r.description)
    ]).toArray),
    ("cells", Json.arr cells.toArray)
  ]

/-! ## 6. 4-Stage × 5-Operator Lifecycle `ClaimAlgebra` (v2) & `systematic_open_grid_v2` -/

/-- Serialize the 4-stage × 5-operator `ClaimAlgebra` (`6 × 21 × 6 = 756` forms, kernel-proved partition). -/
def buildClaimAlgebraV2Json : Json :=
  let stagesJson := allLifecycleStages.map fun st =>
    let obsInStage := allObservableV2.filter fun o => o.stage == st
    Json.mkObj [
      ("id", st.toKey),
      ("label", st.label),
      ("observables", jsonStrArr (obsInStage.map ObservableV2.toKey)),
      ("observable_count", obsInStage.length)
    ]
  let obsCatalog := allObservableV2.map fun o => Json.mkObj [
    ("id", o.toKey),
    ("stage", o.stage.toKey),
    ("stage_label", o.stage.label),
    ("primary_operator", o.primaryOperator.toKey),
    ("is_tier1_core", o.isTier1Core),
    ("v1_observable", o.toV1.toKey)
  ]
  Json.mkObj [
    ("schema_version", "2.0"),
    ("lean_module", "Foundations.Generative.ClaimAlgebra"),
    ("partition_theorem", "OpenTheory.Generative.claimFormsV2_partition"),
    ("total_forms", allClaimFormsV2.length),
    ("admissible_forms", admissibleClaimFormsV2.length),
    ("inadmissible_forms", inadmissibleClaimFormsV2.length),
    ("setting_kinds", jsonStrArr (allSettingKinds.map SettingKind.toKey)),
    ("stages", Json.arr stagesJson.toArray),
    ("operators", jsonStrArr (allClaimOperators.map ClaimOperator.toKey)),
    ("observables", Json.arr obsCatalog.toArray),
    ("modalities", jsonStrArr (allClaimModalities.map ClaimModality.toKey))
  ]

/-- Mechanically enumerate the 4-stage × 21-observable × 6-modality Open-Claim Grid v2
across `canonicalRegionSpine` (`13 × 21 × 6 = 1,638` cells) with per-stage and per-observable
coverage rollups, preserving zero cross-region context leakage. -/
def buildSystematicOpenGridV2Json (allSeqs : List FrontierSeqInfo)
    (openFrontiers : List (String × Name × String × String × String × List String))
    (taskInstanceCtxs : Std.HashSet String := {}) : Json := Id.run do
  let mut provedByKey : Std.HashMap (String × String × String) (List String) := {}
  let mut disprovedByKey : Std.HashMap (String × String × String) (List String) := {}
  let mut openByKey : Std.HashMap (String × String × String) (List String) := {}

  for s in allSeqs do
    if s.sequentRole == SequentRole.canonicalClaim.toKey &&
       !taskInstanceCtxs.contains s.contextId then
      let dStr := s.leanDecl.getD s.sequentId
      if let some cf := mapTemplateToClaimFormV2 s.claimTemplate s.contextId s.status dStr then
        let regIds := resolveCanonicalRegions s.contextId dStr s.observableHead s.premiseHeads
        for rid in regIds do
          let k := (rid, cf.observable.toKey, cf.modality.toKey)
          if s.status == "proved-nonvacuous" || s.status == "proved-unwitnessed" then
            let prev := provedByKey.getD k []
            unless prev.contains s.sequentId do
              provedByKey := provedByKey.insert k (s.sequentId :: prev)
          else if s.status == "disproved" then
            let prev := disprovedByKey.getD k []
            unless prev.contains s.sequentId do
              disprovedByKey := disprovedByKey.insert k (s.sequentId :: prev)

  for (_, declName, ctxId, tmpl, _, _) in openFrontiers do
    if !taskInstanceCtxs.contains ctxId then
      let ds := declName.toString
      if let some cf := mapTemplateToClaimFormV2 tmpl ctxId "uninvestigated" ds then
        let regIds := resolveCanonicalRegions ctxId ds "" []
        for rid in regIds do
          let k := (rid, cf.observable.toKey, cf.modality.toKey)
          let prev := openByKey.getD k []
          unless prev.contains ds do
            openByKey := openByKey.insert k (ds :: prev)

  let mut nNA : Nat := 0
  let mut nProved : Nat := 0
  let mut nDisproved : Nat := 0
  let mut nFormalOpen : Nat := 0
  let mut nUnexplored : Nat := 0
  -- Per-stage and per-observable counters: (total, na, proved, disproved, formalOpen, unexplored)
  let mut stageCounts : Std.HashMap String (Nat × Nat × Nat × Nat × Nat × Nat) := {}
  let mut obsCounts : Std.HashMap String (Nat × Nat × Nat × Nat × Nat × Nat) := {}
  let bump (m : Std.HashMap String (Nat × Nat × Nat × Nat × Nat × Nat)) (k : String) (st : String) :=
    let (t, na, p, d, f, u) := m.getD k (0, 0, 0, 0, 0, 0)
    if st == "n/a" then m.insert k (t + 1, na + 1, p, d, f, u)
    else if st == "proved-direct" then m.insert k (t + 1, na, p + 1, d, f, u)
    else if st == "disproved" then m.insert k (t + 1, na, p, d + 1, f, u)
    else if st == "formal-open" then m.insert k (t + 1, na, p, d, f + 1, u)
    else m.insert k (t + 1, na, p, d, f, u + 1)

  let mut activeCells : List Json := []
  for reg in canonicalRegionSpine do
    for obs in allObservableV2 do
      for mod in allClaimModalities do
        let obsK := obs.toKey
        let modK := mod.toKey
        let stK := obs.stage.toKey
        match ClaimFormV2.naReason reg.settingKind obs mod with
        | some _ =>
            nNA := nNA + 1
            stageCounts := bump stageCounts stK "n/a"
            obsCounts := bump obsCounts obsK "n/a"
        | none =>
            let pU := dedupSorted (provedByKey.getD (reg.id, obsK, modK) [])
            let dU := dedupSorted (disprovedByKey.getD (reg.id, obsK, modK) [])
            let oU := dedupSorted (openByKey.getD (reg.id, obsK, modK) [])
            let st :=
              if !pU.isEmpty then "proved-direct"
              else if !dU.isEmpty then "disproved"
              else if !oU.isEmpty then "formal-open"
              else "unexplored-open"
            if st == "proved-direct" then nProved := nProved + 1
            else if st == "disproved" then nDisproved := nDisproved + 1
            else if st == "formal-open" then nFormalOpen := nFormalOpen + 1
            else nUnexplored := nUnexplored + 1
            stageCounts := bump stageCounts stK st
            obsCounts := bump obsCounts obsK st
            if st != "unexplored-open" then
              activeCells := activeCells ++ [Json.mkObj [
                ("cell_id", s!"{reg.id}:{obsK}:{modK}"),
                ("region_id", reg.id),
                ("stage", stK),
                ("observable", obsK),
                ("operator", obs.primaryOperator.toKey),
                ("is_tier1_core", obs.isTier1Core),
                ("modality", modK),
                ("status", st),
                ("proved_count", pU.length),
                ("proved_sequents", jsonStrArr (pU.take 10)),
                ("disproved_sequents", jsonStrArr (dU.take 5)),
                ("formal_open_decls", jsonStrArr oU),
                ("certified_by_lean", !pU.isEmpty || !dU.isEmpty)
              ]]

  let total := nNA + nProved + nDisproved + nFormalOpen + nUnexplored
  let admissible := total - nNA
  let stageSummaryJson := allLifecycleStages.map fun st =>
    let (t, na, p, d, f, u) := stageCounts.getD st.toKey (0, 0, 0, 0, 0, 0)
    Json.mkObj [
      ("stage_id", st.toKey),
      ("stage_label", st.label),
      ("total_cells", t),
      ("na_cells", na),
      ("admissible_cells", t - na),
      ("proved_direct", p),
      ("disproved", d),
      ("formal_open", f),
      ("unexplored_open", u)
    ]
  let obsSummaryJson := allObservableV2.map fun o =>
    let (t, na, p, d, f, u) := obsCounts.getD o.toKey (0, 0, 0, 0, 0, 0)
    Json.mkObj [
      ("observable_id", o.toKey),
      ("stage_id", o.stage.toKey),
      ("stage_label", o.stage.label),
      ("primary_operator", o.primaryOperator.toKey),
      ("is_tier1_core", o.isTier1Core),
      ("total_cells", t),
      ("na_cells", na),
      ("admissible_cells", t - na),
      ("proved_direct", p),
      ("disproved", d),
      ("formal_open", f),
      ("unexplored_open", u)
    ]
  return Json.mkObj [
    ("schema_version", "2.0"),
    ("source", "lean-graph"),
    ("regions_count", canonicalRegionSpine.length),
    ("observables_count", allObservableV2.length),
    ("summary", Json.mkObj [
      ("total_cells", total),
      ("na_cells", nNA),
      ("admissible_cells", admissible),
      ("proved_direct", nProved),
      ("disproved", nDisproved),
      ("formal_open", nFormalOpen),
      ("unexplored_open", nUnexplored)
    ]),
    ("stage_summary", Json.arr stageSummaryJson.toArray),
    ("observable_summary", Json.arr obsSummaryJson.toArray),
    ("populated_cells", Json.arr activeCells.toArray)
  ]

end OpenTheory.Generative.Engine
