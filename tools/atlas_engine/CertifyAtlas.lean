import Lean
import Atlas.Schema
import tools.atlas_engine.KernelAudit

/-! # Slim Native Lean-Kernel 3-Zoom Atlas Certifier (`tools/atlas_engine/CertifyAtlas.lean`)

Task-agnostic, zero-Python-TCB native Lean 4 executable (`lake exe certify_atlas [--check]`).
Zero compile-time imports of `Atlas.Registry`, `Theorems.*`, or Mathlib; zero hardcoded task
identifiers anywhere. Dynamically loads compiled `OpenTheory` `.olean`s and enforces all 10 fatal
kernel & semantic invariants:
1. Pre-`evalConstCheck` manifest audit (`auditManifestDecl` + `Meta.isDefEq`).
2. 100% `formal/core/Theorems/**/*.lean` disk-to-environment reachability/coverage.
3. Cycle-safe Tarjan SCC 3-axiom audit (`0 sorryAx`, strictly `{propext, Classical.choice,
   Quot.sound}`, zero `unsafe` / `partial` / `@[implemented_by]` / `@[extern]` in `formal/core/`).
4. 100% spine grounding on `{Objects, Assumptions, Problems}` and zero retired legacy module roots.
5. Lean kernel `env.addDeclCore` replay on every registered theorem, family, dominance edge,
   Bridge certificate/contract, open claim, witness, countermodel, and rate bracket endpoint.
6. Head-constant type-shape verification (with reducible `whnf` alias resolution).
7. Literal `ClaimSpec` (`ProblemFamily` / `GuaranteeSignature`) metadata cross-checking.
8. Dominance ID resolution, `StrictlyDominates` acyclicity, Pareto antichain verification, and
   exact `dominance_max_depth`.
9. Bridge 6-element `AccessModel` poset consistency, mandatory `certDecl` on non-`openGap` cells,
   and mandatory non-empty `residualAssumptions` on trained-learner / dataset / held-out transfers.
10. Deterministic pure-Lean emission of Zoom 1 (`atlas/strategic.json`), Zoom 2
    (`atlas/families/<family>.json` × 9), Zoom 3 (`atlas/formal-index.json`, `Json.compress`),
    `atlas/summary.md`, FIPS 180-4 SHA-256 digests, and `--check` CI determinism mode.
-/

namespace OpenTheory.AtlasEngine

open Lean Meta OpenTheory.Problems OpenTheory.Atlas

/-! ## 1. Dynamic Environment Loader & Disk Coverage Walker -/

private def loadImportArts (setupPaths : List System.FilePath) : IO (NameMap ImportArtifacts) := do
  let mut arts : NameMap ImportArtifacts := {}
  for p in setupPaths do
    if ← p.pathExists then
      let setup ← ModuleSetup.load p
      for (modName, modArts) in setup.importArts do
        arts := arts.insert modName modArts
  return arts

private unsafe def loadOpenTheoryEnv (rootDir : System.FilePath) : IO Environment := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let arts ← loadImportArts [rootDir / ".lake" / "build" / "ir" / "OpenTheory.setup.json"]
  importModules #[{ module := `OpenTheory }] {} (loadExts := true) (arts := arts)

private partial def collectLeanFilesAux (baseDir curDir : System.FilePath) :
    IO (Array (String × String)) := do
  let mut out : Array (String × String) := #[]
  if !(← curDir.pathExists) then
    return out
  let entries ← curDir.readDir
  let sortedEntries := entries.qsort (fun a b => a.fileName < b.fileName)
  for entry in sortedEntries do
    let p := entry.path
    if ← p.isDir then
      let sub ← collectLeanFilesAux baseDir p
      out := out ++ sub
    else if entry.fileName.endsWith ".lean" then
      let relSlice := p.toString.drop (baseDir.toString.length + 1)
      let relStr := relSlice.toString
      let noExt := (relSlice.dropEnd 5).toString
      let modName := noExt.replace "/" "."
      let repoRel := "formal/core/" ++ relStr
      out := out.push (modName, repoRel)
  return out

private def readLeanToolchain (rootDir : System.FilePath) : IO String := do
  let p := rootDir / "lean-toolchain"
  if ← p.pathExists then
    return ((← IO.FS.readFile p).trimAscii).toString
  else
    return "leanprover/lean4:v4.35.0"

/-! ## 2. Task-Agnostic Module Classification & Transitive Import Analysis -/

private def inferModuleScope (modName : String) : AtlasScope :=
  let parts := modName.splitOn "."
  match parts with
  | "Theorems" :: "Instances" :: taskName :: _ => .taskInstance taskName
  | _ => .coreGeneral

private def inferModuleFamilyKey (modName : String) : String :=
  let parts := modName.splitOn "."
  match parts with
  | "Theorems" :: "Identifiability" :: _ => "identifiability"
  | "Theorems" :: "Approximation" :: _ => "approximation"
  | "Theorems" :: "Landscape" :: _ => "landscape"
  | "Theorems" :: "Optimization" :: _ => "optimization"
  | "Theorems" :: "Representation" :: _ => "representation"
  | "Theorems" :: "Generalization" :: _ => "generalization"
  | "Theorems" :: "Robustness" :: _ => "robustness"
  | "Theorems" :: "Limits" :: _ => "limits"
  | "Theorems" :: "Bridge" :: _ => "bridge"
  | "Theorems" :: "Witnesses" :: _ => "witnesses"
  | "Theorems" :: "Frontiers" :: _ => "frontiers"
  | "Theorems" :: "Instances" :: _ :: "Bridge" :: _ => "bridge"
  | "Theorems" :: "Instances" :: _ => "instance"
  | _ => "other"

private def computeModuleIndexMap (env : Environment) : Std.HashMap Name Nat := Id.run do
  let mut m : Std.HashMap Name Nat := {}
  let mods := env.header.moduleNames
  for i in [0:mods.size] do
    m := m.insert mods[i]! i
  return m

private def transitiveImportsOf (env : Environment) (idxMap : Std.HashMap Name Nat)
    (startMod : Name) : Array Name := Id.run do
  let mut visited : Std.HashSet Name := {}
  let mut stack : Array Name := #[startMod]
  visited := visited.insert startMod
  let mut out : Array Name := #[]
  while !stack.isEmpty do
    let cur := stack.back!
    stack := stack.pop
    if let some idx := idxMap.get? cur then
      if let some mdata := env.header.moduleData[idx]? then
        for imp in mdata.imports do
          let m := imp.module
          unless visited.contains m do
            visited := visited.insert m
            out := out.push m
            stack := stack.push m
  return out

/-! ## 3. Indexed Declaration & Module Records (Zoom 3) -/

private structure IndexedDecl where
  name : String
  kind : String
  role : String
  axMask : Nat
  deriving Inhabited

private structure IndexedModule where
  modName : String
  file : String
  family : String
  scope : AtlasScope
  groundedLayers : List String
  decls : Array IndexedDecl
  deriving Inhabited

private def lastNameSeg (n : Name) : String :=
  match n with
  | .str _ s => s
  | _ => n.toString

private def classifyDeclRole (env : Environment) (declName : Name) (ci : ConstantInfo)
    (kind : String) : String :=
  let body := peelForalls ci.type
  let headOpt := exprHeadConst body
  match headOpt with
  | some `OpenTheory.Problems.TheoremFamily => "theoremFamily"
  | some `OpenTheory.Problems.Dominates => "dominates"
  | some `OpenTheory.Problems.StrictlyDominates => "strictlyDominates"
  | some `OpenTheory.Problems.DominatesVia => "dominatesVia"
  | some `OpenTheory.Problems.DomEquiv => "domEquiv"
  | some `OpenTheory.Problems.OpenClaim => "openClaim"
  | some `OpenTheory.Problems.WhiteBoxCert => "whiteBoxCert"
  | some `OpenTheory.Problems.LocalToGlobalCert => "localToGlobalCert"
  | some `OpenTheory.Problems.BlackBoxTesterCert => "blackBoxTesterCert"
  | some `OpenTheory.Problems.TesterCert => "blackBoxTesterCert"
  | some `OpenTheory.Problems.UntestableCert => "untestableCert"
  | some `OpenTheory.Problems.NoGoCert => "untestableCert"
  | some `OpenTheory.Problems.NearTransferContract => "nearTransferContract"
  | some `OpenTheory.Problems.CoupledEmpiricalBridgeContract => "coupledEmpiricalContract"
  | some `OpenTheory.Assumptions.Lattice.Witnessed => "witness"
  | some `OpenTheory.Assumptions.Lattice.WellPosedWitnessed => "witness"
  | _ =>
      let last := lastNameSeg declName
      if last.startsWith "witness_" || last.endsWith "_witness" ||
         last.endsWith "_witnessed" || last.endsWith "_wellPosedWitnessed" then
        "witness"
      else if last.startsWith "cm_" || last.startsWith "countermodel_" ||
              last.startsWith "disproved_" then
        "countermodel"
      else if kind == "thm" then
        "theorem"
      else
        -- Check one-step reducible alias for TheoremFamily / OpenClaim / Bridge certs
        match headOpt with
        | some h =>
            if getReducibilityStatusCore env h == .reducible then
              match env.find? h with
              | some hci =>
                  match hci.value? (allowOpaque := true) with
                  | some hv =>
                      match exprHeadConst (peelLambdas hv) with
                      | some `OpenTheory.Problems.TheoremFamily => "theoremFamily"
                      | some `OpenTheory.Problems.OpenClaim => "openClaim"
                      | some `OpenTheory.Problems.BlackBoxTesterCert => "blackBoxTesterCert"
                      | some `OpenTheory.Problems.UntestableCert => "untestableCert"
                      | _ => "def"
                  | none => "def"
              | none => "def"
            else "def"
        | none => "def"

private structure DiscoveredFamily where
  decl : String
  modName : String
  inferredFamily : String
  scope : AtlasScope
  extracted : ExtractedClaimSpec
  axioms : List String
  deriving Inhabited

private structure DiscoveredDomEdge where
  decl : String
  modName : String
  scope : AtlasScope
  extracted : ExtractedDomEdge
  axioms : List String
  deriving Inhabited

private structure GlobalScanStats where
  indexedModules : Array IndexedModule
  discoveredFamilies : Array DiscoveredFamily
  discoveredDomEdges : Array DiscoveredDomEdge
  totalPublicDecls : Nat
  theoremFamiliesDiscovered : Nat
  dominanceEdgesDiscovered : Nat
  witnessesDiscovered : Nat
  groundedCount : Nat
  deriving Inhabited

/-- Invariants #2, #3, #4: 100% disk-to-environment coverage of `formal/core/Theorems/**/*.lean`,
zero retired legacy module roots globally, 100% spine grounding on `{Objects, Assumptions, Problems}`,
and full Tarjan SCC 3-axiom + anti-`unsafe`/`partial`/`@[implemented_by]`/`@[extern]` audit across
every declaration in `Theorems.*` and `Atlas.*`. -/
private def scanAndAuditCoreTheorems (env : Environment) (rootDir : System.FilePath) :
    CertM GlobalScanStats := do
  -- 1. Reject any retired legacy module root anywhere in the loaded environment
  let mods := env.header.moduleNames
  for m in mods do
    let ms := m.toString
    if isRetiredLegacyMod ms then
      throw (IO.userError s!"[FATAL] Retired legacy module root present in OpenTheory build graph: {ms}")

  -- 2. Enumerate 100% of formal/core/Theorems/**/*.lean on disk and verify reachability
  let coreDir := rootDir / "formal" / "core"
  let theoremsDir := coreDir / "Theorems"
  let diskFiles ← collectLeanFilesAux coreDir theoremsDir
  let idxMap := computeModuleIndexMap env
  let mut fileByMod : Std.HashMap String String := {}
  for (modStr, repoRel) in diskFiles do
    fileByMod := fileByMod.insert modStr repoRel
    unless idxMap.contains (parseDeclName modStr) do
      throw (IO.userError
        s!"[FATAL] Orphaned Theorems module on disk not reachable from OpenTheory.lean: {modStr} ({repoRel})")

  -- 3. Audit every declaration in every Theorems.* and Atlas.* module
  let mut indexedModules : Array IndexedModule := #[]
  let mut discoveredFamilies : Array DiscoveredFamily := #[]
  let mut discoveredDomEdges : Array DiscoveredDomEdge := #[]
  let mut totalPublicDecls : Nat := 0
  let mut theoremFamiliesDiscovered : Nat := 0
  let mut dominanceEdgesDiscovered : Nat := 0
  let mut witnessesDiscovered : Nat := 0
  let mut groundedCount : Nat := 0

  let mut targetModIndices : Array (String × Nat) := #[]
  for i in [0:mods.size] do
    let ms := mods[i]!.toString
    if ms.startsWith "Theorems." || ms == "Theorems" ||
       ms.startsWith "Atlas." || ms == "Atlas" then
      targetModIndices := targetModIndices.push (ms, i)
  targetModIndices := targetModIndices.qsort (fun a b => a.1 < b.1)

  for (ms, modIdx) in targetModIndices do
    let mName := mods[modIdx]!
    let isThmMod := ms.startsWith "Theorems." || ms == "Theorems"
    let mdata := env.header.moduleData[modIdx]!

    -- Check transitive imports & spine grounding for every Theorems.* module
    let mut groundedLayers : List String := []
    if isThmMod then
      let trans := transitiveImportsOf env idxMap mName
      let mut layerSet : Std.HashSet String := {}
      for im in trans do
        let ims := im.toString
        if isRetiredLegacyMod ims then
          throw (IO.userError s!"[FATAL] Module {ms} transitively imports retired legacy module {ims}")
        let r := modRoot ims
        if r == "Foundations" || r == "Objects" || r == "Assumptions" || r == "Problems" then
          layerSet := layerSet.insert r
      groundedLayers := dedupSorted layerSet.toList
      let isGrounded := groundedLayers.any (spineGroundingRoots.contains ·)
      unless isGrounded do
        throw (IO.userError
          s!"[FATAL] Theorems module {ms} is not grounded on any spine layer (Objects/Assumptions/Problems); found {groundedLayers}")
      groundedCount := groundedCount + 1

    let mut modDecls : Array IndexedDecl := #[]
    for c in mdata.constNames do
      let some ci := env.find? c | continue
      if (Compiler.getImplementedBy? env c).isSome then
        throw (IO.userError s!"[FATAL] @[implemented_by] rejected in {ms}: {c}")
      if isExtern env c then
        throw (IO.userError s!"[FATAL] @[extern] rejected in {ms}: {c}")
      if ci.isUnsafe then
        if !isLegitCompilerUnsafeAux env c (allowUnsafeRec := false) then
          throw (IO.userError s!"[FATAL] User unsafe or partial (._unsafe_rec) rejected in {ms}: {c}")
        continue
      let st ← get
      let (axsArr, tSt') := (getAxiomsTarjan env c).run st.tarjan
      set { st with tarjan := tSt' }
      for ax in axsArr do
        unless isAllowedAxiom ax do
          throw (IO.userError s!"[FATAL] Unauthorized axiom `{ax}` in {ms}.{c}")

      if isThmMod && isPublicCleanDecl env c then
        let kindOpt : Option String :=
          match ci with
          | .thmInfo _ => some "thm"
          | .defnInfo _ => some "def"
          | _ => none
        if let some kind := kindOpt then
          let axs := dedupSorted (axsArr.toList.map toString)
          let role := classifyDeclRole env c ci kind
          let mask := axiomBitmask axs
          modDecls := modDecls.push {
            name := c.toString
            kind := kind
            role := role
            axMask := mask
          }
          totalPublicDecls := totalPublicDecls + 1
          if role == "theoremFamily" then
            theoremFamiliesDiscovered := theoremFamiliesDiscovered + 1
            let extracted := extractClaimSpecFull env c
            discoveredFamilies := discoveredFamilies.push {
              decl := c.toString
              modName := ms
              inferredFamily := inferModuleFamilyKey ms
              scope := inferModuleScope ms
              extracted := extracted
              axioms := axs
            }
          else if role == "dominates" || role == "strictlyDominates" ||
                  role == "dominatesVia" || role == "domEquiv" then
            dominanceEdgesDiscovered := dominanceEdgesDiscovered + 1
            if let some de := extractDominanceEndpoints env c then
              discoveredDomEdges := discoveredDomEdges.push {
                decl := c.toString
                modName := ms
                scope := inferModuleScope ms
                extracted := de
                axioms := axs
              }
          else if role == "witness" then
            witnessesDiscovered := witnessesDiscovered + 1

    if isThmMod then
      let sortedDecls := modDecls.qsort (fun a b => a.name < b.name)
      let filePath := fileByMod.getD ms ("formal/core/" ++ ms.replace "." "/" ++ ".lean")
      indexedModules := indexedModules.push {
        modName := ms
        file := filePath
        family := inferModuleFamilyKey ms
        scope := inferModuleScope ms
        groundedLayers := groundedLayers
        decls := sortedDecls
      }

  return {
    indexedModules := indexedModules
    discoveredFamilies := discoveredFamilies.qsort (fun a b => a.decl < b.decl)
    discoveredDomEdges := discoveredDomEdges.qsort (fun a b => a.decl < b.decl)
    totalPublicDecls := totalPublicDecls
    theoremFamiliesDiscovered := theoremFamiliesDiscovered
    dominanceEdgesDiscovered := dominanceEdgesDiscovered
    witnessesDiscovered := witnessesDiscovered
    groundedCount := groundedCount
  }

/-! ## 4. Pre-`evalConstCheck` Audited Manifest Discovery (Invariant #1) -/

private unsafe def discoverManifests (env : Environment) : CertM (List AtlasManifest) := do
  let targetTy := mkConst ``OpenTheory.Atlas.AtlasManifest
  let mods := env.header.moduleNames
  let mut candidates : Array (String × Name) := #[]
  for i in [0:mods.size] do
    let modName := mods[i]!.toString
    if (modName.startsWith "Atlas." || modName == "Atlas") && modName != "Atlas.Schema" then
      let mdata := env.header.moduleData[i]!
      for n in mdata.constNames do
        if let some (.defnInfo di) := env.find? n then
          if isPublicCleanDecl env n && di.type == targetTy then
            candidates := candidates.push (modName, n)
  let sorted := candidates.qsort fun a b =>
    if a.1 != b.1 then a.1 < b.1 else a.2.toString < b.2.toString
  let mut out : List AtlasManifest := []
  for (_, n) in sorted do
    let _ ← auditManifestDecl env n
    let val ← match env.evalConstCheck AtlasManifest {} ``OpenTheory.Atlas.AtlasManifest n with
      | .ok m => pure m
      | .error err =>
          throw (IO.userError s!"[FATAL] evalConstCheck failed for audited manifest {n}: {err}")
    if val.schemaVersion != "atlas-v3" then
      throw (IO.userError s!"[FATAL] Manifest {n} has unsupported schemaVersion `{val.schemaVersion}`")
    out := out ++ [val]
  return out

/-! ## 5. Certified Records & Invariants #5–#9 Enforcement -/

private structure CertFrontier where
  entry : FrontierEntry
  modName : String
  axioms : List String
  kernelSetupHead : Option String := none
  kernelRegionConjuncts : List ExtractedConjunct := []
  kernelCountermodelConsts : List String := []

private structure CertDomEdge where
  edge : DominanceEdge
  modName : String
  axioms : List String

private structure CertBridgeCell where
  entry : BridgeMatrixEntry
  axioms : List String
  kernelCertConstants : List String := []

private structure CertOpenClaim where
  entry : OpenClaimEntry
  modName : String
  axioms : List String

private structure CertRateBracket where
  entry : RateBracketEntry
  axioms : List String

private structure CertifiedAtlasData where
  manifestIds : List String
  frontiers : List CertFrontier
  dominanceEdges : List CertDomEdge
  bridgeMatrix : List CertBridgeCell
  openClaims : List CertOpenClaim
  rateBrackets : List CertRateBracket
  quantifierGaps : List QuantifierGapEntry
  deriving Inhabited

private def mergeAxioms (a b : List String) : List String :=
  dedupSorted (a ++ b)

private def dominanceExpectedHeads : DominanceKind → List Name
  | .dominates => [`OpenTheory.Problems.Dominates]
  | .strictlyDominates => [`OpenTheory.Problems.StrictlyDominates]
  | .dominatesVia => [`OpenTheory.Problems.DominatesVia]
  | .domEquiv => [`OpenTheory.Problems.DomEquiv]

private def bridgeExpectedHeads : BridgeCertKind → List Name
  | .whiteBoxCert => [`OpenTheory.Problems.WhiteBoxCert]
  | .localToGlobalCert => [`OpenTheory.Problems.LocalToGlobalCert]
  | .blackBoxTesterCert => [`OpenTheory.Problems.BlackBoxTesterCert]
  | .untestableCert => [`OpenTheory.Problems.UntestableCert]
  | .nearTransferContract => [`OpenTheory.Problems.NearTransferContract]
  | .coupledEmpiricalContract => [`OpenTheory.Problems.CoupledEmpiricalBridgeContract]
  | .theorem => []

private partial def checkAcyclicDfs (adj : Std.HashMap String (List String)) (label : String)
    (colorRef : IO.Ref (Std.HashMap String UInt8)) (u : String) : IO Unit := do
  colorRef.modify (·.insert u 1)
  for v in adj.getD u [] do
    let c := (← colorRef.get).getD v 0
    if c == 1 then
      throw (IO.userError s!"[FATAL] {label}: cycle detected involving `{u}` -> `{v}`")
    else if c == 0 then
      checkAcyclicDfs adj label colorRef v
  colorRef.modify (·.insert u 2)

/-- Check acyclicity of the directed graph `adj` via 3-color DFS (0=unvisited, 1=visiting, 2=done). -/
private def checkAcyclic (nodes : List String) (adj : Std.HashMap String (List String))
    (label : String) : IO Unit := do
  let colorRef ← IO.mkRef ({} : Std.HashMap String UInt8)
  for u in nodes do
    if (← colorRef.get).getD u 0 == 0 then
      checkAcyclicDfs adj label colorRef u

/-- Exact longest directed path length in `edges` (Kahn's algorithm when acyclic, falling back to
simple-path DFS only if non-strict cycles exist). Matches `check_atlas.py._longest_dag_path`. -/
private def computeMaxDepth (edges : List CertDomEdge) : Nat := Id.run do
  if edges.isEmpty then
    return 0
  let mut adj : Std.HashMap String (List String) := {}
  let mut indeg : Std.HashMap String Nat := {}
  let mut nodeSet : Std.HashSet String := {}
  for ce in edges do
    let u := ce.edge.strongerId
    let v := ce.edge.weakerId
    nodeSet := nodeSet.insert u
    nodeSet := nodeSet.insert v
    adj := adj.insert u (v :: adj.getD u [])
    indeg := indeg.insert v (indeg.getD v 0 + 1)
    if !indeg.contains u then
      indeg := indeg.insert u 0
  let nodes := dedupSorted nodeSet.toList
  let mut queue : Array String := #[]
  let mut depth : Std.HashMap String Nat := {}
  for n in nodes do
    depth := depth.insert n 0
    if indeg.getD n 0 == 0 then
      queue := queue.push n
  let mut head : Nat := 0
  let mut visitedCount : Nat := 0
  while head < queue.size do
    let u := queue[head]!
    head := head + 1
    visitedCount := visitedCount + 1
    let du := depth.getD u 0
    for v in adj.getD u [] do
      if du + 1 > depth.getD v 0 then
        depth := depth.insert v (du + 1)
      let deg' := indeg.getD v 1 - 1
      indeg := indeg.insert v deg'
      if deg' == 0 then
        queue := queue.push v
  if visitedCount == nodes.length then
    return nodes.foldl (fun best n => max best (depth.getD n 0)) 0
  -- Fallback when non-strict cycles (e.g., bidirectional DomEquiv) exist: simple-path DFS
  let rec dfsLen (fuel : Nat) (visited : Std.HashSet String) (u : String) : Nat :=
    match fuel with
    | 0 => 0
    | fuel' + 1 =>
        (adj.getD u []).foldl (fun best v =>
          if visited.contains v then best
          else max best (1 + dfsLen fuel' (visited.insert v) v)) 0
  let fuel := nodes.length + 1
  return nodes.foldl (fun best u =>
    max best (dfsLen fuel (Std.HashSet.emptyWithCapacity.insert u) u)) 0

private def certifyManifests (env : Environment) (manifests : List AtlasManifest) :
    CertM CertifiedAtlasData := do
  let mut manifestIds : List String := []
  let mut rawFrontiers : List FrontierEntry := []
  let mut rawEdges : List DominanceEdge := []
  let mut rawBridge : List BridgeMatrixEntry := []
  let mut rawOpen : List OpenClaimEntry := []
  let mut rawBrackets : List RateBracketEntry := []
  let mut rawQGaps : List QuantifierGapEntry := []

  for m in manifests do
    if manifestIds.contains m.manifestId then
      throw (IO.userError s!"[FATAL] Duplicate manifestId: {m.manifestId}")
    manifestIds := manifestIds ++ [m.manifestId]
    rawFrontiers := rawFrontiers ++ m.frontiers
    rawEdges := rawEdges ++ m.dominanceEdges
    rawBridge := rawBridge ++ m.bridgeMatrix
    rawOpen := rawOpen ++ m.openClaims
    rawBrackets := rawBrackets ++ m.rateBrackets
    rawQGaps := rawQGaps ++ m.quantifierGaps

  -- 1. Certify FrontierEntry items
  let mut frontierMap : Std.HashMap String FrontierEntry := {}
  let mut certFrontiers : List CertFrontier := []
  for fe in rawFrontiers do
    if frontierMap.contains fe.id then
      throw (IO.userError s!"[FATAL] Duplicate FrontierEntry id: {fe.id}")
    frontierMap := frontierMap.insert fe.id fe
    let declName := parseDeclName fe.decl
    let mut axs ← auditDeclAxioms env declName
    kernelReplayDecl env declName s!"FrontierEntry({fe.id}).decl"
    let _ ← verifyDeclHead env declName [`OpenTheory.Problems.TheoremFamily]
      s!"FrontierEntry({fe.id}).decl"
    crossCheckClaimSpecMetadata env declName fe.family fe.signature s!"FrontierEntry({fe.id})"
    if let some hStr := fe.headlineDecl then
      let hName := parseDeclName hStr
      let hAxs ← auditDeclAxioms env hName
      kernelReplayDecl env hName s!"FrontierEntry({fe.id}).headlineDecl"
      axs := mergeAxioms axs hAxs
    if let some wStr := fe.witnessDecl then
      let wName := parseDeclName wStr
      let wAxs ← auditDeclAxioms env wName
      kernelReplayDecl env wName s!"FrontierEntry({fe.id}).witnessDecl"
      axs := mergeAxioms axs wAxs
    let mut cmConsts : List String := []
    for cmStr in fe.countermodelDecls do
      let cmName := parseDeclName cmStr
      let cmAxs ← auditDeclAxioms env cmName
      kernelReplayDecl env cmName s!"FrontierEntry({fe.id}).countermodel"
      axs := mergeAxioms axs cmAxs
      cmConsts := cmConsts ++ extractDeclSemanticConstants env cmName
    let extracted := extractClaimSpecFull env declName
    certFrontiers := certFrontiers ++ [{
      entry := fe
      modName := moduleOf env declName
      axioms := axs
      kernelSetupHead := extracted.setupHead
      kernelRegionConjuncts := extracted.regionConjuncts
      kernelCountermodelConsts := dedupSorted cmConsts
    }]

  -- 2. Certify OpenClaimEntry items
  let mut openMap : Std.HashMap String OpenClaimEntry := {}
  let mut certOpen : List CertOpenClaim := []
  for oc in rawOpen do
    if openMap.contains oc.id || frontierMap.contains oc.id then
      throw (IO.userError s!"[FATAL] Duplicate OpenClaimEntry id: {oc.id}")
    openMap := openMap.insert oc.id oc
    let declName := parseDeclName oc.decl
    let axs ← auditDeclAxioms env declName
    kernelReplayDecl env declName s!"OpenClaimEntry({oc.id}).decl"
    let _ ← verifyDeclHead env declName [`OpenTheory.Problems.OpenClaim]
      s!"OpenClaimEntry({oc.id}).decl"
    crossCheckClaimSpecMetadata env declName oc.family oc.signature s!"OpenClaimEntry({oc.id})"
    for relId in oc.relatedFrontierIds do
      unless frontierMap.contains relId do
        throw (IO.userError
          s!"[FATAL] OpenClaimEntry({oc.id}) references unknown relatedFrontierId `{relId}`")
    certOpen := certOpen ++ [{
      entry := oc
      modName := moduleOf env declName
      axioms := axs
    }]

  -- 3. Certify DominanceEdge items + Acyclicity + Pareto Antichain (Invariant #8)
  let mut edgeIds : Std.HashSet String := {}
  let mut certEdges : List CertDomEdge := []
  let mut strictAdj : Std.HashMap String (List String) := {}
  let mut strictNodeSet : Std.HashSet String := {}
  for de in rawEdges do
    if edgeIds.contains de.id then
      throw (IO.userError s!"[FATAL] Duplicate DominanceEdge id: {de.id}")
    edgeIds := edgeIds.insert de.id
    unless frontierMap.contains de.strongerId || openMap.contains de.strongerId do
      throw (IO.userError s!"[FATAL] DominanceEdge({de.id}) unknown strongerId `{de.strongerId}`")
    unless frontierMap.contains de.weakerId || openMap.contains de.weakerId do
      throw (IO.userError s!"[FATAL] DominanceEdge({de.id}) unknown weakerId `{de.weakerId}`")
    let pName := parseDeclName de.proofDecl
    let axs ← auditDeclAxioms env pName
    kernelReplayDecl env pName s!"DominanceEdge({de.id}).proofDecl"
    let _ ← verifyDeclHead env pName (dominanceExpectedHeads de.kind)
      s!"DominanceEdge({de.id}).proofDecl"
    if de.kind == .strictlyDominates then
      strictNodeSet := strictNodeSet.insert de.strongerId
      strictNodeSet := strictNodeSet.insert de.weakerId
      strictAdj := strictAdj.insert de.strongerId
        (de.weakerId :: strictAdj.getD de.strongerId [])
      -- Pareto antichain check: no pareto=true entry has incoming StrictlyDominates from another
      -- pareto=true entry in the same family
      if let (some uF, some vF) := (frontierMap.get? de.strongerId, frontierMap.get? de.weakerId) then
        if uF.pareto && vF.pareto && uF.family == vF.family then
          throw (IO.userError
            s!"[FATAL] Pareto antichain violation in {uF.family.toKey}: `{uF.id}` strictly dominates `{vF.id}` while both have pareto=true")
    certEdges := certEdges ++ [{
      edge := de
      modName := moduleOf env pName
      axioms := axs
    }]
  checkAcyclic (dedupSorted strictNodeSet.toList) strictAdj "StrictlyDominates"

  -- 4. Certify BridgeMatrixEntry items + 6-Element Poset & Residual Honesty (Invariant #9)
  let mut bridgeIds : Std.HashSet String := {}
  let mut certBridge : List CertBridgeCell := []
  for be in rawBridge do
    if bridgeIds.contains be.id then
      throw (IO.userError s!"[FATAL] Duplicate BridgeMatrixEntry id: {be.id}")
    bridgeIds := bridgeIds.insert be.id
    if be.status != .openGap && be.certDecl.isNone then
      throw (IO.userError
        s!"[FATAL] BridgeMatrixEntry({be.id}) has status `{be.status.toKey}` without certDecl")
    let mut axs : List String := []
    let mut certConsts : List String := []
    if let some cStr := be.certDecl then
      let cName := parseDeclName cStr
      let cAxs ← auditDeclAxioms env cName
      kernelReplayDecl env cName s!"BridgeMatrixEntry({be.id}).certDecl"
      axs := mergeAxioms axs cAxs
      certConsts := certConsts ++ extractDeclSemanticConstants env cName
      if let some ck := be.certKind then
        match ck with
        | .theorem => verifyDeclIsTheorem env cName s!"BridgeMatrixEntry({be.id}).certDecl"
        | _ =>
            let _ ← verifyDeclHead env cName (bridgeExpectedHeads ck)
              s!"BridgeMatrixEntry({be.id}).certDecl"
    if let some tStr := be.transferDecl then
      let tName := parseDeclName tStr
      let tAxs ← auditDeclAxioms env tName
      kernelReplayDecl env tName s!"BridgeMatrixEntry({be.id}).transferDecl"
      axs := mergeAxioms axs tAxs
      certConsts := certConsts ++ extractDeclSemanticConstants env tName
    if let some ch := be.transferChannel then
      if ch.requiresExplicitResiduals && be.residualAssumptions.isEmpty then
        throw (IO.userError
          s!"[FATAL] BridgeMatrixEntry({be.id}) uses trained/dataset transfer `{ch.toKey}` with empty residualAssumptions")
    certBridge := certBridge ++ [{
      entry := be
      axioms := axs
      kernelCertConstants := dedupSorted certConsts
    }]

  -- Bridge 6-element poset consistency across all pairs sharing (axis, primitive, metric)
  for c1 in certBridge do
    let e1 := c1.entry
    if e1.status == .whiteBox || e1.status == .testable then
      for c2 in certBridge do
        let e2 := c2.entry
        if e2.status == .untestable &&
           e1.axis == e2.axis && e1.primitive == e2.primitive && e1.metric == e2.metric then
          if e1.access.leBool e2.access then
            throw (IO.userError
              s!"[FATAL] Bridge poset contradiction on ({e1.axis.toKey}, {e1.primitive}, {e1.metric.toKey}): `{e1.id}` ({e1.status.toKey} at {e1.access.toKey}) <= `{e2.id}` (untestable at {e2.access.toKey})")

  -- 5. Certify RateBracketEntry items
  let mut bracketIds : Std.HashSet String := {}
  let mut certBrackets : List CertRateBracket := []
  for rb in rawBrackets do
    if bracketIds.contains rb.id then
      throw (IO.userError s!"[FATAL] Duplicate RateBracketEntry id: {rb.id}")
    bracketIds := bracketIds.insert rb.id
    if rb.sharp && (rb.lowerDecl.isNone || rb.upperDecl.isNone) then
      throw (IO.userError
        s!"[FATAL] Sharp RateBracketEntry({rb.id}) must carry both lowerDecl and upperDecl")
    let mut axs : List String := []
    if let some lStr := rb.lowerDecl then
      let lName := parseDeclName lStr
      let lAxs ← auditDeclAxioms env lName
      kernelReplayDecl env lName s!"RateBracketEntry({rb.id}).lowerDecl"
      axs := mergeAxioms axs lAxs
    if let some uStr := rb.upperDecl then
      let uName := parseDeclName uStr
      let uAxs ← auditDeclAxioms env uName
      kernelReplayDecl env uName s!"RateBracketEntry({rb.id}).upperDecl"
      axs := mergeAxioms axs uAxs
    certBrackets := certBrackets ++ [{ entry := rb, axioms := axs }]

  -- 6. Validate QuantifierGapEntry items
  let mut qgapIds : Std.HashSet String := {}
  for qg in rawQGaps do
    if qgapIds.contains qg.id then
      throw (IO.userError s!"[FATAL] Duplicate QuantifierGapEntry id: {qg.id}")
    qgapIds := qgapIds.insert qg.id
    unless frontierMap.contains qg.frontierId do
      throw (IO.userError
        s!"[FATAL] QuantifierGapEntry({qg.id}) references unknown frontierId `{qg.frontierId}`")

  return {
    manifestIds := manifestIds
    frontiers := certFrontiers.mergeSort (fun a b => a.entry.id ≤ b.entry.id)
    dominanceEdges := certEdges.mergeSort (fun a b => a.edge.id ≤ b.edge.id)
    bridgeMatrix := certBridge.mergeSort (fun a b => a.entry.id ≤ b.entry.id)
    openClaims := certOpen.mergeSort (fun a b => a.entry.id ≤ b.entry.id)
    rateBrackets := certBrackets.mergeSort (fun a b => a.entry.id ≤ b.entry.id)
    quantifierGaps := rawQGaps.mergeSort (fun a b => a.id ≤ b.id)
  }

/-! ## 6. Deterministic Pure-Lean JSON & Markdown Builders (Zoom 1, Zoom 2, Zoom 3, Summary) -/

private def optStrJson : Option String → Json
  | some s => Json.str s
  | none => Json.null

private def strListJson (xs : List String) : Json :=
  Json.arr (xs.toArray.map Json.str)

private def conjunctsJson (xs : List ExtractedConjunct) : Json :=
  Json.arr (xs.toArray.map fun c =>
    Json.mkObj [("const", Json.str c.constName), ("kind", Json.str c.kind)])

private def frontierEntryJson (cf : CertFrontier) : Json :=
  let e := cf.entry
  Json.mkObj [
    ("id", Json.str e.id),
    ("decl", Json.str e.decl),
    ("module", Json.str cf.modName),
    ("headline_decl", optStrJson e.headlineDecl),
    ("family", Json.str e.family.toKey),
    ("observable", Json.str (observableJsonKey e.signature.observable)),
    ("operator", Json.str (operatorJsonKey e.signature.operator)),
    ("quantifier", Json.str (quantifierJsonKey e.signature.quantifier)),
    ("modality", Json.str (modalityJsonKey e.signature.modality)),
    ("setting", Json.str (settingJsonKey e.setting)),
    ("scope", Json.str e.scope.toKey),
    ("region_primitives", strListJson (dedupSorted e.regionPrimitives)),
    ("kernel_setup_head", optStrJson cf.kernelSetupHead),
    ("kernel_region_conjuncts", conjunctsJson cf.kernelRegionConjuncts),
    ("kernel_countermodel_consts", strListJson cf.kernelCountermodelConsts),
    ("witness_decl", optStrJson e.witnessDecl),
    ("countermodel_decls", strListJson (dedupSorted e.countermodelDecls)),
    ("pareto", Json.bool e.pareto),
    ("statement_summary", Json.str e.statementSummary),
    ("axioms", strListJson cf.axioms),
    ("verified", Json.bool true)
  ]

private def domEdgeJson (ce : CertDomEdge) : Json :=
  let e := ce.edge
  Json.mkObj [
    ("id", Json.str e.id),
    ("stronger_id", Json.str e.strongerId),
    ("weaker_id", Json.str e.weakerId),
    ("kind", Json.str e.kind.toKey),
    ("proof_decl", Json.str e.proofDecl),
    ("module", Json.str ce.modName),
    ("scope", Json.str e.scope.toKey),
    ("notes", Json.str e.notes),
    ("axioms", strListJson ce.axioms),
    ("verified", Json.bool true)
  ]

private def bridgeCellJson (cb : CertBridgeCell) : Json :=
  let e := cb.entry
  Json.mkObj [
    ("id", Json.str e.id),
    ("axis", Json.str e.axis.toKey),
    ("primitive", Json.str e.primitive),
    ("access", Json.str e.access.toKey),
    ("metric", Json.str e.metric.toKey),
    ("status", Json.str e.status.toKey),
    ("cert_decl", optStrJson e.certDecl),
    ("cert_kind", optStrJson (e.certKind.map BridgeCertKind.toKey)),
    ("kernel_cert_constants", strListJson cb.kernelCertConstants),
    ("transfer_decl", optStrJson e.transferDecl),
    ("transfer_channel", optStrJson (e.transferChannel.map AtlasTransferChannel.toKey)),
    ("residual_assumptions", strListJson (dedupSorted e.residualAssumptions)),
    ("complexity", Json.str e.complexity),
    ("scope", Json.str e.scope.toKey),
    ("notes", Json.str e.notes),
    ("axioms", strListJson cb.axioms),
    ("verified", Json.bool true)
  ]

private def openClaimJson (co : CertOpenClaim) : Json :=
  let e := co.entry
  Json.mkObj [
    ("id", Json.str e.id),
    ("decl", Json.str e.decl),
    ("module", Json.str co.modName),
    ("family", Json.str e.family.toKey),
    ("observable", Json.str (observableJsonKey e.signature.observable)),
    ("operator", Json.str (operatorJsonKey e.signature.operator)),
    ("quantifier", Json.str (quantifierJsonKey e.signature.quantifier)),
    ("modality", Json.str (modalityJsonKey e.signature.modality)),
    ("setting", Json.str (settingJsonKey e.setting)),
    ("scope", Json.str e.scope.toKey),
    ("related_frontier_ids", strListJson (dedupSorted e.relatedFrontierIds)),
    ("statement_summary", Json.str e.statementSummary),
    ("nonvacuous_verified", Json.bool true),
    ("axioms", strListJson co.axioms),
    ("verified", Json.bool true)
  ]

private def openClaimSummaryJson (co : CertOpenClaim) : Json :=
  let e := co.entry
  Json.mkObj [
    ("id", Json.str e.id),
    ("decl", Json.str e.decl),
    ("module", Json.str co.modName),
    ("family", Json.str e.family.toKey),
    ("scope", Json.str e.scope.toKey),
    ("nonvacuous_verified", Json.bool true),
    ("axioms", strListJson co.axioms),
    ("summary", Json.str e.statementSummary)
  ]

private def rateBracketJson (cr : CertRateBracket) : Json :=
  let e := cr.entry
  Json.mkObj [
    ("id", Json.str e.id),
    ("observable", Json.str (observableJsonKey e.observable)),
    ("scope", Json.str e.scope.toKey),
    ("region_label", Json.str e.regionLabel),
    ("lower_decl", optStrJson e.lowerDecl),
    ("lower_rate", Json.str e.lowerRate),
    ("upper_decl", optStrJson e.upperDecl),
    ("upper_rate", Json.str e.upperRate),
    ("sharp", Json.bool e.sharp),
    ("gap_note", Json.str e.gapNote),
    ("axioms", strListJson cr.axioms),
    ("verified", Json.bool true)
  ]

private def qGapJson (qg : QuantifierGapEntry) : Json :=
  Json.mkObj [
    ("id", Json.str qg.id),
    ("frontier_id", Json.str qg.frontierId),
    ("proved_quantifier", Json.str (quantifierJsonKey qg.provedQuantifier)),
    ("target_quantifier", Json.str (quantifierJsonKey qg.targetQuantifier)),
    ("scope", Json.str qg.scope.toKey),
    ("gap_summary", Json.str qg.gapSummary)
  ]

private def explicitAxisOfPrimitive (prim : String) : Option AtlasAxis :=
  if prim.startsWith "Population." then some .population
  else if prim.startsWith "Task." then some .task
  else if prim.startsWith "Sampling." then some .sampling
  else if prim.startsWith "Architecture." then some .architecture
  else if prim.startsWith "Optimizer." then some .optimizer
  else if prim.startsWith "Objective." then some .objective
  else if prim.startsWith "Joint." then some .joint
  else none

private def axisOfPrimitive (prim : String) : AtlasAxis :=
  (explicitAxisOfPrimitive prim).getD .joint

private def primitiveTail (prim : String) : String :=
  match (prim.splitOn ".").reverse with
  | last :: _ => last
  | [] => prim

private def buildAssumptionLatticeJson (famFrontiers : List CertFrontier)
    (famBridge : List CertBridgeCell) : Json := Id.run do
  let mut byAxis : Std.HashMap String (List String) := {}
  for cf in famFrontiers do
    for p in cf.entry.regionPrimitives do
      let ax := (axisOfPrimitive p).toKey
      byAxis := byAxis.insert ax (p :: byAxis.getD ax [])
  for cb in famBridge do
    let ax := cb.entry.axis.toKey
    byAxis := byAxis.insert ax (cb.entry.primitive :: byAxis.getD ax [])
  let fields := allAtlasAxes.map fun ax =>
    (ax.toKey, strListJson (dedupSorted (byAxis.getD ax.toKey [])))
  return Json.mkObj fields

private def bridgeCellsRelevantToFamily (fam : ProblemFamily)
    (famFrontiers : List CertFrontier) (allBridge : List CertBridgeCell) : List CertBridgeCell :=
  if fam == .bridge then
    allBridge
  else
    let (primSet, tailSet, axisSet) :
        Std.HashSet String × Std.HashSet String × Std.HashSet String := Id.run do
      let mut ps : Std.HashSet String := {}
      let mut ts : Std.HashSet String := {}
      let mut axs : Std.HashSet String := {}
      for cf in famFrontiers do
        for p in cf.entry.regionPrimitives do
          ps := ps.insert p
          ts := ts.insert (primitiveTail p)
          if let some ax := explicitAxisOfPrimitive p then
            axs := axs.insert ax.toKey
      return (ps, ts, axs)
    allBridge.filter fun cb =>
      primSet.contains cb.entry.primitive ||
      tailSet.contains (primitiveTail cb.entry.primitive) ||
      axisSet.contains cb.entry.axis.toKey

private def stageJsonKey : LifecycleStage → String
  | .worldData => "worldData"
  | .networkLandscape => "networkLandscape"
  | .trainingRepresentation => "trainingRepresentation"
  | .inferenceDeployment => "inferenceDeployment"

/-- Kernel-evaluated 882-cell `ClaimForm` taxonomy exported directly from `Problems.Taxonomy`
so downstream tools never duplicate `ClaimForm.naReason` or observable projections. -/
private def buildTaxonomyClaimFormsJson : Json :=
  let obsArr := allObservables.toArray.map fun o =>
    Json.mkObj [
      ("id", Json.str (observableJsonKey o)),
      ("family", Json.str o.family.toKey),
      ("stage", Json.str (stageJsonKey o.stage)),
      ("primary_operator", Json.str (operatorJsonKey o.primaryOperator)),
      ("is_quantitative", Json.bool o.isQuantitative)
    ]
  let formsArr := allClaimForms.toArray.map fun cf =>
    let naOpt := ClaimForm.naReason cf.setting cf.observable cf.modality
    Json.arr #[
      Json.str (settingJsonKey cf.setting),
      Json.str (observableJsonKey cf.observable),
      Json.str (modalityJsonKey cf.modality),
      Json.bool naOpt.isNone,
      optStrJson naOpt
    ]
  Json.mkObj [
    ("source", Json.str "formal/core/Problems/Taxonomy.lean"),
    ("families", strListJson (allProblemFamilies.map ProblemFamily.toKey)),
    ("stages", strListJson (allLifecycleStages.map stageJsonKey)),
    ("settings", strListJson (allSettingKinds.map settingJsonKey)),
    ("operators", strListJson (allClaimOperators.map operatorJsonKey)),
    ("quantifiers", strListJson (allQuantifiers.map quantifierJsonKey)),
    ("modalities", strListJson (allModalities.map modalityJsonKey)),
    ("observables", Json.arr obsArr),
    ("total_count", Json.num allClaimForms.length),
    ("admissible_count", Json.num admissibleClaimForms.length),
    ("inadmissible_count", Json.num inadmissibleClaimForms.length),
    ("claim_forms", Json.arr formsArr)
  ]

private structure AutoDiscoveryIndex where
  nonAliasFamilies : Array DiscoveredFamily
  curatedIdByDecl : Std.HashMap String String
  curatedEdgeIdByDecl : Std.HashMap String String
  strictlyDominatedDecls : Std.HashSet String
  curatedDeclSet : Std.HashSet String
  deriving Inhabited

private def computeAutoDiscovery (stats : GlobalScanStats) (data : CertifiedAtlasData) :
    AutoDiscoveryIndex := Id.run do
  let mut curatedIdByDecl : Std.HashMap String String := {}
  let mut curatedDeclSet : Std.HashSet String := {}
  for cf in data.frontiers do
    curatedIdByDecl := curatedIdByDecl.insert cf.entry.decl cf.entry.id
    curatedDeclSet := curatedDeclSet.insert cf.entry.decl
  -- Also map canonical alias targets of curated entries so re-exports don't look unregistered
  for df in stats.discoveredFamilies do
    if let some cid := curatedIdByDecl.get? df.decl then
      if let some target := df.extracted.aliasTarget then
        unless curatedIdByDecl.contains target do
          curatedIdByDecl := curatedIdByDecl.insert target cid
        curatedDeclSet := curatedDeclSet.insert target

  let mut curatedEdgeIdByDecl : Std.HashMap String String := {}
  for ce in data.dominanceEdges do
    curatedEdgeIdByDecl := curatedEdgeIdByDecl.insert ce.edge.proofDecl ce.edge.id

  let nonAliasFamilies := stats.discoveredFamilies.filter fun df => df.extracted.aliasTarget.isNone

  let mut strictlyDominatedDecls : Std.HashSet String := {}
  for de in stats.discoveredDomEdges do
    if de.extracted.kind == .strictlyDominates then
      if let (some sDecl, some wDecl) := (de.extracted.strongerDecl, de.extracted.weakerDecl) then
        if sDecl != wDecl then
          strictlyDominatedDecls := strictlyDominatedDecls.insert wDecl
  for cf in data.frontiers do
    if !cf.entry.pareto then
      strictlyDominatedDecls := strictlyDominatedDecls.insert cf.entry.decl

  return {
    nonAliasFamilies := nonAliasFamilies
    curatedIdByDecl := curatedIdByDecl
    curatedEdgeIdByDecl := curatedEdgeIdByDecl
    strictlyDominatedDecls := strictlyDominatedDecls
    curatedDeclSet := curatedDeclSet
  }

private def resolvedFamilyKeyOfDiscovered (df : DiscoveredFamily) : String :=
  match df.extracted.family with
  | some f => f.toKey
  | none =>
      match df.extracted.signature with
      | some sig => sig.observable.family.toKey
      | none => df.inferredFamily

private def buildFamilyJson (fam : ProblemFamily) (stats : GlobalScanStats)
    (data : CertifiedAtlasData) (autoIdx : AutoDiscoveryIndex) : Json :=
  let famFrontiers := data.frontiers.filter (·.entry.family == fam)
  let famPareto := famFrontiers.filter (·.entry.pareto)
  let famEdges := data.dominanceEdges.filter (·.edge.family == fam)
  let famOpen := data.openClaims.filter (·.entry.family == fam)
  let famBrackets := data.rateBrackets.filter (·.entry.family == fam)
  let famQGaps := data.quantifierGaps.filter (·.family == fam)
  let maxDepth := computeMaxDepth famEdges
  let relevantBridge := bridgeCellsRelevantToFamily fam famFrontiers data.bridgeMatrix
  let bridgeGaps := relevantBridge.filter fun cb =>
    cb.entry.status == .openGap || cb.entry.status == .untestable

  let unregisteredFamDecls := dedupSorted (
    (autoIdx.nonAliasFamilies.toList.filter fun df =>
      resolvedFamilyKeyOfDiscovered df == fam.toKey &&
      !autoIdx.curatedDeclSet.contains df.decl).map (·.decl)
  )

  let byQuantFields := allAtlasQuantifiers.map fun q =>
    let qItems := famFrontiers.filter (·.entry.signature.quantifier == q)
    (quantifierJsonKey q, Json.arr (qItems.toArray.map frontierEntryJson))

  let nodeList := dedupSorted (
    (famFrontiers.map (·.entry.id)) ++
    (famOpen.map (·.entry.id)) ++
    (famEdges.map (·.edge.strongerId)) ++
    (famEdges.map (·.edge.weakerId))
  )

  let baseFields : List (String × Json) := [
    ("schema_version", Json.str "atlas-v3"),
    ("certified_by", Json.str "tools/atlas_engine/CertifyAtlas.lean"),
    ("family", Json.str fam.toKey),
    ("summary", Json.mkObj [
      ("pareto_frontier_count", Json.num famPareto.length),
      ("dominance_edges_count", Json.num famEdges.length),
      ("dominance_max_depth", Json.num maxDepth),
      ("open_claims_count", Json.num famOpen.length),
      ("unregistered_theorem_families_count", Json.num unregisteredFamDecls.length)
    ]),
    ("assumption_lattice", buildAssumptionLatticeJson famFrontiers
      (if fam == .bridge then data.bridgeMatrix else [])),
    ("pareto_frontier", Json.mkObj [
      ("by_quantifier", Json.mkObj byQuantFields)
    ]),
    ("dominance_dag", Json.mkObj [
      ("max_depth", Json.num maxDepth),
      ("pareto_antichain_verified", Json.bool true),
      ("nodes", strListJson nodeList),
      ("edges", Json.arr (famEdges.toArray.map domEdgeJson))
    ]),
    ("rate_brackets", Json.arr (famBrackets.toArray.map rateBracketJson)),
    ("open_frontiers", Json.mkObj [
      ("open_conjectures", Json.arr (famOpen.toArray.map openClaimJson)),
      ("quantifier_gaps", Json.arr (famQGaps.toArray.map qGapJson)),
      ("rate_bracket_gaps", Json.arr ((famBrackets.filter (!·.entry.sharp)).toArray.map rateBracketJson)),
      ("bridge_gaps", Json.arr (bridgeGaps.toArray.map bridgeCellJson))
    ]),
    ("unregistered_theorem_families", strListJson unregisteredFamDecls)
  ]
  let _ := stats
  if fam == .bridge then
    Json.mkObj (baseFields ++ [
      ("poset_consistency_verified", Json.bool true),
      ("systematic_bridge_matrix", Json.arr (data.bridgeMatrix.toArray.map bridgeCellJson))
    ])
  else
    Json.mkObj baseFields

private def groundingRateJson (grounded total : Nat) : Json :=
  if total == 0 || grounded == total then
    Json.num ⟨10, 1⟩
  else
    let scaled := (grounded * 10000) / total
    Json.num ⟨Int.ofNat scaled, 4⟩

private def buildFormalIndexJson (stats : GlobalScanStats) (data : CertifiedAtlasData)
    (autoIdx : AutoDiscoveryIndex) : Json :=
  let modObjs := stats.indexedModules.map fun im =>
    let declArr := im.decls.map fun d =>
      Json.arr #[Json.str d.name, Json.str d.kind, Json.str d.role, Json.num d.axMask]
    Json.mkObj [
      ("module", Json.str im.modName),
      ("file", Json.str im.file),
      ("family", Json.str im.family),
      ("scope", Json.str im.scope.toKey),
      ("grounded_layers", strListJson im.groundedLayers),
      ("legacy_imports", Json.arr #[]),
      ("decl_count", Json.num im.decls.size),
      ("decls", Json.arr declArr)
    ]
  let curatedByDecl : Std.HashMap String CertFrontier := Id.run do
    let mut m : Std.HashMap String CertFrontier := {}
    for cf in data.frontiers do
      m := m.insert cf.entry.decl cf
    return m
  let discFamArr := autoIdx.nonAliasFamilies.map fun df =>
    let curOpt := curatedByDecl.get? df.decl
    let curIdOpt := autoIdx.curatedIdByDecl.get? df.decl
    let famStr :=
      match curOpt with
      | some cf => cf.entry.family.toKey
      | none => resolvedFamilyKeyOfDiscovered df
    let obsOpt :=
      match curOpt with
      | some cf => some (observableJsonKey cf.entry.signature.observable)
      | none => df.extracted.signature.map (fun s => observableJsonKey s.observable)
    let opOpt :=
      match curOpt with
      | some cf => some (operatorJsonKey cf.entry.signature.operator)
      | none => df.extracted.signature.map (fun s => operatorJsonKey s.operator)
    let qOpt :=
      match curOpt with
      | some cf => some (quantifierJsonKey cf.entry.signature.quantifier)
      | none => df.extracted.signature.map (fun s => quantifierJsonKey s.quantifier)
    let modOpt :=
      match curOpt with
      | some cf => some (modalityJsonKey cf.entry.signature.modality)
      | none => df.extracted.signature.map (fun s => modalityJsonKey s.modality)
    let setStr :=
      match curOpt with
      | some cf => settingJsonKey cf.entry.setting
      | none => settingJsonKey (df.extracted.inferredSetting.getD .batch)
    let isAutoPareto := !autoIdx.strictlyDominatedDecls.contains df.decl
    Json.mkObj [
      ("decl", Json.str df.decl),
      ("module", Json.str df.modName),
      ("scope", Json.str df.scope.toKey),
      ("family", Json.str famStr),
      ("observable", optStrJson obsOpt),
      ("operator", optStrJson opOpt),
      ("quantifier", optStrJson qOpt),
      ("modality", optStrJson modOpt),
      ("setting", Json.str setStr),
      ("setup_head", optStrJson df.extracted.setupHead),
      ("region_conjuncts", conjunctsJson df.extracted.regionConjuncts),
      ("curated_id", optStrJson curIdOpt),
      ("auto_pareto", Json.bool isAutoPareto),
      ("axioms", strListJson df.axioms)
    ]
  let discEdgeArr := stats.discoveredDomEdges.map fun de =>
    let curIdOpt := autoIdx.curatedEdgeIdByDecl.get? de.decl
    Json.mkObj [
      ("decl", Json.str de.decl),
      ("module", Json.str de.modName),
      ("scope", Json.str de.scope.toKey),
      ("kind", Json.str de.extracted.kind.toKey),
      ("stronger_decl", optStrJson de.extracted.strongerDecl),
      ("weaker_decl", optStrJson de.extracted.weakerDecl),
      ("curated_edge_id", optStrJson curIdOpt),
      ("axioms", strListJson de.axioms)
    ]
  Json.mkObj [
    ("schema_version", Json.str "atlas-v3"),
    ("certified_by", Json.str "tools/atlas_engine/CertifyAtlas.lean"),
    ("axiom_table", strListJson allowedAxiomTable),
    ("modules_count", Json.num stats.indexedModules.size),
    ("public_decls_count", Json.num stats.totalPublicDecls),
    ("grounding_rate", groundingRateJson stats.groundedCount stats.indexedModules.size),
    ("taxonomy_claim_forms", buildTaxonomyClaimFormsJson),
    ("discovered_theorem_families", Json.arr discFamArr),
    ("discovered_dominance_edges", Json.arr discEdgeArr),
    ("modules", Json.arr modObjs)
  ]

private def buildStrategicJson (toolchain : String) (stats : GlobalScanStats)
    (data : CertifiedAtlasData) (autoIdx : AutoDiscoveryIndex)
    (digests : List (String × String)) : Json :=
  -- Core vs. dynamically discovered task instances (zero hardcoded task names!)
  let taskNames := dedupSorted (
    (stats.indexedModules.toList.filterMap fun im =>
      match im.scope with | .taskInstance t => some t | .coreGeneral => none) ++
    (data.frontiers.filterMap fun cf =>
      match cf.entry.scope with | .taskInstance t => some t | .coreGeneral => none) ++
    (data.openClaims.filterMap fun co =>
      match co.entry.scope with | .taskInstance t => some t | .coreGeneral => none)
  )
  let coreMods := (stats.indexedModules.toList.filter fun im => im.scope == .coreGeneral).length
  let coreFrontiers := (data.frontiers.filter fun cf => cf.entry.scope == .coreGeneral).length
  let coreOpen := (data.openClaims.filter fun co => co.entry.scope == .coreGeneral).length

  let taskInstFields := taskNames.map fun t =>
    let tMods := (stats.indexedModules.toList.filter fun im => im.scope == .taskInstance t).length
    let tFront := (data.frontiers.filter fun cf => cf.entry.scope == .taskInstance t).length
    let tOpen := (data.openClaims.filter fun co => co.entry.scope == .taskInstance t).length
    (t, Json.mkObj [
      ("modules", Json.num tMods),
      ("curated_frontiers", Json.num tFront),
      ("open_claims", Json.num tOpen)
    ])

  let familyCards := allAtlasFamilies.map fun fam =>
    let fk := fam.toKey
    let famFrontiers := data.frontiers.filter (·.entry.family == fam)
    let famPareto := famFrontiers.filter (·.entry.pareto)
    let famEdges := data.dominanceEdges.filter (·.edge.family == fam)
    let famOpen := data.openClaims.filter (·.entry.family == fam)
    let famBrackets := data.rateBrackets.filter (·.entry.family == fam)
    let famHostedMods : Std.HashSet String := Id.run do
      let mut s : Std.HashSet String := {}
      for cf in famFrontiers do
        s := s.insert cf.modName
      for co in famOpen do
        s := s.insert co.modName
      return s
    let fMods := stats.indexedModules.toList.filter fun im =>
      im.family == fk || (im.scope != .coreGeneral && famHostedMods.contains im.modName)
    let fCoreMods := (fMods.filter fun im => im.scope == .coreGeneral).length
    let fInstMods := (fMods.filter fun im => im.scope != .coreGeneral).length
    let sharpCount := (famBrackets.filter (·.entry.sharp)).length
    let openBrCount := (famBrackets.filter (!·.entry.sharp)).length
    let qHist := Json.mkObj (allAtlasQuantifiers.map fun q =>
      (quantifierJsonKey q, Json.num (famPareto.filter (·.entry.signature.quantifier == q)).length))
    let relBridge := bridgeCellsRelevantToFamily fam famFrontiers data.bridgeMatrix
    let bReady := Json.mkObj [
      ("whiteBox", Json.num (relBridge.filter (·.entry.status == .whiteBox)).length),
      ("testable", Json.num (relBridge.filter (·.entry.status == .testable)).length),
      ("untestable", Json.num (relBridge.filter (·.entry.status == .untestable)).length),
      ("openGap", Json.num (relBridge.filter (·.entry.status == .openGap)).length)
    ]
    Json.mkObj [
      ("id", Json.str fk),
      ("label", Json.str (familyLabel fam)),
      ("detail_file", Json.str s!"atlas/families/{fk}.json"),
      ("modules_count", Json.num fMods.length),
      ("core_modules_count", Json.num fCoreMods),
      ("instance_modules_count", Json.num fInstMods),
      ("pareto_frontier_count", Json.num famPareto.length),
      ("quantifier_histogram", qHist),
      ("dominance_edges_count", Json.num famEdges.length),
      ("dominance_max_depth", Json.num (computeMaxDepth famEdges)),
      ("rate_brackets_sharp", Json.num sharpCount),
      ("rate_brackets_open", Json.num openBrCount),
      ("open_claims_count", Json.num famOpen.length),
      ("open_bottlenecks", strListJson (famOpen.map (·.entry.id))),
      ("bridge_readiness", bReady)
    ]

  let paretoTotal := (data.frontiers.filter (·.entry.pareto)).length
  let strictEdgesTotal := (data.dominanceEdges.filter (·.edge.kind == .strictlyDominates)).length
  let sharpTotal := (data.rateBrackets.filter (·.entry.sharp)).length
  let nonAliasCount := autoIdx.nonAliasFamilies.size
  let unregisteredCount := (autoIdx.nonAliasFamilies.filter fun df =>
    !autoIdx.curatedDeclSet.contains df.decl).size
  let autoParetoCount := (autoIdx.nonAliasFamilies.filter fun df =>
    !autoIdx.strictlyDominatedDecls.contains df.decl).size
  let resolvedDomCount := (stats.discoveredDomEdges.filter fun de =>
    de.extracted.strongerDecl.isSome && de.extracted.weakerDecl.isSome).size

  Json.mkObj [
    ("schema_version", Json.str "atlas-v3"),
    ("certified_by", Json.str "tools/atlas_engine/CertifyAtlas.lean"),
    ("lean_toolchain", Json.str toolchain),
    ("axiom_policy", strListJson allowedAxiomTable),
    ("sorry_count", Json.num 0),
    ("nonstandard_axiom_count", Json.num 0),
    ("manifest_ids", strListJson data.manifestIds),
    ("totals", Json.mkObj [
      ("theorems_modules", Json.num stats.indexedModules.size),
      ("theorems_public_decls", Json.num stats.totalPublicDecls),
      ("theorem_families_discovered", Json.num stats.theoremFamiliesDiscovered),
      ("theorem_families_non_alias", Json.num nonAliasCount),
      ("theorem_families_curated", Json.num data.frontiers.length),
      ("theorem_families_unregistered", Json.num unregisteredCount),
      ("auto_pareto_count", Json.num autoParetoCount),
      ("pareto_frontier_count", Json.num paretoTotal),
      ("dominance_edges_discovered", Json.num stats.dominanceEdgesDiscovered),
      ("dominance_edges_resolved", Json.num resolvedDomCount),
      ("dominance_edges_curated", Json.num data.dominanceEdges.length),
      ("strict_dominance_edges_curated", Json.num strictEdgesTotal),
      ("open_claims_count", Json.num data.openClaims.length),
      ("bridge_matrix_cells", Json.num data.bridgeMatrix.length),
      ("rate_brackets_total", Json.num data.rateBrackets.length),
      ("rate_brackets_sharp", Json.num sharpTotal),
      ("taxonomy_admissible_cells", Json.num admissibleClaimForms.length),
      ("taxonomy_inadmissible_cells", Json.num inadmissibleClaimForms.length),
      ("witnesses_discovered", Json.num stats.witnessesDiscovered),
      ("grounding_rate", groundingRateJson stats.groundedCount stats.indexedModules.size),
      ("core_vs_instance", Json.mkObj [
        ("core_general", Json.mkObj [
          ("modules", Json.num coreMods),
          ("curated_frontiers", Json.num coreFrontiers),
          ("open_claims", Json.num coreOpen)
        ]),
        ("task_instances", Json.mkObj taskInstFields)
      ])
    ]),
    ("families", Json.arr familyCards.toArray),
    ("open_frontiers_summary", Json.arr (data.openClaims.toArray.map openClaimSummaryJson)),
    ("content_sha256", Json.mkObj (digests.map fun (k, v) => (k, Json.str v)))
  ]

private def buildSummaryMarkdown (toolchain : String) (stats : GlobalScanStats)
    (data : CertifiedAtlasData) : String := Id.run do
  let paretoTotal := (data.frontiers.filter (·.entry.pareto)).length
  let strictTotal := (data.dominanceEdges.filter (·.edge.kind == .strictlyDominates)).length
  let sharpTotal := (data.rateBrackets.filter (·.entry.sharp)).length
  let mut lines : Array String := #[
    "# OpenTheory Lean-Certified 3-Zoom Atlas Summary",
    "",
    s!"- **Schema:** `atlas-v3` · **Certifier:** `tools/atlas_engine/CertifyAtlas.lean` · **Toolchain:** `{toolchain}`",
    "- **Axiom Policy:** strictly `{Classical.choice, Quot.sound, propext}` · **`sorryAx`:** `0` · **Legacy Imports:** `0`",
    s!"- **Coverage:** `{stats.indexedModules.size}` `Theorems/` modules (`{stats.totalPublicDecls}` public declarations, `100%` grounded on `Objects`/`Assumptions`/`Problems`)",
    s!"- **Frontier & Graph:** `{paretoTotal}` Pareto frontiers (`{data.frontiers.length}` curated / `{stats.theoremFamiliesDiscovered}` discovered `TheoremFamily`s), `{data.dominanceEdges.length}` curated dominance edges (`{strictTotal}` strict / `{stats.dominanceEdgesDiscovered}` discovered), `{data.bridgeMatrix.length}` Bridge matrix cells, `{sharpTotal}/{data.rateBrackets.length}` sharp rate brackets, `{data.openClaims.length}` zero-`sorry` `OpenClaim`s",
    "",
    "## Problem Families (Zoom 2 Index)",
    "",
    "| Family | Detail File | Pareto Frontiers | Dominance Edges (Max Depth) | Sharp / Total Brackets | Open Claims |",
    "| :--- | :--- | ---: | ---: | ---: | ---: |"
  ]
  for fam in allAtlasFamilies do
    let fk := fam.toKey
    let famPareto := (data.frontiers.filter fun cf => cf.entry.family == fam && cf.entry.pareto).length
    let famEdges := data.dominanceEdges.filter (·.edge.family == fam)
    let depth := computeMaxDepth famEdges
    let famBr := data.rateBrackets.filter (·.entry.family == fam)
    let sharp := (famBr.filter (·.entry.sharp)).length
    let famOpen := (data.openClaims.filter (·.entry.family == fam)).length
    lines := lines.push
      s!"| **{familyLabel fam}** | `atlas/families/{fk}.json` | {famPareto} | {famEdges.length} ({depth}) | {sharp} / {famBr.length} | {famOpen} |"

  lines := lines ++ #[
    "",
    "## Systematic Bridge Readiness by Axis",
    "",
    "| Axis | White-Box | Black-Box Testable | Provably Untestable | Open Gap |",
    "| :--- | ---: | ---: | ---: | ---: |"
  ]
  for ax in allAtlasAxes do
    let axCells := data.bridgeMatrix.filter (·.entry.axis == ax)
    let wb := (axCells.filter (·.entry.status == .whiteBox)).length
    let te := (axCells.filter (·.entry.status == .testable)).length
    let un := (axCells.filter (·.entry.status == .untestable)).length
    let og := (axCells.filter (·.entry.status == .openGap)).length
    lines := lines.push s!"| `{ax.toKey}` | {wb} | {te} | {un} | {og} |"

  lines := lines ++ #[
    "",
    "## First-Class Zero-`sorry` Open Claims (Tier-A Non-Vacuity Verified)",
    ""
  ]
  if data.openClaims.isEmpty then
    lines := lines.push "_No `OpenClaim` entries registered in loaded manifests._"
  else
    lines := lines ++ #[
      "| ID | Family | Scope | Lean Declaration | Summary |",
      "| :--- | :--- | :--- | :--- | :--- |"
    ]
    for co in data.openClaims do
      let e := co.entry
      lines := lines.push
        s!"| `{e.id}` | `{e.family.toKey}` | `{e.scope.toKey}` | `{e.decl}` | {e.statementSummary} |"

  return ("\n".intercalate lines.toList) ++ "\n"

/-! ## 7. CLI Entry Point (`lake exe certify_atlas [--check]`) -/

private structure CliOpts where
  checkMode : Bool := false
  rootDir : System.FilePath := "."
  outDir : System.FilePath := "atlas"

private def parseArgs : List String → IO CliOpts
  | [] => return {}
  | "--check" :: rest => do
      let o ← parseArgs rest
      return { o with checkMode := true }
  | "--root" :: dir :: rest => do
      let o ← parseArgs rest
      return { o with rootDir := dir }
  | "--out" :: dir :: rest => do
      let o ← parseArgs rest
      return { o with outDir := dir }
  | flag :: _ =>
      throw (IO.userError s!"[FATAL] Unknown argument `{flag}`. Usage: certify_atlas [--check] [--root DIR] [--out DIR]")

private unsafe def runCertify (opts : CliOpts) : IO UInt32 := do
  let toolchain ← readLeanToolchain opts.rootDir
  let env ← loadOpenTheoryEnv opts.rootDir

  let ((stats, certData), _) ← (do
    let stats ← scanAndAuditCoreTheorems env opts.rootDir
    let manifests ← discoverManifests env
    let certData ← certifyManifests env manifests
    return (stats, certData)
  ).run {}

  -- Compute full auto-discovered TheoremFamily & dominance index across all `.olean`s
  let autoIdx := computeAutoDiscovery stats certData

  -- Build deterministic Zoom 2 (×9) and Zoom 3 outputs + SHA-256 digests
  let mut outputs : List (String × String) := []
  let mut digests : List (String × String) := []

  for fam in allAtlasFamilies do
    let fk := fam.toKey
    let relPath := s!"atlas/families/{fk}.json"
    let content := (buildFamilyJson fam stats certData autoIdx).pretty ++ "\n"
    let digest := sha256Hex content
    outputs := outputs ++ [(s!"families/{fk}.json", content)]
    digests := digests ++ [(relPath, digest)]

  let formalIndexContent := (buildFormalIndexJson stats certData autoIdx).compress ++ "\n"
  let formalIndexDigest := sha256Hex formalIndexContent
  outputs := outputs ++ [("formal-index.json", formalIndexContent)]
  digests := digests ++ [("atlas/formal-index.json", formalIndexDigest)]

  let strategicContent := (buildStrategicJson toolchain stats certData autoIdx digests).pretty ++ "\n"
  outputs := outputs ++ [("strategic.json", strategicContent)]

  let summaryContent := buildSummaryMarkdown toolchain stats certData
  outputs := outputs ++ [("summary.md", summaryContent)]

  let outBase := opts.rootDir / opts.outDir
  if opts.checkMode then
    let mut diffs : List String := []
    for (subPath, expected) in outputs do
      let fullPath := outBase / subPath
      if !(← fullPath.pathExists) then
        diffs := diffs ++ [s!"MISSING: {fullPath}"]
      else
        let actual ← IO.FS.readFile fullPath
        if actual != expected then
          diffs := diffs ++ [
            s!"DIFF: {fullPath} (disk sha256={sha256Hex actual}, certified sha256={sha256Hex expected})"
          ]
    if !diffs.isEmpty then
      IO.eprintln "[FAIL] `certify_atlas --check` detected stale or missing Atlas files:"
      for d in diffs do
        IO.eprintln s!"  - {d}"
      IO.eprintln "Re-run `lake exe certify_atlas` to regenerate."
      return 1
    IO.println s!"[OK] `certify_atlas --check`: all {outputs.length} Lean-certified 3-zoom Atlas files match deterministically ({stats.indexedModules.size} Theorems modules, {stats.totalPublicDecls} public decls, {certData.frontiers.length} curated frontiers, {certData.dominanceEdges.length} dominance edges, {certData.bridgeMatrix.length} bridge cells, {certData.openClaims.length} open claims, 0 sorryAx)."
    return 0
  else
    IO.FS.createDirAll (outBase / "families")
    for (subPath, content) in outputs do
      let fullPath := outBase / subPath
      IO.FS.writeFile fullPath content
    IO.println s!"[OK] Certified & wrote {outputs.length} 3-zoom Atlas files under {outBase} ({stats.indexedModules.size} Theorems modules, {stats.totalPublicDecls} public decls, {certData.frontiers.length} curated frontiers, {certData.dominanceEdges.length} dominance edges, {certData.bridgeMatrix.length} bridge cells, {certData.openClaims.length} open claims, 0 sorryAx)."
    return 0

end OpenTheory.AtlasEngine

unsafe def main (args : List String) : IO UInt32 := do
  let opts ← OpenTheory.AtlasEngine.parseArgs args
  OpenTheory.AtlasEngine.runCertify opts
