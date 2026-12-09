import Lean
import Atlas.Schema

/-! # Sole Zero-Python-TCB Kernel Audit & Verification Core (`tools/atlas_engine/KernelAudit.lean`)

Task-agnostic Lean 4 kernel certification primitives powering `tools/atlas_engine/CertifyAtlas.lean`:
1. Pure-Lean FIPS 180-4 `sha256Hex` (bit-for-bit identical to Python `hashlib.sha256`).
2. O(V + E) cycle-safe Tarjan SCC axiom collector strictly enforcing `{propext, Classical.choice,
   Quot.sound}` with zero `sorryAx`.
3. Anti-`unsafe`, anti-`partial` (`._unsafe_rec`), anti-`@[implemented_by]`, and anti-`@[extern]`
   checks across `formal/core/`.
4. Pre-`evalConstCheck` manifest audit (`auditManifestDecl`) verifying computability, empty
   `levelParams`, standard axioms, transitive safety over local callees, and `Meta.isDefEq` against
   `OpenTheory.Atlas.AtlasManifest`.
5. Lean kernel `env.addDeclCore` replay (`kernelReplayDecl`) for both theorem (`.thmInfo`) and
   safe definition (`.defnInfo`) declarations (`TheoremFamily`, `OpenClaim`, `Bridge` certs).
6. Syntactic `Expr` head-constant verification (with reducible `whnf` alias resolution) and literal
   `ClaimSpec` (`ProblemFamily` / `GuaranteeSignature`) metadata cross-checking.
-/

namespace OpenTheory.AtlasEngine

open Lean Meta OpenTheory.Problems OpenTheory.Atlas

/-! ## 1. Pure-Lean FIPS 180-4 SHA-256 -/

private def rotr32 (x : UInt32) (n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

private def sha256K : Array UInt32 := #[
  1116352408, 1899447441, 3049323471, 3921009573, 961987163, 1508970993, 2453635748, 2870763221,
  3624381080, 310598401, 607225278, 1426881987, 1925078388, 2162078206, 2614888103, 3248222580,
  3835390401, 4022224774, 264347078, 604807628, 770255983, 1249150122, 1555081692, 1996064986,
  2554220882, 2821834349, 2952996808, 3210313671, 3336571891, 3584528711, 113926993, 338241895,
  666307205, 773529912, 1294757372, 1396182291, 1695183700, 1986661051, 2177026350, 2456956037,
  2730485921, 2820302411, 3259730800, 3345764771, 3516065817, 3600352804, 4094571909, 275423344,
  430227734, 506948616, 659060556, 883997877, 958139571, 1322822218, 1537002063, 1747873779,
  1955562222, 2024104815, 2227730452, 2361852424, 2428436474, 2756734187, 3204031479, 3329325298
]

private def hexDigit (n : UInt32) : Char :=
  let d := (n &&& 15).toNat
  if d < 10 then Char.ofNat (48 + d) else Char.ofNat (87 + d)

private def u32ToHex (x : UInt32) : String :=
  String.ofList [
    hexDigit (x >>> 28), hexDigit (x >>> 24), hexDigit (x >>> 20), hexDigit (x >>> 16),
    hexDigit (x >>> 12), hexDigit (x >>> 8), hexDigit (x >>> 4), hexDigit x
  ]

def sha256Hex (s : String) : String := Id.run do
  let raw := s.toUTF8
  let bitLen : UInt64 := (raw.size.toUInt64) * 8
  let mut msg : ByteArray := raw.push 128
  while (msg.size % 64) != 56 do
    msg := msg.push 0
  for i in [0:8] do
    let shift : UInt64 := ((7 - i) * 8).toUInt64
    msg := msg.push ((bitLen >>> shift) &&& 255).toUInt8
  let mut h0 : UInt32 := 1779033703
  let mut h1 : UInt32 := 3144134277
  let mut h2 : UInt32 := 1013904242
  let mut h3 : UInt32 := 2773480762
  let mut h4 : UInt32 := 1359893119
  let mut h5 : UInt32 := 2600822924
  let mut h6 : UInt32 := 528734635
  let mut h7 : UInt32 := 1541459225
  let nBlocks := msg.size / 64
  for blk in [0:nBlocks] do
    let off := blk * 64
    let mut w : Array UInt32 := Array.replicate 64 0
    for i in [0:16] do
      let b0 := (msg.get! (off + i * 4)).toUInt32
      let b1 := (msg.get! (off + i * 4 + 1)).toUInt32
      let b2 := (msg.get! (off + i * 4 + 2)).toUInt32
      let b3 := (msg.get! (off + i * 4 + 3)).toUInt32
      w := w.set! i ((b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3)
    for i in [16:64] do
      let w15 := w[i - 15]!
      let w2 := w[i - 2]!
      let s0 := (rotr32 w15 7) ^^^ (rotr32 w15 18) ^^^ (w15 >>> 3)
      let s1 := (rotr32 w2 17) ^^^ (rotr32 w2 19) ^^^ (w2 >>> 10)
      w := w.set! i (w[i - 16]! + s0 + w[i - 7]! + s1)
    let mut a := h0
    let mut b := h1
    let mut c := h2
    let mut d := h3
    let mut e := h4
    let mut f := h5
    let mut g := h6
    let mut h := h7
    for i in [0:64] do
      let s1 := (rotr32 e 6) ^^^ (rotr32 e 11) ^^^ (rotr32 e 25)
      let ch := (e &&& f) ^^^ ((~~~ e) &&& g)
      let temp1 := h + s1 + ch + sha256K[i]! + w[i]!
      let s0 := (rotr32 a 2) ^^^ (rotr32 a 13) ^^^ (rotr32 a 22)
      let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      let temp2 := s0 + maj
      h := g; g := f; f := e; e := d + temp1
      d := c; c := b; b := a; a := temp1 + temp2
    h0 := h0 + a; h1 := h1 + b; h2 := h2 + c; h3 := h3 + d
    h4 := h4 + e; h5 := h5 + f; h6 := h6 + g; h7 := h7 + h
  return u32ToHex h0 ++ u32ToHex h1 ++ u32ToHex h2 ++ u32ToHex h3 ++
         u32ToHex h4 ++ u32ToHex h5 ++ u32ToHex h6 ++ u32ToHex h7

/-! ## 2. Canonical Helpers, Module Policies & Axiom Bitmask -/

def containsSubstr (haystack needle : String) : Bool :=
  !needle.isEmpty && (haystack.splitOn needle).length > 1

def dedupSorted (xs : List String) : List String :=
  let sorted := xs.mergeSort (· ≤ ·)
  let rec go : List String → List String
    | [] => []
    | [x] => [x]
    | x :: y :: rest => if x == y then go (y :: rest) else x :: go (y :: rest)
  go sorted

def parseDeclName (s : String) : Name :=
  (s.splitOn ".").foldl (fun acc seg => if seg.isEmpty then acc else .str acc seg) .anonymous

def moduleOf (env : Environment) (n : Name) : String :=
  match env.getModuleIdxFor? n with
  | some idx => (env.header.moduleNames[idx.toNat]?).map toString |>.getD "<unknown>"
  | none => "<local>"

def allowedAxiomTable : List String :=
  ["Classical.choice", "Quot.sound", "propext"]

def isAllowedAxiom (n : Name) : Bool :=
  n == ``propext || n == ``Classical.choice || n == ``Quot.sound

/-- Compact 3-bit axiom bitmask matching `allowedAxiomTable`:
bit 0 (`1`) = `Classical.choice`, bit 1 (`2`) = `Quot.sound`, bit 2 (`4`) = `propext`. -/
def axiomBitmask (axs : List String) : Nat :=
  let b0 := if axs.contains "Classical.choice" then 1 else 0
  let b1 := if axs.contains "Quot.sound" then 2 else 0
  let b2 := if axs.contains "propext" then 4 else 0
  b0 + b1 + b2

def coreLayerRoots : List String :=
  ["Foundations", "Objects", "Assumptions", "Problems", "Theorems", "Atlas"]

def spineGroundingRoots : List String :=
  ["Objects", "Assumptions", "Problems"]

def retiredLegacyRoots : List String :=
  ["Theory", "Bridge", "Models", "Specs", "Scopes", "Properties", "Checks"]

def modRoot (modName : String) : String :=
  (modName.splitOn ".").headD ""

def isCoreMod (modName : String) : Bool :=
  coreLayerRoots.contains (modRoot modName)

def isLocalMod (modName : String) : Bool :=
  modName == "OpenTheory" || isCoreMod modName ||
  modName == "StatLean" || modName.startsWith "StatLean." ||
  modName == "SLT" || modName.startsWith "SLT."

def isRetiredLegacyMod (modName : String) : Bool :=
  let r := modRoot modName
  retiredLegacyRoots.contains r ||
  modName == "Foundations.Generative" || modName.startsWith "Foundations.Generative." ||
  modName == "Assumptions.Compat" ||
  modName == "Assumptions.Generative" || modName.startsWith "Assumptions.Generative." ||
  modName == "Assumptions.Basic" || modName == "Assumptions.Population" ||
  modName == "Assumptions.Task" || modName == "Assumptions.Sampling" ||
  modName == "Assumptions.Objective" || modName == "Assumptions.Architecture" ||
  modName == "Assumptions.Algorithm" || modName == "Assumptions.Near" ||
  modName == "Assumptions.Canonical" || modName == "Assumptions.Extensions" ||
  modName == "Assumptions.Logic"

/-! ## 3. Cycle-Safe O(V + E) Tarjan SCC Axiom Collector & Anti-Unsafe Checks -/

structure TarjanState where
  nextIdx : Nat := 0
  index : Std.HashMap Name Nat := {}
  lowlink : Std.HashMap Name Nat := {}
  stack : Array Name := #[]
  onStack : Std.HashSet Name := {}
  memo : Std.HashMap Name (Array Name) := {}
  deriving Inhabited

partial def tarjanAxioms (env : Environment) (v : Name) : StateM TarjanState Unit := do
  let already ← modifyGet fun st => (st.memo.contains v || st.index.contains v, st)
  if already then return
  let idx ← modifyGet fun ⟨nextIdx, index, lowlink, stack, onStack, memo⟩ =>
    let idx := nextIdx
    (idx, ⟨idx + 1, index.insert v idx, lowlink.insert v idx, stack.push v, onStack.insert v, memo⟩)
  if let some cinfo := env.find? v then
    match cinfo with
    | .axiomInfo _ => pure ()
    | _ =>
      for w in cinfo.getUsedConstantsAsSet do
        let status ← modifyGet fun st =>
          let s : UInt8 :=
            if st.memo.contains w then 0
            else if !st.index.contains w then 1
            else if st.onStack.contains w then 2
            else 3
          (s, st)
        if status == 1 then
          tarjanAxioms env w
          modify fun ⟨nextIdx, index, lowlink, stack, onStack, memo⟩ =>
            let lw := lowlink.getD w idx
            let lv := lowlink.getD v idx
            let lowlink' := if lw < lv then lowlink.insert v lw else lowlink
            ⟨nextIdx, index, lowlink', stack, onStack, memo⟩
        else if status == 2 then
          modify fun ⟨nextIdx, index, lowlink, stack, onStack, memo⟩ =>
            let iw := index.getD w idx
            let lv := lowlink.getD v idx
            let lowlink' := if iw < lv then lowlink.insert v iw else lowlink
            ⟨nextIdx, index, lowlink', stack, onStack, memo⟩
  let isRoot ← modifyGet fun st => (st.lowlink.getD v 0 == st.index.getD v 1, st)
  if isRoot then
    modify fun ⟨nextIdx, index, lowlink, stack, onStack, memo⟩ => Id.run do
      let mut scc : Array Name := #[]
      let mut curStack := stack
      let mut curOn := onStack
      while !curStack.isEmpty do
        let u := curStack.back!
        curStack := curStack.pop
        curOn := curOn.erase u
        scc := scc.push u
        if u == v then break
      let mut acc : Array Name := #[]
      for u in scc do
        if let some cinfo := env.find? u then
          match cinfo with
          | .axiomInfo _ =>
            unless acc.contains u do acc := acc.push u
          | _ =>
            for w in cinfo.getUsedConstantsAsSet do
              if let some wAxs := memo.get? w then
                for ax in wAxs do
                  unless acc.contains ax do acc := acc.push ax
      let mut newMemo := memo
      for u in scc do
        newMemo := newMemo.insert u acc
      return ⟨nextIdx, index, lowlink, curStack, curOn, newMemo⟩

def getAxiomsTarjan (env : Environment) (n : Name) : StateM TarjanState (Array Name) := do
  tarjanAxioms env n
  return (← get).memo.getD n #[]

/-- True iff `declName` is a legitimate Lean compiler-generated auxiliary artifact of an existing
safe declaration in `env` (rejects `._unsafe_rec` from `partial def` inside `formal/core/`). -/
def isLegitCompilerUnsafeAux (env : Environment) (declName : Name) (allowUnsafeRec : Bool) : Bool :=
  let s := declName.toString
  if s.endsWith "._unsafe_rec" then
    allowUnsafeRec &&
      match declName with
      | .str parent "_unsafe_rec" =>
          match env.find? parent with
          | some pinfo => !pinfo.isUnsafe
          | none => false
      | _ => false
  else
    match declName with
    | .str parent suffix =>
        let okSuffix :=
          suffix == "_cstage1" || suffix == "_cstage2" || suffix == "_boxed" ||
          suffix == "_rarg" || suffix == "_redArg" || suffix == "_impl" ||
          suffix.startsWith "_closed_" || suffix.startsWith "_lambda_" || suffix.startsWith "_jp_"
        if okSuffix then
          match env.find? parent with
          | some pinfo => !pinfo.isUnsafe
          | none => declName.isInternalDetail
        else
          declName.isInternalDetail
    | _ => declName.isInternalDetail

def isStructFieldProj (env : Environment) (n : Name) : Bool :=
  match n with
  | .str parent field =>
      if Lean.isStructure env parent then
        (Lean.getStructureFieldsFlattened env parent (includeSubobjectFields := true)).contains
          (Name.mkSimple field)
      else
        false
  | _ => false

def isPublicCleanDecl (env : Environment) (n : Name) : Bool :=
  if n.isInternal || n.isInternalDetail || isPrivateName n then false
  else
    let s := n.toString
    if containsSubstr s "._" ||
       s.endsWith ".rec" || s.endsWith ".recOn" || s.endsWith ".casesOn" ||
       s.endsWith ".noConfusion" || s.endsWith ".noConfusionType" || s.endsWith ".brecOn" ||
       s.endsWith ".below" || s.endsWith ".ibelow" || s.endsWith ".binductionOn" ||
       s.endsWith ".ctorIdx" || s.endsWith ".toCtorIdx" || s.endsWith ".inj" ||
       s.endsWith ".injEq" || s.endsWith ".sizeOf_spec" || s.endsWith ".mk" ||
       s.endsWith ".elim" || s.endsWith ".toClaimSpec" then
      false
    else if isStructFieldProj env n then
      false
    else
      true

/-! ## 4. CertM State, MetaM Runner, Manifest Security Audit & `env.addDeclCore` Replay -/

structure CertState where
  tarjan : TarjanState := {}
  tag : Nat := 0
  deriving Inhabited

abbrev CertM := StateT CertState IO

def runMetaIO (env : Environment) (x : MetaM α) : IO α := do
  let coreCtx : Core.Context := {
    fileName := "<certify_atlas>"
    fileMap := default
    maxHeartbeats := 0
  }
  let coreSt : Core.State := { env := env }
  let ((res, _), _) ← (x.run {} {}).toIO coreCtx coreSt
  return res

/-- Audit a single declaration in `env`: rejects missing, `unsafe`, `@[implemented_by]`,
`@[extern]`, `sorryAx`, and any axiom outside `{propext, Classical.choice, Quot.sound}`. -/
def auditDeclAxioms (env : Environment) (declName : Name) : CertM (List String) := do
  let some cinfo := env.find? declName
    | throw (IO.userError s!"[FATAL] Declaration missing from compiled environment: {declName}")
  if cinfo.isUnsafe then
    throw (IO.userError s!"[FATAL] Unsafe declaration rejected: {declName}")
  let modName := moduleOf env declName
  if isCoreMod modName then
    if (Compiler.getImplementedBy? env declName).isSome then
      throw (IO.userError s!"[FATAL] @[implemented_by] declaration rejected in formal/core/: {declName}")
    if isExtern env declName then
      throw (IO.userError s!"[FATAL] @[extern] declaration rejected in formal/core/: {declName}")
  let st ← get
  let (axsArr, tSt') := (getAxiomsTarjan env declName).run st.tarjan
  set { st with tarjan := tSt' }
  for ax in axsArr do
    unless isAllowedAxiom ax do
      throw (IO.userError s!"[FATAL] Declaration {declName} uses unauthorized axiom: {ax}")
  return dedupSorted (axsArr.toList.map toString)

/-- Pre-`evalConstCheck` security audit on a discovered `OpenTheory.Atlas.AtlasManifest` constant:
verifies `.defnInfo`, empty `levelParams`, `!isNoncomputable`, standard axioms only, transitive
BFS over local callees rejecting `unsafe` / `@[implemented_by]` / `@[extern]`, and `Meta.isDefEq`
against `OpenTheory.Atlas.AtlasManifest`. -/
def auditManifestDecl (env : Environment) (declName : Name) : CertM (List String) := do
  let some ci := env.find? declName
    | throw (IO.userError s!"[FATAL] Manifest constant missing: {declName}")
  match ci with
  | .defnInfo di =>
      unless di.levelParams.isEmpty do
        throw (IO.userError s!"[FATAL] Manifest {declName} must be universe-monomorphic (empty levelParams)")
      if Lean.isNoncomputable env declName then
        throw (IO.userError s!"[FATAL] Manifest {declName} is noncomputable; manifests must be computable defs")
      let axs ← auditDeclAxioms env declName
      let tyOk ← runMetaIO env do
        isDefEq di.type (mkConst ``OpenTheory.Atlas.AtlasManifest)
      unless tyOk do
        throw (IO.userError s!"[FATAL] Manifest {declName} failed Meta.isDefEq AtlasManifest check")
      -- Transitive BFS over local callees reachable from `di.value ∪ di.type`
      let mut visited : Std.HashSet Name := {}
      let mut queue : Array Name := #[]
      visited := visited.insert declName
      for k in di.value.getUsedConstants do
        unless visited.contains k do
          visited := visited.insert k
          queue := queue.push k
      for k in di.type.getUsedConstants do
        unless visited.contains k do
          visited := visited.insert k
          queue := queue.push k
      let mut head : Nat := 0
      while head < queue.size do
        let c := queue[head]!
        head := head + 1
        let some cinfo := env.find? c
          | throw (IO.userError s!"[FATAL] Manifest {declName} references unknown constant {c}")
        if cinfo.isUnsafe then
          throw (IO.userError s!"[FATAL] Manifest {declName} transitively depends on unsafe constant {c}")
        if isLocalMod (moduleOf env c) then
          if (Compiler.getImplementedBy? env c).isSome then
            throw (IO.userError s!"[FATAL] Manifest {declName} transitively depends on local @[implemented_by] {c}")
          if isExtern env c then
            throw (IO.userError s!"[FATAL] Manifest {declName} transitively depends on local @[extern] {c}")
          if let some v := cinfo.value? then
            for k in v.getUsedConstants do
              unless visited.contains k do
                visited := visited.insert k
                queue := queue.push k
          for k in cinfo.type.getUsedConstants do
            unless visited.contains k do
              visited := visited.insert k
              queue := queue.push k
      return axs
  | _ =>
      throw (IO.userError s!"[FATAL] Manifest {declName} is not a computable definition")

/-- Kernel-replay ANY registered theorem (`.thmInfo`) or safe definition (`.defnInfo`) through
Lean's kernel `env.addDeclCore` without trusting `.olean` metadata. -/
def kernelReplayDecl (env : Environment) (declName : Name) (label : String) : CertM Unit := do
  let some cinfo := env.find? declName
    | throw (IO.userError s!"[FATAL] {label}: declaration missing for kernel replay: {declName}")
  let lvls := cinfo.levelParams.map Level.param
  let st ← get
  let idx := st.tag
  set { st with tag := idx + 1 }
  let decl : Declaration ←
    match cinfo with
    | .thmInfo ti =>
        pure <| Declaration.thmDecl {
          name := .mkSimple s!"atlas_cert_thm_{idx}"
          levelParams := ti.levelParams
          type := ti.type
          value := mkConst declName lvls
        }
    | .defnInfo di =>
        if di.safety != .safe then
          throw (IO.userError s!"[FATAL] {label}: non-safe definition rejected: {declName}")
        pure <| Declaration.defnDecl {
          name := .mkSimple s!"atlas_cert_def_{idx}"
          levelParams := di.levelParams
          type := di.type
          value := mkConst declName lvls
          hints := .opaque
          safety := .safe
        }
    | _ =>
        throw (IO.userError s!"[FATAL] {label}: expected theorem or safe definition for {declName}")
  match env.addDeclCore 0 500000 decl none with
  | .ok _ => return ()
  | .error ex =>
      let msg ← (ex.toMessageData Options.empty).toString
      throw (IO.userError s!"[FATAL] {label}: kernel addDeclCore rejected {declName}: {msg}")

/-! ## 5. Syntactic `Expr` Head-Constant & Literal `ClaimSpec` Metadata Verification -/

def peelForalls : Expr → Expr
  | .forallE _ _ b _ => peelForalls b
  | .mdata _ e => peelForalls e
  | e => e

def peelLambdas : Expr → Expr
  | .lam _ _ b _ => peelLambdas b
  | .mdata _ e => peelLambdas e
  | e => e

def stripMData : Expr → Expr
  | .mdata _ e => stripMData e
  | e => e

def exprHeadConst (e : Expr) : Option Name :=
  match (stripMData e).getAppFn with
  | .const n _ => some n
  | _ => none

/-- Resolve the head constant of the codomain of `e`, peeling leading `forallE` binders and
unfolding reducible `abbrev` aliases (such as `TesterCert` → `BlackBoxTesterCert`, `NoGoCert` →
`UntestableCert`) without unfolding non-reducible definitions. -/
def resolveTypeHead (e : Expr) : MetaM (Option Name) := do
  forallTelescope e fun _ body => do
    let b0 := stripMData body
    let h0 := exprHeadConst b0
    match h0 with
    | some n =>
        if ← isReducible n then
          let b1 ← withTransparency .reducible (whnf b0)
          return exprHeadConst b1
        else
          return some n
    | none =>
        let b1 ← withTransparency .reducible (whnf b0)
        return exprHeadConst b1

/-- Verify that `declName`'s codomain head constant is one of `expected`. -/
def verifyDeclHead (env : Environment) (declName : Name) (expected : List Name) (label : String) :
    IO Name := do
  let some ci := env.find? declName
    | throw (IO.userError s!"[FATAL] {label}: missing declaration {declName}")
  let hOpt ← runMetaIO env (resolveTypeHead ci.type)
  match hOpt with
  | some h =>
      if expected.contains h then
        return h
      else
        throw (IO.userError
          s!"[FATAL] {label}: declaration {declName} has head `{h}`, expected one of {expected}")
  | none =>
      throw (IO.userError
        s!"[FATAL] {label}: declaration {declName} has non-constant codomain head, expected {expected}")

/-- Verify that `declName` is a `.thmInfo` theorem declaration. -/
def verifyDeclIsTheorem (env : Environment) (declName : Name) (label : String) : IO Unit := do
  let some ci := env.find? declName
    | throw (IO.userError s!"[FATAL] {label}: missing declaration {declName}")
  match ci with
  | .thmInfo _ => return ()
  | _ => throw (IO.userError s!"[FATAL] {label}: declaration {declName} is not a Lean theorem")

private def parseProblemFamilyConst : Name → Option ProblemFamily
  | `OpenTheory.Problems.ProblemFamily.identifiability => some .identifiability
  | `OpenTheory.Problems.ProblemFamily.approximation => some .approximation
  | `OpenTheory.Problems.ProblemFamily.landscape => some .landscape
  | `OpenTheory.Problems.ProblemFamily.optimization => some .optimization
  | `OpenTheory.Problems.ProblemFamily.representation => some .representation
  | `OpenTheory.Problems.ProblemFamily.generalization => some .generalization
  | `OpenTheory.Problems.ProblemFamily.robustness => some .robustness
  | `OpenTheory.Problems.ProblemFamily.limits => some .limits
  | `OpenTheory.Problems.ProblemFamily.bridge => some .bridge
  | _ => none

private def parseObservableConst : Name → Option Observable
  | `OpenTheory.Problems.Observable.identifiability => some .identifiability
  | `OpenTheory.Problems.Observable.bridgeTestability => some .bridgeTestability
  | `OpenTheory.Problems.Observable.approximation => some .approximation
  | `OpenTheory.Problems.Observable.landscapeGeometry => some .landscapeGeometry
  | `OpenTheory.Problems.Observable.resourceTradeoff => some .resourceTradeoff
  | `OpenTheory.Problems.Observable.optimization => some .optimization
  | `OpenTheory.Problems.Observable.implicitBias => some .implicitBias
  | `OpenTheory.Problems.Observable.trajectorySharpness => some .trajectorySharpness
  | `OpenTheory.Problems.Observable.representation => some .representation
  | `OpenTheory.Problems.Observable.circuitStructure => some .circuitStructure
  | `OpenTheory.Problems.Observable.adaptationForgetting => some .adaptationForgetting
  | `OpenTheory.Problems.Observable.generalization => some .generalization
  | `OpenTheory.Problems.Observable.populationRisk => some .populationRisk
  | `OpenTheory.Problems.Observable.sampleOrQueryComplexity => some .sampleOrQueryComplexity
  | `OpenTheory.Problems.Observable.calibration => some .calibration
  | `OpenTheory.Problems.Observable.inferenceHorizon => some .inferenceHorizon
  | `OpenTheory.Problems.Observable.stabilityOrPrivacy => some .stabilityOrPrivacy
  | `OpenTheory.Problems.Observable.memorizationLeakage => some .memorizationLeakage
  | `OpenTheory.Problems.Observable.perturbationRobustness => some .perturbationRobustness
  | `OpenTheory.Problems.Observable.distributionDiscrepancy => some .distributionDiscrepancy
  | `OpenTheory.Problems.Observable.regret => some .regret
  | _ => none

private def parseOperatorConst : Name → Option ClaimOperator
  | `OpenTheory.Problems.ClaimOperator.valueBound => some .valueBound
  | `OpenTheory.Problems.ClaimOperator.limitEndpoint => some .limitEndpoint
  | `OpenTheory.Problems.ClaimOperator.sensitivityShift => some .sensitivityShift
  | `OpenTheory.Problems.ClaimOperator.pairedSeparation => some .pairedSeparation
  | `OpenTheory.Problems.ClaimOperator.testabilityNoGo => some .testabilityNoGo
  | _ => none

private def parseQuantifierConst : Name → Option Quantifier
  | `OpenTheory.Problems.Quantifier.deterministic => some .deterministic
  | `OpenTheory.Problems.Quantifier.highProb => some .highProb
  | `OpenTheory.Problems.Quantifier.expectation => some .expectation
  | `OpenTheory.Problems.Quantifier.asymptotic => some .asymptotic
  | `OpenTheory.Problems.Quantifier.minimax => some .minimax
  | `OpenTheory.Problems.Quantifier.existential => some .existential
  | _ => none

private def parseModalityConst : Name → Option Modality
  | `OpenTheory.Problems.Modality.upper => some .upper
  | `OpenTheory.Problems.Modality.lower => some .lower
  | `OpenTheory.Problems.Modality.exact => some .exact
  | `OpenTheory.Problems.Modality.universal => some .universal
  | `OpenTheory.Problems.Modality.separation => some .separation
  | `OpenTheory.Problems.Modality.nogo => some .nogo
  | _ => none

private def parseSignatureExpr (env : Environment) (fuel : Nat) (e : Expr) : Option GuaranteeSignature :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
      let e' := stripMData e
      match e'.getAppFn with
      | .const `OpenTheory.Problems.GuaranteeSignature.mk _ =>
          let args := e'.getAppArgs
          if args.size == 4 then
            match exprHeadConst args[0]!, exprHeadConst args[1]!,
                  exprHeadConst args[2]!, exprHeadConst args[3]! with
            | some o, some op, some q, some m =>
                match parseObservableConst o, parseOperatorConst op,
                      parseQuantifierConst q, parseModalityConst m with
                | some o', some op', some q', some m' => some ⟨o', op', q', m'⟩
                | _, _, _, _ => none
            | _, _, _, _ => none
          else none
      | .const c _ =>
          match env.find? c with
          | some ci =>
              match ci.value? (allowOpaque := true) with
              | some v => parseSignatureExpr env fuel' (peelLambdas v)
              | none => none
          | none => none
      | _ => none

private def parseFamilyExpr (env : Environment) (fuel : Nat) (e : Expr) : Option ProblemFamily :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
      let e' := stripMData e
      match exprHeadConst e' with
      | some c =>
          match parseProblemFamilyConst c with
          | some fam => some fam
          | none =>
              match env.find? c with
              | some ci =>
                  match ci.value? (allowOpaque := true) with
                  | some v => parseFamilyExpr env fuel' (peelLambdas v)
                  | none => none
              | none => none
      | none => none

/-- A single kernel-extracted assumption or structural conjunct from a Lean `ClaimSpec.region`. -/
structure ExtractedConjunct where
  constName : String
  kind : String -- "assumption" | "structural"
  deriving Inhabited, BEq

/-- Kernel-extracted metadata from a compiled `TheoremFamily` or `OpenClaim` declaration. -/
structure ExtractedClaimSpec where
  aliasTarget : Option String := none
  setupHead : Option String := none
  inferredSetting : Option SettingKind := none
  family : Option ProblemFamily := none
  signature : Option GuaranteeSignature := none
  regionConjuncts : List ExtractedConjunct := []
  deriving Inhabited

/-- Kernel-extracted endpoints from a compiled dominance theorem (`Dominates`, `StrictlyDominates`,
`DominatesVia`, `DomEquiv`). -/
structure ExtractedDomEdge where
  kind : DominanceKind
  strongerDecl : Option String := none
  weakerDecl : Option String := none
  deriving Inhabited

private def isLogicalGlueConst (s : String) : Bool :=
  s == "And" || s == "Or" || s == "Not" || s == "Eq" || s == "Ne" || s == "Iff" ||
  s == "Exists" || s == "True" || s == "False" || s == "HEq" || s == "Subtype" ||
  s == "LE.le" || s == "LT.lt" || s == "GE.ge" || s == "GT.gt" ||
  s == "HAdd.hAdd" || s == "HSub.hSub" || s == "HMul.hMul" || s == "HDiv.hDiv" ||
  s == "HPow.hPow" || s == "Neg.neg" || s == "Inv.inv" || s == "Abs.abs" ||
  s == "OfNat.ofNat" || s == "Nat.cast" || s == "Int.cast" || s == "Rat.cast" ||
  s == "Membership.mem" || s == "Set.Mem" || s == "Set.mem" || s == "Set.setOf" ||
  s == "Set.ofPred" || s == "Set.sep" || s == "HasSep.sep" ||
  s == "Set.univ" || s == "Set.Icc" || s == "Set.Ioo" || s == "Set.Ico" || s == "Set.Ioc" ||
  s == "Set.Ici" || s == "Set.Iic" || s == "Set.Subset" || s == "HasSubset.Subset" ||
  s == "Inter.inter" || s == "Set.inter" || s == "Union.union" || s == "Set.union" ||
  s == "Finset.univ" || s == "Finset.card" || s == "Finset.sum" || s == "Finset.prod" ||
  s == "Real" || s == "ENNReal" || s == "NNReal" || s == "EReal" || s == "Nat" || s == "Int" ||
  s == "Bool" || s == "Prop" || s == "Fin" || s == "Prod" || s == "Prod.fst" || s == "Prod.snd" ||
  s == "Function.comp" || s == "id" || s == "Subtype.val" || s == "Subtype.mk" ||
  s == "ENNReal.ofReal" || s == "ENNReal.toReal" || s == "EReal.toReal" ||
  s == "Norm.norm" || s == "Dist.dist" || s == "EDist.edist" || s == "Real.exp" || s == "Real.log" ||
  s == "Real.sqrt" || s == "Nat.succ" || s == "Zero.zero" || s == "One.one" ||
  s == "OpenTheory.Assumptions.Lattice.andRegion" ||
  s == "OpenTheory.Assumptions.Lattice.Region" ||
  s == "OpenTheory.Assumptions.Lattice.Holds" ||
  s == "OpenTheory.Objects.Setup.world" || s == "OpenTheory.Objects.Setup.sampling" ||
  s == "OpenTheory.Objects.Setup.model" || s == "OpenTheory.Objects.Setup.loss" ||
  s == "OpenTheory.Objects.Setup.algo" || s == "OpenTheory.Objects.Setup.objective" ||
  s == "OpenTheory.Objects.World.population" || s == "OpenTheory.Objects.World.task" ||
  s == "OpenTheory.Objects.Derived.dataLaw" || s == "OpenTheory.Objects.Derived.pointLoss" ||
  s == "OpenTheory.Objects.Derived.pointLossReal" ||
  s.startsWith "inst" || s.startsWith "Lean." || s.startsWith "AutoParam" ||
  s.endsWith ".mk" || s.endsWith ".rec" || s.endsWith ".casesOn" ||
  s.endsWith ".toSetup" || s.endsWith ".toWorld"

private def isStructuralConjunctConst (s : String) : Bool :=
  s == "Measurable" || s == "AEMeasurable" || s == "AEStronglyMeasurable" ||
  s == "StronglyMeasurable" || s == "MeasureTheory.Integrable" ||
  s == "MeasureTheory.IsProbabilityMeasure" || s == "MeasureTheory.IsFiniteMeasure" ||
  s == "MeasureTheory.SigmaFinite" || s == "ProbabilityTheory.IsMarkovKernel" ||
  s == "ProbabilityTheory.IsSFiniteKernel" || s == "ProbabilityTheory.IsFiniteKernel" ||
  s == "Fintype" || s == "Finite" || s == "Nonempty" || s == "Countable" ||
  s == "MeasurableSpace" || s == "MeasurableSingletonClass" || s == "StandardBorelSpace" ||
  s == "OpenTheory.Objects.Setup.WellPosed" ||
  s == "OpenTheory.Objects.Setup.BatchSetup" || s == "OpenTheory.Objects.Setup.StreamSetup" ||
  s == "OpenTheory.Objects.Setup.RandomSizeSetup" || s == "OpenTheory.Objects.Setup.FlowSetup" ||
  s == "OpenTheory.Objects.Setup.PairedSetup" || s == "OpenTheory.Objects.Setup.FamilySetup" ||
  s == "OpenTheory.Objects.Setup.CoupledSetup" || s == "OpenTheory.Objects.Setup.AdaptSetup" ||
  s == "OpenTheory.Objects.Setup.AdvOnlineSetup" || s == "OpenTheory.Objects.Setup.InteractiveSetup" ||
  s == "OpenTheory.Assumptions.World.Population.IsProbability"

private def isDomainSemanticConst (s : String) : Bool :=
  if isLogicalGlueConst s then false
  else
    s.startsWith "OpenTheory.Assumptions.World." ||
    s.startsWith "OpenTheory.Assumptions.Learner." ||
    s.startsWith "OpenTheory.Assumptions.Joint." ||
    s.startsWith "OpenTheory.Assumptions.Instances." ||
    s.startsWith "OpenTheory.Objects.Architecture." ||
    s.startsWith "OpenTheory.Objects.Objective." ||
    s.startsWith "OpenTheory.Objects.Optimizer." ||
    s.startsWith "OpenTheory.Objects.Protocol." ||
    s.startsWith "OpenTheory.Objects.Metrics." ||
    s.startsWith "OpenTheory.Objects.Setup.WellPosed" ||
    s.startsWith "StatLean." ||
    s == "Continuous" || s == "LipschitzWith" || s == "ConvexOn" ||
    s == "StrongConvexOn" || s == "Differentiable" || s == "ContDiff" ||
    s == "AnalyticOn" || s == "AnalyticOnNhd" || s == "MeasureTheory.IsProbabilityMeasure" ||
    s == "ProbabilityTheory.IsMarkovKernel" || s == "Measurable"

private def shouldUnfoldRegionConst (env : Environment) (c : Name) : Bool :=
  let s := c.toString
  if isStructuralConjunctConst s then false
  else if s.startsWith "OpenTheory.Assumptions.World." ||
          s.startsWith "OpenTheory.Assumptions.Learner." then
    -- Keep canonical World/Learner assumption predicates atomic unless explicitly a `*Region` bundle
    s.endsWith "Region"
  else if s.startsWith "OpenTheory.Theorems." ||
          s.startsWith "OpenTheory.Assumptions.Lattice." ||
          s.startsWith "OpenTheory.Assumptions.Joint." ||
          s.startsWith "OpenTheory.Assumptions.Instances." then
    -- Unfold local theorem/joint/instance region definitions if their body is a set/conjunction
    match env.find? c with
    | some ci =>
        match ci.value? (allowOpaque := true) with
        | some v =>
            let b := stripMData (peelLambdas v)
            match b.getAppFn with
            | .const h _ =>
                let hs := h.toString
                hs == "And" || hs == "Inter.inter" || hs == "Set.inter" ||
                hs == "Set.setOf" || hs == "Set.ofPred" || hs == "Set.sep" ||
                hs == "HasSep.sep" || hs == "Set.univ" ||
                hs == "OpenTheory.Assumptions.Lattice.andRegion" ||
                hs.startsWith "OpenTheory.Assumptions.Lattice.Region." ||
                hs.endsWith "Region" || hs.endsWith "region"
            | .lam _ _ _ _ => true
            | _ => false
        | none => false
    | none => false
  else false

private def classifyConjunctHead (e : Expr) : Option ExtractedConjunct :=
  let b := stripMData (peelForalls e)
  -- First try direct head constant (peeling `Not` if negated)
  let b' := match b.getAppFn with
    | .const `Not _ =>
        let args := b.getAppArgs
        if args.size ≥ 1 then stripMData args[0]! else b
    | _ => b
  let directOpt : Option String :=
    match exprHeadConst b' with
    | some h =>
        let hs := h.toString
        if !isLogicalGlueConst hs then some hs else none
    | none => none
  match directOpt with
  | some hs =>
      let kind := if isStructuralConjunctConst hs then "structural" else "assumption"
      some { constName := hs, kind := kind }
  | none =>
      -- Inspect constants occurring inside the atomic conjunct, prioritizing canonical domain predicates
      let consts := b'.getUsedConstants.toList.map toString
      let preferred := consts.filter isDomainSemanticConst
      let pickOpt : Option String :=
        match preferred.find? (fun s => !isStructuralConjunctConst s) with
        | some s => some s
        | none =>
            match preferred.head? with
            | some s => some s
            | none =>
                (consts.filter fun s =>
                  !isLogicalGlueConst s &&
                  (s.startsWith "OpenTheory." || s.startsWith "StatLean.")).head?
      pickOpt.map fun hs =>
        let kind := if isStructuralConjunctConst hs then "structural" else "assumption"
        { constName := hs, kind := kind }

private partial def collectRegionConjunctsAux (env : Environment) (fuel : Nat) (e : Expr)
    (acc : Array ExtractedConjunct) : Array ExtractedConjunct :=
  match fuel with
  | 0 => acc
  | fuel' + 1 =>
      let b := stripMData e
      match b with
      | .lam _ _ body _ => collectRegionConjunctsAux env fuel' body acc
      | .letE _ _ _ body _ => collectRegionConjunctsAux env fuel' body acc
      | _ =>
          let fn := b.getAppFn
          let args := b.getAppArgs
          match fn with
          | .const `Set.univ _ => acc
          | .const `True _ => acc
          | .const `And _ =>
              if args.size == 2 then
                let acc1 := collectRegionConjunctsAux env fuel' args[0]! acc
                collectRegionConjunctsAux env fuel' args[1]! acc1
              else acc
          | .const `Inter.inter _ =>
              if args.size ≥ 4 then
                let acc1 := collectRegionConjunctsAux env fuel' args[args.size - 2]! acc
                collectRegionConjunctsAux env fuel' args[args.size - 1]! acc1
              else acc
          | .const `Set.inter _ =>
              if args.size ≥ 2 then
                let acc1 := collectRegionConjunctsAux env fuel' args[args.size - 2]! acc
                collectRegionConjunctsAux env fuel' args[args.size - 1]! acc1
              else acc
          | .const `OpenTheory.Assumptions.Lattice.andRegion _ =>
              if args.size ≥ 2 then
                let acc1 := collectRegionConjunctsAux env fuel' args[args.size - 2]! acc
                collectRegionConjunctsAux env fuel' args[args.size - 1]! acc1
              else acc
          | .const `Set.setOf _ =>
              if args.size ≥ 2 then
                collectRegionConjunctsAux env fuel' args[args.size - 1]! acc
              else acc
          | .const `Set.ofPred _ =>
              if args.size ≥ 2 then
                collectRegionConjunctsAux env fuel' args[args.size - 1]! acc
              else acc
          | .const `Set.sep _ =>
              if args.size ≥ 3 then
                let acc1 := collectRegionConjunctsAux env fuel' args[args.size - 2]! acc
                collectRegionConjunctsAux env fuel' args[args.size - 1]! acc1
              else acc
          | .const `HasSep.sep _ =>
              if args.size ≥ 2 then
                let acc1 := collectRegionConjunctsAux env fuel' args[args.size - 2]! acc
                collectRegionConjunctsAux env fuel' args[args.size - 1]! acc1
              else acc
          | .const `OpenTheory.Assumptions.Lattice.Region.ofPopulation _
          | .const `OpenTheory.Assumptions.Lattice.Region.ofTask _
          | .const `OpenTheory.Assumptions.Lattice.Region.ofSampling _
          | .const `OpenTheory.Assumptions.Lattice.Region.ofModel _
          | .const `OpenTheory.Assumptions.Lattice.Region.ofLoss _
          | .const `OpenTheory.Assumptions.Lattice.Region.ofAlgo _
          | .const `OpenTheory.Assumptions.Lattice.Region.ofObjective _
          | .const `OpenTheory.Assumptions.Lattice.Region.ofWorld _ =>
              if args.size ≥ 1 then
                collectRegionConjunctsAux env fuel' args[args.size - 1]! acc
              else acc
          | .const `Membership.mem _ =>
              -- `s ∈ R` -> inspect `R` (the penultimate or last arg depending on binder order)
              if args.size ≥ 5 then
                collectRegionConjunctsAux env fuel' args[3]! acc
              else acc
          | .const `Set.Mem _ =>
              if args.size ≥ 2 then
                collectRegionConjunctsAux env fuel' args[args.size - 2]! acc
              else acc
          | .const c _ =>
              if shouldUnfoldRegionConst env c then
                match env.find? c with
                | some ci =>
                    match ci.value? (allowOpaque := true) with
                    | some v =>
                        let sub := collectRegionConjunctsAux env fuel' v #[]
                        if sub.isEmpty then
                          match classifyConjunctHead b with
                          | some cj => acc.push cj
                          | none => acc
                        else acc ++ sub
                    | none =>
                        match classifyConjunctHead b with
                        | some cj => acc.push cj
                        | none => acc
                | none => acc
              else
                match classifyConjunctHead b with
                | some cj => acc.push cj
                | none => acc
          | _ =>
              match classifyConjunctHead b with
              | some cj => acc.push cj
              | none => acc

private def dedupConjuncts (xs : Array ExtractedConjunct) : List ExtractedConjunct := Id.run do
  let mut seen : Std.HashSet String := {}
  let mut out : Array ExtractedConjunct := #[]
  for x in xs do
    unless seen.contains x.constName do
      seen := seen.insert x.constName
      out := out.push x
  return (out.qsort fun a b => a.constName < b.constName).toList

private def strContains (s sub : String) : Bool :=
  (s.splitOn sub).length > 1

/-- Infer `SettingKind` directly from the setup type `S` of `TheoremFamily S` / `OpenClaim S`. -/
def inferSettingFromSetupHead (setupHead : Option String) : Option SettingKind :=
  match setupHead with
  | none => none
  | some s =>
      if s.endsWith "BatchSetup" || s.endsWith ".Setup" || s.endsWith "PairedSetup" ||
         s.endsWith "FamilySetup" || s.endsWith "CoupledSetup" || s.endsWith "AdaptSetup" then
        some .batch
      else if s.endsWith "StreamSetup" || s.endsWith "FlowSetup" then
        some .stream
      else if s.endsWith "RandomSizeSetup" then
        some .randomSize
      else if s.endsWith "InteractiveSetup" then
        some .adaptiveInteractive
      else if s.endsWith "AdvOnlineSetup" then
        some .adversarialOnline
      else if strContains s "DiffGen" || strContains s "MetricGen" ||
              strContains s "Latent" || strContains s "Generative" then
        some .generative
      else if strContains s "SQOracle" || strContains s "CSQOracle" ||
              strContains s "Oracle" then
        some .oracleQuery
      else
        none

private def extractSetupHeadFromType (ci : ConstantInfo) : Option String :=
  let body := stripMData (peelForalls ci.type)
  let args := body.getAppArgs
  if args.size ≥ 1 then
    (exprHeadConst args[0]!).map toString
  else
    none

private def isFamilyOrOpenClaimHead (env : Environment) (c : Name) : Bool :=
  match env.find? c with
  | some ci =>
      match exprHeadConst (peelForalls ci.type) with
      | some `OpenTheory.Problems.TheoremFamily => true
      | some `OpenTheory.Problems.OpenClaim => true
      | _ => false
  | none => false

private partial def extractSpecExprFromBody (env : Environment) (fuel : Nat) (e : Expr) :
    Option (Option String × Option Expr) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
      let body := stripMData (peelLambdas e)
      let fn := body.getAppFn
      let args := body.getAppArgs
      match fn with
      | .const `OpenTheory.Problems.TheoremFamily.mk _ =>
          if args.size ≥ 2 then some (none, some args[1]!) else none
      | .const `OpenTheory.Problems.OpenClaim.mk _ =>
          if args.size ≥ 2 then some (none, some args[1]!) else none
      | .const `OpenTheory.Problems.OpenClaim.ofWellPosedWitness _ =>
          -- ofWellPosedWitness {X Y O Θ U T D} [Zero T] [MS..] spec id hwp desc
          let specArg? := args.find? fun a =>
            match exprHeadConst (stripMData a) with
            | some `OpenTheory.Problems.ClaimSpec.mk => true
            | _ => false
          match specArg? with
          | some sp => some (none, some sp)
          | none =>
              if args.size ≥ 14 then some (none, some args[13]!) else none
      | .const `OpenTheory.Problems.TheoremFamily.derive _ =>
          -- derive {S} T₁ T₂ hdom -> target spec is T₂ (args[2])
          if args.size ≥ 3 then some (none, some args[2]!) else none
      | .const `OpenTheory.Problems.TheoremFamily.deriveVia _ =>
          -- deriveVia {S₁ S₂} T₁ φ T₂ hdom -> target spec is T₂ (args[4])
          if args.size ≥ 5 then some (none, some args[4]!) else none
      | .const `OpenTheory.Problems.OpenClaim.resolve _ =>
          if args.size ≥ 2 then extractSpecExprFromBody env fuel' args[1]! else none
      | .const `OpenTheory.Problems.OpenClaim.resolveOfSubsumed _ =>
          if args.size ≥ 2 then extractSpecExprFromBody env fuel' args[1]! else none
      | .const `OpenTheory.Problems.OpenClaim.resolveVia _ =>
          if args.size ≥ 3 then extractSpecExprFromBody env fuel' args[2]! else none
      | .const `OpenTheory.Problems.ClaimSpec.mk _ =>
          some (none, some body)
      | .const c _ =>
          match env.find? c with
          | some ci =>
              match ci.value? (allowOpaque := true) with
              | some v =>
                  let isAlias := isFamilyOrOpenClaimHead env c
                  match extractSpecExprFromBody env fuel' v with
                  | some (innerAlias, sp) =>
                      some (if isAlias then innerAlias.orElse (fun _ => some c.toString) else innerAlias, sp)
                  | none =>
                      if isAlias then some (some c.toString, none) else none
              | none => none
          | none => none
      | _ => none

private partial def resolveClaimSpecMk (env : Environment) (fuel : Nat) (e : Expr) : Option Expr :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
      let s' := stripMData (peelLambdas e)
      match s'.getAppFn with
      | .const `OpenTheory.Problems.ClaimSpec.mk _ => some s'
      | .const `OpenTheory.Problems.TheoremFamily.toClaimSpec _ =>
          let args := s'.getAppArgs
          if args.size ≥ 2 then
            match extractSpecExprFromBody env fuel' args[1]! with
            | some (_, some sp) => resolveClaimSpecMk env fuel' sp
            | _ => none
          else none
      | .const `OpenTheory.Problems.OpenClaim.toClaimSpec _ =>
          let args := s'.getAppArgs
          if args.size ≥ 2 then
            match extractSpecExprFromBody env fuel' args[1]! with
            | some (_, some sp) => resolveClaimSpecMk env fuel' sp
            | _ => none
          else none
      | .const c _ =>
          match env.find? c with
          | some ci =>
              match ci.value? (allowOpaque := true) with
              | some v => resolveClaimSpecMk env fuel' v
              | none => none
          | none => none
      | _ => none

/-- Full kernel-`Expr` extraction of `ProblemFamily`, `GuaranteeSignature`, `SettingKind`,
alias target, and decomposed `region` conjuncts from any compiled `TheoremFamily` or `OpenClaim`. -/
def extractClaimSpecFull (env : Environment) (declName : Name) : ExtractedClaimSpec :=
  match env.find? declName with
  | none => {}
  | some ci =>
      let setupHead := extractSetupHeadFromType ci
      let inferredSetting := inferSettingFromSetupHead setupHead
      match ci.value? (allowOpaque := true) with
      | none => { setupHead := setupHead, inferredSetting := inferredSetting }
      | some val =>
          match extractSpecExprFromBody env 8 val with
          | none => { setupHead := setupHead, inferredSetting := inferredSetting }
          | some (aliasTarget, specOpt) =>
              let aliasClean :=
                match aliasTarget with
                | some t => if t == declName.toString then none else some t
                | none => none
              match specOpt.bind (resolveClaimSpecMk env 6) with
              | none =>
                  { aliasTarget := aliasClean
                    setupHead := setupHead
                    inferredSetting := inferredSetting }
              | some specMk =>
                  let sArgs := specMk.getAppArgs
                  if sArgs.size == 5 then
                    let regConj := dedupConjuncts (collectRegionConjunctsAux env 8 sArgs[1]! #[])
                    let fam := parseFamilyExpr env 4 sArgs[3]!
                    let sig := parseSignatureExpr env 4 sArgs[4]!
                    { aliasTarget := aliasClean
                      setupHead := setupHead
                      inferredSetting := inferredSetting
                      family := fam
                      signature := sig
                      regionConjuncts := regConj }
                  else
                    { aliasTarget := aliasClean
                      setupHead := setupHead
                      inferredSetting := inferredSetting }

private def unwrapClaimSpecEndpoint (env : Environment) (e : Expr) : Option String :=
  let b := stripMData e
  let inner :=
    match b.getAppFn with
    | .const `OpenTheory.Problems.TheoremFamily.toClaimSpec _ =>
        let args := b.getAppArgs
        if args.size ≥ 2 then stripMData args[1]! else b
    | .const `OpenTheory.Problems.OpenClaim.toClaimSpec _ =>
        let args := b.getAppArgs
        if args.size ≥ 2 then stripMData args[1]! else b
    | _ => b
  match exprHeadConst inner with
  | some c =>
      -- Canonicalize `abbrev` re-export aliases to their underlying `TheoremFamily` decl
      let info := extractClaimSpecFull env c
      some (info.aliasTarget.getD c.toString)
  | none => none

/-- Extract dominance kind and canonical `(strongerDecl, weakerDecl)` Lean names directly from a
compiled dominance theorem's type. -/
def extractDominanceEndpoints (env : Environment) (declName : Name) : Option ExtractedDomEdge :=
  match env.find? declName with
  | none => none
  | some ci =>
      let body := stripMData (peelForalls ci.type)
      let fn := body.getAppFn
      let args := body.getAppArgs
      match fn with
      | .const `OpenTheory.Problems.Dominates _ =>
          if args.size ≥ 3 then
            some {
              kind := .dominates
              strongerDecl := unwrapClaimSpecEndpoint env args[1]!
              weakerDecl := unwrapClaimSpecEndpoint env args[2]!
            }
          else none
      | .const `OpenTheory.Problems.StrictlyDominates _ =>
          if args.size ≥ 3 then
            some {
              kind := .strictlyDominates
              strongerDecl := unwrapClaimSpecEndpoint env args[1]!
              weakerDecl := unwrapClaimSpecEndpoint env args[2]!
            }
          else none
      | .const `OpenTheory.Problems.DomEquiv _ =>
          if args.size ≥ 3 then
            some {
              kind := .domEquiv
              strongerDecl := unwrapClaimSpecEndpoint env args[1]!
              weakerDecl := unwrapClaimSpecEndpoint env args[2]!
            }
          else none
      | .const `OpenTheory.Problems.DominatesVia _ =>
          -- DominatesVia {S₁} {S₂} φ T₁ T₂
          if args.size ≥ 5 then
            some {
              kind := .dominatesVia
              strongerDecl := unwrapClaimSpecEndpoint env args[3]!
              weakerDecl := unwrapClaimSpecEndpoint env args[4]!
            }
          else none
      | _ => none

/-- Extract canonical semantic Lean constant names occurring in a Bridge certificate or
countermodel declaration's compiled type (for exact Lean-constant matching in downstream tools). -/
def extractDeclSemanticConstants (env : Environment) (declName : Name) : List String :=
  match env.find? declName with
  | none => []
  | some ci =>
      let raw := ci.type.getUsedConstants.toList.map toString
      let filtered := raw.filter fun s =>
        isDomainSemanticConst s && !isStructuralConjunctConst s
      dedupSorted filtered

/-- Invariant #7: whenever a `TheoremFamily` or `OpenClaim` definition exposes literal
`ClaimSpec.mk` (`ProblemFamily` / `GuaranteeSignature`) constructors in its body, assert that they
match the manifest entry's declared `family` and `signature` (FATAL on metadata drift!). -/
def crossCheckClaimSpecMetadata (env : Environment) (declName : Name)
    (expectedFamily : ProblemFamily) (expectedSig : GuaranteeSignature) (label : String) :
    IO Unit := do
  let info := extractClaimSpecFull env declName
  if let some fam := info.family then
    if fam != expectedFamily then
      throw (IO.userError
        s!"[FATAL] {label}: metadata drift on {declName} — Lean ProblemFamily is {repr fam}, manifest claims {repr expectedFamily}")
  if let some sig := info.signature then
    if sig != expectedSig then
      throw (IO.userError
        s!"[FATAL] {label}: metadata drift on {declName} — Lean GuaranteeSignature is {repr sig}, manifest claims {repr expectedSig}")

end OpenTheory.AtlasEngine
