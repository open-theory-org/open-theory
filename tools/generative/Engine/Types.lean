import Lean
import Foundations.Generative.AtlasMeta
import Foundations.Generative.ClaimGrammar

/-! # Shared Engine Types, JSON Helpers & Pure-Lean SHA-256 (`tools/generative/Engine/Types.lean`)

Provides the single shared pure-Lean FIPS 180-4 `sha256Hex` implementation (bit-for-bit identical
to Python `hashlib.sha256`), shared records used across `SpecializeSig.lean`, `CertifyGraph.lean`,
and all `Engine.*` modules, and canonical JSON helpers.
-/

namespace OpenTheory.Generative.Engine

open Lean OpenTheory.Generative

/-! ## 1. Pure Lean Standard FIPS 180-4 SHA-256 (bit-for-bit identical to Python `hashlib.sha256`) -/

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

/-! ## Shared Engine Records & Canonical Helpers -/

def containsSubstr (haystack needle : String) : Bool :=
  !needle.isEmpty && (haystack.splitOn needle).length > 1

def dedupSorted (xs : List String) : List String :=
  xs.eraseDups.mergeSort (· ≤ ·)

def jsonStrArr (xs : List String) : Json :=
  Json.arr (xs.map Json.str).toArray

def optStrJson : Option String → Json
  | some s => Json.str s
  | none => Json.null

def mkNativePropId (minCtx : String) (canonAst : String) : String :=
  s!"prop:sig_native_ml:{minCtx}:{sha256Hex canonAst}"

def mkNativeSeqId (declName : Name) : String :=
  "seq:" ++ (declName.toString.replace "." "_")

def assumptionSetId (ctxId : String) (prems : List String) : String :=
  let sorted := dedupSorted prems
  let key := s!"{ctxId}|{"&&".intercalate sorted}"
  s!"aset:{ctxId}:{(sha256Hex key).take 16}"

def closureClassId (ctxId : String) (closure : List String) : String :=
  let sorted := dedupSorted closure
  let key := s!"{ctxId}|{"&&".intercalate sorted}"
  s!"cls:{ctxId}:{(sha256Hex key).take 16}"

/-- Fixed-point Moore/Horn closure over non-vacuous guarded Horn rules. -/
def hornClosure (rules : List (List String × String)) (seed : List String) : List String := Id.run do
  let mut cur := dedupSorted seed
  let mut changed := true
  while changed do
    changed := false
    for (prems, concl) in rules do
      if !cur.contains concl && prems.all (cur.contains ·) then
        cur := dedupSorted (concl :: cur)
        changed := true
  return cur

instance : Inhabited AtlasScope := ⟨.coreGeneral⟩
instance : Inhabited AtlasModuleManifest := ⟨{ manifestId := "" }⟩

/-- Structural context node in the unified extension DAG (M1 + Layer 1 base + additive instances). -/
structure ContextNode where
  id : String
  signatureId : String := "sig_native_ml"
  parentIds : List String
  intrinsicStructs : List String
  intrinsicCarriers : List String := []
  activeStructs : List String
  scope : AtlasScope := .coreGeneral
  description : String
  dagDepth : Nat := 0
  deriving Inhabited, Repr

/-- Canonical proposition record shared between `SpecializeSig` and `CertifyGraph`. -/
structure NativePropRec where
  id : String
  minCtx : String
  headConst : String
  targetHead : String
  canonicalAst : String
  pretty : String
  leanProp : String
  reqTypeclasses : List String
  origin : String := "metam-extracted"
  tags : List String := []
  deriving Inhabited

/-- Extracted premise record of a native Lean theorem. -/
structure ExtractedPremise where
  name : String
  propId : String
  minCtx : String
  headConst : String
  targetHead : String
  canonicalAst : String
  pretty : String
  reqTypeclasses : List String
  isSideCondition : Bool
  fromTypeclass : Bool
  deriving Inhabited

/-- Discovered and `MetaM`-inspected theorem record. -/
structure DiscoveredTheorem where
  seqId : String
  leanDecl : Name
  moduleName : String
  contextId : String
  claimTemplate : String
  sequentRole : String := "canonical-claim"
  tier : String
  reqTypeclasses : List String
  structHypotheses : List String
  premises : List ExtractedPremise
  distinctNonDefEqPremiseCount : Nat
  sideConditionIds : List String
  sideConditionExprs : List String
  conclPropId : String
  conclMinCtx : String
  conclHead : String
  conclTargetHead : String
  conclCanonicalAst : String
  conclPretty : String
  conclReqTypeclasses : List String
  fullTypePretty : String
  axioms : List String
  usedLibDecls : List String
  usedLibDeclCount : Nat := 0
  tags : List String := []
  deriving Inhabited

/-- Audited module manifest metadata emitted into `atlas/graph.json["manifests"]`. -/
structure ManifestRecord where
  manifestId : String
  moduleName : String
  leanDecl : String
  scope : AtlasScope
  contextIds : List String
  coveredModules : List String
  axioms : List String
  manifest : AtlasModuleManifest
  deriving Inhabited

/-- Candidate witness theorem discovered from `.olean`s or manifests. -/
structure WitnessCandidate where
  declName : Name
  contextId : String
  targetDecls : List String := []
  axioms : List String := []
  deriving Inhabited

/-- Result of Tier-A kernel non-vacuity check on a theorem (sole path to `proved-nonvacuous`). -/
structure WitnessCheckResult where
  kernelCertified : Bool := false
  witnessDecl : Option Name := none
  witnessAxioms : List String := []
  advisoryHint : Option String := none
  unmetCarriers : List String := []
  unmetDomainPreds : List String := []
  unmetNatBounds : List String := []
  deriving Inhabited

/-- Untrusted proposal entry parsed from `--proposals` JSON (0% Python TCB). -/
structure ProposalEntry where
  id : String
  contextId : String
  steps : List Name
  deriving Inhabited

/-- Summary of a certified sequent fed into frontier, bracket, and queue engines. -/
structure FrontierSeqInfo where
  sequentId : String
  leanDecl : Option String := none
  contextId : String
  closureClassId : String
  premiseIds : List String := []
  premiseHeads : List String := []
  closurePropIds : List String
  observableHead : String
  conclusionId : String
  claimTemplate : String := "supporting_lemma"
  sequentRole : String := "canonical-claim"
  status : String
  tier : String
  provedSubsetMin : Bool := false
  counterDecl : Option String := none
  certifiedByLean : Bool := false
  nonvacuityKernelCertified : Bool := false
  deriving Inhabited

/-- Entry in `missing_minimality_queue[]`. -/
structure MissingMinItem where
  sequentId : String
  leanDecl : String
  contextId : String
  droppedPremiseId : String
  droppedPremisePretty : String
  keptPremiseIds : List String
  conclusionId : String
  remainingToSeal : Nat
  deriving Inhabited

/-- Entry in `missing_witness_queue[]`. -/
structure MissingWitItem where
  sequentId : String
  leanDecl : String
  contextId : String
  unmetCarriers : List String
  unmetDomainPreds : List String
  unmetNatBounds : List String
  witnessHint : Option String := none
  deriving Inhabited

/-- Summary of an audited assumption set & closure class. -/
structure ClosureClassInfo where
  contextId : String
  closureClassId : String
  basePropIds : List String
  closurePropIds : List String
  consistencyStatus : String
  deriving Inhabited

end OpenTheory.Generative.Engine
