import Lean
import Specs.Generative.SeedTheory

/-! # Native Lean + Systematic Templates `MetaM` Extractor (`tools/generative/SpecializeSig.lean`)

Standalone Lean 4.35 `MetaM` script operating directly on compiled Lean `Expr`s (zero fragile
string-elaboration round-trips):

    lake env lean --run tools/generative/SpecializeSig.lean <out.json>

Extracts OpenTheory's Native Lean ML proposition and guarded-rule catalog (`sig_native_ml`):
1. Walks curated flagship theorems from `OpenTheory.Specs.Generative.nativeSeedEntries` plus
   automated scans across `Theory/Regions/`, `Theory/Learning/`, `Theory/Training/`,
   `Theory/Representation/`, `Bridge/`, `Specs/`, `Assumptions/`, and pinned Mathlib
   `InformationTheory.klDiv` / `MeasureTheory.tvDist` lemmas.
2. Uses `MetaM` (`forallTelescope`, `inferType`, `isProp`, `isClass?`, `BinderInfo.instImplicit`,
   `ppExpr`, `Meta.check`) to mechanically split every theorem's telescope into:
   - `req_typeclasses`: every `[instImplicit]` binder (permanently exposing B1 typeclass guards),
   - `struct_hypotheses`: structured data-carrying inputs (`Setting`, `DescentPath`, `MuPScaling`, etc.),
   - `premises` & `side_conditions`: every `Prop`-typed non-instance hypothesis,
   - `conclusion`: the final `Prop` body,
   - `axioms`: cycle-safe Tarjan SCC axiom audit (rejecting `sorryAx` or non-standard axioms),
   - `used_library_decls`: referenced Mathlib / StatLean / TorchLean / OpenTheory constants.
3. Classifies every theorem against OpenTheory's 9 Systematic Claim Templates and emits
   canonical SHA-256 proposition IDs (`prop:sig_native_ml:<min_ctx>:<sha256_full>`) into clean JSON.
-/

open Lean Meta OpenTheory.Specs.Generative

namespace SpecializeSig

/-! ## 1. Pure Lean Standard FIPS 180-4 SHA-256 (identical to `CertifyGraph.lean` & Python `hashlib`) -/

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

/-! ## 2. Tarjan SCC Cycle-Safe Axiom Audit & Library Constant Collector -/

def isAllowedAxiom (n : Name) : Bool :=
  n == ``Classical.choice || n == ``Quot.sound || n == ``propext

structure TarjanState where
  nextIdx : Nat := 0
  index : Std.HashMap Name Nat := {}
  lowlink : Std.HashMap Name Nat := {}
  stack : Array Name := #[]
  onStack : Std.HashSet Name := {}
  memo : Std.HashMap Name (Array Name) := {}

partial def tarjanAxioms (env : Environment) (v : Name) : StateM TarjanState Unit := do
  let st ← get
  if st.memo.contains v || st.index.contains v then
    return
  let idx := st.nextIdx
  set { st with
    nextIdx := idx + 1
    index := st.index.insert v idx
    lowlink := st.lowlink.insert v idx
    stack := st.stack.push v
    onStack := st.onStack.insert v }
  if let some cinfo := env.find? v then
    match cinfo with
    | .axiomInfo _ => pure ()
    | _ =>
      for w in cinfo.getUsedConstantsAsSet do
        let st' ← get
        if st'.memo.contains w then
          pure ()
        else if !st'.index.contains w then
          tarjanAxioms env w
          let st'' ← get
          let lw := st''.lowlink.getD w idx
          let lv := st''.lowlink.getD v idx
          if lw < lv then
            set { st'' with lowlink := st''.lowlink.insert v lw }
        else if st'.onStack.contains w then
          let iw := st'.index.getD w idx
          let lv := st'.lowlink.getD v idx
          if iw < lv then
            set { st' with lowlink := st'.lowlink.insert v iw }
  let stEnd ← get
  if stEnd.lowlink.getD v 0 == stEnd.index.getD v 1 then
    let mut scc : Array Name := #[]
    let mut curStack := stEnd.stack
    let mut curOn := stEnd.onStack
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
            if let some wAxs := stEnd.memo.get? w then
              for ax in wAxs do
                unless acc.contains ax do acc := acc.push ax
    let mut newMemo := stEnd.memo
    for u in scc do
      newMemo := newMemo.insert u acc
    set { stEnd with stack := curStack, onStack := curOn, memo := newMemo }

def getAxiomsTarjan (env : Environment) (n : Name) : StateM TarjanState (Array Name) := do
  tarjanAxioms env n
  return (← get).memo.getD n #[]

def moduleOf (env : Environment) (n : Name) : String :=
  match env.getModuleIdxFor? n with
  | some idx => (env.header.moduleNames[idx.toNat]!).toString
  | none => ""

def isLibDeclName (s : String) : Bool :=
  s.startsWith "OpenTheory." ||
  s.startsWith "StatLean." ||
  s.startsWith "TorchLean." ||
  s.startsWith "InformationTheory." ||
  s.startsWith "MeasureTheory." ||
  s.startsWith "ProbabilityTheory." ||
  s.startsWith "LipschitzWith." ||
  s.startsWith "Continuous." ||
  s.startsWith "AnalyticOnNhd"

def collectLibraryDecls (env : Environment) (declName : Name) : List String := Id.run do
  let some cinfo := env.find? declName | return []
  let mut out : Std.HashSet String := {}
  for dep in cinfo.getUsedConstantsAsSet do
    let s := dep.toString
    if isLibDeclName s && dep != declName then
      out := out.insert s
  return (out.toList.mergeSort (· ≤ ·)).take 40

/-! ## 3. Clean `MetaM` Pretty-Printing, Telescope Inspection & Template Classification -/

def ppOpts : Options :=
  ({} : Options)
    |>.setBool `pp.unicode.fun true
    |>.setBool `pp.funBinderTypes true
    |>.set `pp.deepTerms.threshold (500 : Nat)

def ppStr (e : Expr) : MetaM String := do
  let f ← ppExpr e
  let s := (f.pretty 1000000).replace "\n" " "
  return " ".intercalate (s.splitOn " " |>.filter fun w => !w.isEmpty)

def identChar (c : Char) : Bool := c.isAlphanum || c == '_'

def isCleanIdent (s : String) : Bool :=
  !s.isEmpty && s.all (fun c => identChar c || c == '\'' || c.toNat > 127) &&
    !(s.contains '✝') && !(s.startsWith "_") && !(s.front).isDigit

def cleanBinderName (n : Name) (used : Std.HashSet String) : String := Id.run do
  let base := match n.eraseMacroScopes with
    | .str _ s => if isCleanIdent s then s else "x"
    | _ => "x"
  if !used.contains base then return base
  let mut i := 1
  while used.contains s!"{base}_{i}" do i := i + 1
  return s!"{base}_{i}"

def withCleanTelescope {α : Type} (ty : Expr) (k : Array Expr → Expr → MetaM α) : MetaM α :=
  forallTelescope ty fun xs body => do
    let mut lctx ← getLCtx
    let mut used : Std.HashSet String := {}
    for x in xs do
      let d := lctx.getFVar! x
      let nm := cleanBinderName d.userName used
      used := used.insert nm
      lctx := lctx.setUserName x.fvarId! (Name.mkSimple nm)
    withLCtx lctx (← getLocalInstances) (k xs body)

partial def peelMDataAndLetHead (e : Expr) : Expr :=
  match e with
  | .mdata _ inner => peelMDataAndLetHead inner
  | .letE _ _ val body _ =>
      match body with
      | .bvar 0 => peelMDataAndLetHead val
      | _ => peelMDataAndLetHead body
  | _ => e

def exprHeadConst (e : Expr) : String :=
  match (peelMDataAndLetHead e).getAppFn with
  | .const n _ => n.toString
  | .forallE _ _ _ _ => "Forall"
  | .lam _ _ _ _ => "Lambda"
  | .fvar _ => "FVar"
  | .proj s idx _ => s!"{s}.proj{idx}"
  | _ => "Expr"

def isSideConditionHead (head : String) : Bool :=
  head == "LE.le" || head == "LT.lt" || head == "Ne" || head == "Eq" ||
  head == "Measurable" || head == "MeasurableSet" || head == "AEMeasurable" ||
  head == "AEStronglyMeasurable" || head == "MeasureTheory.Integrable" ||
  head == "OpenTheory.Population.IntegrableLoss" ||
  head == "Filter.Eventually" || head == "HasCompactSupport" || head == "AnalyticOnNhd" ||
  head == "Continuous" || head == "Forall" || head == "And" || head == "Exists"

def isPropTypeclassPremiseHead (head : String) : Bool :=
  head == "MeasureTheory.IsProbabilityMeasure" ||
  head == "MeasureTheory.IsFiniteMeasure" ||
  head == "ProbabilityTheory.IsMarkovKernel" ||
  head == "MeasureTheory.NullSingletonClass"

def isStructHypHead (head : String) : Bool :=
  head == "OpenTheory.Assumptions.Setting" ||
  head == "OpenTheory.DescentPath" ||
  head == "OpenTheory.MuPScaling" ||
  head == "OpenTheory.TwoLayerNet" ||
  head == "OpenTheory.Sample" ||
  head == "OpenTheory.Population" ||
  head == "MeasureTheory.Measure" ||
  head == "ProbabilityTheory.Kernel" ||
  head == "OpenTheory.Assumptions.Algorithm"

/-! ### 3a. Context-Scoped, Shared-Telescope Canonical `Expr` Serializer & `target_head` Extractor -/

/-- Collect `FVarId`s playing structural modulus (`ZMod p`) or sample-size (`Setting`/`Sample`/`sampleLaw`/
`CoupledContext`/`Measure (Fin n → ...)`) roles directly from Lean `Expr`s. -/
partial def collectRoleFVars (e : Expr) (modS sampleS : Std.HashSet FVarId) :
    Std.HashSet FVarId × Std.HashSet FVarId :=
  let e := e.consumeMData
  match e with
  | .app .. =>
      e.withApp fun fn args =>
        let (m0, s0) :=
          match fn.consumeMData with
          | .const n _ =>
              let ns := n.toString
              if ns == "ZMod" then
                match (args[0]? : Option Expr).map Expr.consumeMData with
                | some (Expr.fvar fid) => (modS.insert fid, sampleS)
                | _ => (modS, sampleS)
              else if ns == "OpenTheory.Assumptions.Setting" then
                match (args[5]? : Option Expr).map Expr.consumeMData with
                | some (Expr.fvar fid) => (modS, sampleS.insert fid)
                | _ => (modS, sampleS)
              else if ns == "StatLean.StatisticalLearning.Sample" ||
                      ns == "StatLean.StatisticalLearning.sampleLaw" ||
                      ns == "OpenTheory.Generative.CoupledContext" then
                match (args[args.size - 1]? : Option Expr).map Expr.consumeMData with
                | some (Expr.fvar fid) => (modS, sampleS.insert fid)
                | _ => (modS, sampleS)
              else if ns == "MeasureTheory.Measure" then
                match (args[0]? : Option Expr) with
                | some arg =>
                    match arg.consumeMData with
                    | .forallE _ dom _ _ =>
                        let domC := dom.consumeMData
                        match domC.getAppFn, (domC.getAppArgs[0]? : Option Expr).map Expr.consumeMData with
                        | Expr.const ``Fin _, some (Expr.fvar fid) => (modS, sampleS.insert fid)
                        | _, _ => (modS, sampleS)
                    | _ => (modS, sampleS)
                | none => (modS, sampleS)
              else (modS, sampleS)
          | _ => (modS, sampleS)
        args.foldl (fun (accM, accS) a => collectRoleFVars a accM accS)
          (collectRoleFVars fn m0 s0)
  | .lam _ d b _ =>
      let (m1, s1) := collectRoleFVars d modS sampleS
      collectRoleFVars b m1 s1
  | .forallE _ d b _ =>
      let (m1, s1) := collectRoleFVars d modS sampleS
      collectRoleFVars b m1 s1
  | .letE _ t v b _ =>
      let (m1, s1) := collectRoleFVars t modS sampleS
      let (m2, s2) := collectRoleFVars v m1 s1
      collectRoleFVars b m2 s2
  | .proj _ _ inner => collectRoleFVars inner modS sampleS
  | _ => (modS, sampleS)

def isSampleDomainExpr (sampleNFVars : Std.HashSet FVarId) (dom : Expr) : Bool :=
  let dom := peelMDataAndLetHead dom
  match dom.getAppFn with
  | .const n _ => n.toString == "StatLean.StatisticalLearning.Sample"
  | .forallE _ d _ _ =>
      let dC := d.consumeMData
      match dC.getAppFn, (dC.getAppArgs[0]? : Option Expr) with
      | Expr.const ``Fin _, some (Expr.fvar fid) => sampleNFVars.contains fid
      | _, _ => false
  | _ => false

def isLossCodomainExpr (body : Expr) : Bool :=
  match (peelMDataAndLetHead body) with
  | .forallE _ _ ret _ =>
      match (peelMDataAndLetHead ret).getAppFn with
      | .const n _ => n.toString == "Real" || n.toString == "ENNReal"
      | _ => false
  | _ => false

def shortTypeTag (modFVars sampleNFVars : Std.HashSet FVarId) (eOpt : Option Expr) (ty : Expr) : String :=
  match eOpt with
  | some (.fvar fid) =>
      if modFVars.contains fid then "Mod"
      else if sampleNFVars.contains fid then "SampleN"
      else shortTypeTag modFVars sampleNFVars none ty
  | _ =>
      let ty := peelMDataAndLetHead ty
      match ty.getAppFn with
      | .const n _ =>
          match n.toString with
          | "OpenTheory.Assumptions.Setting" => "Setting"
          | "MeasureTheory.Measure" =>
              match ty.getAppArgs[0]? with
              | some arg =>
                  match (peelMDataAndLetHead arg).getAppFn with
                  | .const m _ =>
                      if m.toString == "MeasureTheory.Measure" then "MeasureOfMeasure"
                      else if m.toString == "Prod" then "MeasureProd"
                      else "Measure"
                  | .forallE _ _ _ _ => "MeasureDataset"
                  | _ => "Measure"
              | none => "Measure"
          | "ProbabilityTheory.Kernel" => "Kernel"
          | "Equiv.Perm" => "Perm"
          | "ZMod" => "ZMod"
          | "Nat" => "Nat"
          | "Real" => "Real"
          | "NNReal" => "NNReal"
          | "ENNReal" => "ENNReal"
          | "Bool" => "Bool"
          | "Set" => "Set"
          | s =>
              match n.componentsRev.head? with
              | some (.str _ last) => last
              | _ => s
      | .forallE _ dom body _ =>
          if isSampleDomainExpr sampleNFVars dom then "Learner"
          else if isLossCodomainExpr body then "LossFn"
          else "Fn"
      | .sort u => if u.isZero then "Prop" else "Type"
      | .fvar _ => "Elem"
      | _ => "Val"

def canonicalPrettyName (tag : String) (idx : Nat) : String :=
  match tag with
  | "Setting" => if idx == 0 then "s" else s!"s_{idx}"
  | "Measure" => if idx == 0 then "μ" else s!"μ_{idx}"
  | "MeasureProd" => if idx == 0 then "P" else if idx == 1 then "Q" else s!"P_{idx}"
  | "MeasureDataset" => if idx == 0 then "S" else s!"S_{idx}"
  | "MeasureOfMeasure" => if idx == 0 then "M" else s!"M_{idx}"
  | "Kernel" => if idx == 0 then "κ" else s!"κ_{idx}"
  | "Perm" => if idx == 0 then "π" else s!"π_{idx}"
  | "Mod" => if idx == 0 then "p" else if idx == 1 then "q" else s!"p_{idx}"
  | "SampleN" => if idx == 0 then "n" else s!"n_{idx}"
  | "Nat" => if idx == 0 then "k" else s!"k_{idx}"
  | "Real" => if idx == 0 then "r" else s!"r_{idx}"
  | "NNReal" => if idx == 0 then "c" else s!"c_{idx}"
  | "ENNReal" => if idx == 0 then "e" else s!"e_{idx}"
  | "Learner" => if idx == 0 then "A" else s!"A_{idx}"
  | "LossFn" => if idx == 0 then "ℓ" else s!"ℓ_{idx}"
  | "Fn" => if idx == 0 then "f" else if idx == 1 then "g" else s!"f_{idx}"
  | "Type" => if idx == 0 then "α" else if idx == 1 then "β" else if idx == 2 then "γ" else s!"α_{idx}"
  | "ZMod" => if idx == 0 then "z" else s!"z_{idx}"
  | "Bool" => if idx == 0 then "u" else s!"u_{idx}"
  | "Set" => if idx == 0 then "E" else s!"E_{idx}"
  | "Elem" => if idx == 0 then "x" else if idx == 1 then "y" else s!"x_{idx}"
  | "CoupledContext" | "StreamContext" | "AdvOnlineContext" | "RandomSizeContext" |
    "AdaptiveFactoredContext" | "SeqContext" | "ICLContext" | "GenMeasContext" |
    "GenMetricContext" | "GenDiffContext" | "GenLatentContext" | "MultiDistContext" |
    "AdaptContext" | "SaddleContext" | "PairedContext" | "ScaleContext" =>
      if idx == 0 then "ctx" else s!"ctx_{idx}"
  | _ => if idx == 0 then s!"v_{tag}" else s!"v_{tag}_{idx}"

structure AlphaState where
  fvarMap : Std.HashMap FVarId String := {}
  byTag : Std.HashMap String Nat := {}
  modFVars : Std.HashSet FVarId := {}
  sampleNFVars : Std.HashSet FVarId := {}

/-- Resolve a structure projection `.proj sName idx _` to `StructName.fieldName`. -/
def projFieldName (env : Environment) (sName : Name) (idx : Nat) : String :=
  let fields := Lean.getStructureFields env sName
  match fields[idx]? with
  | some fn => s!"{sName}.{fn}"
  | none => s!"{sName}.proj{idx}"

/-- Argument-preserving, context-scoped α-normalized canonical string of a Lean `Expr`.
Shares ONE `AlphaState` across all premises and the conclusion of a sequent so distinct
variables (`η` vs `wd`, `β₁` vs `β₂`, `μ` vs `ν`, `ZMod p` modulus vs depth `D`) NEVER collide. -/
partial def canonicalExprGo (env : Environment) (e : Expr) (depth : Nat) :
    StateT AlphaState MetaM String := do
  if depth > 24 then
    return "..."
  let e := e.consumeMData
  match e with
  | .mdata _ inner => canonicalExprGo env inner depth
  | .bvar i => return s!"b{i}"
  | .fvar fid =>
      let st ← get
      match st.fvarMap.get? fid with
      | some lbl => return lbl
      | none =>
          let tyTag ← try
            let ty ← inferType e
            pure (shortTypeTag st.modFVars st.sampleNFVars (some e) (← instantiateMVars ty))
          catch _ =>
            pure "Var"
          let idx := st.byTag.getD tyTag 0
          let lbl := s!"v{idx}:{tyTag}"
          set ({ st with
            fvarMap := st.fvarMap.insert fid lbl
            byTag := st.byTag.insert tyTag (idx + 1) } : AlphaState)
          return lbl
  | .mvar mid => return s!"m({mid.name})"
  | .sort u => return if u.isZero then "Prop" else "Type"
  | .const n _ => return n.toString
  | .lit (.natVal n) => return s!"nat({n})"
  | .lit (.strVal s) => return s!"str({s})"
  | .proj sName idx inner =>
      let innerStr ← canonicalExprGo env inner (depth + 1)
      return s!"{projFieldName env sName idx}({innerStr})"
  | .lam _ dom body _ =>
      let domStr ← canonicalExprGo env dom (depth + 1)
      let bodyStr ← canonicalExprGo env body (depth + 1)
      return s!"lam({domStr},{bodyStr})"
  | .forallE _ dom body bi =>
      if bi.isInstImplicit then
        canonicalExprGo env body (depth + 1)
      else
        let domStr ← canonicalExprGo env dom (depth + 1)
        let bodyStr ← canonicalExprGo env body (depth + 1)
        if body.hasLooseBVars then
          return s!"forall({domStr},{bodyStr})"
        else
          return s!"imp({domStr},{bodyStr})"
  | .letE _ _ val body _ =>
      let valStr ← canonicalExprGo env val (depth + 1)
      let bodyStr ← canonicalExprGo env body (depth + 1)
      return s!"let({valStr},{bodyStr})"
  | .app .. =>
      e.withApp fun fn args => do
        match fn.consumeMData with
        | .const n _ =>
            let ns := n.toString
            -- Keep type + numeral for `OfNat.ofNat` so `(0 : ℝ)` ≠ `(0 : ℕ)`.
            if ns == "OfNat.ofNat" && args.size >= 2 then
              let tyStr ← canonicalExprGo env args[0]! (depth + 1)
              let numStr ← canonicalExprGo env args[1]! (depth + 1)
              return s!"OfNat({tyStr},{numStr})"
            let explicitIdxs : Array Nat ← try
              let fi ← getFunInfo fn args.size
              let mut idxs : Array Nat := #[]
              for i in [0:args.size] do
                if i < fi.paramInfo.size then
                  if fi.paramInfo[i]!.binderInfo.isExplicit then
                    idxs := idxs.push i
                else
                  idxs := idxs.push i
              if idxs.isEmpty && args.size > 0 then
                for i in [0:args.size] do
                  if i < fi.paramInfo.size then
                    if !fi.paramInfo[i]!.binderInfo.isInstImplicit then
                      idxs := idxs.push i
              pure idxs
            catch _ =>
              pure ((List.range args.size).toArray)
            if explicitIdxs.isEmpty then
              return ns
            let mut rendered : List String := []
            for i in explicitIdxs do
              let s ← canonicalExprGo env args[i]! (depth + 1)
              rendered := rendered ++ [s]
            return s!"{ns}({",".intercalate rendered})"
        | _ =>
            let fnStr ← canonicalExprGo env fn (depth + 1)
            let mut rendered : List String := []
            for a in args do
              let s ← canonicalExprGo env a (depth + 1)
              rendered := rendered ++ [s]
            return s!"app({fnStr},{",".intercalate rendered})"

def canonicalExprWithState (env : Environment) (st : AlphaState) (e : Expr) :
    MetaM (String × AlphaState) := do
  (canonicalExprGo env (← instantiateMVars e) 0).run st

def canonicalExprStr (env : Environment) (e : Expr) : MetaM String := do
  let (modS, sampleS) := collectRoleFVars (← instantiateMVars e) {} {}
  let (s, _) ← canonicalExprWithState env { modFVars := modS, sampleNFVars := sampleS } e
  return s

/-- Collect all `FVarId`s occurring in an `Expr`. -/
partial def collectFVarIds (e : Expr) (acc : Std.HashSet FVarId := {}) : Std.HashSet FVarId :=
  match e with
  | .fvar fid => acc.insert fid
  | .app f a => collectFVarIds a (collectFVarIds f acc)
  | .lam _ d b _ => collectFVarIds b (collectFVarIds d acc)
  | .forallE _ d b _ => collectFVarIds b (collectFVarIds d acc)
  | .letE _ t v b _ => collectFVarIds b (collectFVarIds v (collectFVarIds t acc))
  | .mdata _ inner => collectFVarIds inner acc
  | .proj _ _ inner => collectFVarIds inner acc
  | _ => acc

/-- Build ONE shared sequent-wide `AlphaState` and canonicalized `LocalContext` across all
premises and conclusion of a theorem telescope `xs`, pre-allocating slots per domain role tag
in telescope order for every transitively referenced non-`Prop` binder. -/
def initSequentAlpha (xs : Array Expr) (propExprs : Array Expr) : MetaM (AlphaState × LocalContext) := do
  let mut modS : Std.HashSet FVarId := {}
  let mut sampleS : Std.HashSet FVarId := {}
  for x in xs do
    let d ← x.fvarId!.getDecl
    let ty ← instantiateMVars d.type
    (modS, sampleS) := collectRoleFVars ty modS sampleS
  for pe in propExprs do
    (modS, sampleS) := collectRoleFVars (← instantiateMVars pe) modS sampleS
  let mut usedFVars : Std.HashSet FVarId := {}
  for pe in propExprs do
    usedFVars := collectFVarIds (← instantiateMVars pe) usedFVars
  let mut worklist := usedFVars.toList
  while !worklist.isEmpty do
    match worklist with
    | [] => break
    | fid :: rest =>
        worklist := rest
        if let some ldecl := (← getLCtx).find? fid then
          let tyFVars := collectFVarIds (← instantiateMVars ldecl.type)
          for nf in tyFVars do
            unless usedFVars.contains nf do
              usedFVars := usedFVars.insert nf
              worklist := nf :: worklist
  let mut st : AlphaState := { modFVars := modS, sampleNFVars := sampleS }
  let mut canonLCtx ← getLCtx
  let mut usedNames : Std.HashSet String := {}
  for x in xs do
    let fid := x.fvarId!
    let d ← fid.getDecl
    if !d.binderInfo.isInstImplicit then
      let xTy ← instantiateMVars d.type
      if !(← isProp xTy) && usedFVars.contains fid then
        let tag := shortTypeTag modS sampleS (some x) xTy
        let idx := st.byTag.getD tag 0
        let canonLbl := s!"v{idx}:{tag}"
        let baseName := canonicalPrettyName tag idx
        let mut pname := baseName
        let mut bump := 1
        while usedNames.contains pname do
          pname := s!"{baseName}_{bump}"
          bump := bump + 1
        usedNames := usedNames.insert pname
        st := { st with
          fvarMap := st.fvarMap.insert fid canonLbl
          byTag := st.byTag.insert tag (idx + 1) }
        canonLCtx := canonLCtx.setUserName fid (Name.mkSimple pname)
  return (st, canonLCtx)

/-- Compute the exact `[instImplicit]` typeclass binders from telescope `xs` transitively
referenced by proposition expression `e` (needed to state `e` well-typedly). -/
def extractExprReqTypeclasses (xs : Array Expr) (e : Expr) : MetaM (List String) := do
  let mut closure := collectFVarIds (← instantiateMVars e)
  let mut worklist := closure.toList
  while !worklist.isEmpty do
    match worklist with
    | [] => break
    | fid :: rest =>
        worklist := rest
        if let some ldecl := (← getLCtx).find? fid then
          let tyFVars := collectFVarIds (← instantiateMVars ldecl.type)
          for nf in tyFVars do
            unless closure.contains nf do
              closure := closure.insert nf
              worklist := nf :: worklist
  let mut out : List String := []
  for x in xs do
    let fid := x.fvarId!
    if closure.contains fid then
      let d ← fid.getDecl
      if d.binderInfo.isInstImplicit then
        let s ← ppStr (← instantiateMVars d.type)
        unless out.contains s do
          out := out ++ [s]
  return out.mergeSort (· ≤ ·)

def isGenericGlueConst (s : String) : Bool :=
  s == "LE.le" || s == "LT.lt" || s == "GE.ge" || s == "GT.gt" ||
  s == "Eq" || s == "Ne" || s == "Not" || s == "And" || s == "Or" || s == "Iff" ||
  s == "Exists" || s == "Forall" || s == "Set.Subset" || s == "HasSubset.Subset" ||
  s == "Membership.mem" || s == "Set.Mem" || s == "Set.mem" || s == "Set.mem_setOf_eq" ||
  s == "Set.ofPred" || s == "Set.setOf" ||
  s == "MeasurableSet" || s == "iSup" || s == "sSup" || s == "iInf" || s == "sInf" ||
  s == "Max.max" || s == "Min.min" || s == "ZMod.decidableEq" ||
  s == "ite" || s == "dite" || s == "Classical.propDecidable" ||
  s == "Fintype.ofFinite" || s == "Subtype.fintype" ||
  s == "Filter.EventuallyEq" || s == "Filter.Eventually" ||
  s == "Filter.Tendsto" || s == "Filter.atTop" || s == "nhds" || s == "nhdsWithin" ||
  s == "MeasureTheory.ae" || s == "MeasureTheory.lintegral" || s == "MeasureTheory.integral" ||
  s == "DFunLike.coe" || s == "FunLike.coe" || s == "EquivLike.toFunLike" ||
  s == "MeasureTheory.Measure.instFunLike" || s == "ProbabilityTheory.Kernel.instFunLike" ||
  s == "ENNReal.ofReal" || s == "ENNReal.toReal" || s == "Real.exp" || s == "Real.log" ||
  s == "Real.sqrt" || s == "abs" || s == "Abs.abs" || s == "Nat.cast" || s == "Int.cast" ||
  s == "OfNat.ofNat" || s == "HAdd.hAdd" || s == "HSub.hSub" || s == "HMul.hMul" ||
  s == "HDiv.hDiv" || s == "HPow.hPow" || s == "Inv.inv" || s == "Neg.neg" ||
  s == "Finset.sum" || s == "Finset.univ" || s == "Finset.card" || s == "Prod.fst" ||
  s == "Prod.snd" || s == "Prod.mk" || s == "List.cons" || s == "List.nil" ||
  s == "id" || s == "Function.comp" || s == "Set.univ" || s == "Set.Icc" || s == "Set.Ici" ||
  s == "Nat.card" || s == "Fintype.card" || s == "MeasureTheory.Measure.real" ||
  s == "Set.Elem" || s == "Subtype.val" || s == "Subtype" || s == "Prod" || s == "Fin" ||
  s == "Real" || s == "Nat" || s == "Int" || s == "Rat" || s == "Bool" || s == "Unit" ||
  s == "PUnit" || s == "NNReal" || s == "ENNReal" || s == "EReal" || s == "Set" ||
  s == "List" || s == "Option" || s == "Finset" || s == "ZMod" || s == "Equiv.Perm" ||
  s == "MeasureTheory.Measure" || s == "ProbabilityTheory.Kernel" ||
  s == "StatLean.StatisticalLearning.Sample" || s == "StatLean.StatisticalLearning.sampleLaw" ||
  s == "AddCommMonoid" || s == "NormedAddCommGroup" || s == "Lattice" || s == "LinearOrder" ||
  s == "AddGroup" || s == "DivInvMonoid" || s == "Semiring" || s == "Ring" || s == "Field" ||
  s == "MeasurableSpace" || s == "TopologicalSpace" || s == "BorelSpace" ||
  s == "WithLp" || s == "EuclideanSpace" ||
  s.startsWith "inst" || s.startsWith "Decidable" || s.endsWith ".decidableEq" ||
  s.startsWith "MeasurableSpace." || s.startsWith "TopologicalSpace." ||
  s.endsWith ".lattice" || s.endsWith ".measurableSpace" || s.endsWith ".topologicalSpace" ||
  s.endsWith ".borelSpace" || s.endsWith ".pseudoMetricSpace" ||
  s.endsWith ".instLE" || s.endsWith ".instLT" ||
  s.endsWith ".instFunLike" || s.endsWith ".toFunLike" || s.endsWith ".instTop" ||
  s.endsWith ".instMembership" || s.endsWith ".fintype" || s.endsWith ".toDiv" ||
  s.endsWith ".toMul" || s.endsWith ".toAdd" || s.endsWith ".toSub" || s.endsWith ".toInv" ||
  s.endsWith ".toOfNat0" || s.endsWith ".toOfNat1" || s.endsWith ".toZero" || s.endsWith ".toOne" ||
  s.startsWith "Zero." || s.startsWith "One." || s.startsWith "DivInvMonoid." ||
  s.startsWith "SetLike." || s.startsWith "Fin." || s.startsWith "CommRing." ||
  s.startsWith "Semiring." || s.startsWith "Ring." || s.startsWith "Field." ||
  s.startsWith "Real.inst" || s.startsWith "ENNReal.inst" || s.startsWith "Nat.inst" ||
  s.startsWith "NonUnital" || s.startsWith "Semifield" || s.startsWith "CommMonoid" ||
  s.startsWith "LinearOrdered" || s.startsWith "AddComm" || s.startsWith "Ordered" ||
  (s.splitOn ".inst").length > 1 || ((s.splitOn ".to").length > 1 && !s.startsWith "OpenTheory.")

/-- Mechanically extract the open-world Lean target observable head symbol (`target_head`) from
a proposition `Expr` (zero hard-coded `T1`–`T6` taxonomy). Unwraps quantifiers, negations,
conjunctions, inequalities, and measure-event applications to surface the actual Lean observable
symbol (e.g., `OpenTheory.Assumptions.Setting.empRisk`, `OpenTheory.Pillars.minimaxExcess`,
`InformationTheory.klDiv`, `OpenTheory.Singular.IsRLCT`, `OpenTheory.PACBayes.badEvent`). -/
partial def findTargetObservable (env : Environment) (e : Expr) (depth : Nat := 0) : Option String :=
  if depth > 16 then none else
  let e := e.consumeMData
  match e with
  | .letE _ _ val body _ =>
      match body with
      | .bvar 0 => findTargetObservable env val (depth + 1)
      | _ => findTargetObservable env body (depth + 1)
  | .forallE _ _ body _ => findTargetObservable env body (depth + 1)
  | .lam _ _ body _ => findTargetObservable env body (depth + 1)
  | .proj sName idx _ =>
      let full := projFieldName env sName idx
      if isGenericGlueConst full then none else some full
  | .const n _ =>
      let ns := n.toString
      if isGenericGlueConst ns then none else some ns
  | .app .. =>
      e.withApp fun fn args =>
        match fn.consumeMData with
        | .const n _ =>
            let ns := n.toString
            if ns == "Exists" && args.size >= 1 then
              findTargetObservable env args[args.size - 1]! (depth + 1)
            else if ns == "Not" && args.size >= 1 then
              findTargetObservable env args[args.size - 1]! (depth + 1)
            else if (ns == "And" || ns == "Or" || ns == "Iff") && args.size >= 2 then
              (findTargetObservable env args[args.size - 2]! (depth + 1)).orElse fun _ =>
                findTargetObservable env args[args.size - 1]! (depth + 1)
            else if (ns == "LE.le" || ns == "LT.lt" || ns == "GE.ge" || ns == "GT.gt" ||
                     ns == "Eq" || ns == "Ne" || ns == "Filter.EventuallyEq" ||
                     ns == "Set.Subset" || ns == "HasSubset.Subset") && args.size >= 2 then
              (findTargetObservable env args[args.size - 2]! (depth + 1)).orElse fun _ =>
                findTargetObservable env args[args.size - 1]! (depth + 1)
            else if (ns == "DFunLike.coe" || ns == "FunLike.coe") && args.size >= 2 then
              -- Inspect the applied argument (e.g., event set `{d | ...}`) before falling back to measure/kernel
              let argHit := findTargetObservable env args[args.size - 1]! (depth + 1)
              argHit.orElse fun _ =>
                findTargetObservable env args[args.size - 2]! (depth + 1)
            else if (ns == "Fintype.card" || ns == "Nat.card") && args.size >= 1 then
              -- Inspect carrier type `args[0]` first so `Fintype` / `DecidableEq` instances never shadow domain types
              findTargetObservable env args[0]! (depth + 1)
            else if ns == "MeasurableSet" && args.size >= 1 then
              findTargetObservable env args[args.size - 1]! (depth + 1)
            else if (ns == "abs" || ns == "Abs.abs") && args.size >= 1 then
              findTargetObservable env args[args.size - 1]! (depth + 1)
            else if (ns == "MeasureTheory.lintegral" || ns == "MeasureTheory.integral") && args.size >= 2 then
              -- Inspect integrand first, then measure
              (findTargetObservable env args[args.size - 1]! (depth + 1)).orElse fun _ =>
                findTargetObservable env args[args.size - 2]! (depth + 1)
            else if !isGenericGlueConst ns then
              some ns
            else
              -- Search trailing value arguments (right-to-left skips leading type/instance args!)
              Id.run do
                let mut i := args.size
                while i > 0 do
                  i := i - 1
                  if let some hit := findTargetObservable env args[i]! (depth + 1) then
                    return some hit
                return none
        | _ =>
            -- e.g. `S {d | ...}` where `S` is a measure fvar or projection: inspect args first, then fn
            Id.run do
              for a in args do
                if let some hit := findTargetObservable env a (depth + 1) then
                  return some hit
              return findTargetObservable env fn (depth + 1)
  | _ => none

def extractTargetHead (env : Environment) (e : Expr) : String :=
  (findTargetObservable env e 0).getD (exprHeadConst e)

def extractTargetHeadForDecl (env : Environment) (declName : Name) (xs : Array Expr) (body : Expr) :
    MetaM String := do
  if let some hit := findTargetObservable env body 0 then
    return hit
  let mut firstHit : Option String := none
  for x in xs do
    let d ← x.fvarId!.getDecl
    if !d.binderInfo.isInstImplicit then
      let xTy ← instantiateMVars d.type
      if ← isProp xTy then
        if let some hit := findTargetObservable env xTy 0 then
          if hit.startsWith "OpenTheory." then
            return hit
          if firstHit.isNone then
            firstHit := some hit
  match firstHit with
  | some hit => return hit
  | none => return declName.toString

/-- Compute argument-preserving, α-normalized canonical `(minCtx, canonicalAst, cleanPretty)`
directly from the Lean `Expr` `e` (NEVER collapsing distinct arguments like `s.population` vs
`s.sampling` vs `s.law`, or distinct `Task.Deterministic` targets).
Assigns a **canonical minimal introducing context** determined strictly by the proposition's own
formal symbols so identical Lean propositions share ONE `prop_id` across the entire theorem DAG! -/
def canonicalAtomInfoWithStateMeta (env : Environment) (fallbackCtx : String) (st : AlphaState)
    (e : Expr) (headConst : String) (pretty : String) :
    MetaM (String × String × String × AlphaState) := do
  let (canon, st') ← canonicalExprWithState env st e
  let has (sub : String) : Bool := (canon.splitOn sub).length > 1
  let minCtx :=
    match headConst with
    | "OpenTheory.Assumptions.Objective.ZeroOne"
    | "OpenTheory.Assumptions.Objective.Bounded01"
    | "OpenTheory.Assumptions.Objective.Nonneg"
    | "OpenTheory.Assumptions.Architecture.FiniteClass"
    | "OpenTheory.Assumptions.Architecture.CountableClass"
    | "OpenTheory.Assumptions.Sampling.IID" =>
        "ctx_setting_iid"
    | "OpenTheory.Assumptions.Population.Uniform"
    | "OpenTheory.Assumptions.Population.Probability"
    | "OpenTheory.Assumptions.Task.Deterministic"
    | "ProbabilityTheory.IsMarkovKernel"
    | "OpenTheory.Generative.WellPosedSetting"
    | "OpenTheory.Assumptions.Holds"
    | "MeasureTheory.IsProbabilityMeasure"
    | "MeasureTheory.IsFiniteMeasure"
    | "Measurable"
    | "MeasurableSet"
    | "AEMeasurable"
    | "AEStronglyMeasurable"
    | "MeasureTheory.Integrable" =>
        "ctx_setting_wellposed"
    | "OpenTheory.Grammar.Properties.IsPiecewiseAffine"
    | "OpenTheory.Grammar.Properties.IsPositivelyHomogeneous"
    | "OpenTheory.Generative.GuardedWithoutReplacement"
    | "OpenTheory.Generative.GuardedContaminated"
    | "OpenTheory.Generative.GuardedSelectionBiased"
    | "OpenTheory.Assumptions.Architecture.ArchitectureIs"
    | "OpenTheory.Assumptions.Architecture.DepthLE"
    | "OpenTheory.Assumptions.Architecture.WidthLE" =>
        "ctx_l3_contexts"
    | "OpenTheory.Bridge.LocalToGlobal"
    | "OpenTheory.Assumptions.Near"
    | "OpenTheory.Bridge.RiskRegular"
    | "OpenTheory.Bridge.RetaskBound"
    | "OpenTheory.Bridge.Accepts" =>
        "ctx_setting_bridge_near"
    | "OpenTheory.Generative.CoupledStabilityAndRobustness.UniformLossStable"
    | "OpenTheory.Generative.CoupledStabilityAndRobustness.PureDP" =>
        "ctx_coupled_stability_robustness"
    | "OpenTheory.Generative.ModArithSOTAArchs.IsValidTopKRouter" =>
        "ctx_sota_architectures"
    | "OpenTheory.AttentionLogitStability.IsFocused" =>
        "ctx_training_dynamics"
    | "InformationTheory.klDiv"
    | "MeasureTheory.tvDist"
    | "OpenTheory.Probability.tvDist"
    | "OpenTheory.Probability.wasserstein1" =>
        "ctx_info_theory"
    | "Nat.Prime" =>
        "ctx_setting_wellposed"
    | "LE.le" | "LT.lt" | "Eq" | "Ne" | "Not" | "Dvd.dvd" =>
        if has "OpenTheory." || has "InformationTheory." || has "MeasureTheory." ||
           has "ProbabilityTheory." || has "StatLean." || has "TorchLean." then
          fallbackCtx
        else
          "ctx_setting_wellposed"
    | _ =>
        if headConst.startsWith "OpenTheory.Bridge." then "ctx_setting_bridge_near"
        else if headConst.startsWith "OpenTheory.Grammar." then "ctx_l3_contexts"
        else if headConst.startsWith "OpenTheory.FeatureStep." ||
                headConst.startsWith "OpenTheory.DeepResidualScaling." ||
                headConst.startsWith "OpenTheory.AttentionLogitStability." ||
                headConst.startsWith "OpenTheory.AttentionAblation." ||
                headConst.startsWith "OpenTheory.InContextRetrieval." ||
                headConst.startsWith "OpenTheory.TransformerGeneralization." ||
                headConst.startsWith "OpenTheory.FeatureLearningAdvantage." ||
                headConst.startsWith "OpenTheory.TrainedRidge." ||
                headConst.startsWith "OpenTheory.RidgeRisk." ||
                headConst.startsWith "OpenTheory.ConvolutionalGeneralization." ||
                headConst.startsWith "OpenTheory.JointPLConvergence." then
          "ctx_training_dynamics"
        else if headConst.startsWith "OpenTheory.Singular." ||
                headConst.startsWith "OpenTheory.Plateau." then
          "ctx_singular_slt"
        else if headConst.startsWith "OpenTheory.Probability." ||
                headConst.startsWith "InformationTheory." then
          "ctx_info_theory"
        else
          fallbackCtx
  return (minCtx, canon, pretty, st')

/-! ### 3b. Genuine Isolated Abstract `LocalContext` Typeclass Synthesis Check (`checkContextIsolation`) -/

structure IsolationProbeResult where
  contextId : String
  synthesized : List String
  blocked : List String
  defEqVerified : Bool
  passed : Bool
  deriving Inhabited

/-- Run `Meta.synthInstance?` + `Meta.isDefEq` + `Meta.check` on canonical abstract carriers
`(X, Y, O, Θ, U)` in a strictly empty isolated `LocalContext` populated with ONLY the declared
typeclass instances of `ctxId`. Proves mechanically that stronger typeclasses (`PseudoMetricSpace`,
`BorelSpace`, `Fintype`, `Nonempty`) CANNOT synthesize in weaker contexts (`ctx_bare`, `ctx_prob`). -/
def runIsolatedProbes (ctxId : String) (x y : Expr) (pOpt : Option Expr) :
    MetaM IsolationProbeResult := do
  let mkTopGoal : MetaM (Option Expr) :=
    try some <$> mkAppM ``TopologicalSpace #[x] catch _ => pure none
  let mkMeasGoal : MetaM (Option Expr) :=
    try some <$> mkAppM ``MeasurableSpace #[x] catch _ => pure none
  let mkBorelGoal : MetaM (Option Expr) := do
    let some tg ← mkTopGoal | return none
    let some mg ← mkMeasGoal | return none
    let some tInst ← (try synthInstance? tg catch _ => pure none) | return none
    let some mInst ← (try synthInstance? mg catch _ => pure none) | return none
    try some <$> mkAppOptM ``BorelSpace #[some x, some tInst, some mInst] catch _ => pure none
  let mkSingGoal : MetaM (Option Expr) := do
    let some mg ← mkMeasGoal | return none
    let some mInst ← (try synthInstance? mg catch _ => pure none) | return none
    try some <$> mkAppOptM ``MeasurableSingletonClass #[some x, some mInst] catch _ => pure none

  let probeDefs : List (String × MetaM (Option Expr)) := [
    ("TopologicalSpace X", mkTopGoal),
    ("PseudoEMetricSpace X", try some <$> mkAppM ``PseudoEMetricSpace #[x] catch _ => pure none),
    ("PseudoMetricSpace X", try some <$> mkAppM ``PseudoMetricSpace #[x] catch _ => pure none),
    ("MeasurableSpace X", mkMeasGoal),
    ("BorelSpace X", mkBorelGoal),
    ("Fintype X", try some <$> mkAppM ``Fintype #[x] catch _ => pure none),
    ("Nonempty X", try some <$> mkAppM ``Nonempty #[x] catch _ => pure none),
    ("DecidableEq Y", try some <$> mkAppM ``DecidableEq #[y] catch _ => pure none),
    ("MeasurableSingletonClass X", mkSingGoal),
    ("IsProbabilityMeasure P", match pOpt with
      | some p => try some <$> mkAppM ``MeasureTheory.IsProbabilityMeasure #[p] catch _ => pure none
      | none => pure none)
  ]
  let mut synth : List String := []
  let mut blocked : List String := []
  let mut allDefEq : Bool := true
  for (lbl, mkGoal) in probeDefs do
    let goalOpt ← mkGoal
    match goalOpt with
    | none =>
        blocked := blocked ++ [lbl]
    | some goal =>
        let instOpt ← try synthInstance? goal catch _ => pure none
        match instOpt with
        | some inst =>
            let instTy ← inferType inst
            let eqOk ← isDefEq instTy goal
            let chkOk ← try Meta.check inst; pure true catch _ => pure false
            if eqOk && chkOk then
              synth := synth ++ [lbl]
            else
              allDefEq := false
              blocked := blocked ++ [lbl]
        | none =>
            blocked := blocked ++ [lbl]
  return {
    contextId := ctxId
    synthesized := synth
    blocked := blocked
    defEqVerified := allDefEq
    passed := allDefEq
  }

/-- Introduce an `[instImplicit]` local declaration inside the isolated `LocalContext`,
resetting the `synthInstance` cache so only instances declared in the current scope apply. -/
def withLocalInst {α : Type} (name : Name) (type : Expr) (k : Expr → MetaM α) : MetaM α :=
  withLocalDecl name .instImplicit type fun fvar => do
    resetSynthInstanceCache
    k fvar

/-- Check structural isolation across weak and strong contexts using fresh isolated `LocalContext`s
with `withLCtx {} {}` + `withLocalDecl` + `withLocalInst` + `synthInstance?` + `isDefEq`. Throws on any leak! -/
def checkContextIsolation : MetaM (List IsolationProbeResult) := do
  -- Strictly empty LocalContext & LocalInstances so ZERO ambient instances leak in!
  withLCtx {} {} do
    withLocalDeclD `X (mkSort Level.one) fun x =>
    withLocalDeclD `Y (mkSort Level.one) fun y =>
    withLocalDeclD `O (mkSort Level.one) fun _o =>
    withLocalDeclD `Θ (mkSort Level.one) fun _θ =>
    withLocalDeclD `U (mkSort Level.one) fun _u => do
      -- 1. `ctx_bare`: ZERO typeclasses active!
      let rBare ← runIsolatedProbes "ctx_bare" x y none
      for mustBlock in ["TopologicalSpace X", "PseudoEMetricSpace X", "PseudoMetricSpace X",
                        "MeasurableSpace X", "BorelSpace X", "Fintype X", "Nonempty X", "DecidableEq Y"] do
        unless rBare.blocked.contains mustBlock do
          throwError "[FATAL] Context isolation breach in ctx_bare: {mustBlock} synthesized!"

      -- 2. `ctx_top`: ONLY `[TopologicalSpace X]`
      let rTop ←
        withLocalInst `instTopX (← mkAppM ``TopologicalSpace #[x]) fun _ =>
          runIsolatedProbes "ctx_top" x y none
      unless rTop.synthesized.contains "TopologicalSpace X" &&
             rTop.blocked.contains "PseudoMetricSpace X" &&
             rTop.blocked.contains "MeasurableSpace X" &&
             rTop.blocked.contains "BorelSpace X" &&
             rTop.blocked.contains "Fintype X" do
        throwError "[FATAL] Context isolation breach in ctx_top! synth={rTop.synthesized} blocked={rTop.blocked}"

      -- 3. `ctx_metric`: ONLY `[PseudoMetricSpace X]` (synthesizes Top/PseudoEMetric, blocks Meas/Borel/Fintype)
      let rMetric ←
        withLocalInst `instMetX (← mkAppM ``PseudoMetricSpace #[x]) fun _ =>
          runIsolatedProbes "ctx_metric" x y none
      unless rMetric.synthesized.contains "PseudoMetricSpace X" &&
             rMetric.synthesized.contains "TopologicalSpace X" &&
             rMetric.blocked.contains "MeasurableSpace X" &&
             rMetric.blocked.contains "BorelSpace X" &&
             rMetric.blocked.contains "Fintype X" do
        throwError "[FATAL] Context isolation breach in ctx_metric! synth={rMetric.synthesized} blocked={rMetric.blocked}"

      -- 4. `ctx_prob`: ONLY `[MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]`
      let rProb ←
        withLocalInst `instMeasX (← mkAppM ``MeasurableSpace #[x]) fun instMeasX => do
        let measTy ← mkAppOptM ``MeasureTheory.Measure #[some x, some instMeasX]
        withLocalDeclD `P measTy fun p => do
        withLocalInst `instProbP (← mkAppM ``MeasureTheory.IsProbabilityMeasure #[p]) fun _ =>
          runIsolatedProbes "ctx_prob" x y (some p)
      unless rProb.synthesized.contains "MeasurableSpace X" &&
             rProb.synthesized.contains "IsProbabilityMeasure P" &&
             rProb.blocked.contains "TopologicalSpace X" &&
             rProb.blocked.contains "PseudoMetricSpace X" &&
             rProb.blocked.contains "BorelSpace X" &&
             rProb.blocked.contains "Fintype X" do
        throwError "[FATAL] Context isolation breach in ctx_prob! synth={rProb.synthesized} blocked={rProb.blocked}"

      -- 5. `ctx_borel_prob`: explicit join `[PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] [IsProbabilityMeasure P]`
      let rBorel ←
        withLocalInst `instMetX (← mkAppM ``PseudoMetricSpace #[x]) fun _ => do
        withLocalInst `instMeasX (← mkAppM ``MeasurableSpace #[x]) fun instMeasX => do
        let topInst ← synthInstance (← mkAppM ``TopologicalSpace #[x])
        let borelTy ← mkAppOptM ``BorelSpace #[some x, some topInst, some instMeasX]
        withLocalInst `instBorelX borelTy fun _ => do
        let measTy ← mkAppOptM ``MeasureTheory.Measure #[some x, some instMeasX]
        withLocalDeclD `P measTy fun p => do
        withLocalInst `instProbP (← mkAppM ``MeasureTheory.IsProbabilityMeasure #[p]) fun _ =>
          runIsolatedProbes "ctx_borel_prob" x y (some p)
      unless rBorel.synthesized.contains "PseudoMetricSpace X" &&
             rBorel.synthesized.contains "MeasurableSpace X" &&
             rBorel.synthesized.contains "BorelSpace X" &&
             rBorel.synthesized.contains "IsProbabilityMeasure P" &&
             rBorel.blocked.contains "Fintype X" do
        throwError "[FATAL] Context isolation breach in ctx_borel_prob! synth={rBorel.synthesized} blocked={rBorel.blocked}"

      -- 6. `ctx_setting_wellposed`: `[MeasurableSpace X/Y] (P : Measure X) [IsProbabilityMeasure P]` (blocks Metric/Borel/Fintype)
      let rSettingWP ←
        withLocalInst `instMeasX (← mkAppM ``MeasurableSpace #[x]) fun instMeasX => do
        withLocalInst `instMeasY (← mkAppM ``MeasurableSpace #[y]) fun _ => do
        let measTy ← mkAppOptM ``MeasureTheory.Measure #[some x, some instMeasX]
        withLocalDeclD `P measTy fun p => do
        withLocalInst `instProbP (← mkAppM ``MeasureTheory.IsProbabilityMeasure #[p]) fun _ =>
          runIsolatedProbes "ctx_setting_wellposed" x y (some p)
      unless rSettingWP.synthesized.contains "MeasurableSpace X" &&
             rSettingWP.synthesized.contains "IsProbabilityMeasure P" &&
             rSettingWP.blocked.contains "PseudoMetricSpace X" &&
             rSettingWP.blocked.contains "BorelSpace X" &&
             rSettingWP.blocked.contains "Fintype X" do
        throwError "[FATAL] Context isolation breach in ctx_setting_wellposed! synth={rSettingWP.synthesized} blocked={rSettingWP.blocked}"

      -- 7. `ctx_setting_bridge_near`: full Borel metric + DecidableEq + MeasurableSingletonClass
      let rBridge ←
        withLocalInst `instMetX (← mkAppM ``PseudoMetricSpace #[x]) fun _ => do
        withLocalInst `instMeasX (← mkAppM ``MeasurableSpace #[x]) fun instMeasX => do
        let topInst ← synthInstance (← mkAppM ``TopologicalSpace #[x])
        let borelTy ← mkAppOptM ``BorelSpace #[some x, some topInst, some instMeasX]
        withLocalInst `instBorelX borelTy fun _ => do
        let singTy ← mkAppOptM ``MeasurableSingletonClass #[some x, some instMeasX]
        withLocalInst `instSingX singTy fun _ => do
        withLocalInst `instDecY (← mkAppM ``DecidableEq #[y]) fun _ => do
        let measTy ← mkAppOptM ``MeasureTheory.Measure #[some x, some instMeasX]
        withLocalDeclD `P measTy fun p => do
        withLocalInst `instProbP (← mkAppM ``MeasureTheory.IsProbabilityMeasure #[p]) fun _ =>
          runIsolatedProbes "ctx_setting_bridge_near" x y (some p)
      unless rBridge.synthesized.contains "PseudoMetricSpace X" &&
             rBridge.synthesized.contains "BorelSpace X" &&
             rBridge.synthesized.contains "DecidableEq Y" &&
             rBridge.synthesized.contains "MeasurableSingletonClass X" &&
             rBridge.blocked.contains "Fintype X" do
        throwError "[FATAL] Context isolation breach in ctx_setting_bridge_near! synth={rBridge.synthesized} blocked={rBridge.blocked}"

      return [rBare, rTop, rMetric, rProb, rBorel, rSettingWP, rBridge]

def mkNativePropId (minCtx : String) (canonAst : String) : String :=
  s!"prop:sig_native_ml:{minCtx}:{sha256Hex canonAst}"

def containsSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

def inferClaimTemplate (declName : String) (conclHead : String) (conclPretty : String) : String :=
  if containsSubstr declName "untestable" || containsSubstr declName "undetectable" ||
     containsSubstr declName "Bridge.Limits." then
    "bridge_untestable"
  else if containsSubstr declName "Bridge.Holds.near" || containsSubstr declName "near_transfer" ||
          containsSubstr declName "risk_transfer" || containsSubstr declName "Near" then
    "bridge_near_transfer"
  else if containsSubstr declName "locate_" || containsSubstr declName "Bridge.Sampling.soundness" ||
          containsSubstr declName "Bridge.Lipschitz." || containsSubstr declName "Bridge.Demo." then
    "bridge_testable"
  else if containsSubstr declName "minimax" || containsSubstr conclPretty "minimaxExcess" ||
          containsSubstr declName "klDiv" || containsSubstr declName "tvDist" ||
          containsSubstr declName "etvDist" then
    "minimax_lower"
  else if containsSubstr declName "identifiable" || containsSubstr conclHead "Identifiable" ||
          containsSubstr declName "isProbabilityMeasure_law" || containsSubstr declName "isMarkovKernel" then
    "identifiable"
  else if containsSubstr declName "RLCT" || containsSubstr declName "alignment" ||
          containsSubstr declName "lip_bound" || containsSubstr declName "depth_scaled" then
    "approx_error"
  else if containsSubstr declName "plateau" || containsSubstr declName "stopping_rule" ||
          containsSubstr declName "exponential_approach" || containsSubstr declName "MuP" ||
          containsSubstr declName "preactivation_shift" then
    "opt_error"
  else if containsSubstr declName "Deviation" || containsSubstr declName "pacBayes" ||
          containsSubstr declName "occam" || containsSubstr declName "rademacher" ||
          containsSubstr declName "symmetrization" || containsSubstr declName "sampling_count" ||
          containsSubstr declName "universal_heldout" then
    "gen_gap"
  else
    "risk_upper"

def inferContextForDecl (declName : String) : String :=
  if declName.startsWith "InformationTheory." || declName.startsWith "MeasureTheory." ||
     declName.startsWith "OpenTheory.Probability." then
    "ctx_info_theory"
  else if declName.startsWith "OpenTheory.Bridge." then
    "ctx_setting_bridge_near"
  else if declName.startsWith "OpenTheory.Grammar." || declName.startsWith "OpenTheory.OnRegion." ||
          declName == "OpenTheory.onRegion_sound" ||
          declName.startsWith "OpenTheory.Assumptions.Canonical." then
    "ctx_l3_contexts"
  else if declName.startsWith "OpenTheory.Generative.SparseParityFeatureLearning." ||
          declName.startsWith "OpenTheory.Generative.ContinuousFeatureLearning." then
    "ctx_feature_learning"
  else if declName.startsWith "OpenTheory.Generative.GenerativeModelingTheory." ||
          declName.startsWith "OpenTheory.Specs.Generative.PredictiveTheoryMaster." then
    "ctx_generative_dro"
  else if declName.startsWith "OpenTheory.Generative.MeasureStabilityTransfer." then
    "ctx_coupled_stability_robustness"
  else if declName.startsWith "OpenTheory.Generative.DepthSeparationAndHierarchy." then
    "ctx_depth_hierarchy"
  else if declName.startsWith "OpenTheory.Generative.SequenceArchSeparation." ||
          declName.startsWith "OpenTheory.Generative.ICLLinearAttentionGD." then
    "ctx_sequence_icl"
  else if declName.startsWith "OpenTheory.Generative.ModArithSOTAArchs." ||
          declName.startsWith "OpenTheory.Specs.Generative.ModArithExpandedMaster." then
    "ctx_sota_architectures"
  else if declName.startsWith "OpenTheory.Generative.ModArithPredictiveDynamics." ||
          declName.startsWith "OpenTheory.Generative.CoupledStabilityAndRobustness." then
    "ctx_coupled_stability_robustness"
  else if declName.startsWith "OpenTheory.Generative.ExpandedAssumptionsTheory." ||
          declName.startsWith "OpenTheory.Generative.Task2TightAndNoise." ||
          declName.startsWith "OpenTheory.Generative.ExpandedWitnesses." then
    "ctx_expanded_assumptions"
  else if declName.startsWith "OpenTheory.Assumptions.Instances.FoldedModularAddition." ||
          declName.startsWith "OpenTheory.Generative.FoldedModAdd." then
    "ctx_folded_modadd"
  else if declName.startsWith "OpenTheory.Assumptions.Instances.RelabelledModularAddition." ||
          declName.startsWith "OpenTheory.Generative.RelabelledModAdd" ||
          declName.startsWith "OpenTheory.Generative.ModArith" ||
          declName.startsWith "OpenTheory.Specs.Generative.ModArithMaster." then
    "ctx_relabelled_modadd"
  else if declName.startsWith "OpenTheory.Singular." || declName.startsWith "OpenTheory.Plateau." then
    "ctx_singular_slt"
  else if declName.startsWith "OpenTheory.FeatureLearningAdvantage." ||
          declName.startsWith "OpenTheory.FeatureStep." ||
          declName.startsWith "OpenTheory.DeepResidualScaling." ||
          declName.startsWith "OpenTheory.AttentionAblation." ||
          declName.startsWith "OpenTheory.AttentionLogitStability." ||
          declName.startsWith "OpenTheory.InContextRetrieval." ||
          declName.startsWith "OpenTheory.TransformerGeneralization." ||
          declName.startsWith "OpenTheory.TrainedRidge." ||
          declName.startsWith "OpenTheory.RidgeRisk." ||
          declName.startsWith "OpenTheory.ConvolutionalGeneralization." ||
          declName.startsWith "OpenTheory.JointPLConvergence." ||
          declName.startsWith "OpenTheory.MuPScaling." ||
          declName.startsWith "OpenTheory.MLPTrajectory." ||
          declName.startsWith "OpenTheory.MLPComparison." ||
          declName.startsWith "OpenTheory.MLPEndpoint." ||
          declName.startsWith "OpenTheory.MLPResidual." ||
          declName.startsWith "OpenTheory.MLPBatchBounds." ||
          declName.startsWith "OpenTheory.MLPBatchTrajectory." ||
          declName.startsWith "OpenTheory.MLPContractive." ||
          declName.startsWith "OpenTheory.LocalSharpnessDescent." ||
          declName.startsWith "OpenTheory.MLPLocalSharpness." ||
          declName.startsWith "OpenTheory.TangentStep." ||
          declName.startsWith "OpenTheory.PreconditionedDescent." ||
          declName.startsWith "OpenTheory.MultiStepSpectralBias." ||
          declName.startsWith "OpenTheory.MLPFixedDesign." ||
          declName.startsWith "OpenTheory.MLPRisk." ||
          declName.startsWith "OpenTheory.MLPBatchRisk." ||
          declName.startsWith "OpenTheory.TrajectoryGeneralization." ||
          declName.startsWith "OpenTheory.KernelRidge." ||
          declName.startsWith "OpenTheory.Covering." ||
          declName.startsWith "OpenTheory.BallCover." ||
          declName.startsWith "OpenTheory.FiniteLearning." ||
          declName.startsWith "OpenTheory.PredictionGap." ||
          declName == "OpenTheory.risk_exponential_approach" then
    "ctx_training_dynamics"
  else if declName.startsWith "OpenTheory.Regions.minimax" ||
          declName.startsWith "OpenTheory.Assumptions.Population." ||
          declName.startsWith "OpenTheory.Assumptions.Task." ||
          declName.startsWith "OpenTheory.Assumptions.Holds." ||
          declName == "OpenTheory.Regions.isProbabilityMeasure_law" then
    "ctx_setting_wellposed"
  else
    "ctx_setting_iid"

def isStructFieldProj (env : Environment) (n : Name) : Bool :=
  if env.isProjectionFn n then
    true
  else
    match n with
    | .str parent field =>
        if Lean.isStructure env parent then
          (Lean.getStructureFieldsFlattened env parent (includeSubobjectFields := true)).contains
            (Name.mkSimple field)
        else
          false
    | _ => false

def isCompilerAuxComponent (s : String) : Bool :=
  s.startsWith "match_" || s.startsWith "proof_" || s.startsWith "eq_" ||
  s.startsWith "_" || s == "rec" || s == "recOn" || s == "casesOn" ||
  s == "noConfusion" || s == "noConfusionType" || s == "congr_simp" ||
  s == "inj" || s == "injEq" || s == "inj_iff" || s == "sizeOf_spec" ||
  s == "below" || s == "brecOn" || s == "binductionOn" || s == "ctorIdx" ||
  s == "eq_def" || s == "eq_unfold" || s == "mk" || s == "ofNat_ctorIdx" ||
  s.startsWith "inst"

def isPublicCleanDecl (env : Environment) (n : Name) : Bool :=
  !n.isInternalDetail && !n.isInternal &&
  !isStructFieldProj env n &&
  !Lean.isAuxRecursor env n &&
  !(n.components.any fun c => match c with
    | .str _ s => isCompilerAuxComponent s
    | _ => true)

/-! ## 4. Structured Extraction Records -/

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
  fromTypeclass : Bool := false
  deriving Inhabited

structure ExtractedRule where
  ruleId : String
  leanDecl : String
  moduleName : String
  contextId : String
  claimTemplate : String
  tier : String
  reqTypeclasses : Array String
  structHypotheses : Array String
  premises : Array ExtractedPremise
  sideConditions : Array String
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
  tags : List String
  deriving Inhabited

structure PropRecord where
  id : String
  minCtx : String
  headConst : String
  targetHead : String
  canonicalAst : String
  pretty : String
  leanProp : String
  reqTypeclasses : List String
  origin : String
  tags : List String
  deriving Inhabited

/-- Extract one theorem directly via `MetaM` (`Meta.check`, `forallTelescope`, `isProp`,
`BinderInfo.instImplicit`, `ppExpr`) without any string-elaboration round-trip. -/
def extractTheoremMeta (env : Environment) (ruleId : String) (declName : Name)
    (ctxId : String) (templateOpt : Option String) (tier : String) (tags : List String)
    (axs : List String) (usedLib : List String) : MetaM (Option ExtractedRule) := do
  let some cinfo := env.find? declName | return none
  let ty := cinfo.type
  -- Kernel/Meta type-validity check directly on the `Expr`!
  try
    Meta.check ty
  catch _ =>
    return none
  let fullPretty ← ppStr ty
  withCleanTelescope ty fun xs body => do
    unless ← isProp body do
      return none
    let bodyInst ← instantiateMVars body
    -- Collect all premise + conclusion Exprs to initialize ONE shared sequent-wide AlphaState
    let mut propExprs : Array Expr := #[]
    for x in xs do
      let d ← x.fvarId!.getDecl
      let xTy ← instantiateMVars d.type
      let head := exprHeadConst xTy
      if d.binderInfo.isInstImplicit then
        if (← isProp xTy) && isPropTypeclassPremiseHead head then
          propExprs := propExprs.push xTy
      else if ← isProp xTy then
        propExprs := propExprs.push xTy
    propExprs := propExprs.push bodyInst
    let (initSt, canonLCtx) ← initSequentAlpha xs propExprs
    withLCtx canonLCtx (← getLocalInstances) do
      let mut alphaSt := initSt
      let mut reqTCs : Array String := #[]
      let mut structHyps : Array String := #[]
      let mut prems : Array ExtractedPremise := #[]
      let mut sideConds : Array String := #[]
      for x in xs do
        let d ← x.fvarId!.getDecl
        let xTy ← instantiateMVars d.type
        let xTyStr ← ppStr xTy
        let head := exprHeadConst xTy
        if d.binderInfo.isInstImplicit then
          reqTCs := reqTCs.push xTyStr
          if (← isProp xTy) && isPropTypeclassPremiseHead head then
            let (minCtx, canon, cleanPretty, stNext) ←
              canonicalAtomInfoWithStateMeta env ctxId alphaSt xTy head xTyStr
            alphaSt := stNext
            let pid := mkNativePropId minCtx canon
            let pReqTCs ← extractExprReqTypeclasses xs xTy
            let pTargetHead := extractTargetHead env xTy
            prems := prems.push {
              name := d.userName.toString
              propId := pid
              minCtx := minCtx
              headConst := head
              targetHead := pTargetHead
              canonicalAst := canon
              pretty := cleanPretty
              reqTypeclasses := pReqTCs
              isSideCondition := false
              fromTypeclass := true
            }
        else if ← isProp xTy then
          let (minCtx, canon, cleanPretty, stNext) ←
            canonicalAtomInfoWithStateMeta env ctxId alphaSt xTy head xTyStr
          alphaSt := stNext
          let pid := mkNativePropId minCtx canon
          let pReqTCs ← extractExprReqTypeclasses xs xTy
          let pTargetHead := extractTargetHead env xTy
          let isSide := isSideConditionHead head
          if isSide then
            sideConds := sideConds.push s!"({d.userName} : {xTyStr})"
          prems := prems.push {
            name := d.userName.toString
            propId := pid
            minCtx := minCtx
            headConst := head
            targetHead := pTargetHead
            canonicalAst := canon
            pretty := cleanPretty
            reqTypeclasses := pReqTCs
            isSideCondition := isSide
          }
        else if isStructHypHead head then
          let entry := s!"({d.userName} : {xTyStr})"
          structHyps := structHyps.push entry
          if head == "OpenTheory.DescentPath" || head == "OpenTheory.MuPScaling" then
            sideConds := sideConds.push entry
      let bodyPretty ← ppStr bodyInst
      let bodyHead := exprHeadConst bodyInst
      let bodyTargetHead ← extractTargetHeadForDecl env declName xs bodyInst
      let (cMinCtx, cCanon, cCleanPretty, _) ←
        canonicalAtomInfoWithStateMeta env ctxId alphaSt bodyInst bodyHead bodyPretty
      let cPid := mkNativePropId cMinCtx cCanon
      let cReqTCs ← extractExprReqTypeclasses xs bodyInst
      let tmpl := templateOpt.getD (inferClaimTemplate declName.toString bodyHead bodyPretty)
      return some {
        ruleId := ruleId
        leanDecl := declName.toString
        moduleName := moduleOf env declName
        contextId := ctxId
        claimTemplate := tmpl
        tier := tier
        reqTypeclasses := reqTCs
        structHypotheses := structHyps
        premises := prems
        sideConditions := sideConds
        conclPropId := cPid
        conclMinCtx := cMinCtx
        conclHead := bodyHead
        conclTargetHead := bodyTargetHead
        conclCanonicalAst := cCanon
        conclPretty := cCleanPretty
        conclReqTypeclasses := cReqTCs
        fullTypePretty := fullPretty
        axioms := axs
        usedLibDecls := usedLib
        tags := tags
      }

def claimTemplatesJson : Json :=
  Json.arr #[
    Json.mkObj [
      ("id", "risk_upper"),
      ("observable", "Setting.risk / Population.risk / Objective.Bounded01"),
      ("description", "Population or excess risk upper bounds and objective loss regularity")
    ],
    Json.mkObj [
      ("id", "approx_error"),
      ("observable", "approxError / alignment / RLCT / transformerStackLip"),
      ("description", "Expressivity, feature alignment, residual Lipschitz stability, and singular RLCT")
    ],
    Json.mkObj [
      ("id", "opt_error"),
      ("observable", "EmpiricalRisk / DescentPath / MuPScaling / Plateau"),
      ("description", "Gradient-flow convergence, µP feature-step scaling, and plateau optimization error")
    ],
    Json.mkObj [
      ("id", "gen_gap"),
      ("observable", "empRisk - risk / PACBayes.badEvent / occamEvent / rademacherAvg"),
      ("description", "Uniform deviation, PAC-Bayes, Occam, Rademacher, and covering-number generalization bounds")
    ],
    Json.mkObj [
      ("id", "identifiable"),
      ("observable", "Pillars.Identifiable / IsProbabilityMeasure s.law / IsMarkovKernel"),
      ("description", "Identifiability of data law, population, and task from the sampling distribution")
    ],
    Json.mkObj [
      ("id", "minimax_lower"),
      ("observable", "Pillars.minimaxExcess / InformationTheory.klDiv / MeasureTheory.tvDist"),
      ("description", "Minimax excess risk lower bounds and information-theoretic divergence inequalities")
    ],
    Json.mkObj [
      ("id", "bridge_testable"),
      ("observable", "Bridge.Accepts / locate_lipschitz / locate_groupLaw / Bridge.Sampling.soundness"),
      ("description", "Black-box query or two-sample property testers with proved sample/query complexity")
    ],
    Json.mkObj [
      ("id", "bridge_untestable"),
      ("observable", "Bridge.Limits.untestable_of_ae_eq / mixtureOfIID_undetectable"),
      ("description", "Information-theoretic impossibility / untestability boundaries under sample access")
    ],
    Json.mkObj [
      ("id", "bridge_near_transfer"),
      ("observable", "Bridge.Holds.near / Bridge.Sampling.risk_transfer"),
      ("description", "Quantitative risk and comparison transfer across task or IPM neighborhoods")
    ]
  ]

def mathlibInfoDecls : List (String × Name × List String) := [
  ("mathlib_klDiv_map_le", `InformationTheory.klDiv_map_le, ["mathlib", "kl-div", "dpi"]),
  ("mathlib_klDiv_comp_right_le", `InformationTheory.klDiv_comp_right_le, ["mathlib", "kl-div", "markov-dpi"]),
  ("mathlib_klDiv_trim_le", `InformationTheory.klDiv_trim_le, ["mathlib", "kl-div", "dpi"]),
  ("mathlib_klDiv_self", `InformationTheory.klDiv_self, ["mathlib", "kl-div"]),
  ("mathlib_klDiv_ne_top_iff", `InformationTheory.klDiv_ne_top_iff, ["mathlib", "kl-div"]),
  ("mathlib_klDiv_eq_zero_iff", `InformationTheory.klDiv_eq_zero_iff, ["mathlib", "kl-div", "gibbs"]),
  ("mathlib_tvDist_eq_rnDeriv", `MeasureTheory.tvDist_eq_integral_abs_rnDeriv_add_singularPart, ["mathlib", "total-variation"]),
  ("mathlib_tvDist_of_ac", `MeasureTheory.tvDist_eq_integral_abs_rnDeriv_of_ac, ["mathlib", "total-variation"]),
  ("mathlib_tvDist_mutuallySingular", `MeasureTheory.tvDist_of_mutuallySingular, ["mathlib", "total-variation"]),
  ("mathlib_tvDist_comm", `MeasureTheory.tvDist_comm, ["mathlib", "total-variation"]),
  ("mathlib_etvDist_triangle", `MeasureTheory.etvDist_triangle, ["mathlib", "total-variation"])
]

def autoScanPrefixes : List String := [
  "OpenTheory.Regions.",
  "OpenTheory.PACBayes.",
  "OpenTheory.FeatureStep.",
  "OpenTheory.FeatureLearningAdvantage.",
  "OpenTheory.DeepResidualScaling.",
  "OpenTheory.AttentionAblation.",
  "OpenTheory.AttentionLogitStability.",
  "OpenTheory.InContextRetrieval.",
  "OpenTheory.TransformerGeneralization.",
  "OpenTheory.TrainedRidge.",
  "OpenTheory.RidgeRisk.",
  "OpenTheory.ConvolutionalGeneralization.",
  "OpenTheory.JointPLConvergence.",
  "OpenTheory.MLPTrajectory.",
  "OpenTheory.MLPComparison.",
  "OpenTheory.MLPEndpoint.",
  "OpenTheory.MLPResidual.",
  "OpenTheory.MLPBatchBounds.",
  "OpenTheory.MLPBatchTrajectory.",
  "OpenTheory.MLPContractive.",
  "OpenTheory.LocalSharpnessDescent.",
  "OpenTheory.MLPLocalSharpness.",
  "OpenTheory.TangentStep.",
  "OpenTheory.PreconditionedDescent.",
  "OpenTheory.MultiStepSpectralBias.",
  "OpenTheory.MLPFixedDesign.",
  "OpenTheory.MLPRisk.",
  "OpenTheory.MLPBatchRisk.",
  "OpenTheory.TrajectoryGeneralization.",
  "OpenTheory.KernelRidge.",
  "OpenTheory.Covering.",
  "OpenTheory.BallCover.",
  "OpenTheory.FiniteLearning.",
  "OpenTheory.PredictionGap.",
  "OpenTheory.Assumptions.Canonical.",
  "OpenTheory.Grammar.Properties.",
  "OpenTheory.Singular.",
  "OpenTheory.Plateau.",
  "OpenTheory.Bridge.Lipschitz.",
  "OpenTheory.Bridge.Limits.",
  "OpenTheory.Bridge.Sampling.",
  "OpenTheory.Bridge.Invariance.",
  "OpenTheory.Bridge.Junta.",
  "OpenTheory.Bridge.Linearity.",
  "OpenTheory.Bridge.LinearityZMod.",
  "OpenTheory.Bridge.Demo.",
  "OpenTheory.Bridge.Generative.",
  "OpenTheory.Assumptions.Instances.RelabelledModularAddition.",
  "OpenTheory.Assumptions.Instances.FoldedModularAddition.",
  "OpenTheory.Generative.RelabelledModAdd",
  "OpenTheory.Generative.FoldedModAdd.",
  "OpenTheory.Generative.ModArith",
  "OpenTheory.Generative.Task2TightAndNoise.",
  "OpenTheory.Generative.CoupledStabilityAndRobustness.",
  "OpenTheory.Generative.ExpandedAssumptionsTheory.",
  "OpenTheory.Generative.SparseParityFeatureLearning.",
  "OpenTheory.Generative.ContinuousFeatureLearning.",
  "OpenTheory.Generative.MeasureStabilityTransfer.",
  "OpenTheory.Generative.SequenceArchSeparation.",
  "OpenTheory.Generative.ICLLinearAttentionGD.",
  "OpenTheory.Generative.DepthSeparationAndHierarchy.",
  "OpenTheory.Generative.GenerativeModelingTheory.",
  "OpenTheory.Specs.Generative.ModArithMaster.",
  "OpenTheory.Specs.Generative.ModArithExpandedMaster.",
  "OpenTheory.Specs.Generative.PredictiveTheoryMaster.",
  "OpenTheory.Assumptions.Objective.",
  "OpenTheory.Assumptions.Population.",
  "OpenTheory.Assumptions.Task.",
  "OpenTheory.Assumptions.Architecture.",
  "OpenTheory.Assumptions.Sampling.",
  "OpenTheory.Assumptions.Holds.",
  "OpenTheory.Assumptions.Setting.",
  "OpenTheory.Probability."
]

def runMeta {α : Type} (env : Environment) (x : MetaM α) : IO α := do
  let ctx : Core.Context := {
    fileName := "<SpecializeSig>",
    fileMap := default,
    maxHeartbeats := 400000 * 1000,
    options := ppOpts
  }
  let (r, _) ← (x.run' {} {}).toIO ctx { env }
  return r

unsafe def main (argv : List String) : IO UInt32 := do
  let outPath := argv.head?.getD "/tmp/native_catalog.json"
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `Specs.Generative.SeedTheory }] {} (loadExts := true)

  -- Build deduplicated extraction queue: curated `nativeSeedEntries` + Mathlib KL/TV + auto-scanned theorems
  let mut targets : Array (String × Name × String × Option String × String × List String) := #[]
  let mut seenDecls : Std.HashSet Name := {}

  for entry in nativeSeedEntries do
    let nm := entry.leanDeclName.toName
    unless seenDecls.contains nm do
      seenDecls := seenDecls.insert nm
      targets := targets.push (entry.id, nm, entry.contextId, some entry.template.toKey, entry.tier, entry.tags)

  for (rid, nm, tags) in mathlibInfoDecls do
    if (env.find? nm).isSome && !seenDecls.contains nm then
      seenDecls := seenDecls.insert nm
      targets := targets.push (rid, nm, "ctx_info_theory", some "minimax_lower", "tier2-substantive", tags)

  -- Complete uncapped scan across all declared OpenTheory core theorem namespaces (no arbitrary 8/180 cap)
  let mut byPrefix : Std.HashMap String (Array Name) := {}
  for (n, ci) in env.constants.map₁.toList do
    match ci with
    | .thmInfo _ =>
      if isPublicCleanDecl env n && !seenDecls.contains n then
        let s := n.toString
        if let some pref := autoScanPrefixes.find? (s.startsWith ·) then
          byPrefix := byPrefix.insert pref ((byPrefix.getD pref #[]).push n)
    | _ => pure ()
  for pref in autoScanPrefixes do
    let arr := (byPrefix.getD pref #[]).qsort (fun a b => a.toString < b.toString)
    for n in arr do
      unless seenDecls.contains n do
        seenDecls := seenDecls.insert n
        let rid := "auto_" ++ (n.toString.replace "." "_")
        targets := targets.push (rid, n, inferContextForDecl n.toString, none, "tier2-substantive", ["auto-scanned"])

  -- Audit axioms via Tarjan SCC (fatal on sorryAx or unauthorized axioms!)
  let mut tarjanSt : TarjanState := {}
  let mut auditedTargets : Array (String × Name × String × Option String × String × List String × List String × List String) := #[]
  for (rid, nm, ctxId, tmplOpt, tier, tags) in targets do
    let some cinfo := env.find? nm
      | throw (IO.userError s!"[FATAL] Curated declaration missing from compiled environment: {nm}")
    if cinfo.isUnsafe then
      throw (IO.userError s!"[FATAL] Unsafe declaration rejected: {nm}")
    if (Compiler.getImplementedBy? env nm).isSome then
      throw (IO.userError s!"[FATAL] @[implemented_by] declaration rejected: {nm}")
    if isExtern env nm then
      throw (IO.userError s!"[FATAL] @[extern] declaration rejected: {nm}")
    let (axsArr, st') := (getAxiomsTarjan env nm).run tarjanSt
    tarjanSt := st'
    for ax in axsArr do
      unless isAllowedAxiom ax do
        throw (IO.userError s!"[FATAL] Declaration {nm} uses unauthorized axiom: {ax}")
    let axList := (axsArr.toList.map toString).mergeSort (· ≤ ·)
    let libList := collectLibraryDecls env nm
    auditedTargets := auditedTargets.push (rid, nm, ctxId, tmplOpt, tier, tags, axList, libList)

  -- Run genuine isolated abstract LocalContext typeclass synthesis checks (`checkContextIsolation`)
  let isolationResults : List IsolationProbeResult ← runMeta env checkContextIsolation

  -- Run MetaM telescope extraction directly on Lean `Expr`
  let extracted : Array ExtractedRule ← runMeta env do
    let mut out : Array ExtractedRule := #[]
    for (rid, nm, ctxId, tmplOpt, tier, tags, axList, libList) in auditedTargets do
      if let some rule ← extractTheoremMeta env rid nm ctxId tmplOpt tier tags axList libList then
        out := out.push rule
    return out

  -- Deduplicate canonical native proposition registry and collect active typeclasses per context
  let mut propsMap : Std.HashMap String PropRecord := {}
  let mut ctxTypeclasses : Std.HashMap String (List String) := {}
  let addCtxTCs (m : Std.HashMap String (List String)) (cid : String) (tcs : List String) :
      Std.HashMap String (List String) := Id.run do
    let mut cur := m.getD cid []
    for tc in tcs do
      unless cur.contains tc do
        cur := cur ++ [tc]
    return m.insert cid cur

  for r in extracted do
    ctxTypeclasses := addCtxTCs ctxTypeclasses r.contextId r.reqTypeclasses.toList
    for p in r.premises do
      match propsMap.get? p.propId with
      | none =>
          propsMap := propsMap.insert p.propId {
            id := p.propId
            minCtx := p.minCtx
            headConst := p.headConst
            targetHead := p.targetHead
            canonicalAst := p.canonicalAst
            pretty := p.pretty
            leanProp := p.pretty
            reqTypeclasses := p.reqTypeclasses
            origin := "metam-extracted"
            tags := if p.isSideCondition then ["side-condition"] else ["assumption"]
          }
          ctxTypeclasses := addCtxTCs ctxTypeclasses p.minCtx p.reqTypeclasses
      | some existing =>
          -- Keep canonical reqTypeclasses intersected across occurrences if carrier names differ,
          -- or keep existing if non-empty intersection; always ensure minCtx covers them.
          let inter := existing.reqTypeclasses.filter fun tc => p.reqTypeclasses.contains tc
          let mergedTCs := if !inter.isEmpty || p.reqTypeclasses.isEmpty then inter else existing.reqTypeclasses
          propsMap := propsMap.insert p.propId { existing with reqTypeclasses := mergedTCs }
          ctxTypeclasses := addCtxTCs ctxTypeclasses existing.minCtx mergedTCs
    match propsMap.get? r.conclPropId with
    | none =>
        propsMap := propsMap.insert r.conclPropId {
          id := r.conclPropId
          minCtx := r.conclMinCtx
          headConst := r.conclHead
          targetHead := r.conclTargetHead
          canonicalAst := r.conclCanonicalAst
          pretty := r.conclPretty
          leanProp := r.conclPretty
          reqTypeclasses := r.conclReqTypeclasses
          origin := "metam-extracted"
          tags := [r.claimTemplate]
        }
        ctxTypeclasses := addCtxTCs ctxTypeclasses r.conclMinCtx r.conclReqTypeclasses
    | some existing =>
        let inter := existing.reqTypeclasses.filter fun tc => r.conclReqTypeclasses.contains tc
        let mergedTCs := if !inter.isEmpty || r.conclReqTypeclasses.isEmpty then inter else existing.reqTypeclasses
        propsMap := propsMap.insert r.conclPropId { existing with reqTypeclasses := mergedTCs }
        ctxTypeclasses := addCtxTCs ctxTypeclasses existing.minCtx mergedTCs

  let propsSorted := (propsMap.toList.map Prod.snd).mergeSort (fun a b => a.id ≤ b.id)

  let contextsJson : Array Json := (nativeContexts.map fun c =>
    let mergedStructs := (c.activeStructs ++ ctxTypeclasses.getD c.id []).eraseDups.mergeSort (· ≤ ·)
    Json.mkObj [
      ("id", c.id),
      ("signature_id", "sig_native_ml"),
      ("parent_ids", Json.arr (c.parentIds.map Json.str).toArray),
      ("active_structs", Json.arr (mergedStructs.map Json.str).toArray),
      ("description", c.description)
    ]).toArray

  let isolationChecksJson : Array Json := (isolationResults.map fun ir =>
    Json.mkObj [
      ("context_id", ir.contextId),
      ("synthesized", Json.arr (ir.synthesized.map Json.str).toArray),
      ("blocked", Json.arr (ir.blocked.map Json.str).toArray),
      ("def_eq_verified", ir.defEqVerified),
      ("passed", ir.passed)
    ]).toArray

  let propsJson : Array Json := (propsSorted.map fun p =>
    let tmplOpt := p.tags.head?
    Json.mkObj [
      ("id", p.id),
      ("min_signature_id", "sig_native_ml"),
      ("min_context_id", p.minCtx),
      ("head_const", p.headConst),
      ("target_head", p.targetHead),
      ("canonical_ast", p.canonicalAst),
      ("ast", Json.mkObj [
        ("kind", "native"),
        ("head", p.headConst),
        ("target_head", p.targetHead),
        ("template", match tmplOpt with | some t => Json.str t | none => Json.null),
        ("req_typeclasses", Json.arr (p.reqTypeclasses.map Json.str).toArray)
      ]),
      ("pretty", p.pretty),
      ("lean_prop", p.leanProp),
      ("origin", p.origin),
      ("tags", Json.arr (p.tags.map Json.str).toArray)
    ]).toArray

  let rulesJson : Array Json := extracted.map fun r =>
    let premIds := (r.premises.toList.map (·.propId)).eraseDups
    let sideCondPropIds := (r.premises.toList.filter (·.isSideCondition) |>.map (·.propId)).eraseDups
    Json.mkObj [
      ("rule_id", r.ruleId),
      ("lean_decl", r.leanDecl),
      ("module", r.moduleName),
      ("context_id", r.contextId),
      ("claim_template", r.claimTemplate),
      ("target_head", r.conclTargetHead),
      ("tier", r.tier),
      ("req_typeclasses", Json.arr (r.reqTypeclasses.map Json.str)),
      ("struct_hypotheses", Json.arr (r.structHypotheses.map Json.str)),
      ("premise_ids", Json.arr (premIds.map Json.str).toArray),
      ("premises", Json.arr (r.premises.map fun p => Json.mkObj [
        ("name", p.name),
        ("prop_id", p.propId),
        ("head_const", p.headConst),
        ("target_head", p.targetHead),
        ("canonical_ast", p.canonicalAst),
        ("pretty", p.pretty),
        ("req_typeclasses", Json.arr (p.reqTypeclasses.map Json.str).toArray),
        ("is_side_condition", p.isSideCondition),
        ("from_typeclass", p.fromTypeclass)
      ])),
      ("side_conditions", Json.arr (sideCondPropIds.map Json.str).toArray),
      ("side_condition_exprs", Json.arr (r.sideConditions.map Json.str)),
      ("conclusion_id", r.conclPropId),
      ("conclusion", Json.mkObj [
        ("prop_id", r.conclPropId),
        ("head_const", r.conclHead),
        ("target_head", r.conclTargetHead),
        ("canonical_ast", r.conclCanonicalAst),
        ("pretty", r.conclPretty),
        ("req_typeclasses", Json.arr (r.conclReqTypeclasses.map Json.str).toArray)
      ]),
      ("full_type_pretty", r.fullTypePretty),
      ("axioms", Json.arr (r.axioms.map Json.str).toArray),
      ("used_library_decls", Json.arr (r.usedLibDecls.map Json.str).toArray),
      ("meta_checked", true),
      ("tags", Json.arr (r.tags.map Json.str).toArray)
    ]

  let payload := Json.mkObj [
    ("schema_version", "1.0"),
    ("extractor", "tools/generative/SpecializeSig.lean"),
    ("signature_id", "sig_native_ml"),
    ("contexts", Json.arr contextsJson),
    ("isolation_checks", Json.arr isolationChecksJson),
    ("claim_templates", claimTemplatesJson),
    ("propositions", Json.arr propsJson),
    ("rules", Json.arr rulesJson)
  ]

  IO.FS.writeFile outPath (payload.pretty ++ "\n")
  IO.println s!"[EXTRACTED] Wrote {outPath}: {contextsJson.size} contexts, {isolationChecksJson.size} isolated LocalContext checks passed, 9 claim templates, {propsJson.size} native propositions, {rulesJson.size} MetaM-verified guarded rules."
  return 0

end SpecializeSig

unsafe def main (argv : List String) : IO UInt32 :=
  SpecializeSig.main argv
