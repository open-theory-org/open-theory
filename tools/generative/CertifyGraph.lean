import Lean
import Specs.Generative.SeedTheory

/-! # Zero-Python-TCB Lean Graph Certifier (`tools/generative/CertifyGraph.lean`)

Executes directly against compiled `.olean`s (`Specs.Generative.SeedTheory`):
1. Runs `enumForm` natively in Lean across the full Milestone 1 structural extension DAG
   (`ctxBare` .. `ctxFull`) to compute exact bounded space sizes `G_{k,b}`.
2. Audits `checkDeriv_sound`, `m1Rules_sound`, and every referenced direct Lean theorem
   (witnesses, inconsistencies, vacuity-blocks, polymorphic countermodels, isolation theorems,
   enumeration soundness theorems, and Bridge classification/transfer theorems) via memoized
   axiom traversal — failing fatally on any `sorryAx`, `unsafe`, or non-standard axiom.
3. Kernel-verifies EVERY reflective derivation via `env.addDeclCore` with `@Eq.refl Bool true`
   on `checkDeriv sig₀ ctxFull.activeStructs m1Rules ctxFull.freeTys hyps concl deriv = true`
   (zero `native_decide`, zero `@[implemented_by]`, zero Python in the TCB).
4. Kernel-verifies direct Lean theorem types via `env.addDeclCore` wrapper declarations against
   the exact AST-constructed `SequentValid` / `SequentDisproved` / `AssumptionsWitnessed` /
   `AssumptionsInconsistent` expressions.
5. Computes exact Moore-closure equivalence classes `Cl_R(A)`, all 3 minimality indicators,
   consistency propagation, and writes Lean-certified `atlas/graph.json` (`schema_version = "1.0"`).
-/

open Lean OpenTheory.Generative OpenTheory.Specs.Generative

namespace CertifyGraph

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

/-! ## 2. Memoized Axiom Audit & Pure Kernel `env.addDeclCore` Certification -/

def isAllowedAxiom (n : Name) : Bool :=
  n == ``Classical.choice || n == ``Quot.sound || n == ``propext

structure TarjanState where
  nextIdx : Nat := 0
  index : Std.HashMap Name Nat := {}
  lowlink : Std.HashMap Name Nat := {}
  stack : Array Name := #[]
  onStack : Std.HashSet Name := {}
  memo : Std.HashMap Name (Array Name) := {}

/-- Exact O(V + E) cycle-safe axiom collector via Tarjan's SCC algorithm. -/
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

/-- Collect mathematical library constants referenced by `declName` and up to 2 hops through
`OpenTheory.Generative.rule*` wrappers (so underlying Mathlib theorems like `LipschitzWith.comp`,
`Continuous.measurable`, and `MeasureTheory.measure_union_le` are surfaced cleanly). -/
def collectLibraryDecls (env : Environment) (roots : List Name) : List String := Id.run do
  let mut visited : Std.HashSet Name := {}
  let mut out : List String := []
  let mut queue : List (Name × Nat) := roots.map (·, 0)
  while !queue.isEmpty do
    match queue with
    | [] => break
    | (n, depth) :: rest =>
      queue := rest
      if visited.contains n then
        continue
      visited := visited.insert n
      if let some cinfo := env.find? n then
        for dep in cinfo.getUsedConstantsAsSet do
          let s := dep.toString
          let isLib :=
            s.startsWith "LipschitzWith." || s.startsWith "Continuous." ||
            s.startsWith "MeasureTheory." || s.startsWith "OpenTheory.Bridge." ||
            s.startsWith "OpenTheory.Generative.rule" || s.startsWith "OpenTheory.Generative.checkDeriv_sound" ||
            s.startsWith "OpenTheory.Generative.m1Rules_sound"
          if isLib && !out.contains s then
            out := s :: out
          if depth < 2 && s.startsWith "OpenTheory.Generative." && !visited.contains dep then
            queue := queue ++ [(dep, depth + 1)]
  return out.mergeSort (· ≤ ·)

def litNat (n : Nat) : Expr := .lit (.natVal n)

def mkListExpr (ty : Expr) (xs : List Expr) : Expr :=
  xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [Level.zero]) ty x acc)
    (mkApp (mkConst ``List.nil [Level.zero]) ty)

/-- Pure kernel proof term of `a < b` using `Nat.zero_lt_succ` / `Nat.succ_lt_succ`. -/
def encodeNatLt : Nat → Nat → Expr
  | 0, b + 1 => mkApp (mkConst ``Nat.zero_lt_succ) (litNat b)
  | a + 1, b + 1 => mkApp3 (mkConst ``Nat.succ_lt_succ) (litNat a) (litNat b) (encodeNatLt a b)
  | _, _ => mkConst ``Nat.zero_lt_one

def encodeFin (n : Nat) (i : Fin n) : Expr :=
  mkApp3 (mkConst ``Fin.mk) (litNat n) (litNat i.val) (encodeNatLt i.val n)

def encodeTy (n : Nat) : Ty n → Expr
  | .base i => mkApp2 (mkConst ``Ty.base) (litNat n) (encodeFin n i)
  | .prod a b => mkApp3 (mkConst ``Ty.prod) (litNat n) (encodeTy n a) (encodeTy n b)
  | .arrow a b => mkApp3 (mkConst ``Ty.arrow) (litNat n) (encodeTy n a) (encodeTy n b)
  | .set a => mkApp2 (mkConst ``Ty.set) (litNat n) (encodeTy n a)

def encodeNode (n : Nat) : RawNode n → Expr
  | .var idx => mkApp2 (mkConst ``RawNode.var) (litNat n) (litNat idx)
  | .op idx args => mkApp3 (mkConst ``RawNode.op) (litNat n) (litNat idx) (encodeNode n args)
  | .sep τ body => mkApp3 (mkConst ``RawNode.sep) (litNat n) (encodeTy n τ) (encodeNode n body)
  | .argNil => mkApp (mkConst ``RawNode.argNil) (litNat n)
  | .argCons h t => mkApp3 (mkConst ``RawNode.argCons) (litNat n) (encodeNode n h) (encodeNode n t)
  | .eq τ l r => mkApp4 (mkConst ``RawNode.eq) (litNat n) (encodeTy n τ) (encodeNode n l) (encodeNode n r)
  | .pred idx args => mkApp3 (mkConst ``RawNode.pred) (litNat n) (litNat idx) (encodeNode n args)
  | .top => mkApp (mkConst ``RawNode.top) (litNat n)
  | .bot => mkApp (mkConst ``RawNode.bot) (litNat n)
  | .not φ => mkApp2 (mkConst ``RawNode.not) (litNat n) (encodeNode n φ)
  | .and φ ψ => mkApp3 (mkConst ``RawNode.and) (litNat n) (encodeNode n φ) (encodeNode n ψ)
  | .or φ ψ => mkApp3 (mkConst ``RawNode.or) (litNat n) (encodeNode n φ) (encodeNode n ψ)
  | .imp φ ψ => mkApp3 (mkConst ``RawNode.imp) (litNat n) (encodeNode n φ) (encodeNode n ψ)
  | .iff φ ψ => mkApp3 (mkConst ``RawNode.iff) (litNat n) (encodeNode n φ) (encodeNode n ψ)
  | .all τ body => mkApp3 (mkConst ``RawNode.all) (litNat n) (encodeTy n τ) (encodeNode n body)
  | .ex τ body => mkApp3 (mkConst ``RawNode.ex) (litNat n) (encodeTy n τ) (encodeNode n body)

def encodeNodeList (n : Nat) (xs : List (RawNode n)) : Expr :=
  mkListExpr (mkApp (mkConst ``RawNode) (litNat n)) (xs.map (encodeNode n))

partial def encodeDeriv (n : Nat) : Deriv n → Expr
  | .hyp idx => mkApp2 (mkConst ``Deriv.hyp) (litNat n) (litNat idx)
  | .weaken d => mkApp2 (mkConst ``Deriv.weaken) (litNat n) (encodeDeriv n d)
  | .cut lem d1 d2 =>
      mkApp4 (mkConst ``Deriv.cut) (litNat n) (encodeNode n lem) (encodeDeriv n d1) (encodeDeriv n d2)
  | .topIntro => mkApp (mkConst ``Deriv.topIntro) (litNat n)
  | .botElim d => mkApp2 (mkConst ``Deriv.botElim) (litNat n) (encodeDeriv n d)
  | .notIntro d => mkApp2 (mkConst ``Deriv.notIntro) (litNat n) (encodeDeriv n d)
  | .notElim p d1 d2 =>
      mkApp4 (mkConst ``Deriv.notElim) (litNat n) (encodeNode n p) (encodeDeriv n d1) (encodeDeriv n d2)
  | .andIntro d1 d2 => mkApp3 (mkConst ``Deriv.andIntro) (litNat n) (encodeDeriv n d1) (encodeDeriv n d2)
  | .andElimL r d => mkApp3 (mkConst ``Deriv.andElimL) (litNat n) (encodeNode n r) (encodeDeriv n d)
  | .andElimR l d => mkApp3 (mkConst ``Deriv.andElimR) (litNat n) (encodeNode n l) (encodeDeriv n d)
  | .orIntroL d => mkApp2 (mkConst ``Deriv.orIntroL) (litNat n) (encodeDeriv n d)
  | .orIntroR d => mkApp2 (mkConst ``Deriv.orIntroR) (litNat n) (encodeDeriv n d)
  | .orElim l r d0 d1 d2 =>
      mkAppN (mkConst ``Deriv.orElim) #[litNat n, encodeNode n l, encodeNode n r,
        encodeDeriv n d0, encodeDeriv n d1, encodeDeriv n d2]
  | .impIntro d => mkApp2 (mkConst ``Deriv.impIntro) (litNat n) (encodeDeriv n d)
  | .impElim p d1 d2 =>
      mkApp4 (mkConst ``Deriv.impElim) (litNat n) (encodeNode n p) (encodeDeriv n d1) (encodeDeriv n d2)
  | .iffIntro d1 d2 => mkApp3 (mkConst ``Deriv.iffIntro) (litNat n) (encodeDeriv n d1) (encodeDeriv n d2)
  | .iffElimL p d1 d2 =>
      mkApp4 (mkConst ``Deriv.iffElimL) (litNat n) (encodeNode n p) (encodeDeriv n d1) (encodeDeriv n d2)
  | .iffElimR q d1 d2 =>
      mkApp4 (mkConst ``Deriv.iffElimR) (litNat n) (encodeNode n q) (encodeDeriv n d1) (encodeDeriv n d2)
  | .byContra d => mkApp2 (mkConst ``Deriv.byContra) (litNat n) (encodeDeriv n d)
  | .eqRefl => mkApp (mkConst ``Deriv.eqRefl) (litNat n)
  | .eqSymm d => mkApp2 (mkConst ``Deriv.eqSymm) (litNat n) (encodeDeriv n d)
  | .eqTrans m d1 d2 =>
      mkApp4 (mkConst ``Deriv.eqTrans) (litNat n) (encodeNode n m) (encodeDeriv n d1) (encodeDeriv n d2)
  | .allIntro d => mkApp2 (mkConst ``Deriv.allIntro) (litNat n) (encodeDeriv n d)
  | .allElim τ b t d =>
      mkAppN (mkConst ``Deriv.allElim) #[litNat n, encodeTy n τ, encodeNode n b, encodeNode n t, encodeDeriv n d]
  | .exIntro t d => mkApp3 (mkConst ``Deriv.exIntro) (litNat n) (encodeNode n t) (encodeDeriv n d)
  | .exElim τ b d1 d2 =>
      mkAppN (mkConst ``Deriv.exElim) #[litNat n, encodeTy n τ, encodeNode n b, encodeDeriv n d1, encodeDeriv n d2]
  | .allToEx d => mkApp2 (mkConst ``Deriv.allToEx) (litNat n) (encodeDeriv n d)
  | .ruleApp idx subs =>
      let subList := mkListExpr (mkApp (mkConst ``Deriv) (litNat n)) (subs.map (encodeDeriv n))
      mkApp3 (mkConst ``Deriv.ruleApp) (litNat n) (litNat idx) subList

structure CertState where
  tarjan : TarjanState := {}
  tag : Nat := 0

abbrev CertM := StateT CertState IO

/-- Audit `declName`: exists in compiled `.olean` environment, safe (`!isUnsafe`), no
`@[implemented_by]`/`@[extern]`, and depends strictly on `{propext, Classical.choice, Quot.sound}`
via O(V + E) cycle-safe Tarjan SCC axiom collection. -/
def auditDecl (env : Environment) (declName : Name) (extraLibRoots : List Name := []) :
    CertM (List String × List String) := do
  let some cinfo := env.find? declName
    | throw (IO.userError s!"[FATAL] Declaration not found in compiled environment: {declName}")
  if cinfo.isUnsafe then
    throw (IO.userError s!"[FATAL] Unsafe declaration rejected: {declName}")
  if (Compiler.getImplementedBy? env declName).isSome then
    throw (IO.userError s!"[FATAL] @[implemented_by] declaration rejected: {declName}")
  if isExtern env declName then
    throw (IO.userError s!"[FATAL] @[extern] declaration rejected: {declName}")
  let st ← get
  let (axs, tarjan') := (getAxiomsTarjan env declName).run st.tarjan
  set { st with tarjan := tarjan' }
  for ax in axs do
    unless isAllowedAxiom ax do
      throw (IO.userError s!"[FATAL] Declaration {declName} depends on unauthorized axiom: {ax}")
  let axList := (axs.toList.map toString).mergeSort (· ≤ ·)
  let usedList := collectLibraryDecls env (declName :: extraLibRoots)
  return (axList, usedList)

/-- Kernel-verify via `env.addDeclCore` that `declName` is a genuine `Prop`-valued theorem
(cannot be spoofed by a `def` or non-`Prop` value!). -/
def kernelVerifyIsTheorem (env : Environment) (declName : Name) : CertM Unit := do
  let some cinfo := env.find? declName
    | throw (IO.userError s!"[FATAL] Declaration not found: {declName}")
  match cinfo with
  | .thmInfo ti =>
      let st ← get
      let idx := st.tag
      set { st with tag := idx + 1 }
      let lvls := ti.levelParams.map Level.param
      let decl := Declaration.thmDecl
        { name := .mkSimple s!"cert_thm_{idx}", levelParams := ti.levelParams,
          type := ti.type, value := mkConst declName lvls }
      match env.addDeclCore 0 500000 decl none with
      | .ok _ => pure ()
      | .error _ =>
        throw (IO.userError s!"[FATAL] Kernel rejected theorem wrapper for {declName}!")
  | _ =>
      throw (IO.userError s!"[FATAL] Expected theorem (`Prop`) for certified entry, got non-theorem: {declName}")

/-- Submit `@Eq.refl Bool true` to the Lean 4 kernel checking `checkDeriv ... = true`. -/
def kernelVerifyReflective (env : Environment) (hyps : List (RawNode nSorts₀))
    (concl : RawNode nSorts₀) (deriv : Deriv nSorts₀) : CertM Unit := do
  let st ← get
  let idx := st.tag
  set { st with tag := idx + 1 }
  let activeExpr := mkApp2 (mkConst ``Ctx.activeStructs) (mkConst ``sig₀) (mkConst ``ctxFull)
  let envTysExpr := mkApp2 (mkConst ``Ctx.freeTys) (mkConst ``sig₀) (mkConst ``ctxFull)
  let chkApp := mkAppN (mkConst ``checkDeriv) #[
    mkConst ``sig₀, activeExpr, mkConst ``m1Rules, envTysExpr,
    encodeNodeList nSorts₀ hyps, encodeNode nSorts₀ concl, encodeDeriv nSorts₀ deriv
  ]
  let prop := mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Bool) chkApp (mkConst ``Bool.true)
  let val := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  let decl := Declaration.thmDecl
    { name := .mkSimple s!"cert_reflective_{idx}", levelParams := [], type := prop, value := val }
  match env.addDeclCore 0 500000 decl none with
  | .ok _ => pure ()
  | .error _ =>
    throw (IO.userError s!"[FATAL] Kernel rejected reflective derivation #{idx}!")

/-- Submit a typed wrapper `declName : expectedType` directly to the Lean 4 kernel (`addDeclCore`). -/
def kernelVerifyDirectType (env : Environment) (declName : Name) (expectedType : Expr) : CertM Unit := do
  let st ← get
  let idx := st.tag
  set { st with tag := idx + 1 }
  let decl := Declaration.thmDecl
    { name := .mkSimple s!"cert_direct_{idx}", levelParams := [], type := expectedType,
      value := mkConst declName [] }
  match env.addDeclCore 0 500000 decl none with
  | .ok _ => pure ()
  | .error _ =>
    throw (IO.userError s!"[FATAL] Kernel type mismatch on direct declaration {declName}!")

def mkNotExpr (e : Expr) : Expr :=
  mkApp (mkConst ``Not) e

def mkSequentJudgmentExpr (headConst : Name) (hyps : List (RawNode nSorts₀))
    (concl : RawNode nSorts₀) : Expr :=
  let activeExpr := mkApp2 (mkConst ``Ctx.activeStructs) (mkConst ``sig₀) (mkConst ``ctxFull)
  let envTysExpr := mkApp2 (mkConst ``Ctx.freeTys) (mkConst ``sig₀) (mkConst ``ctxFull)
  mkAppN (mkConst headConst [Level.zero]) #[
    mkConst ``sig₀, activeExpr, mkConst ``fullModelFamily, envTysExpr,
    encodeNodeList nSorts₀ hyps, encodeNode nSorts₀ concl
  ]

def mkAssumptionsJudgmentExpr (headConst : Name) (hyps : List (RawNode nSorts₀)) : Expr :=
  let activeExpr := mkApp2 (mkConst ``Ctx.activeStructs) (mkConst ``sig₀) (mkConst ``ctxFull)
  let envTysExpr := mkApp2 (mkConst ``Ctx.freeTys) (mkConst ``sig₀) (mkConst ``ctxFull)
  mkAppN (mkConst headConst [Level.zero]) #[
    mkConst ``sig₀, activeExpr, mkConst ``fullModelFamily, envTysExpr,
    encodeNodeList nSorts₀ hyps
  ]

/-! ## 3. Canonical AST Serialization, Pretty-Printing & Minimal Introducing Context -/

def tyToStr (sig : Sig) : Ty sig.nSorts → String
  | .base i => sig.baseSorts[i.val]?.getD s!"S{i.val}"
  | .prod a b => s!"({tyToStr sig a} × {tyToStr sig b})"
  | .arrow a b => s!"({tyToStr sig a} → {tyToStr sig b})"
  | .set a => s!"Set({tyToStr sig a})"

def structKindStr : StructKind → String
  | .nonempty => "Nonempty"
  | .topological => "TopologicalSpace"
  | .metric => "PseudoEMetricSpace"
  | .measurable => "MeasurableSpace"
  | .borel => "BorelSpace"
  | .measurableSingleton => "MeasurableSingletonClass"
  | .probSpace => "IsProbabilityMeasure"
  | .costModel => "SubadditiveCost"
  | .group => "Group"
  | .normed => "NormedSpace"
  | .paramScaling => "ParamScaling"
  | .initLaw => "InitLaw"
  | .evalMetric => "EvalMetric"
  | .flowDynamics => "FlowDynamics"
  | .singular => "SingularModel"
  | .whiteBoxRep => "WhiteBoxRep"
  | .oracleClass => "OracleClass"

def structDeclStr (sig : Sig) (sd : StructDecl sig.nSorts) : String :=
  let args := ", ".intercalate (sd.targetSorts.map (tyToStr sig))
  s!"{structKindStr sd.kind}[{args}]"

def canonicalTyStr : Ty nSorts₀ → String
  | .base i => s!"B{i.val}"
  | .prod a b => s!"P({canonicalTyStr a},{canonicalTyStr b})"
  | .arrow a b => s!"A({canonicalTyStr a},{canonicalTyStr b})"
  | .set a => s!"S({canonicalTyStr a})"

def canonicalAstStr : RawNode nSorts₀ → String
  | .var i => s!"V({i})"
  | .op i a => s!"O({i},{canonicalAstStr a})"
  | .sep τ b => s!"Sep({canonicalTyStr τ},{canonicalAstStr b})"
  | .argNil => "Nil"
  | .argCons h t => s!"C({canonicalAstStr h},{canonicalAstStr t})"
  | .eq τ l r => s!"Eq({canonicalTyStr τ},{canonicalAstStr l},{canonicalAstStr r})"
  | .pred i a => s!"Pr({i},{canonicalAstStr a})"
  | .top => "Top"
  | .bot => "Bot"
  | .not p => s!"Not({canonicalAstStr p})"
  | .and p q => s!"And({canonicalAstStr p},{canonicalAstStr q})"
  | .or p q => s!"Or({canonicalAstStr p},{canonicalAstStr q})"
  | .imp p q => s!"Imp({canonicalAstStr p},{canonicalAstStr q})"
  | .iff p q => s!"Iff({canonicalAstStr p},{canonicalAstStr q})"
  | .all τ b => s!"All({canonicalTyStr τ},{canonicalAstStr b})"
  | .ex τ b => s!"Ex({canonicalTyStr τ},{canonicalAstStr b})"

partial def collectArgNodes : RawNode nSorts₀ → List (RawNode nSorts₀)
  | .argNil => []
  | .argCons h t => h :: collectArgNodes t
  | x => [x]

partial def prettyNode (varNames : List String) : RawNode nSorts₀ → String
  | .var i => varNames[i]?.getD s!"v{i}"
  | .op i args =>
      let nm := (sig₀.ops[i]?.map (·.id)).getD s!"op{i}"
      let ps := ", ".intercalate ((collectArgNodes args).map (prettyNode varNames))
      s!"{nm}({ps})"
  | .sep τ body =>
      let v := s!"x{varNames.length}"
      s!"\{{v} : {tyToStr sig₀ τ} | {prettyNode (v :: varNames) body}}"
  | .argNil => ""
  | .argCons h t =>
      let hs := prettyNode varNames h
      let ts := prettyNode varNames t
      if ts.isEmpty then hs else s!"{hs}, {ts}"
  | .eq _ l r => s!"({prettyNode varNames l} = {prettyNode varNames r})"
  | .pred i args =>
      let nm := (sig₀.preds[i]?.map (·.id)).getD s!"P{i}"
      let ps := ", ".intercalate ((collectArgNodes args).map (prettyNode varNames))
      s!"{nm}({ps})"
  | .top => "⊤"
  | .bot => "⊥"
  | .not p => s!"¬({prettyNode varNames p})"
  | .and p q => s!"({prettyNode varNames p} ∧ {prettyNode varNames q})"
  | .or p q => s!"({prettyNode varNames p} ∨ {prettyNode varNames q})"
  | .imp p q => s!"({prettyNode varNames p} → {prettyNode varNames q})"
  | .iff p q => s!"({prettyNode varNames p} ↔ {prettyNode varNames q})"
  | .all τ body =>
      let v := s!"x{varNames.length}"
      s!"(∀ {v} : {tyToStr sig₀ τ}, {prettyNode (v :: varNames) body})"
  | .ex τ body =>
      let v := s!"x{varNames.length}"
      s!"(∃ {v} : {tyToStr sig₀ τ}, {prettyNode (v :: varNames) body})"

partial def astToJson : RawNode nSorts₀ → Json
  | .var i => Json.mkObj [("kind", "var"), ("idx", i)]
  | .op i args =>
      let nm := (sig₀.ops[i]?.map (·.id)).getD s!"op{i}"
      Json.mkObj [("kind", "op"), ("op_idx", i), ("op_name", nm),
        ("args", Json.arr ((collectArgNodes args).map astToJson).toArray)]
  | .sep τ body => Json.mkObj [("kind", "sep"), ("ty", tyToStr sig₀ τ), ("body", astToJson body)]
  | .argNil => Json.mkObj [("kind", "argNil")]
  | .argCons h t => Json.mkObj [("kind", "argCons"), ("head", astToJson h), ("tail", astToJson t)]
  | .eq τ l r => Json.mkObj [("kind", "eq"), ("ty", tyToStr sig₀ τ), ("lhs", astToJson l), ("rhs", astToJson r)]
  | .pred i args =>
      let nm := (sig₀.preds[i]?.map (·.id)).getD s!"P{i}"
      Json.mkObj [("kind", "pred"), ("pred_idx", i), ("pred_name", nm),
        ("args", Json.arr ((collectArgNodes args).map astToJson).toArray)]
  | .top => Json.mkObj [("kind", "top")]
  | .bot => Json.mkObj [("kind", "bot")]
  | .not p => Json.mkObj [("kind", "not"), ("arg", astToJson p)]
  | .and p q => Json.mkObj [("kind", "and"), ("lhs", astToJson p), ("rhs", astToJson q)]
  | .or p q => Json.mkObj [("kind", "or"), ("lhs", astToJson p), ("rhs", astToJson q)]
  | .imp p q => Json.mkObj [("kind", "imp"), ("lhs", astToJson p), ("rhs", astToJson q)]
  | .iff p q => Json.mkObj [("kind", "iff"), ("lhs", astToJson p), ("rhs", astToJson q)]
  | .all τ b => Json.mkObj [("kind", "all"), ("ty", tyToStr sig₀ τ), ("body", astToJson b)]
  | .ex τ b => Json.mkObj [("kind", "ex"), ("ty", tyToStr sig₀ τ), ("body", astToJson b)]

/-- Find the minimal introducing context in `m1Contexts` where `φ` is well-formed. -/
def minIntroducingCtx (φ : RawNode nSorts₀) : Ctx sig₀ :=
  let admissible := m1Contexts.filter fun c => checkForm sig₀ c.activeStructs c.freeTys φ
  let minimal := admissible.filter fun c =>
    !admissible.any fun c' =>
      c'.id != c.id && c'.activeStructs.all fun s => c.activeStructs.contains s
  match minimal.mergeSort (fun a b => a.id ≤ b.id) with
  | c :: _ => c
  | [] => ctxFull

def canonicalPropId (φ : RawNode nSorts₀) : String :=
  let mc := minIntroducingCtx φ
  s!"prop:sig0:{mc.id}:{sha256Hex (canonicalAstStr φ)}"

/-- Strict structural descendants of `mc` in `m1Contexts` for formal transport links (`ML-10`). -/
def transportLinksFor (mc : Ctx sig₀) : List Json :=
  (m1Contexts.filter fun c =>
    c.id != mc.id && mc.activeStructs.all fun s => c.activeStructs.contains s).map fun c =>
    Json.mkObj [("target_ctx_id", c.id), ("morphism", "weaken")]

/-! ## 4. Horn Closure & Minimality Computation -/

def hornClosure (rules : List (List String × String)) (seed : List String) : List String := Id.run do
  let mut cur : List String := seed.eraseDups
  let mut changed := true
  while changed do
    changed := false
    for (prems, concl) in rules do
      if prems.all (cur.contains ·) && !cur.contains concl then
        cur := concl :: cur
        changed := true
  return cur.mergeSort (· ≤ ·)

def closureClassId (ctxId : String) (closure : List String) : String :=
  let key := ctxId ++ "|" ++ ",".intercalate closure
  s!"cls:{ctxId}:{(sha256Hex key).take 16}"

def assumptionSetId (ctxId : String) (prems : List String) : String :=
  let sorted := prems.eraseDups.mergeSort (· ≤ ·)
  let key := ctxId ++ "|" ++ ",".intercalate sorted
  s!"aset:{ctxId}:{(sha256Hex key).take 16}"

/-! ## 5. Main Certifier Entry Point -/

/-- Canonical serialized `Deriv` certificate string (`deriv_cert`, `SPEC.md §5.1.5`). -/
partial def canonicalDerivStr : Deriv nSorts₀ → String
  | .hyp idx => s!"hyp({idx})"
  | .weaken d => s!"weaken({canonicalDerivStr d})"
  | .cut lem d1 d2 => s!"cut({canonicalAstStr lem},{canonicalDerivStr d1},{canonicalDerivStr d2})"
  | .topIntro => "topIntro"
  | .botElim d => s!"botElim({canonicalDerivStr d})"
  | .notIntro d => s!"notIntro({canonicalDerivStr d})"
  | .notElim p d1 d2 => s!"notElim({canonicalAstStr p},{canonicalDerivStr d1},{canonicalDerivStr d2})"
  | .andIntro d1 d2 => s!"andIntro({canonicalDerivStr d1},{canonicalDerivStr d2})"
  | .andElimL r d => s!"andElimL({canonicalAstStr r},{canonicalDerivStr d})"
  | .andElimR l d => s!"andElimR({canonicalAstStr l},{canonicalDerivStr d})"
  | .orIntroL d => s!"orIntroL({canonicalDerivStr d})"
  | .orIntroR d => s!"orIntroR({canonicalDerivStr d})"
  | .orElim l r d0 d1 d2 =>
      s!"orElim({canonicalAstStr l},{canonicalAstStr r},{canonicalDerivStr d0},{canonicalDerivStr d1},{canonicalDerivStr d2})"
  | .impIntro d => s!"impIntro({canonicalDerivStr d})"
  | .impElim p d1 d2 => s!"impElim({canonicalAstStr p},{canonicalDerivStr d1},{canonicalDerivStr d2})"
  | .iffIntro d1 d2 => s!"iffIntro({canonicalDerivStr d1},{canonicalDerivStr d2})"
  | .iffElimL p d1 d2 => s!"iffElimL({canonicalAstStr p},{canonicalDerivStr d1},{canonicalDerivStr d2})"
  | .iffElimR q d1 d2 => s!"iffElimR({canonicalAstStr q},{canonicalDerivStr d1},{canonicalDerivStr d2})"
  | .byContra d => s!"byContra({canonicalDerivStr d})"
  | .eqRefl => "eqRefl"
  | .eqSymm d => s!"eqSymm({canonicalDerivStr d})"
  | .eqTrans m d1 d2 => s!"eqTrans({canonicalAstStr m},{canonicalDerivStr d1},{canonicalDerivStr d2})"
  | .allIntro d => s!"allIntro({canonicalDerivStr d})"
  | .allElim τ b t d => s!"allElim({canonicalTyStr τ},{canonicalAstStr b},{canonicalAstStr t},{canonicalDerivStr d})"
  | .exIntro t d => s!"exIntro({canonicalAstStr t},{canonicalDerivStr d})"
  | .exElim τ b d1 d2 => s!"exElim({canonicalTyStr τ},{canonicalAstStr b},{canonicalDerivStr d1},{canonicalDerivStr d2})"
  | .allToEx d => s!"allToEx({canonicalDerivStr d})"
  | .ruleApp idx subs =>
      let ss := ",".intercalate (subs.map canonicalDerivStr)
      s!"ruleApp({idx},[{ss}])"

/-- Collect exact rule-level `req_structs` used by a derivation (never over-stamping `ctxFull`!). -/
partial def derivReqStructs : Deriv nSorts₀ → List (StructDecl nSorts₀)
  | .ruleApp idx subs =>
      let own := (m1Rules[idx]?.map (·.reqStructs)).getD []
      let sub := subs.flatMap derivReqStructs
      (own ++ sub).eraseDups
  | .weaken d | .botElim d | .notIntro d | .andElimL _ d | .andElimR _ d
  | .orIntroL d | .orIntroR d | .impIntro d | .byContra d | .eqSymm d
  | .allIntro d | .allElim _ _ _ d | .exIntro _ d | .allToEx d => derivReqStructs d
  | .cut _ d1 d2 | .notElim _ d1 d2 | .andIntro d1 d2 | .impElim _ d1 d2
  | .iffIntro d1 d2 | .iffElimL _ d1 d2 | .iffElimR _ d1 d2 | .eqTrans _ d1 d2
  | .exElim _ _ d1 d2 => (derivReqStructs d1 ++ derivReqStructs d2).eraseDups
  | .orElim _ _ d0 d1 d2 => (derivReqStructs d0 ++ derivReqStructs d1 ++ derivReqStructs d2).eraseDups
  | .hyp _ | .topIntro | .eqRefl => []

/-- Map `ruleApp` indices in `deriv` to their Mathlib-backed `rule*_sound` Lean theorem names. -/
partial def derivRuleSoundDecls : Deriv nSorts₀ → List Name
  | .ruleApp idx subs =>
      let own : List Name :=
        match idx with
        | 0 => [``OpenTheory.Generative.ruleLipComp_sound]
        | 1 => [``OpenTheory.Generative.ruleLipContF_sound]
        | 2 => [``OpenTheory.Generative.ruleLipContGF_sound]
        | 3 => [``OpenTheory.Generative.ruleContComp_sound]
        | 4 => [``OpenTheory.Generative.ruleContMeasF_sound]
        | 5 => [``OpenTheory.Generative.ruleContMeasGF_sound]
        | 6 => [``OpenTheory.Generative.ruleProbUnion_sound]
        | 7 => [``OpenTheory.Generative.ruleCostComp_sound]
        | _ => []
      (own ++ subs.flatMap derivRuleSoundDecls).eraseDups
  | .weaken d | .botElim d | .notIntro d | .andElimL _ d | .andElimR _ d
  | .orIntroL d | .orIntroR d | .impIntro d | .byContra d | .eqSymm d
  | .allIntro d | .allElim _ _ _ d | .exIntro _ d | .allToEx d => derivRuleSoundDecls d
  | .cut _ d1 d2 | .notElim _ d1 d2 | .andIntro d1 d2 | .impElim _ d1 d2
  | .iffIntro d1 d2 | .iffElimL _ d1 d2 | .iffElimR _ d1 d2 | .eqTrans _ d1 d2
  | .exElim _ _ d1 d2 => (derivRuleSoundDecls d1 ++ derivRuleSoundDecls d2).eraseDups
  | .orElim _ _ d0 d1 d2 => (derivRuleSoundDecls d0 ++ derivRuleSoundDecls d1 ++ derivRuleSoundDecls d2).eraseDups
  | .hyp _ | .topIntro | .eqRefl => []

/-- Canonical Lean denotation expression string for `propositions[].lean_prop` (`SPEC.md §5.1.3`). -/
def leanPropStr (φ : RawNode nSorts₀) : String :=
  s!"OpenTheory.Generative.denoteFormOrFalse (OpenTheory.Generative.fullInterp c) " ++
  s!"OpenTheory.Generative.ctxFull.activeStructs OpenTheory.Generative.ctxFull.freeTys ({canonicalAstStr φ}) ρ"

structure SeqSpec where
  id : String
  prems : List (RawNode nSorts₀)
  concl : RawNode nSorts₀
  status : String
  tier : String
  ruleId : String
  proofKind : Option String := none
  deriv : Option (Deriv nSorts₀) := none
  directDecl : Option Name := none
  nonVacuousDecl : Option Name := none
  vacuousBlockDecl : Option Name := none
  inconsistentDecl : Option Name := none
  counterDecl : Option Name := none
  counterSummary : Option String := none
  usedSeqIds : List String := []
  tags : List String := []
  searchBudget : Option Json := none

def main (argv : List String) : IO UInt32 := do
  let outPath := argv.head?.getD "atlas/graph.json"
  let env ← importModules #[{ module := `Specs.Generative.SeedTheory }] {}

  let runAction : CertM Json := do
    -- 1. Audit AND kernel-verify core soundness theorems first (hard prerequisite for reflective proofs!)
    let (sigWfAx, _) ← auditDecl env ``OpenTheory.Generative.sig₀_wf
    kernelVerifyIsTheorem env ``OpenTheory.Generative.sig₀_wf
    let (chkSoundAx, _) ← auditDecl env ``OpenTheory.Generative.checkDeriv_sound
    kernelVerifyIsTheorem env ``OpenTheory.Generative.checkDeriv_sound
    let (m1RulesAx, _) ← auditDecl env ``OpenTheory.Generative.m1Rules_sound
    kernelVerifyIsTheorem env ``OpenTheory.Generative.m1Rules_sound
    let reflAxioms := (chkSoundAx ++ m1RulesAx).eraseDups.mergeSort (· ≤ ·)

    -- 2. Audit & kernel-verify enumeration, soundness, and isolation foundational theorems
    let enumDeclList : List (String × Name) := [
      ("enumNodeExact_mem_iff", ``OpenTheory.Generative.enumNodeExact_mem_iff),
      ("enumNodeExact_nodup", ``OpenTheory.Generative.enumNodeExact_nodup),
      ("enumForm_mem_iff", ``OpenTheory.Generative.enumForm_mem_iff),
      ("enumForm_nodup", ``OpenTheory.Generative.enumForm_nodup),
      ("enumForm_prefix_mono", ``OpenTheory.Generative.enumForm_prefix_mono),
      ("enumForm_extend_sub", ``OpenTheory.Generative.enumForm_extend_sub),
      ("enumNode_lift_subsig", ``OpenTheory.Generative.enumNode_lift_subsig),
      ("denote_sound", ``OpenTheory.Generative.denote_sound),
      ("checkDeriv_sound", ``OpenTheory.Generative.checkDeriv_sound),
      ("m1Rules_sound", ``OpenTheory.Generative.m1Rules_sound),
      ("m1CorePropositions_all_wf", ``OpenTheory.Specs.Generative.m1CorePropositions_all_wf),
      ("not_nonVacuous_vacuousImp_neg", ``OpenTheory.Generative.not_nonVacuous_vacuousImp_neg)
    ]
    let mut enumTheoremsJson : List Json := []
    for (label, dn) in enumDeclList do
      let (axs, _) ← auditDecl env dn
      kernelVerifyIsTheorem env dn
      enumTheoremsJson := enumTheoremsJson ++ [Json.mkObj [
        ("id", label), ("lean_decl", dn.toString),
        ("axioms", Json.arr (axs.map Json.str).toArray),
        ("certified_by_lean", true)
      ]]

    let isoDeclList : List (String × String × Name) := [
      ("bare_no_continuous", "syntactic", ``OpenTheory.Generative.bare_no_continuous),
      ("bare_no_lipschitz", "syntactic", ``OpenTheory.Generative.bare_no_lipschitz),
      ("bare_no_measurable", "syntactic", ``OpenTheory.Generative.bare_no_measurable),
      ("bare_no_prob", "syntactic", ``OpenTheory.Generative.bare_no_prob),
      ("bare_no_cost", "syntactic", ``OpenTheory.Generative.bare_no_cost),
      ("metric_no_measurable", "syntactic", ``OpenTheory.Generative.metric_no_measurable),
      ("prob_no_lipschitz", "syntactic", ``OpenTheory.Generative.prob_no_lipschitz),
      ("borelProb_no_cost", "syntactic", ``OpenTheory.Generative.borelProb_no_cost),
      ("bare_bijection_invariance", "semantic-bijection-invariance", ``OpenTheory.Generative.bare_bijection_invariance),
      ("continuous_not_definable_in_bare", "semantic-bijection-invariance", ``OpenTheory.Generative.continuous_not_definable_in_bare)
    ]
    let mut isoTheoremsJson : List Json := []
    for (label, kind, dn) in isoDeclList do
      let (axs, _) ← auditDecl env dn
      kernelVerifyIsTheorem env dn
      isoTheoremsJson := isoTheoremsJson ++ [Json.mkObj [
        ("id", label), ("kind", kind), ("lean_decl", dn.toString),
        ("axioms", Json.arr (axs.map Json.str).toArray),
        ("certified_by_lean", true)
      ]]

    -- 3. Execute exact Lean `enumForm` on all 8 DAG contexts!
    let ctxDeltaJson (ctxId : String) : Json :=
      let mkDelta (req added : List (StructDecl sig₀.nSorts)) : Json :=
        Json.mkObj [
          ("req_structs", Json.arr (req.map (fun s => Json.str (structDeclStr sig₀ s))).toArray),
          ("added_vars", Json.arr #[]),
          ("added_structs", Json.arr (added.map (fun s => Json.str (structDeclStr sig₀ s))).toArray)
        ]
      match ctxId with
      | "ctx_bare" => mkDelta [] []
      | "ctx_top" => mkDelta extTop.reqStructs extTop.addedStructs
      | "ctx_metric" => mkDelta extMetric.reqStructs extMetric.addedStructs
      | "ctx_meas" => mkDelta extMeas.reqStructs extMeas.addedStructs
      | "ctx_prob" => mkDelta extProb.reqStructs extProb.addedStructs
      | "ctx_cost" => mkDelta extCost.reqStructs extCost.addedStructs
      | "ctx_borel_prob" => mkDelta [] [stBorelX, stBorelY, stBorelZ]
      | _ => mkDelta [] []

    let mut contextsJson : List Json := []
    for ctx in m1Contexts do
      let c30 := (enumForm sig₀ ctx 3 0).length
      let c40 := (enumForm sig₀ ctx 4 0).length
      let c21 := (enumForm sig₀ ctx 2 1).length
      let modelDeclJson : Json :=
        if ctx.id == "ctx_bare" then Json.str "OpenTheory.Generative.bareModelFamily"
        else if ctx.id == "ctx_full" then Json.str "OpenTheory.Generative.fullModelFamily"
        else Json.null
      contextsJson := contextsJson ++ [Json.mkObj [
        ("id", ctx.id),
        ("signature_id", "sig0"),
        ("parent_ids", Json.arr (ctx.parentIds.map Json.str).toArray),
        ("extension_delta", ctxDeltaJson ctx.id),
        ("semantics_mode", "polymorphic"),
        ("free_vars", Json.arr (ctx.freeVars.map fun (nm, ty) =>
          Json.mkObj [("name", nm), ("ty", tyToStr sig₀ ty)]).toArray),
        ("active_structs", Json.arr (ctx.activeStructs.map (fun s => Json.str (structDeclStr sig₀ s))).toArray),
        ("lean_ctx_models_decl", modelDeclJson),
        ("enum_counts", Json.mkObj [("k3_b0", c30), ("k4_b0", c40), ("k2_b1", c21)])
      ]]

    -- 4. Build unified proposition pool (exact `G_{4,0}` on `ctxFull` + core Milestone 1 + compound formulas)
    let enumPool : List (RawNode nSorts₀) := enumForm sig₀ ctxFull 4 0
    let formAndContra : RawNode nSorts₀ := .and formLipF (.not formLipF)
    let formVacImp : RawNode nSorts₀ := .imp formAndContra formContGF
    let extraProps : List (RawNode nSorts₀) := [
      formContF, formContG, formContGF, formLipF, formLipG, formLipGF,
      formMeasF, formMeasGF, formProbE1, formProbE2, formProbUnion,
      formCostF, formCostG, formCostGF,
      .bot, .not formLipF, formAndContra, formVacImp
    ]
    let mut allNodes : List (RawNode nSorts₀) := []
    for φ in enumPool ++ extraProps do
      unless allNodes.contains φ do
        allNodes := allNodes ++ [φ]

    let varNames := ctxFull.freeVars.map Prod.fst
    let mut propsJson : List Json := []
    for φ in allNodes do
      let mc := minIntroducingCtx φ
      let canon := canonicalAstStr φ
      let pid := canonicalPropId φ
      let inEnum40 := enumPool.contains φ
      -- Optional non-constraining descriptive tags on a few core propositions (tested by tag-stripping invariance!)
      let optTags : List String :=
        if φ == formLipF || φ == formLipG || φ == formLipGF then ["metric", "T1"]
        else if φ == formContF || φ == formContG || φ == formContGF then ["topology", "T1"]
        else if φ == formMeasF || φ == formMeasGF then ["measure", "borel"]
        else if φ == formProbE1 || φ == formProbE2 || φ == formProbUnion then ["probability", "T2"]
        else if φ == formCostF || φ == formCostG || φ == formCostGF then ["cost", "T4"]
        else []
      propsJson := propsJson ++ [Json.mkObj [
        ("id", pid),
        ("min_signature_id", "sig0"),
        ("min_context_id", mc.id),
        ("canonical_ast", canon),
        ("ast", astToJson φ),
        ("size", nodeSize sig₀ φ),
        ("bool_depth", boolDepth φ),
        ("pretty", prettyNode varNames φ),
        ("lean_prop", leanPropStr φ),
        ("origin", if inEnum40 then "enumerated" else "manual-formal"),
        ("min_budget_k", nodeSize sig₀ φ),
        ("transport_links", Json.arr (transportLinksFor mc).toArray),
        ("tags", Json.arr (optTags.map Json.str).toArray)
      ]]

    -- 5. Define & Kernel-Certify all Milestone 1 Sequents!
    let m1SeqSpecs : List SeqSpec := [
      { id := "seq_lip_comp", prems := [formLipF, formLipG], concl := formLipGF,
        status := "proved-nonvacuous", tier := "tier2-substantive", ruleId := "ruleLipComp",
        proofKind := some "reflective-deriv", deriv := some derivLipComp,
        directDecl := some ``OpenTheory.Generative.valid_lipComp,
        nonVacuousDecl := some ``OpenTheory.Generative.nonVacuous_lipComp,
        tags := ["metric", "composition", "T1"] },
      { id := "seq_lip_cont_f", prems := [formLipF], concl := formContF,
        status := "proved-nonvacuous", tier := "tier2-substantive", ruleId := "ruleLipContF",
        proofKind := some "reflective-deriv", deriv := some derivLipContF,
        directDecl := some ``OpenTheory.Generative.valid_lipContF,
        nonVacuousDecl := some ``OpenTheory.Generative.nonVacuous_lipContF,
        tags := ["metric", "topology", "T1"] },
      { id := "seq_lip_cont_gf", prems := [formLipGF], concl := formContGF,
        status := "proved-nonvacuous", tier := "tier2-substantive", ruleId := "ruleLipContGF",
        proofKind := some "reflective-deriv", deriv := some derivLipContGF,
        directDecl := some ``OpenTheory.Generative.valid_lipContGF,
        nonVacuousDecl := some ``OpenTheory.Generative.nonVacuous_lipContGF,
        tags := ["metric", "topology", "shared-prop"] },
      { id := "seq_cont_comp", prems := [formContF, formContG], concl := formContGF,
        status := "proved-nonvacuous", tier := "tier2-substantive", ruleId := "ruleContComp",
        proofKind := some "reflective-deriv", deriv := some derivContComp,
        directDecl := some ``OpenTheory.Generative.valid_contComp,
        nonVacuousDecl := some ``OpenTheory.Generative.nonVacuous_contComp,
        tags := ["topology", "composition"] },
      { id := "seq_cont_meas_f", prems := [formContF], concl := formMeasF,
        status := "proved-nonvacuous", tier := "tier2-substantive", ruleId := "ruleContMeasF",
        proofKind := some "reflective-deriv", deriv := some derivContMeasF,
        directDecl := some ``OpenTheory.Generative.valid_contMeasF,
        nonVacuousDecl := some ``OpenTheory.Generative.nonVacuous_contMeasF,
        tags := ["topology", "borel", "measure"] },
      { id := "seq_cont_meas_gf", prems := [formContGF], concl := formMeasGF,
        status := "proved-nonvacuous", tier := "tier2-substantive", ruleId := "ruleContMeasGF",
        proofKind := some "reflective-deriv", deriv := some derivContMeasGF,
        directDecl := some ``OpenTheory.Generative.valid_contMeasGF,
        nonVacuousDecl := some ``OpenTheory.Generative.nonVacuous_contMeasGF,
        tags := ["topology", "borel", "shared-prop"] },
      { id := "seq_lip_to_meas_gf", prems := [formLipF, formLipG], concl := formMeasGF,
        status := "proved-nonvacuous", tier := "tier2-substantive", ruleId := "cut(ruleLipComp,ruleLipContGF,ruleContMeasGF)",
        proofKind := some "reflective-deriv", deriv := some derivLipToMeasGF,
        directDecl := some ``OpenTheory.Generative.valid_lipToMeasGF,
        nonVacuousDecl := some ``OpenTheory.Generative.nonVacuous_lipToMeasGF,
        usedSeqIds := ["seq_lip_comp", "seq_lip_cont_gf", "seq_cont_meas_gf"],
        tags := ["metric", "borel", "composed-chain"] },
      { id := "seq_prob_union", prems := [formProbE1, formProbE2], concl := formProbUnion,
        status := "proved-nonvacuous", tier := "tier2-substantive", ruleId := "ruleProbUnion",
        proofKind := some "reflective-deriv", deriv := some derivProbUnion,
        directDecl := some ``OpenTheory.Generative.valid_probUnion,
        nonVacuousDecl := some ``OpenTheory.Generative.nonVacuous_probUnion,
        tags := ["probability", "T2"] },
      { id := "seq_cost_comp", prems := [formCostF, formCostG], concl := formCostGF,
        status := "proved-nonvacuous", tier := "tier2-substantive", ruleId := "ruleCostComp",
        proofKind := some "reflective-deriv", deriv := some derivCostComp,
        directDecl := some ``OpenTheory.Generative.valid_costComp,
        nonVacuousDecl := some ``OpenTheory.Generative.nonVacuous_costComp,
        tags := ["cost", "T4"] },
      { id := "seq_vacuous_imp_contra", prems := [], concl := formVacImp,
        status := "proved-antecedent-vacuous", tier := "tier1-logical", ruleId := "tier1:impIntro",
        proofKind := some "reflective-deriv", deriv := some derivVacuousImp,
        directDecl := some ``OpenTheory.Generative.valid_vacuousImp,
        vacuousBlockDecl := some ``OpenTheory.Generative.not_nonVacuous_vacuousImp,
        tags := ["vacuity-guard"] },
      { id := "seq_vacuous_bot", prems := [.bot], concl := formContGF,
        status := "proved-vacuous", tier := "tier1-logical", ruleId := "tier1:botElim",
        proofKind := some "reflective-deriv", deriv := some derivVacuousBot,
        directDecl := some ``OpenTheory.Generative.valid_vacuousBot,
        inconsistentDecl := some ``OpenTheory.Generative.inconsistent_bot,
        tags := ["vacuity-guard"] },
      -- Formal polymorphic countermodels (`disproved`)
      { id := "seq_disproved_cont_imp_lip", prems := [formContF], concl := formLipF,
        status := "disproved", tier := "none", ruleId := "none",
        counterDecl := some ``OpenTheory.Generative.disproved_contF_imp_lipF,
        counterSummary := some "X=Y=Z=Real, f(x)=x^2, L1=1 (continuous, not 1-Lipschitz)",
        tags := ["countermodel", "metric"] },
      { id := "seq_disproved_lip_comp_drop_f", prems := [formLipG], concl := formLipGF,
        status := "disproved", tier := "none", ruleId := "none",
        counterDecl := some ``OpenTheory.Generative.disproved_lipComp_drop_f,
        counterSummary := some "X=Y=Z=Real, f(x)=x^2, g=id, L1=L2=1",
        tags := ["countermodel", "minimality"] },
      { id := "seq_disproved_lip_comp_drop_g", prems := [formLipF], concl := formLipGF,
        status := "disproved", tier := "none", ruleId := "none",
        counterDecl := some ``OpenTheory.Generative.disproved_lipComp_drop_g,
        counterSummary := some "X=Y=Z=Real, f=id, g(y)=y^2, L1=L2=1",
        tags := ["countermodel", "minimality"] },
      { id := "seq_disproved_prob_union_drop_e1", prems := [formProbE2], concl := formProbUnion,
        status := "disproved", tier := "none", ruleId := "none",
        counterDecl := some ``OpenTheory.Generative.disproved_probUnion_drop_e1,
        counterSummary := some "Dirac(0), E1={0}, E2=empty, d1=d2=0",
        tags := ["countermodel", "minimality"] },
      { id := "seq_disproved_prob_union_drop_e2", prems := [formProbE1], concl := formProbUnion,
        status := "disproved", tier := "none", ruleId := "none",
        counterDecl := some ``OpenTheory.Generative.disproved_probUnion_drop_e2,
        counterSummary := some "Dirac(0), E1=empty, E2={0}, d1=d2=0",
        tags := ["countermodel", "minimality"] },
      { id := "seq_disproved_cost_comp_drop_f", prems := [formCostG], concl := formCostGF,
        status := "disproved", tier := "none", ruleId := "none",
        counterDecl := some ``OpenTheory.Generative.disproved_costComp_drop_f,
        counterSummary := some "cost=(1,1,2), B1=0, B2=1",
        tags := ["countermodel", "minimality"] },
      { id := "seq_disproved_cost_comp_drop_g", prems := [formCostF], concl := formCostGF,
        status := "disproved", tier := "none", ruleId := "none",
        counterDecl := some ``OpenTheory.Generative.disproved_costComp_drop_g,
        counterSummary := some "cost=(1,1,2), B1=1, B2=0",
        tags := ["countermodel", "minimality"] },
      -- Budget-scoped unresolved and uninvestigated
      { id := "seq_unresolved_meas_imp_cont", prems := [formMeasF], concl := formContF,
        status := "unresolved", tier := "none", ruleId := "none",
        searchBudget := some (Json.mkObj [
          ("calculus_id", "tier1+m1Rules"), ("max_size_k", 7), ("max_bool_depth_b", 1), ("max_steps", 256)
        ]),
        tags := ["open"] },
      { id := "seq_uninvestigated_lip_imp_cost", prems := [formLipF], concl := formCostF,
        status := "uninvestigated", tier := "none", ruleId := "none",
        tags := ["orthogonal-branches"] }
    ]

    -- Precompute non-vacuous proved Horn rules & disproved keys (strictly excluding vacuous rules!)
    let isNonVacuousProved (st : String) : Bool :=
      st == "proved-nonvacuous" || st == "proved-unwitnessed"

    let hornRules : List (List String × String) :=
      m1SeqSpecs.filterMap fun s =>
        if isNonVacuousProved s.status then
          some (s.prems.map canonicalPropId, canonicalPropId s.concl)
        else none

    let disprovedKeys : List (List String × String) :=
      m1SeqSpecs.filterMap fun s =>
        if s.status == "disproved" then
          some ((s.prems.map canonicalPropId).eraseDups.mergeSort (· ≤ ·), canonicalPropId s.concl)
        else none

    -- Zero-contradiction check inside the Lean certifier (`SPEC.md §5.2.1`):
    let provedKeySet : List (List String × String) :=
      m1SeqSpecs.filterMap fun s =>
        if s.status.startsWith "proved" then
          some ((s.prems.map canonicalPropId).eraseDups.mergeSort (· ≤ ·), canonicalPropId s.concl)
        else none
    for dk in disprovedKeys do
      if provedKeySet.contains dk then
        throw (IO.userError s!"[FATAL] Contradiction: sequent key {dk} is both proved and formally disproved!")

    -- 6. Kernel-certify EVERY Assumption Set (ZERO unverified fallbacks!)
    let witnessDeclMap : List (List (RawNode nSorts₀) × String × Name) := [
      ([], "witnessed", ``OpenTheory.Generative.witness_empty),
      ([formLipF, formLipG], "witnessed", ``OpenTheory.Generative.witness_lipF_lipG),
      ([formLipF], "witnessed", ``OpenTheory.Generative.witness_lipF),
      ([formLipG], "witnessed", ``OpenTheory.Generative.witness_lipG),
      ([formLipGF], "witnessed", ``OpenTheory.Generative.witness_lipGF),
      ([formContF, formContG], "witnessed", ``OpenTheory.Generative.witness_contF_contG),
      ([formContF], "witnessed", ``OpenTheory.Generative.witness_contF),
      ([formContGF], "witnessed", ``OpenTheory.Generative.witness_contGF),
      ([formMeasF], "witnessed", ``OpenTheory.Generative.witness_measF),
      ([formProbE1, formProbE2], "witnessed", ``OpenTheory.Generative.witness_probE1_probE2),
      ([formProbE1], "witnessed", ``OpenTheory.Generative.witness_probE1),
      ([formProbE2], "witnessed", ``OpenTheory.Generative.witness_probE2),
      ([formCostF, formCostG], "witnessed", ``OpenTheory.Generative.witness_costF_costG),
      ([formCostF], "witnessed", ``OpenTheory.Generative.witness_costF),
      ([formCostG], "witnessed", ``OpenTheory.Generative.witness_costG),
      ([.bot], "refuted-inconsistent", ``OpenTheory.Generative.inconsistent_bot),
      ([formLipF, .not formLipF], "refuted-inconsistent", ``OpenTheory.Generative.inconsistent_lip_contra),
      ([formAndContra], "refuted-inconsistent", ``OpenTheory.Generative.inconsistent_and_contra)
    ]

    -- Collect every unique premise list appearing in sequents + explicit inconsistency witnesses
    let mut allPremLists : List (List (RawNode nSorts₀)) := []
    for s in m1SeqSpecs do
      let key := assumptionSetId "ctx_full" (s.prems.map canonicalPropId)
      unless allPremLists.any (fun pl => assumptionSetId "ctx_full" (pl.map canonicalPropId) == key) do
        allPremLists := allPremLists ++ [s.prems]
    for (pl, _, _) in witnessDeclMap do
      let key := assumptionSetId "ctx_full" (pl.map canonicalPropId)
      unless allPremLists.any (fun x => assumptionSetId "ctx_full" (x.map canonicalPropId) == key) do
        allPremLists := allPremLists ++ [pl]

    let mut asetsJson : List Json := []
    -- Track `(cid, basePids, closure, status)` for minimality, propagation, and Bridge coverage
    let mut allClosureInfo : List (String × List String × List String × String) := []
    for pl in allPremLists do
      let pids := (pl.map canonicalPropId).eraseDups.mergeSort (· ≤ ·)
      let aid := assumptionSetId "ctx_full" pids
      let cl := hornClosure hornRules pids
      let cid := closureClassId "ctx_full" cl
      -- Check zero contradiction in witnessDeclMap for this assumption set!
      let matchesAll := witnessDeclMap.filter fun (wpl, _, _) =>
        assumptionSetId "ctx_full" (wpl.map canonicalPropId) == aid
      let hasWit := matchesAll.any fun (_, st, _) => st == "witnessed"
      let hasInc := matchesAll.any fun (_, st, _) => st == "refuted-inconsistent"
      if hasWit && hasInc then
        throw (IO.userError s!"[FATAL] Contradiction: assumption set {aid} is both witnessed and refuted-inconsistent!")
      let (cStatus, cLean, cAxioms, cCert) ←
        match matchesAll with
        | (wpl, st, dn) :: _ =>
            let (axs, _) ← auditDecl env dn
            let headConst := if st == "witnessed" then ``AssumptionsWitnessed else ``AssumptionsInconsistent
            kernelVerifyDirectType env dn (mkAssumptionsJudgmentExpr headConst wpl)
            pure (st, some dn.toString, axs, true)
        | [] =>
            pure ("unknown", none, [], false)
      allClosureInfo := allClosureInfo ++ [(cid, pids, cl, cStatus)]
      asetsJson := asetsJson ++ [Json.mkObj [
        ("id", aid),
        ("context_id", "ctx_full"),
        ("prop_ids", Json.arr (pids.map Json.str).toArray),
        ("closure_prop_ids", Json.arr (cl.map Json.str).toArray),
        ("closure_class_id", cid),
        ("consistency_status", cStatus),
        ("consistency_lean", match cLean with | some s => Json.str s | none => Json.null),
        ("axioms", Json.arr (cAxioms.map Json.str).toArray),
        ("certified_by_lean", cCert)
      ]]

    -- Verify monotonic consistency propagation inside the Lean certifier (`SPEC.md §5.2.2`):
    for (cidU, _, clU, stU) in allClosureInfo do
      for (cidV, _, clV, stV) in allClosureInfo do
        if cidU != cidV && clU.all (clV.contains ·) then
          if stV == "witnessed" && stU != "witnessed" then
            throw (IO.userError s!"[FATAL] Monotonicity violation: stronger class {cidV} is witnessed but weaker {cidU} is {stU}!")
          if stU == "refuted-inconsistent" && stV != "refuted-inconsistent" then
            throw (IO.userError s!"[FATAL] Monotonicity violation: weaker class {cidU} is inconsistent but stronger {cidV} is {stV}!")

    -- 7. Certify every sequent (kernel reflective check + direct type check + minimality!)
    let mut seqsJson : List Json := []
    for s in m1SeqSpecs do
      let pids := (s.prems.map canonicalPropId).eraseDups.mergeSort (· ≤ ·)
      let conclId := canonicalPropId s.concl
      let aid := assumptionSetId "ctx_full" pids
      let cl := hornClosure hornRules pids
      let cid := closureClassId "ctx_full" cl

      -- Minimality computations (`ML-9`, strictly over non-vacuous proved rules, excluding trivial
      -- reflexive self-entailment classes where `conclId` is directly in the class's base premises!)
      let nonVac := isNonVacuousProved s.status
      let curSubsetMin : Bool :=
        nonVac &&
        pids.all fun p =>
          let dropped := pids.filter (· != p)
          !(hornClosure hornRules dropped).contains conclId
      let curWeakestClass : Bool :=
        nonVac &&
        !allClosureInfo.any fun (cid', basePids', cl', _) =>
          cid' != cid &&
          !(basePids'.contains conclId) &&
          cl'.contains conclId &&
          cl'.all (cl.contains ·)
      let provedSubsetMin : Bool :=
        nonVac && !pids.isEmpty &&
        pids.all fun p =>
          let dropped := (pids.filter (· != p)).mergeSort (· ≤ ·)
          disprovedKeys.contains (dropped, conclId)

      let mut proofObj : Json := Json.mkObj [("certified_by_lean", false)]
      let mut ceObj : Json := Json.null
      let mut reqStructsStr : List String := []

      if s.status.startsWith "proved" then
        if s.deriv.isNone && s.directDecl.isNone then
          throw (IO.userError s!"[FATAL] Proved sequent {s.id} has neither reflective deriv nor directDecl!")
        if s.status == "proved-nonvacuous" && s.nonVacuousDecl.isNone then
          throw (IO.userError s!"[FATAL] proved-nonvacuous sequent {s.id} missing nonVacuousDecl!")
        if s.status == "proved-antecedent-vacuous" && s.vacuousBlockDecl.isNone then
          throw (IO.userError s!"[FATAL] proved-antecedent-vacuous sequent {s.id} missing vacuousBlockDecl!")
        if s.status == "proved-vacuous" && s.inconsistentDecl.isNone then
          throw (IO.userError s!"[FATAL] proved-vacuous sequent {s.id} missing inconsistentDecl!")

        let mut usedDecls : List String := []
        let mut allAxs : List String := reflAxioms
        let mut extraLibRoots : List Name := []
        let mut derivCertJson : Json := Json.null
        if let some d := s.deriv then
          kernelVerifyReflective env s.prems s.concl d
          derivCertJson := Json.str (canonicalDerivStr d)
          reqStructsStr := (derivReqStructs d).map (structDeclStr sig₀)
          extraLibRoots := derivRuleSoundDecls d
          -- Verify tier honesty (`DL-1`): `tier2-substantive` MUST use a math rule!
          if s.tier == "tier2-substantive" && !d.usesMathRule then
            throw (IO.userError s!"[FATAL] Sequent {s.id} claims tier2-substantive without using a math rule!")
        if let some dn := s.directDecl then
          let (axs, u) ← auditDecl env dn extraLibRoots
          kernelVerifyDirectType env dn (mkSequentJudgmentExpr ``SequentValid s.prems s.concl)
          allAxs := (allAxs ++ axs).eraseDups.mergeSort (· ≤ ·)
          usedDecls := (usedDecls ++ u).eraseDups.mergeSort (· ≤ ·)
        if let some nv := s.nonVacuousDecl then
          let (axs, _) ← auditDecl env nv
          kernelVerifyDirectType env nv (mkSequentJudgmentExpr ``SequentNonVacuous s.prems s.concl)
          allAxs := (allAxs ++ axs).eraseDups.mergeSort (· ≤ ·)
        if let some vb := s.vacuousBlockDecl then
          let (axs, _) ← auditDecl env vb
          kernelVerifyDirectType env vb (mkNotExpr (mkSequentJudgmentExpr ``SequentNonVacuous s.prems s.concl))
          allAxs := (allAxs ++ axs).eraseDups.mergeSort (· ≤ ·)
        if let some inc := s.inconsistentDecl then
          let (axs, _) ← auditDecl env inc
          kernelVerifyDirectType env inc (mkAssumptionsJudgmentExpr ``AssumptionsInconsistent s.prems)
          allAxs := (allAxs ++ axs).eraseDups.mergeSort (· ≤ ·)
        proofObj := Json.mkObj [
          ("kind", s.proofKind.getD "reflective-deriv"),
          ("lean_decl", match s.directDecl with | some dn => Json.str dn.toString | none => Json.null),
          ("deriv_cert", derivCertJson),
          ("nonvacuous_lean_decl", match s.nonVacuousDecl with | some dn => Json.str dn.toString | none => Json.null),
          ("vacuity_block_lean_decl", match s.vacuousBlockDecl with | some dn => Json.str dn.toString | none => Json.null),
          ("inconsistent_lean_decl", match s.inconsistentDecl with | some dn => Json.str dn.toString | none => Json.null),
          ("rule_id", s.ruleId),
          ("used_sequent_ids", Json.arr (s.usedSeqIds.map Json.str).toArray),
          ("used_library_decls", Json.arr (usedDecls.map Json.str).toArray),
          ("axioms", Json.arr (allAxs.map Json.str).toArray),
          ("certified_by_lean", true),
          ("comparator_credited", false)
        ]
      else if s.status == "disproved" then
        unless checkForm sig₀ ctxFull.activeStructs ctxFull.freeTys s.concl do
          throw (IO.userError s!"[FATAL] Disproved sequent {s.id} has ill-formed conclusion!")
        let some dn := s.counterDecl
          | throw (IO.userError s!"[FATAL] Disproved sequent {s.id} missing counterDecl")
        let (axs, _) ← auditDecl env dn
        kernelVerifyDirectType env dn (mkSequentJudgmentExpr ``SequentDisproved s.prems s.concl)
        ceObj := Json.mkObj [
          ("kind", "formal"),
          ("model_fidelity", "exact-submodel"),
          ("lean_decl", dn.toString),
          ("witness_summary", s.counterSummary.getD ""),
          ("axioms", Json.arr (axs.map Json.str).toArray),
          ("certified_by_lean", true)
        ]

      let mut fields : List (String × Json) := [
        ("id", s.id),
        ("signature_id", "sig0"),
        ("context_id", "ctx_full"),
        ("assumption_set_id", aid),
        ("closure_class_id", cid),
        ("premise_ids", Json.arr (pids.map Json.str).toArray),
        ("conclusion_id", conclId),
        ("req_structs", Json.arr (reqStructsStr.map Json.str).toArray),
        ("status", s.status),
        ("tier", s.tier),
        ("proof", proofObj),
        ("counterexample", ceObj),
        ("currently_subset_minimal_in_R", curSubsetMin),
        ("currently_weakest_class_in_R", curWeakestClass),
        ("proved_subset_minimal", provedSubsetMin),
        ("tags", Json.arr (s.tags.map Json.str).toArray)
      ]
      if let some sb := s.searchBudget then
        fields := fields ++ [("search_budget", sb)]
      seqsJson := seqsJson ++ [Json.mkObj fields]

    -- 8. Systematic Quantitative Bridge Layer (`bridge_regions[]` covering ALL classes & honest `bridge_transfers[]`)
    let cidLipF := closureClassId "ctx_full" (hornClosure hornRules [canonicalPropId formLipF])
    let cidContF := closureClassId "ctx_full" (hornClosure hornRules [canonicalPropId formContF])
    let cidCostFG := closureClassId "ctx_full" (hornClosure hornRules [canonicalPropId formCostF, canonicalPropId formCostG])

    let (axCostWB, _) ← auditDecl env ``OpenTheory.Bridge.Generative.bridge_cost_whitebox_checkable
    kernelVerifyIsTheorem env ``OpenTheory.Bridge.Generative.bridge_cost_whitebox_checkable
    let (axLipQ, _) ← auditDecl env ``OpenTheory.Bridge.Generative.bridge_lipschitz_query_testable
    kernelVerifyIsTheorem env ``OpenTheory.Bridge.Generative.bridge_lipschitz_query_testable
    let (axLipUntest, _) ← auditDecl env ``OpenTheory.Bridge.Generative.bridge_lipschitz_iid_untestable
    kernelVerifyIsTheorem env ``OpenTheory.Bridge.Generative.bridge_lipschitz_iid_untestable
    let (axContUntest, _) ← auditDecl env ``OpenTheory.Bridge.Generative.bridge_continuous_iid_untestable
    kernelVerifyIsTheorem env ``OpenTheory.Bridge.Generative.bridge_continuous_iid_untestable
    let (axNearTr, _) ← auditDecl env ``OpenTheory.Bridge.Generative.rule_near_transfer_fixedParam
    kernelVerifyIsTheorem env ``OpenTheory.Bridge.Generative.rule_near_transfer_fixedParam
    let (axLipTr, _) ← auditDecl env ``OpenTheory.Bridge.Generative.bridge_near_lipschitz_transfer
    kernelVerifyIsTheorem env ``OpenTheory.Bridge.Generative.bridge_near_lipschitz_transfer

    let certifiedBridgeRegions : List Json := [
      Json.mkObj [
        ("closure_class_id", cidCostFG),
        ("access_model", "white-box"),
        ("distance_metric", "exact-nat-budget"),
        ("bridge_status", "white-box-checkable"),
        ("region_alignment", "exact-context-model"),
        ("domain_specialization", "arbitrary SubadditiveCost X Y Z with decidable Nat budgets"),
        ("tester_lean_decl", "OpenTheory.Bridge.Generative.bridge_cost_whitebox_checkable"),
        ("sample_query_complexity", "O(1) deterministic check"),
        ("axioms", Json.arr (axCostWB.map Json.str).toArray),
        ("certified_by_lean", true)
      ],
      Json.mkObj [
        ("closure_class_id", cidLipF),
        ("access_model", "queries"),
        ("distance_metric", "taskDist_uniformOn"),
        ("bridge_status", "black-box-testable"),
        ("region_alignment", "specialized-fiber"),
        ("domain_specialization", "Fintype X, PseudoMetricSpace X, MeasurableSingletonClass X, Nonempty X, Y = Real, uniformOn pair queries"),
        ("tester_lean_decl", "OpenTheory.Bridge.Generative.bridge_lipschitz_query_testable"),
        ("sample_query_complexity", "exp(-2 * m * t^2) at radius N*(tau + t) under uniform pair queries"),
        ("axioms", Json.arr (axLipQ.map Json.str).toArray),
        ("certified_by_lean", true)
      ],
      Json.mkObj [
        ("closure_class_id", cidLipF),
        ("access_model", "samples"),
        ("distance_metric", "ae_eq_NullSingletonClass"),
        ("bridge_status", "provably-untestable"),
        ("region_alignment", "specialized-fiber"),
        ("domain_specialization", "X = Y = Real with atomless [NullSingletonClass P] IID sample law"),
        ("nogo_lean_decl", "OpenTheory.Bridge.Generative.bridge_lipschitz_iid_untestable"),
        ("sample_query_complexity", "impossible at any finite n (identical IID dataset laws)"),
        ("axioms", Json.arr (axLipUntest.map Json.str).toArray),
        ("certified_by_lean", true)
      ],
      Json.mkObj [
        ("closure_class_id", cidContF),
        ("access_model", "samples"),
        ("distance_metric", "ae_eq_NullSingletonClass"),
        ("bridge_status", "provably-untestable"),
        ("region_alignment", "specialized-fiber"),
        ("domain_specialization", "X = Y = Real with atomless [NullSingletonClass P] IID sample law"),
        ("nogo_lean_decl", "OpenTheory.Bridge.Generative.bridge_continuous_iid_untestable"),
        ("sample_query_complexity", "impossible at any finite n (identical IID dataset laws)"),
        ("axioms", Json.arr (axContUntest.map Json.str).toArray),
        ("certified_by_lean", true)
      ]
    ]
    let coveredBridgeClasses : List String := [cidCostFG, cidLipF, cidContF]
    let uniqueClassIds : List String :=
      (allClosureInfo.map fun (cid, _, _, _) => cid).eraseDups.mergeSort (· ≤ ·)
    let openBridgeRegions : List Json :=
      (uniqueClassIds.filter fun cid => !coveredBridgeClasses.contains cid).map fun cid =>
        Json.mkObj [
          ("closure_class_id", cid),
          ("access_model", "samples"),
          ("distance_metric", "unspecified"),
          ("bridge_status", "bridge-open"),
          ("region_alignment", "open"),
          ("axioms", Json.arr #[]),
          ("certified_by_lean", false)
        ]
    let bridgeRegionsJson : List Json := certifiedBridgeRegions ++ openBridgeRegions

    -- Honest Setting-native Bridge transfers (`sequent_id = null` until M2.2 adds Setting sequents!)
    let bridgeTransfersJson : List Json := [
      Json.mkObj [
        ("id", "transfer_near_fixed_param"),
        ("sequent_id", Json.null),
        ("region_alignment", "setting-native"),
        ("target_setting_class", "Assumptions.Setting (Near eps T ∩ RiskRegular B theta ∩ RetaskBound T theta b)"),
        ("distance_metric", "Assumptions.taskDist"),
        ("transfer_scope", "fixed-param"),
        ("penalty_formula", "b + B * eps.toReal"),
        ("regularity_lemmas", Json.arr #[Json.str "Bridge.RiskRegular", Json.str "Bridge.RetaskBound"]),
        ("lean_decl", "OpenTheory.Bridge.Generative.rule_near_transfer_fixedParam"),
        ("axioms", Json.arr (axNearTr.map Json.str).toArray),
        ("certified_by_lean", true)
      ],
      Json.mkObj [
        ("id", "transfer_near_lipschitz_fixed_param"),
        ("sequent_id", Json.null),
        ("region_alignment", "setting-native"),
        ("target_setting_class", "Assumptions.Setting (Near eps (lipschitzSet X L) ∩ RiskRegular B theta ∩ RetaskBound (lipschitzSet X L) theta b)"),
        ("distance_metric", "Assumptions.taskDist"),
        ("transfer_scope", "fixed-param"),
        ("penalty_formula", "b + B * eps.toReal"),
        ("regularity_lemmas", Json.arr #[Json.str "Bridge.RiskRegular", Json.str "Bridge.RetaskBound", Json.str "BorelSpace"]),
        ("lean_decl", "OpenTheory.Bridge.Generative.bridge_near_lipschitz_transfer"),
        ("axioms", Json.arr (axLipTr.map Json.str).toArray),
        ("certified_by_lean", true)
      ]
    ]

    -- 9. Assemble final signature + top-level Lean-certified JSON graph
    let sigJson := Json.mkObj [
      ("id", "sig0"),
      ("version", "1.0"),
      ("lean_decl", "OpenTheory.Generative.sig₀"),
      ("wf_lean_decl", "OpenTheory.Generative.sig₀_wf"),
      ("wf_axioms", Json.arr (sigWfAx.map Json.str).toArray),
      ("library_pins", Json.mkObj [
        ("lean4", "v4.35.0"),
        ("mathlib", "56a005855ea17e0b0958f73ec801ae140b0a1679"),
        ("TorchLean", "1c08e752b722e3fd331bb487253ec5880ca0703c"),
        ("hironaka", "044d89c9455859446fc5e986667319f910e15f4b")
      ]),
      ("base_sorts", Json.arr (sig₀.baseSorts.map Json.str).toArray),
      ("ops", Json.arr (sig₀.ops.map fun o => Json.mkObj [
        ("id", o.id), ("arg_tys", Json.arr (o.argTys.map (fun t => Json.str (tyToStr sig₀ t))).toArray),
        ("ret_ty", tyToStr sig₀ o.retTy), ("cost", o.cost),
        ("req_structs", Json.arr (o.reqStructs.map (fun s => Json.str (structDeclStr sig₀ s))).toArray)
      ]).toArray),
      ("preds", Json.arr (sig₀.preds.map fun p => Json.mkObj [
        ("id", p.id), ("arg_tys", Json.arr (p.argTys.map (fun t => Json.str (tyToStr sig₀ t))).toArray),
        ("cost", p.cost),
        ("req_structs", Json.arr (p.reqStructs.map (fun s => Json.str (structDeclStr sig₀ s))).toArray)
      ]).toArray),
      ("quant_tys", Json.arr (sig₀.quantTys.map (fun t => Json.str (tyToStr sig₀ t))).toArray),
      ("eq_tys", Json.arr (sig₀.eqTys.map (fun t => Json.str (tyToStr sig₀ t))).toArray),
      ("sep_tys", Json.arr (sig₀.sepTys.map (fun t => Json.str (tyToStr sig₀ t))).toArray)
    ]

    return Json.mkObj [
      ("schema_version", "1.0"),
      ("certified_by_lean", true),
      ("certifier", Json.mkObj [
        ("tool", "tools/generative/CertifyGraph.lean"),
        ("kernel_reflective_mode", "env.addDeclCore + Eq.refl true"),
        ("kernel_direct_mode", "env.addDeclCore typed wrapper"),
        ("allowed_axioms", Json.arr #[Json.str "propext", Json.str "Classical.choice", Json.str "Quot.sound"])
      ]),
      ("signatures", Json.arr #[sigJson]),
      ("contexts", Json.arr contextsJson.toArray),
      ("propositions", Json.arr propsJson.toArray),
      ("assumption_sets", Json.arr asetsJson.toArray),
      ("sequents", Json.arr seqsJson.toArray),
      ("bridge_regions", Json.arr bridgeRegionsJson.toArray),
      ("bridge_transfers", Json.arr bridgeTransfersJson.toArray),
      ("bridge_cards", Json.arr #[]),
      ("spec_claims", Json.arr #[]),
      ("isolation_theorems", Json.arr isoTheoremsJson.toArray),
      ("enumeration_theorems", Json.arr enumTheoremsJson.toArray)
    ]

  let (graphJson, finalState) ← runAction.run {}
  IO.FS.writeFile outPath (graphJson.pretty ++ "\n")
  IO.println s!"[CERTIFIED] Wrote Lean-kernel-verified {outPath} ({finalState.tag} kernel addDeclCore checks passed)."
  return 0

end CertifyGraph

def main (argv : List String) : IO UInt32 :=
  CertifyGraph.main argv

