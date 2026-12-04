import Lean
import Foundations.Generative.Enumerate
import Assumptions.Generative.Isolation
import Theory.Generative.Milestone1
import Bridge.Generative.Rules
import Specs.Generative.SpecClaimsManifest
import Engine.Types
import Engine.KernelCert

/-! # Frozen Milestone 1 Kernel Certifier (`tools/generative/Engine/M1Cert.lean`)

Standalone frozen Milestone 1 certifier preserving 100% of `SPEC.md §8`.
-/

namespace OpenTheory.Generative.Engine

open Lean OpenTheory.Generative OpenTheory.Specs.Generative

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


private def kernelVerifyReflective (env : Environment) (hyps : List (RawNode nSorts₀))
    (concl : RawNode nSorts₀) (d : Deriv nSorts₀) : CertM Unit := do
  let activeExpr := mkApp2 (mkConst ``Ctx.activeStructs) (mkConst ``sig₀) (mkConst ``ctxFull)
  let envTysExpr := mkApp2 (mkConst ``Ctx.freeTys) (mkConst ``sig₀) (mkConst ``ctxFull)
  let lhs := mkAppN (mkConst ``checkDeriv)
    #[mkConst ``sig₀, activeExpr, mkConst ``m1Rules, envTysExpr,
      encodeNodeList nSorts₀ hyps, encodeNode nSorts₀ concl, encodeDeriv nSorts₀ d]
  let rhs := mkConst ``Bool.true
  let eqTy := mkAppN (mkConst ``Eq [Level.one]) #[mkConst ``Bool, lhs, rhs]
  let prf := mkAppN (mkConst ``Eq.refl [Level.one]) #[mkConst ``Bool, rhs]
  let st ← get
  let idx := st.tag
  set { st with tag := idx + 1 }
  let decl := Declaration.thmDecl
    { name := .mkSimple s!"cert_refl_{idx}", levelParams := [], type := eqTy, value := prf }
  match env.addDeclCore 0 500000 decl none with
  | .ok _ => return ()
  | .error ex =>
      let msg ← (ex.toMessageData Options.empty).toString
      throw (IO.userError s!"[FATAL] Kernel addDeclCore rejected reflective derivation: {msg}")

private def mkNotExpr (e : Expr) : Expr := mkApp (mkConst ``Not) e

private def mkSequentJudgmentExpr (headConst : Name) (hyps : List (RawNode nSorts₀))
    (concl : RawNode nSorts₀) : Expr :=
  let activeExpr := mkApp2 (mkConst ``Ctx.activeStructs) (mkConst ``sig₀) (mkConst ``ctxFull)
  let envTysExpr := mkApp2 (mkConst ``Ctx.freeTys) (mkConst ``sig₀) (mkConst ``ctxFull)
  mkAppN (mkConst headConst [Level.zero]) #[
    mkConst ``sig₀, activeExpr, mkConst ``fullModelFamily, envTysExpr,
    encodeNodeList nSorts₀ hyps, encodeNode nSorts₀ concl
  ]

private def mkAssumptionsJudgmentExpr (headConst : Name) (hyps : List (RawNode nSorts₀)) : Expr :=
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


private def m1ObservableHead : RawNode nSorts₀ → String
  | .pred i _ => s!"pred:{(sig₀.preds[i]?.map (·.id)).getD s!"P{i}"}"
  | .eq τ _ _ => s!"eq:{tyToStr sig₀ τ}"
  | .imp _ q => m1ObservableHead q
  | .all τ _ => s!"all:{tyToStr sig₀ τ}"
  | .ex τ _ => s!"ex:{tyToStr sig₀ τ}"
  | .not p => s!"not:{m1ObservableHead p}"
  | .and p _ => m1ObservableHead p
  | .or p _ => m1ObservableHead p
  | .iff p _ => m1ObservableHead p
  | .top => "top"
  | .bot => "bot"
  | _ => "expr"

private structure M1SeqSpec where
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
  searchBudget : Option Json := none
  usedSeqIds : List String := []
  tags : List String := []

structure M1CertBundle where
  sig0Json : Json
  enumTheoremsJson : List Json
  isoTheoremsJson : List Json
  contextsJson : List Json
  propsJson : List Json
  propPrettyMap : Std.HashMap String String
  asetsJson : List Json
  closureClasses : List ClosureClassInfo
  seqsJson : List Json
  bridgeRegionsJson : List Json
  bridgeTransfersJson : List Json
  frontierSeqs : List FrontierSeqInfo
  deriving Inhabited

/-- Execute full frozen Milestone 1 certification (`SPEC.md §8`). -/
def runM1Cert (env : Environment) : CertM M1CertBundle := do
  let (sigWfAx, _) ← auditDecl env ``OpenTheory.Generative.sig₀_wf
  kernelVerifyIsTheorem env ``OpenTheory.Generative.sig₀_wf
  let (reflAxioms, _) ← auditDecl env ``OpenTheory.Generative.checkDeriv_sound
  kernelVerifyIsTheorem env ``OpenTheory.Generative.checkDeriv_sound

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
      ("axioms", jsonStrArr axs), ("certified_by_lean", true)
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
      ("axioms", jsonStrArr axs), ("certified_by_lean", true)
    ]]

  let ctxDeltaJson (ctxId : String) : Json :=
    let mkDelta (req added : List (StructDecl sig₀.nSorts)) : Json :=
      Json.mkObj [
        ("req_structs", jsonStrArr (req.map (structDeclStr sig₀))),
        ("added_vars", Json.arr #[]),
        ("added_structs", jsonStrArr (added.map (structDeclStr sig₀)))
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
      ("scope", "m1_frozen"),
      ("instance_name", Json.null),
      ("parent_ids", jsonStrArr ctx.parentIds),
      ("extension_delta", ctxDeltaJson ctx.id),
      ("semantics_mode", "polymorphic"),
      ("free_vars", Json.arr (ctx.freeVars.map fun (nm, ty) =>
        Json.mkObj [("name", nm), ("ty", tyToStr sig₀ ty)]).toArray),
      ("active_structs", jsonStrArr (ctx.activeStructs.map (structDeclStr sig₀))),
      ("lean_ctx_models_decl", modelDeclJson),
      ("enum_counts", Json.mkObj [("k3_b0", c30), ("k4_b0", c40), ("k2_b1", c21)])
    ]]

  let enumPool : List (RawNode nSorts₀) := enumForm sig₀ ctxFull 4 0
  let formAndContra : RawNode nSorts₀ := .and formLipF (.not formLipF)
  let formVacImp : RawNode nSorts₀ := .imp formAndContra formContGF
  let extraProps : List (RawNode nSorts₀) := [
    formContF, formContG, formContGF, formLipF, formLipG, formLipGF,
    formMeasF, formMeasGF, formProbE1, formProbE2, formProbUnion,
    formCostF, formCostG, formCostGF, .bot, .not formLipF, formAndContra, formVacImp
  ]
  let mut allNodes : List (RawNode nSorts₀) := []
  for φ in enumPool ++ extraProps do
    unless allNodes.contains φ do allNodes := allNodes ++ [φ]

  let varNames := ctxFull.freeVars.map Prod.fst
  let mut propsJson : List Json := []
  let mut propPrettyMap : Std.HashMap String String := {}
  for φ in allNodes do
    let mc := minIntroducingCtx φ
    let canon := canonicalAstStr φ
    let pid := canonicalPropId φ
    let pretty := prettyNode varNames φ
    propPrettyMap := propPrettyMap.insert pid pretty
    let inEnum40 := enumPool.contains φ
    let optTags : List String :=
      if φ == formLipF || φ == formLipG || φ == formLipGF then ["metric", "T1"]
      else if φ == formContF || φ == formContG || φ == formContGF then ["topology", "T1"]
      else if φ == formMeasF || φ == formMeasGF then ["measure", "borel"]
      else if φ == formProbE1 || φ == formProbE2 || φ == formProbUnion then ["probability", "T2"]
      else if φ == formCostF || φ == formCostG || φ == formCostGF then ["cost", "T4"]
      else []
    propsJson := propsJson ++ [Json.mkObj [
      ("id", pid), ("min_signature_id", "sig0"), ("min_context_id", mc.id),
      ("canonical_ast", canon), ("ast", astToJson φ),
      ("size", nodeSize sig₀ φ), ("bool_depth", boolDepth φ),
      ("pretty", pretty), ("lean_prop", s!"denote sig₀ fullModelFamily ({canon})"),
      ("origin", if inEnum40 then "enumerated" else "manual-formal"),
      ("min_budget_k", nodeSize sig₀ φ),
      ("transport_links", Json.arr (transportLinksFor mc).toArray),
      ("tags", jsonStrArr optTags)
    ]]

  let m1SeqSpecs : List M1SeqSpec := [
    { id := "seq_lip_comp", prems := [formLipF, formLipG], concl := formLipGF,
      status := "proved-nonvacuous", tier := "tier2-substantive", ruleId := "ruleLipComp",
      proofKind := some "reflective-deriv", deriv := some derivLipComp,
      directDecl := some ``OpenTheory.Generative.valid_lipComp,
      nonVacuousDecl := some ``OpenTheory.Generative.nonVacuous_lipComp, tags := ["metric", "composition", "T1"] },
    { id := "seq_lip_cont_f", prems := [formLipF], concl := formContF,
      status := "proved-nonvacuous", tier := "tier2-substantive", ruleId := "ruleLipContF",
      proofKind := some "reflective-deriv", deriv := some derivLipContF,
      directDecl := some ``OpenTheory.Generative.valid_lipContF,
      nonVacuousDecl := some ``OpenTheory.Generative.nonVacuous_lipContF, tags := ["metric", "topology", "T1"] },
    { id := "seq_lip_cont_gf", prems := [formLipGF], concl := formContGF,
      status := "proved-nonvacuous", tier := "tier2-substantive", ruleId := "ruleLipContGF",
      proofKind := some "reflective-deriv", deriv := some derivLipContGF,
      directDecl := some ``OpenTheory.Generative.valid_lipContGF,
      nonVacuousDecl := some ``OpenTheory.Generative.nonVacuous_lipContGF, tags := ["metric", "topology", "shared-prop"] },
    { id := "seq_cont_comp", prems := [formContF, formContG], concl := formContGF,
      status := "proved-nonvacuous", tier := "tier2-substantive", ruleId := "ruleContComp",
      proofKind := some "reflective-deriv", deriv := some derivContComp,
      directDecl := some ``OpenTheory.Generative.valid_contComp,
      nonVacuousDecl := some ``OpenTheory.Generative.nonVacuous_contComp, tags := ["topology", "composition"] },
    { id := "seq_cont_meas_f", prems := [formContF], concl := formMeasF,
      status := "proved-nonvacuous", tier := "tier2-substantive", ruleId := "ruleContMeasF",
      proofKind := some "reflective-deriv", deriv := some derivContMeasF,
      directDecl := some ``OpenTheory.Generative.valid_contMeasF,
      nonVacuousDecl := some ``OpenTheory.Generative.nonVacuous_contMeasF, tags := ["topology", "borel", "measure"] },
    { id := "seq_cont_meas_gf", prems := [formContGF], concl := formMeasGF,
      status := "proved-nonvacuous", tier := "tier2-substantive", ruleId := "ruleContMeasGF",
      proofKind := some "reflective-deriv", deriv := some derivContMeasGF,
      directDecl := some ``OpenTheory.Generative.valid_contMeasGF,
      nonVacuousDecl := some ``OpenTheory.Generative.nonVacuous_contMeasGF, tags := ["topology", "borel", "shared-prop"] },
    { id := "seq_lip_to_meas_gf", prems := [formLipF, formLipG], concl := formMeasGF,
      status := "proved-nonvacuous", tier := "tier2-substantive", ruleId := "cut(ruleLipComp,ruleLipContGF,ruleContMeasGF)",
      proofKind := some "reflective-deriv", deriv := some derivLipToMeasGF,
      directDecl := some ``OpenTheory.Generative.valid_lipToMeasGF,
      nonVacuousDecl := some ``OpenTheory.Generative.nonVacuous_lipToMeasGF,
      usedSeqIds := ["seq_lip_comp", "seq_lip_cont_gf", "seq_cont_meas_gf"], tags := ["metric", "borel", "composed-chain"] },
    { id := "seq_prob_union", prems := [formProbE1, formProbE2], concl := formProbUnion,
      status := "proved-nonvacuous", tier := "tier2-substantive", ruleId := "ruleProbUnion",
      proofKind := some "reflective-deriv", deriv := some derivProbUnion,
      directDecl := some ``OpenTheory.Generative.valid_probUnion,
      nonVacuousDecl := some ``OpenTheory.Generative.nonVacuous_probUnion, tags := ["probability", "T2"] },
    { id := "seq_cost_comp", prems := [formCostF, formCostG], concl := formCostGF,
      status := "proved-nonvacuous", tier := "tier2-substantive", ruleId := "ruleCostComp",
      proofKind := some "reflective-deriv", deriv := some derivCostComp,
      directDecl := some ``OpenTheory.Generative.valid_costComp,
      nonVacuousDecl := some ``OpenTheory.Generative.nonVacuous_costComp, tags := ["cost", "T4"] },
    { id := "seq_vacuous_imp_contra", prems := [], concl := formVacImp,
      status := "proved-antecedent-vacuous", tier := "tier1-logical", ruleId := "tier1:impIntro",
      proofKind := some "reflective-deriv", deriv := some derivVacuousImp,
      directDecl := some ``OpenTheory.Generative.valid_vacuousImp,
      vacuousBlockDecl := some ``OpenTheory.Generative.not_nonVacuous_vacuousImp, tags := ["vacuity-guard"] },
    { id := "seq_vacuous_bot", prems := [.bot], concl := formContGF,
      status := "proved-vacuous", tier := "tier1-logical", ruleId := "tier1:botElim",
      proofKind := some "reflective-deriv", deriv := some derivVacuousBot,
      directDecl := some ``OpenTheory.Generative.valid_vacuousBot,
      inconsistentDecl := some ``OpenTheory.Generative.inconsistent_bot, tags := ["vacuity-guard"] },
    { id := "seq_disproved_cont_imp_lip", prems := [formContF], concl := formLipF,
      status := "disproved", tier := "none", ruleId := "none",
      counterDecl := some ``OpenTheory.Generative.disproved_contF_imp_lipF,
      counterSummary := some "X=Y=Z=Real, f(x)=x^2, L1=1 (continuous, not 1-Lipschitz)", tags := ["countermodel", "metric"] },
    { id := "seq_disproved_lip_comp_drop_f", prems := [formLipG], concl := formLipGF,
      status := "disproved", tier := "none", ruleId := "none",
      counterDecl := some ``OpenTheory.Generative.disproved_lipComp_drop_f,
      counterSummary := some "X=Y=Z=Real, f(x)=x^2, g=id, L1=L2=1", tags := ["countermodel", "minimality"] },
    { id := "seq_disproved_lip_comp_drop_g", prems := [formLipF], concl := formLipGF,
      status := "disproved", tier := "none", ruleId := "none",
      counterDecl := some ``OpenTheory.Generative.disproved_lipComp_drop_g,
      counterSummary := some "X=Y=Z=Real, f=id, g(y)=y^2, L1=L2=1", tags := ["countermodel", "minimality"] },
    { id := "seq_disproved_prob_union_drop_e1", prems := [formProbE2], concl := formProbUnion,
      status := "disproved", tier := "none", ruleId := "none",
      counterDecl := some ``OpenTheory.Generative.disproved_probUnion_drop_e1,
      counterSummary := some "Dirac(0), E1={0}, E2=empty, d1=d2=0", tags := ["countermodel", "minimality"] },
    { id := "seq_disproved_prob_union_drop_e2", prems := [formProbE1], concl := formProbUnion,
      status := "disproved", tier := "none", ruleId := "none",
      counterDecl := some ``OpenTheory.Generative.disproved_probUnion_drop_e2,
      counterSummary := some "Dirac(0), E1=empty, E2={0}, d1=d2=0", tags := ["countermodel", "minimality"] },
    { id := "seq_disproved_cost_comp_drop_f", prems := [formCostG], concl := formCostGF,
      status := "disproved", tier := "none", ruleId := "none",
      counterDecl := some ``OpenTheory.Generative.disproved_costComp_drop_f,
      counterSummary := some "cost=(1,1,2), B1=0, B2=1", tags := ["countermodel", "minimality"] },
    { id := "seq_disproved_cost_comp_drop_g", prems := [formCostF], concl := formCostGF,
      status := "disproved", tier := "none", ruleId := "none",
      counterDecl := some ``OpenTheory.Generative.disproved_costComp_drop_g,
      counterSummary := some "cost=(1,1,2), B1=1, B2=0", tags := ["countermodel", "minimality"] },
    { id := "seq_unresolved_meas_imp_cont", prems := [formMeasF], concl := formContF,
      status := "unresolved", tier := "none", ruleId := "none",
      searchBudget := some (Json.mkObj [
        ("calculus_id", "tier1+m1Rules"), ("max_size_k", 7), ("max_bool_depth_b", 1), ("max_steps", 256)
      ]), tags := ["open"] },
    { id := "seq_uninvestigated_lip_imp_cost", prems := [formLipF], concl := formCostF,
      status := "uninvestigated", tier := "none", ruleId := "none", tags := ["orthogonal-branches"] }
  ]

  let isNonVac (st : String) : Bool := st == "proved-nonvacuous" || st == "proved-unwitnessed"
  let hornRules : List (List String × String) :=
    m1SeqSpecs.filterMap fun s =>
      if isNonVac s.status then some (s.prems.map canonicalPropId, canonicalPropId s.concl) else none
  let disprovedKeys : List (List String × String) :=
    m1SeqSpecs.filterMap fun s =>
      if s.status == "disproved" then some (dedupSorted (s.prems.map canonicalPropId), canonicalPropId s.concl) else none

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
  let mut closureClasses : List ClosureClassInfo := []
  for pl in allPremLists do
    let pids := dedupSorted (pl.map canonicalPropId)
    let aid := assumptionSetId "ctx_full" pids
    let cl := hornClosure hornRules pids
    let cid := closureClassId "ctx_full" cl
    let matchesAll := witnessDeclMap.filter fun (wpl, _, _) =>
      assumptionSetId "ctx_full" (wpl.map canonicalPropId) == aid
    let (cStatus, cLean, cAxioms, cCert) ←
      match matchesAll with
      | (wpl, st, dn) :: _ =>
          let (axs, _) ← auditDecl env dn
          let headConst := if st == "witnessed" then ``AssumptionsWitnessed else ``AssumptionsInconsistent
          kernelVerifyDirectType env dn (mkAssumptionsJudgmentExpr headConst wpl)
          pure (st, some dn.toString, axs, true)
      | [] => pure ("unknown", none, [], false)
    closureClasses := closureClasses ++ [{
      contextId := "ctx_full", closureClassId := cid, basePropIds := pids,
      closurePropIds := cl, consistencyStatus := cStatus
    }]
    asetsJson := asetsJson ++ [Json.mkObj [
      ("id", aid), ("context_id", "ctx_full"),
      ("prop_ids", jsonStrArr pids), ("closure_prop_ids", jsonStrArr cl),
      ("closure_class_id", cid), ("consistency_status", cStatus),
      ("consistency_lean", optStrJson cLean),
      ("axioms", jsonStrArr cAxioms), ("certified_by_lean", cCert)
    ]]

  -- Verify M1 monotonic consistency propagation
  for u in closureClasses do
    for v in closureClasses do
      if u.closureClassId != v.closureClassId && u.closurePropIds.all (v.closurePropIds.contains ·) then
        if v.consistencyStatus == "witnessed" && u.consistencyStatus != "witnessed" then
          throw (IO.userError s!"[FATAL] M1 monotonicity violation: {v.closureClassId} witnessed but {u.closureClassId} is {u.consistencyStatus}")
        if u.consistencyStatus == "refuted-inconsistent" && v.consistencyStatus != "refuted-inconsistent" then
          throw (IO.userError s!"[FATAL] M1 monotonicity violation: {u.closureClassId} inconsistent but {v.closureClassId} is {v.consistencyStatus}")

  let mut seqsJson : List Json := []
  let mut frontierSeqs : List FrontierSeqInfo := []
  for s in m1SeqSpecs do
    let pids := dedupSorted (s.prems.map canonicalPropId)
    let conclId := canonicalPropId s.concl
    let aid := assumptionSetId "ctx_full" pids
    let cl := hornClosure hornRules pids
    let cid := closureClassId "ctx_full" cl
    let nonVac := isNonVac s.status
    let curSubsetMin := nonVac && pids.all fun p =>
      !(hornClosure hornRules (pids.filter (· != p))).contains conclId
    let curWeakest := nonVac && !closureClasses.any fun c' =>
      c'.closureClassId != cid && !(c'.basePropIds.contains conclId) &&
      c'.closurePropIds.contains conclId && c'.closurePropIds.all (cl.contains ·)
    let provedSubMin := nonVac && !pids.isEmpty && pids.all fun p =>
      disprovedKeys.contains (dedupSorted (pids.filter (· != p)), conclId)

    let mut proofObj : Json := Json.mkObj [("certified_by_lean", false), ("nonvacuity_kernel_certified", false)]
    let mut ceObj : Json := Json.null
    let mut reqStructsStr : List String := []
    if s.status.startsWith "proved" then
      let mut usedDecls : List String := []
      let mut allAxs : List String := reflAxioms
      let mut extraLibRoots : List Name := []
      let mut derivCertJson : Json := Json.null
      if let some d := s.deriv then
        kernelVerifyReflective env s.prems s.concl d
        derivCertJson := Json.str (canonicalDerivStr d)
        reqStructsStr := (derivReqStructs d).map (structDeclStr sig₀)
        extraLibRoots := derivRuleSoundDecls d
      if let some dn := s.directDecl then
        let (axs, u) ← auditDecl env dn extraLibRoots
        kernelVerifyDirectType env dn (mkSequentJudgmentExpr ``SequentValid s.prems s.concl)
        allAxs := dedupSorted (allAxs ++ axs)
        usedDecls := dedupSorted (usedDecls ++ u)
      if let some nv := s.nonVacuousDecl then
        let (axs, _) ← auditDecl env nv
        kernelVerifyDirectType env nv (mkSequentJudgmentExpr ``SequentNonVacuous s.prems s.concl)
        allAxs := dedupSorted (allAxs ++ axs)
      if let some vb := s.vacuousBlockDecl then
        let (axs, _) ← auditDecl env vb
        kernelVerifyDirectType env vb (mkNotExpr (mkSequentJudgmentExpr ``SequentNonVacuous s.prems s.concl))
        allAxs := dedupSorted (allAxs ++ axs)
      if let some inc := s.inconsistentDecl then
        let (axs, _) ← auditDecl env inc
        kernelVerifyDirectType env inc (mkAssumptionsJudgmentExpr ``AssumptionsInconsistent s.prems)
        allAxs := dedupSorted (allAxs ++ axs)
      proofObj := Json.mkObj [
        ("kind", s.proofKind.getD "reflective-deriv"),
        ("lean_decl", optStrJson (s.directDecl.map toString)),
        ("deriv_cert", derivCertJson),
        ("nonvacuous_lean_decl", optStrJson (s.nonVacuousDecl.map toString)),
        ("nonvacuity_kernel_certified", s.status == "proved-nonvacuous"),
        ("vacuity_block_lean_decl", optStrJson (s.vacuousBlockDecl.map toString)),
        ("inconsistent_lean_decl", optStrJson (s.inconsistentDecl.map toString)),
        ("rule_id", s.ruleId),
        ("used_sequent_ids", jsonStrArr s.usedSeqIds),
        ("used_library_decls", jsonStrArr usedDecls),
        ("axioms", jsonStrArr allAxs),
        ("certified_by_lean", true),
        ("comparator_credited", false)
      ]
    else if s.status == "disproved" then
      let some dn := s.counterDecl | throw (IO.userError s!"[FATAL] M1 disproved {s.id} missing counterDecl")
      let (axs, _) ← auditDecl env dn
      kernelVerifyDirectType env dn (mkSequentJudgmentExpr ``SequentDisproved s.prems s.concl)
      ceObj := Json.mkObj [
        ("kind", "formal"), ("model_fidelity", "exact-submodel"),
        ("lean_decl", dn.toString), ("witness_summary", s.counterSummary.getD ""),
        ("axioms", jsonStrArr axs), ("certified_by_lean", true)
      ]

    let mut fields : List (String × Json) := [
      ("id", s.id), ("signature_id", "sig0"), ("context_id", "ctx_full"),
      ("assumption_set_id", aid), ("closure_class_id", cid),
      ("premise_ids", jsonStrArr pids), ("conclusion_id", conclId),
      ("req_structs", jsonStrArr reqStructsStr),
      ("status", s.status), ("tier", s.tier),
      ("proof", proofObj), ("counterexample", ceObj),
      ("currently_subset_minimal_in_R", curSubsetMin),
      ("currently_weakest_class_in_R", curWeakest),
      ("proved_subset_minimal", provedSubMin),
      ("tags", jsonStrArr s.tags)
    ]
    if let some sb := s.searchBudget then fields := fields ++ [("search_budget", sb)]
    seqsJson := seqsJson ++ [Json.mkObj fields]
    frontierSeqs := frontierSeqs ++ [{
      sequentId := s.id, leanDecl := s.directDecl.map toString,
      contextId := "ctx_full", closureClassId := cid, premiseIds := pids,
      closurePropIds := cl, observableHead := m1ObservableHead s.concl,
      conclusionId := conclId, claimTemplate := "stability_robustness",
      status := s.status, tier := s.tier, provedSubsetMin := provedSubMin,
      counterDecl := s.counterDecl.map toString,
      certifiedByLean := s.status.startsWith "proved" || s.status == "disproved",
      nonvacuityKernelCertified := s.status == "proved-nonvacuous"
    }]

  -- M1 Bridge regions (100% coverage of M1 closure classes) + Setting-native M1 transfers
  let cidOf (ps : List (RawNode nSorts₀)) : String :=
    closureClassId "ctx_full" (hornClosure hornRules (ps.map canonicalPropId))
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

  let mkBR (cid acc metric st align spec declKey decl cplx axs) : Json := Json.mkObj [
    ("closure_class_id", cid), ("access_model", acc), ("distance_metric", metric),
    ("bridge_status", st), ("region_alignment", align), ("domain_specialization", spec),
    (declKey, decl), ("sample_query_complexity", cplx), ("axioms", jsonStrArr axs),
    ("certified_by_lean", true)
  ]
  let certifiedBRs : List Json := [
    mkBR (cidOf [formCostF, formCostG]) "white-box" "exact-nat-budget" "white-box-checkable"
      "exact-context-model" "SubadditiveCost X Y Z" "tester_lean_decl"
      "OpenTheory.Bridge.Generative.bridge_cost_whitebox_checkable" "O(1) deterministic" axCostWB,
    mkBR (cidOf [formCostF]) "white-box" "exact-nat-budget" "white-box-checkable"
      "exact-context-model" "SubadditiveCost on f" "tester_lean_decl"
      "OpenTheory.Bridge.Generative.bridge_cost_whitebox_checkable" "O(1) deterministic" axCostWB,
    mkBR (cidOf [formCostG]) "white-box" "exact-nat-budget" "white-box-checkable"
      "exact-context-model" "SubadditiveCost on g" "tester_lean_decl"
      "OpenTheory.Bridge.Generative.bridge_cost_whitebox_checkable" "O(1) deterministic" axCostWB,
    mkBR (cidOf [formLipF]) "queries" "taskDist_uniformOn" "black-box-testable"
      "specialized-fiber" "Fintype PseudoMetricSpace X, uniformOn pair queries" "tester_lean_decl"
      "OpenTheory.Bridge.Generative.bridge_lipschitz_query_testable" "exp(-2 m t^2)" axLipQ,
    mkBR (cidOf [formLipF]) "samples" "ae_eq_NullSingletonClass" "provably-untestable"
      "specialized-fiber" "Atomless ℝ IID sample law" "nogo_lean_decl"
      "OpenTheory.Bridge.Generative.bridge_lipschitz_iid_untestable" "impossible at any finite n" axLipUntest,
    mkBR (cidOf [formLipG]) "queries" "taskDist_uniformOn" "black-box-testable"
      "specialized-fiber" "Fintype PseudoMetricSpace Y, uniformOn pair queries" "tester_lean_decl"
      "OpenTheory.Bridge.Generative.bridge_lipschitz_query_testable" "exp(-2 m t^2)" axLipQ,
    mkBR (cidOf [formLipG]) "samples" "ae_eq_NullSingletonClass" "provably-untestable"
      "specialized-fiber" "Atomless ℝ IID sample law" "nogo_lean_decl"
      "OpenTheory.Bridge.Generative.bridge_lipschitz_iid_untestable" "impossible at any finite n" axLipUntest,
    mkBR (cidOf [formLipGF]) "queries" "taskDist_uniformOn" "black-box-testable"
      "specialized-fiber" "Fintype PseudoMetricSpace X, g ∘ f" "tester_lean_decl"
      "OpenTheory.Bridge.Generative.bridge_lipschitz_query_testable" "exp(-2 m t^2)" axLipQ,
    mkBR (cidOf [formLipGF]) "samples" "ae_eq_NullSingletonClass" "provably-untestable"
      "specialized-fiber" "Atomless ℝ IID sample law on g ∘ f" "nogo_lean_decl"
      "OpenTheory.Bridge.Generative.bridge_lipschitz_iid_untestable" "impossible at any finite n" axLipUntest,
    mkBR (cidOf [formLipF, formLipG]) "samples" "ae_eq_NullSingletonClass" "provably-untestable"
      "specialized-fiber" "Atomless ℝ IID sample law on (f, g)" "nogo_lean_decl"
      "OpenTheory.Bridge.Generative.bridge_lipschitz_iid_untestable" "impossible at any finite n" axLipUntest,
    mkBR (cidOf [formContF]) "samples" "ae_eq_NullSingletonClass" "provably-untestable"
      "specialized-fiber" "Atomless ℝ IID sample law" "nogo_lean_decl"
      "OpenTheory.Bridge.Generative.bridge_continuous_iid_untestable" "impossible at any finite n" axContUntest,
    mkBR (cidOf [formContF, formContG]) "samples" "ae_eq_NullSingletonClass" "provably-untestable"
      "specialized-fiber" "Atomless ℝ IID sample law" "nogo_lean_decl"
      "OpenTheory.Bridge.Generative.bridge_continuous_iid_untestable" "impossible at any finite n" axContUntest,
    mkBR (cidOf [formContGF]) "samples" "ae_eq_NullSingletonClass" "provably-untestable"
      "specialized-fiber" "Atomless ℝ IID sample law" "nogo_lean_decl"
      "OpenTheory.Bridge.Generative.bridge_continuous_iid_untestable" "impossible at any finite n" axContUntest
  ]
  let coveredIds := [
    cidOf [formCostF, formCostG], cidOf [formCostF], cidOf [formCostG],
    cidOf [formLipF], cidOf [formLipG], cidOf [formLipGF], cidOf [formLipF, formLipG],
    cidOf [formContF], cidOf [formContF, formContG], cidOf [formContGF]
  ]
  let uniqueM1Cids := dedupSorted (closureClasses.map (·.closureClassId))
  let openBRs := (uniqueM1Cids.filter fun cid => !coveredIds.contains cid).map fun cid => Json.mkObj [
    ("closure_class_id", cid), ("access_model", "samples"), ("distance_metric", "unspecified"),
    ("bridge_status", "bridge-open"), ("region_alignment", "open"),
    ("axioms", Json.arr #[]), ("certified_by_lean", false)
  ]

  let bridgeTransfersJson : List Json := [
    Json.mkObj [
      ("id", "transfer_near_fixed_param"), ("sequent_id", Json.null),
      ("region_alignment", "setting-native"),
      ("target_setting_class", "Assumptions.Setting (Near eps T ∩ RiskRegular B theta ∩ RetaskBound T theta b)"),
      ("distance_metric", "Assumptions.taskDist"), ("transfer_scope", "fixed-param"),
      ("penalty_formula", "b + B * eps.toReal"),
      ("regularity_lemmas", jsonStrArr ["Bridge.RiskRegular", "Bridge.RetaskBound"]),
      ("lean_decl", "OpenTheory.Bridge.Generative.rule_near_transfer_fixedParam"),
      ("axioms", jsonStrArr axNearTr), ("certified_by_lean", true)
    ],
    Json.mkObj [
      ("id", "transfer_near_lipschitz_fixed_param"), ("sequent_id", Json.null),
      ("region_alignment", "setting-native"),
      ("target_setting_class", "Assumptions.Setting (Near eps (lipschitzSet X L) ∩ RiskRegular B theta ∩ RetaskBound (lipschitzSet X L) theta b)"),
      ("distance_metric", "Assumptions.taskDist"), ("transfer_scope", "fixed-param"),
      ("penalty_formula", "b + B * eps.toReal"),
      ("regularity_lemmas", jsonStrArr ["Bridge.RiskRegular", "Bridge.RetaskBound", "BorelSpace"]),
      ("lean_decl", "OpenTheory.Bridge.Generative.bridge_near_lipschitz_transfer"),
      ("axioms", jsonStrArr axLipTr), ("certified_by_lean", true)
    ]
  ]

  let sig0Json := Json.mkObj [
    ("id", "sig0"), ("version", "1.0"),
    ("lean_decl", "OpenTheory.Generative.sig₀"),
    ("wf_lean_decl", "OpenTheory.Generative.sig₀_wf"),
    ("wf_axioms", jsonStrArr sigWfAx),
    ("library_pins", Json.mkObj [
      ("lean4", "v4.35.0"),
      ("mathlib", "56a005855ea17e0b0958f73ec801ae140b0a1679"),
      ("TorchLean", "1c08e752b722e3fd331bb487253ec5880ca0703c"),
      ("hironaka", "044d89c9455859446fc5e986667319f910e15f4b")
    ]),
    ("base_sorts", jsonStrArr sig₀.baseSorts),
    ("ops", Json.arr (sig₀.ops.map fun o => Json.mkObj [
      ("id", o.id), ("arg_tys", jsonStrArr (o.argTys.map (tyToStr sig₀))),
      ("ret_ty", tyToStr sig₀ o.retTy), ("cost", o.cost),
      ("req_structs", jsonStrArr (o.reqStructs.map (structDeclStr sig₀)))
    ]).toArray),
    ("preds", Json.arr (sig₀.preds.map fun p => Json.mkObj [
      ("id", p.id), ("arg_tys", jsonStrArr (p.argTys.map (tyToStr sig₀))),
      ("cost", p.cost), ("req_structs", jsonStrArr (p.reqStructs.map (structDeclStr sig₀)))
    ]).toArray),
    ("quant_tys", jsonStrArr (sig₀.quantTys.map (tyToStr sig₀))),
    ("eq_tys", jsonStrArr (sig₀.eqTys.map (tyToStr sig₀))),
    ("sep_tys", jsonStrArr (sig₀.sepTys.map (tyToStr sig₀)))
  ]

  return {
    sig0Json := sig0Json, enumTheoremsJson := enumTheoremsJson, isoTheoremsJson := isoTheoremsJson,
    contextsJson := contextsJson, propsJson := propsJson, propPrettyMap := propPrettyMap,
    asetsJson := asetsJson, closureClasses := closureClasses, seqsJson := seqsJson,
    bridgeRegionsJson := certifiedBRs ++ openBRs, bridgeTransfersJson := bridgeTransfersJson,
    frontierSeqs := frontierSeqs
  }

end OpenTheory.Generative.Engine
