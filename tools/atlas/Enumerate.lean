import Lean

/-! # Atlas enumerator: every Mathlib (and TorchLean) structure as an assumption primitive

Run from the repository root (one process; it imports all of Mathlib):

    lake env lean --run tools/atlas/Enumerate.lean <out.json>

`tools/atlas/generate.py` calls it and writes the Lean files, the cards and the coverage
manifest from its output. The program walks the environment and finds every case of four
generators of the assumption space (docs/atlas.md):

* `hom`: every bundled map type `F` with a `FunLike F A B` instance (directly, or through
  `EquivLike`): `→+`, `→*`, `→ₗ[R]`, `→o`, `C(·,·)`, `≃ᵢ`, …, and every reducible alias of one
  (`SimpleGraph.Hom`, `Equiv.Perm`, `Module.End`, …). Each becomes
  `def Is<F> … (f : A → B) : Prop := Task.IsHom F f`.
* `quotient`: every definition returning a `Setoid α`. Each becomes
  `def Respects<s> … (f : α → Y) : Prop := Task.Respects s f`.
* `law`: every `Measure`- or `PMF`-valued definition under `Mathlib.Probability`. Each becomes
  `def Is<law> … (P : Measure α) : Prop := P = law …`.
* `kernel`: every `Kernel`-valued definition under `Mathlib.Probability`. Each becomes
  `def Is<kernel> … (κ : Kernel α β) : Prop := κ = kernel …`.
* `torchlean`: the constructors of TorchLean's operator, activation and optimizer types, and
  TorchLean's neural-network layers: every public definition of a `NN.Spec.Layers` module (losses
  excluded) that maps data over the scalar type to data over the scalar type (`torch-layer`;
  TorchLean's own building blocks of a layer, `layerBuildingBlocks`, are skipped), and its losses:
  every definition of `NN.Spec.Layers.Loss` that maps a prediction and a target to the scalar
  type (`torch-loss`, objective axis).

Each candidate declaration is printed with the delaborator and then **elaborated from its text**
in the loaded environment (four printing variants, from notation to fully explicit, until one
elaborates); only candidates that elaborate are kept (`status = "generated"`), the others are
reported with the error (`status = "failed"`). Structural exclusions are `status = "skipped"`
(dependent codomain, deprecated names). For `hom`, every ordered pair
`(F, G)` is then tested: when `F` coerces to `G` with the same underlying function (Mathlib's
`*HomClass` coercions), the theorem `Is<F> f → Is<G> f` is printed and elaborated, with the
proof `fun ⟨φ, h⟩ => ⟨φ, h⟩`. The kernel checks every kept statement again when the generated
files are compiled. -/

open Lean Meta Elab

namespace Atlas

/-! ## Names and printing -/

def capitalize (s : String) : String :=
  match s.toList with
  | c :: cs => String.ofList (c.toUpper :: cs)
  | [] => s

def lowerFirst (s : String) : String :=
  match s.toList with
  | c :: cs => String.ofList (c.toLower :: cs)
  | [] => s

def identChar (c : Char) : Bool := c.isAlphanum || c == '_'

/-- `ProbabilityTheory.Kernel.deterministic` ↦ `KernelDeterministic`. -/
def camel (n : Name) : String :=
  let drop := ["ProbabilityTheory", "MeasureTheory", "_root_"]
  let parts := n.components.filterMap fun c =>
    match c with
    | .str _ s => if drop.contains s then none else some (capitalize (String.ofList (s.toList.filter identChar)))
    | _ => none
  String.join parts

def isAsciiIdent (s : String) : Bool :=
  !s.isEmpty && s.all (fun c => identChar c || c == '\'' || c.toNat > 127) &&
    !(s.contains '✝') && !(s.startsWith "_") && !(s.front).isDigit

/-- A readable, unique binder name. -/
def cleanName (n : Name) (used : Std.HashSet String) : String := Id.run do
  let base := match n.eraseMacroScopes with
    | .str _ s => if isAsciiIdent s then s else "x"
    | _ => "x"
  let base := if ["fun", "at", "by", "do", "then", "else", "if", "let", "have", "show", "from",
    "in", "with", "where", "match", "λ", "Type", "Sort", "Prop"].contains base then base ++ "'" else base
  if !used.contains base then return base
  let mut i := 1
  while used.contains s!"{base}_{i}" do i := i + 1
  return s!"{base}_{i}"

def ppOpts : Options :=
  ({} : Options)
    |>.setBool `pp.unicode.fun true
    |>.setBool `pp.funBinderTypes true
    |>.set `pp.deepTerms.threshold (1000 : Nat)
    |>.setBool `pp.proofs true
    |>.setBool `pp.mvars true

def ppStr (e : Expr) : MetaM String := do
  let f ← ppExpr e
  return (f.pretty 1000000).replace "\n" " "

/-- Run `k` in the telescope of `ty`, with readable binder names (avoiding `reserved`). -/
def withCleanTelescope {α : Type} (ty : Expr) (reserved : List String)
    (k : Array Expr → Expr → MetaM α) : MetaM α :=
  forallTelescope ty fun xs body => do
    let mut lctx ← getLCtx
    let mut used : Std.HashSet String := Std.HashSet.ofList reserved
    for x in xs do
      let d := lctx.getFVar! x
      let nm := cleanName d.userName used
      used := used.insert nm
      lctx := lctx.setUserName x.fvarId! (Name.mkSimple nm)
    withLCtx lctx (← getLocalInstances) (k xs body)

/-- Universe parameters renamed `u_1 … u_n`; a parameter used as `Sort u` for a binder becomes
`u + 1` (so `α : Sort u` is read as `α : Type u`: `IsHom` is about maps between types). -/
def normalizeLevels (ps : List Name) (ty : Expr) : List Name × Expr × List Level := Id.run do
  let mut sorts : NameSet := {}
  let mut e := ty
  while e.isForall do
    match e.bindingDomain! with
    | .sort (.param u) => sorts := sorts.insert u
    | _ => pure ()
    e := e.bindingBody!
  -- parameters that do not occur in the type are set to `0`
  let occ := (collectLevelParams {} ty).params
  let live := ps.filter occ.contains
  let names := (List.range live.length).map fun i => Name.mkSimple s!"u_{i+1}"
  let lvls := ps.map fun p => match live.idxOf? p with
    | some i => if sorts.contains p then Level.succ (.param names[i]!) else Level.param names[i]!
    | none => Level.zero
  return (names, ty.instantiateLevelParams ps lvls, lvls)

def univText (us : List Name) : String :=
  if us.isEmpty then "" else ".{" ++ ", ".intercalate (us.map toString) ++ "}"

/-- Binder text: inst-implicit `[C]`; others explicit unless they occur in `keep`. -/
def binderText (x : Expr) (explicit : Bool) : MetaM String := do
  let d ← x.fvarId!.getDecl
  let ty ← ppStr d.type
  if d.binderInfo.isInstImplicit then return s!"[{ty}]"
  if explicit then return s!"({d.userName} : {ty})"
  return "{" ++ s!"{d.userName} : {ty}" ++ "}"

/-- Binder data of a telescope for a generated predicate on `target`. -/
structure Telescope where
  universes : List Name
  binders : Array String          -- binder texts, in order
  implicitBinders : Array String  -- the same with explicit binders made implicit
  explicitNames : Array String    -- names of the explicit binders, in order
  explicitIdx : Array Nat         -- their positions in the telescope
  deriving Inhabited

def mkTelescope (us : List Name) (xs : Array Expr) (occurs : Expr → Bool) (extra : Array Expr) :
    MetaM Telescope := do
  let mut st : CollectLevelParams.State := {}
  for x in xs do st := collectLevelParams st (← inferType x)
  for e in extra do st := collectLevelParams st e
  let us := us.filter st.params.contains
  let mut t : Telescope :=
    { universes := us, binders := #[], implicitBinders := #[], explicitNames := #[],
      explicitIdx := #[] }
  for h : i in [0:xs.size] do
    let x := xs[i]
    let d ← x.fvarId!.getDecl
    let explicit := !d.binderInfo.isInstImplicit && !occurs x
    t := { t with
      binders := t.binders.push (← binderText x explicit)
      implicitBinders := t.implicitBinders.push (← binderText x false) }
    if explicit then
      t := { t with
        explicitNames := t.explicitNames.push d.userName.toString
        explicitIdx := t.explicitIdx.push i }
  return t

def paren (s : String) : String :=
  if s.all (fun c => identChar c || c == '.' || (c.toNat > 127 && c != '→' && c != '⧸')) then s
  else s!"({s})"

def bindersStr (bs : Array String) : String := " ".intercalate bs.toList

/-! ## Elaborating generated text -/

structure ElabResult where
  ok : Bool
  env : Environment
  error : String

def elabText (env : Environment) (src : String) : IO ElabResult := do
  let opts := ({} : Options) |>.set `maxHeartbeats (100000 : Nat)
    |>.setBool `linter.unusedVariables false
  let (env', msgs) ← Elab.process src env opts
  if msgs.hasErrors then
    let errs ← msgs.toList.filter (·.severity == .error) |>.mapM (·.toString)
    let e := (String.intercalate " | " errs).replace "\n" " "
    return { ok := false, env := env, error := (e.take 400).toString }
  return { ok := true, env := env', error := "" }

/-- Modules declaring the constants used by `n` (type and value). -/
def usedModules (env : Environment) (n : Name) : Array String := Id.run do
  let some ci := env.find? n | return #[]
  let mut out : Std.HashSet String := {}
  for c in ci.getUsedConstantsAsSet do
    if let some idx := env.getModuleIdxFor? c then
      out := out.insert (env.header.moduleNames[idx.toNat]!).toString
  return out.toArray.qsort (· < ·)

def moduleOf (env : Environment) (n : Name) : String :=
  match env.getModuleIdxFor? n with
  | some idx => (env.header.moduleNames[idx.toNat]!).toString
  | none => ""

/-- `Mathlib.Algebra.Group.Hom.Defs` ↦ `Algebra`; TorchLean ↦ `TorchLean`. -/
def familyOf (m : String) : String :=
  match m.splitOn "." with
  | "Mathlib" :: top :: _ => top
  | "NN" :: _ => "TorchLean"
  | top :: _ => top
  | [] => "Other"

/-! ## Candidates -/

/-- One case found in the environment, with the declaration generated for it. -/
structure Cand where
  source : String
  key : Name                 -- the Mathlib constant (structure head, or definition)
  inst : Name := .anonymous  -- the `FunLike` instance (hom)
  name : Name := .anonymous  -- generated declaration
  decl : String := ""        -- its Lean source
  doc : String := ""         -- one-line description (Markdown)
  status : String := "found" -- found | generated | failed | skipped
  reason : String := ""
  tel : Telescope := default
  -- hom only: the (level-normalized) instance type and the side of the codomain
  instType : Expr := .sort .zero
  variant : Nat := 0          -- the printing variant used (`variantOpts`)
  argIdx : Nat := 0           -- predicates: the position of the map, measure or kernel
  equivLike : Bool := false  -- the instance is `FunLike`/`EquivLike` (codomain given directly)
  deriving Inhabited

def Cand.toJson (env : Environment) (c : Cand) : Json :=
  Json.mkObj [
    ("source", c.source), ("key", c.key.toString), ("instance", c.inst.toString),
    ("module", moduleOf env c.key), ("family", familyOf (moduleOf env c.key)),
    ("name", c.name.toString), ("status", c.status), ("reason", c.reason), ("doc", c.doc),
    ("decl", c.decl), ("explicit", Lean.toJson c.tel.explicitNames),
    ("modules", Lean.toJson (if c.status == "generated" then usedModules env c.name else #[]))]

def genNs : Name := `OpenTheory.Assumptions.Generated

/-- Skip internal and auxiliary declarations. -/
def isPublicDecl (n : Name) : Bool :=
  !n.isInternalDetail && !n.isInternal &&
    !(n.components.any fun c => match c with
      | .str _ s => s.startsWith "match_" || s.startsWith "proof_" || s.startsWith "eq_" ||
          s == "_unsafe_rec" || s.startsWith "_" || s == "rec" || s == "casesOn"
      | _ => true)

/-! ### hom: bundled maps with a `FunLike` (or `EquivLike`) instance -/

def homCandidates (env : Environment) : Array Cand := Id.run do
  let mut out := #[]
  for (n, ci) in env.constants.map₁.toList do
    unless isInstanceCore env n do continue
    let concl := ci.type.getForallBody
    let fn := concl.getAppFn
    let isDFun := fn.isConstOf `DFunLike
    -- `FunLike F α β` and `EquivLike E α β` have a nondependent codomain
    let direct := fn.isConstOf `FunLike || fn.isConstOf `EquivLike
    unless (isDFun || direct) && concl.getAppNumArgs == 3 do continue
    match concl.getAppArgs[0]!.getAppFn with
    | .const h _ =>
      out := out.push { source := "hom", key := h, inst := n, equivLike := direct,
                        instType := ci.type }
    | _ => pure ()  -- generic instances (`F` a variable) are not new types
  return out

/-- Reducible type aliases of bundled-map types (`SimpleGraph.Hom G G' := RelHom G.Adj G'.Adj`,
`Equiv.Perm α := α ≃ α`): they get the `FunLike` instance of the type they unfold to. -/
def aliasCandidates (env : Environment) (heads : NameSet) : Array Cand := Id.run do
  let mut out := #[]
  for (n, ci) in env.constants.map₁.toList do
    unless ci.isDefinition && isPublicDecl n do continue
    if heads.contains n || isInstanceCore env n then continue
    unless getReducibilityStatusCore env n == .reducible do continue
    unless ci.type.getForallBody.isSort do continue
    let some v := ci.value? | continue
    let rec body : Expr → Expr
      | .lam _ _ b _ => body b
      | e => e
    match (body v).getAppFn with
    | .const h _ => if heads.contains h then out := out.push { source := "hom", key := n }
    | _ => pure ()
  return out

/-- The `FunLike`/`EquivLike` instance type `∀ xs, FunLike (alias xs) α β` of an alias, found by
instance synthesis. -/
def aliasInstType (env : Environment) (c : Cand) : MetaM (Option Expr) := do
  let some ci := env.find? c.key | return none
  let us := ci.levelParams.map Level.param
  forallTelescope ci.type fun xs _ => do
    let F := mkAppN (.const c.key us) xs
    for cls in [`FunLike, `EquivLike] do
      let α ← mkFreshExprMVar none
      let β ← mkFreshExprMVar none
      let some cinfo := env.find? cls | continue
      let lvls ← cinfo.levelParams.mapM fun _ => mkFreshLevelMVar
      let goal := mkApp3 (.const cls lvls) F α β
      try
        let some _ ← synthInstance? goal | continue
        let goal ← instantiateMVars goal
        if goal.hasMVar then continue
        return some (← mkForallFVars xs goal)
      catch _ => continue
    return none

/-- The domain and nondependent codomain of a `DFunLike F α β` (`direct = false`), or of a
`FunLike F α β` / `EquivLike F α β` (`direct = true`). -/
def funLikeSides (concl : Expr) (equivLike : Bool) : Option (Expr × Expr × Expr) :=
  let args := concl.getAppArgs
  let F := args[0]!
  let α := args[1]!
  let β := args[2]!
  if equivLike then some (F, α, β)
  else match β with
    | .lam _ _ b _ => if b.hasLooseBVars then none else some (F, α, b)
    | _ => none

def isTypeLevel (e : Expr) : MetaM Bool := do
  match ← whnf (← inferType e) with
  | .sort l => return !(← isLevelDefEq l Level.zero)
  | _ => return false

def prepareHom (env : Environment) (c : Cand) (name : Name) : MetaM Cand := do
  let (ps, ty) ← if c.inst.isAnonymous then do
      let some t ← aliasInstType env c
        | return { c with status := "failed", reason := "no FunLike or EquivLike instance" }
      pure ((collectLevelParams {} t).params.toList, t)
    else do
      let some ci := env.find? c.inst | return { c with status := "failed", reason := "no instance" }
      pure (ci.levelParams, ci.type)
  let c := if c.inst.isAnonymous then { c with equivLike := true } else c
  let (us, ty, _) := normalizeLevels ps ty
  withCleanTelescope ty ["f"] fun xs concl => do
    let some (F, α, β) := funLikeSides concl c.equivLike
      | return { c with status := "skipped", reason := "dependent-codomain" }
    unless (← isTypeLevel α) && (← isTypeLevel β) do
      return { c with status := "skipped", reason := "not-types" }
    let tel ← mkTelescope us xs (fun x => α.containsFVar x.fvarId! || β.containsFVar x.fvarId!) #[F, α, β]
    let fTy ← ppStr (← mkArrow α β)
    let FTxt ← ppStr F
    let decl := s!"/-- `f` is a map of the Mathlib type `{FTxt}` (generated from `{c.key}`). -/\n" ++
      s!"def {name}{univText us} {bindersStr tel.binders} (f : {fTy}) : Prop :=\n" ++
      s!"  OpenTheory.Assumptions.Task.IsHom ({FTxt}) f"
    return { c with name, decl, tel, instType := ty, status := "found",
                    doc := s!"`f` is a map of type `{FTxt}`." }

/-! ### quotient, law, kernel: definitions with a given result type -/

def resultHead (ty : Expr) : Option Name :=
  match ty.getForallBody.getAppFn with
  | .const h _ => some h
  | _ => none

def underProbability (env : Environment) (n : Name) : Bool :=
  (moduleOf env n).startsWith "Mathlib.Probability"

def valueCandidates (env : Environment) : Array Cand := Id.run do
  let mut out := #[]
  for (n, ci) in env.constants.map₁.toList do
    unless ci.isDefinition || (match ci with | .opaqueInfo _ => true | _ => false) do continue
    unless isPublicDecl n do continue
    if isInstanceCore env n then continue
    match resultHead ci.type with
    | some `Setoid => out := out.push { source := "quotient", key := n }
    | some `MeasureTheory.Measure =>
      if underProbability env n then out := out.push { source := "law", key := n }
    | some `PMF =>
      if underProbability env n then out := out.push { source := "law", key := n }
    | some `ProbabilityTheory.Kernel =>
      if underProbability env n then out := out.push { source := "kernel", key := n }
    | _ => pure ()
  return out

def prepareValue (env : Environment) (c : Cand) (name : Name) : MetaM Cand := do
  let some ci := env.find? c.key | return { c with status := "failed", reason := "missing" }
  let (us, ty, lvls) := normalizeLevels ci.levelParams ci.type
  let reserved := ["f", "Y", "P", "κ"]
  withCleanTelescope ty reserved fun xs res => do
    let app := mkAppN (.const c.key lvls) xs
    let appTxt ← ppStr app
    let resArgs := res.getAppArgs
    match c.source with
    | "quotient" =>
      let α := resArgs[0]!
      let tel ← mkTelescope us xs (fun x => α.containsFVar x.fvarId!) #[app, res]
      let v := Name.mkSimple s!"u_{us.length + 1}"
      let tel := { tel with
        universes := us ++ [v]
        binders := tel.binders.push ("{Y : Type " ++ v.toString ++ "}") }
      let αTxt := paren (← ppStr α)
      let decl := s!"/-- `f` is constant on the classes of `{appTxt}` (generated from `{c.key}`). -/\n" ++
        s!"def {name}{univText tel.universes} {bindersStr tel.binders} (f : {αTxt} → Y) : Prop :=\n" ++
        s!"  OpenTheory.Assumptions.Task.Respects ({appTxt}) f"
      return { c with name, decl, tel, doc := s!"`f` is constant on the classes of `{appTxt}`." }
    | "kernel" =>
      let tel ← mkTelescope us xs (fun x => res.containsFVar x.fvarId!) #[app, res]
      let resTxt ← ppStr res
      let decl := s!"/-- The label kernel is `{appTxt}` (generated from `{c.key}`). -/\n" ++
        s!"def {name}{univText us} {bindersStr tel.binders} (κ : {resTxt}) : Prop :=\n" ++
        s!"  κ = {appTxt}"
      return { c with name, decl, tel, doc := s!"The label kernel is `{appTxt}`." }
    | _ => -- law: Measure or PMF
      if res.getAppFn.isConstOf `PMF then
        let α := resArgs[0]!
        let tel ← mkTelescope us xs (fun x => α.containsFVar x.fvarId!) #[app, res]
        let αTxt := paren (← ppStr α)
        let hasMS ← try pure (← synthInstance? (← mkAppM `MeasurableSpace #[α])).isSome
          catch _ => pure false
        let ms := if hasMS then "" else s!" [MeasurableSpace {αTxt}]"
        let decl := s!"/-- The input law is the law of the mass function `{appTxt}` (generated from `{c.key}`). -/\n" ++
          s!"def {name}{univText us} {bindersStr tel.binders}{ms} (P : MeasureTheory.Measure {αTxt}) : Prop :=\n" ++
          s!"  P = ({appTxt}).toMeasure"
        return { c with name, decl, tel, doc := s!"The input law is `{appTxt}` (a mass function)." }
      else
        let tel ← mkTelescope us xs (fun x => res.containsFVar x.fvarId!) #[app, res]
        let resTxt ← ppStr res
        let decl := s!"/-- The input law is `{appTxt}` (generated from `{c.key}`). -/\n" ++
          s!"def {name}{univText us} {bindersStr tel.binders} (P : {resTxt}) : Prop :=\n" ++
          s!"  P = {appTxt}"
        return { c with name, decl, tel, doc := s!"The input law is `{appTxt}`." }

/-! ### TorchLean: operators, activations, optimizer updates, layers -/

/-- A candidate layer of TorchLean: a public definition of a `NN.Spec.Layers` module that is not a
structure projection, losses (`NN.Spec.Layers.Loss`, objectives rather than layers) excluded, outside the `Internal` namespaces
and the activation kinds (the `torch-activation` source), that is not a derivative, a backward or
JVP pass, a linearization or a pass exposing intermediates. Whether it maps data to data is
checked on its type (`isLayerType`). -/
def isLayerCandidate (env : Environment) (n : Name) : Bool :=
  let m := moduleOf env n
  let s := n.toString.toLower
  m.startsWith "NN.Spec.Layers." && m != "NN.Spec.Layers.Loss" && isPublicDecl n &&
    !env.isProjectionFn n &&
    !(n.components.any (· == `Internal)) && !(`Activation.Kind).isPrefixOf n &&
    !(["backward", "jvp", "vjp", "deriv", "grad", "linearization", "intermediate"].any
      fun b => (s.splitOn b).length > 1)

/-- TorchLean's own building blocks of a layer, each with a layer that uses it: the core and the
bias broadcast of a convolution, the max and shifted exponentials of a numerically stable
softmax, the head split and merge of multi-head attention, the pair rotation of RoPE, the shared
normalization step, the associative combine of a selective scan, PyTorch parameter remaps. They
are skipped (`building block of <layer>`, a rule of `tools/atlas/exclusions.toml`): the layer is
generated, so the atlas shows layers, not their implementation steps. -/
def layerBuildingBlocks : List (Name × Name) := [
  (`Activation.maxVecSpec, `Activation.softmaxSpec),
  (`Activation.maxShiftedExpVecSpec, `Activation.softmaxSpec),
  (`Activation.softmaxVecSpec, `Activation.softmaxSpec),
  (`Activation.logSoftmaxVecSpec, `Activation.logSoftmaxSpec),
  (`Spec.splitHeadsSpec, `Spec.MultiHeadAttention.forward),
  (`Spec.combineHeadsSpec, `Spec.MultiHeadAttention.forward),
  (`Spec.hardMaskedMax?, `Spec.hardMaskedSoftmaxSpec),
  (`Spec.hardMaskedSoftmaxVecSpec, `Spec.hardMaskedSoftmaxSpec),
  (`Spec.convCoreSpec, `Spec.convSpec),
  (`Spec.convBiasBroadcastSpec, `Spec.convSpec),
  (`Spec.convBiasBroadcastDilatedSpec, `Spec.groupedConvSpec),
  (`Spec.groupedConvCoreSpec, `Spec.groupedConvSpec),
  (`Spec.groupedConvPackedCoreSpec, `Spec.groupedConvPackedSpec),
  (`Spec.groupedConvDenseWeights, `Spec.groupedConvSpec),
  (`Spec.broadcastChannel, `Spec.batchNorm),
  (`Spec.normalizeCore, `Spec.layerNorm),
  (`Spec.ropeRotatePairsSpec, `Spec.ropeApplySpec),
  (`Spec.GRUResetAfterSpec.ofPyTorch, `Spec.gruResetAfterCellSpec),
  (`Spec.DiagonalTransition.compose, `Spec.runDiagonalTransitions),
  (`Spec.ScalarAffineTransition.compose, `Spec.scalarAffineScan)]

/-- A candidate loss of TorchLean: a public definition of `NN.Spec.Layers.Loss` that is not a
derivative or a backward pass (`isLossType` checks its type). -/
def isLossCandidate (env : Environment) (n : Name) : Bool :=
  let s := n.toString.toLower
  moduleOf env n == "NN.Spec.Layers.Loss" && isPublicDecl n && !env.isProjectionFn n &&
    !(n.components.any (· == `Internal)) &&
    !(["backward", "jvp", "vjp", "deriv", "grad"].any fun b => (s.splitOn b).length > 1)

def torchCandidates (env : Environment) : Array Cand := Id.run do
  let mut out := #[]
  if let some (.inductInfo v) := env.find? `NN.IR.OpKind then
    for c in v.ctors do out := out.push { source := "torch-op", key := c }
  if let some (.inductInfo v) := env.find? `Activation.Kind then
    for c in v.ctors do out := out.push { source := "torch-activation", key := c }
  for (n, ci) in env.constants.map₁.toList do
    unless ci.isDefinition && isPublicDecl n do continue
    let m := moduleOf env n
    unless m.startsWith "NN.Runtime.Optim" || m.startsWith "NN.MLTheory.Optimization" do continue
    match n with
    | .str _ s => if s == "update" || s == "step" then
        out := out.push { source := "torch-optimizer", key := n }
    | _ => pure ()
  for (n, ci) in env.constants.map₁.toList do
    if ci.isDefinition && isLayerCandidate env n then
      out := out.push { source := "torch-layer", key := n }
    if ci.isDefinition && isLossCandidate env n then
      out := out.push { source := "torch-loss", key := n }
  return out

/-- Data over a scalar type: a type whose head is applied to one of the `scalars` first (a
`Tensor α s`, a `TensorPack α ss`, a parameter or state structure `LSTMSpec α …`), or a product
of data. A tensor of naturals (a shape) or of booleans (a mask) is not data. -/
partial def isDataType (scalars : Array Expr) (e : Expr) : Bool :=
  let e := e.consumeTypeAnnotations
  if e.isAppOfArity ``Prod 2 then isDataType scalars e.appFn!.appArg! && isDataType scalars e.appArg!
  else match e.getAppFn, e.getAppArgs with
    | .const _ _, args => args.size > 0 && scalars.contains args[0]!
    | _, _ => false

/-- A layer maps data to data: some explicit argument and the result are data over a scalar type
variable of the declaration (a binder `α : Type`). -/
def isLayerType (ty : Expr) : MetaM Bool :=
  forallTelescope ty fun xs body => do
    let mut scalars := #[]
    let mut hasInput := false
    for x in xs do
      let d ← x.fvarId!.getDecl
      if d.type.isType then scalars := scalars.push x
      if d.binderInfo == .default && isDataType scalars d.type then hasInput := true
    return hasInput && isDataType scalars body

/-- A loss maps a prediction and a target to the scalar type: the result is a scalar type variable
of the declaration and at least two explicit arguments are data over it or the scalar itself. -/
def isLossType (ty : Expr) : MetaM Bool :=
  forallTelescope ty fun xs body => do
    let mut scalars := #[]
    let mut inputs := 0
    for x in xs do
      let d ← x.fvarId!.getDecl
      if d.type.isType then scalars := scalars.push x
      let t := d.type.consumeTypeAnnotations
      if d.binderInfo == .default && (isDataType scalars t || scalars.contains t) then
        inputs := inputs + 1
    return inputs ≥ 2 && scalars.contains body.consumeTypeAnnotations

/-- `Spec.MultiHeadAttention.forward` ↦ `MultiHeadAttentionForward`, `Activation.leakyReluSpec` ↦
`LeakyRelu`: the name without TorchLean's `Spec`/`Activation` namespaces and `Spec` suffix. -/
def layerCamel (n : Name) : String :=
  let parts := n.components.filterMap fun c => match c with
    | .str _ s => if s == "Spec" || s == "Activation" then none else some s
    | _ => none
  let parts := match parts.reverse with
    | last :: rest =>
      let last := if last.endsWith "Spec" && last.length > 4 then
        String.ofList (last.toList.take (last.length - 4)) else last
      (last :: rest).reverse
    | [] => []
  String.join (parts.map fun s => capitalize (String.ofList (s.toList.filter identChar)))

/-- Binder types without `optParam`/`autoParam` (a default argument becomes a parameter). -/
def stripDefaults : Expr → Expr
  | .forallE n d b bi => .forallE n d.consumeTypeAnnotations (stripDefaults b) bi
  | e => e

/-- A primitive "the object `v` is `const` applied to its leading implicit parameters" (and, for
an activation, to the constructor): `def name {params} (v : rest) : Prop := v = const …`. -/
def prepareFixed (env : Environment) (c : Cand) (name : Name) (const : Name) (ctor : Option Name)
    (var : String) (what : String) (strip : Bool := false) (bare : Bool := false) : MetaM Cand := do
  let some ci := env.find? const | return { c with status := "failed", reason := s!"missing {const}" }
  let (us, ty, lvls) := normalizeLevels ci.levelParams (if strip then stripDefaults ci.type else ci.type)
  withCleanTelescope ty [var] fun xs body => do
    -- split at the constructor argument (activation) or at the first explicit binder
    let mut j := xs.size
    for h : i in [0:xs.size] do
      let d ← xs[i].fvarId!.getDecl
      let isSplit ← match ctor with
        | some k => do
          let some kty := (env.find? k).map (·.type) | pure false
          pure (d.type == kty)
        | none => pure (d.binderInfo == .default)
      if isSplit then
        j := i
        break
    let params := xs.extract 0 j
    let rest := xs.extract (if ctor.isSome then j + 1 else j) xs.size
    let fnTy ← mkForallFVars rest body
    let head := mkAppN (.const const lvls) params
    let app := match ctor with
      | some k => mkApp head (.const k [])
      | none => head
    let tel ← mkTelescope us params (fun x => fnTy.containsFVar x.fvarId!) #[fnTy, app]
    -- `bare`: the constant with a hole per leading parameter, elaborated from the type of `var`
    -- (`@` keeps default and automatic arguments unfilled: they stay arguments of `var`)
    let appTxt ← if bare then pure const.toString else ppStr app
    let rhs := if bare then "@" ++ const.toString ++ String.join (List.replicate params.size " _")
      else appTxt
    let decl := s!"/-- {what} is `{appTxt}` (generated from `{c.key}`). -/\n" ++
      s!"def {name}{univText tel.universes} {bindersStr tel.binders} ({var} : {← ppStr fnTy}) : Prop :=\n" ++
      s!"  {var} = {rhs}"
    return { c with name, decl, tel, doc := s!"{what} is `{appTxt}`." }

def prepareTorch (env : Environment) (c : Cand) (name : Name) : MetaM Cand := do
  match c.source with
  | "torch-op" =>
    let tag := `NN.IR.OpTag ++ Name.mkSimple c.key.getString!
    let decl := s!"/-- The TorchLean IR graph `g` has an operator node `{c.key.getString!}` " ++
      s!"(generated from `{c.key}`). -/\n" ++
      s!"def {name} (g : NN.IR.Graph) : Prop :=\n  ∃ n ∈ g.nodes, n.kind.opTag = {tag}"
    return { c with name, decl, doc := s!"The IR graph has a `{c.key.getString!}` node." }
  | "torch-activation" =>
    prepareFixed env c name `Activation.Kind.applySpec c.key "σ" "The activation"
  | "torch-layer" =>
    let some ci := env.find? c.key | return { c with status := "failed", reason := "missing" }
    unless ← isLayerType ci.type do return { c with status := "failed", reason := "not a layer" }
    prepareFixed env c name c.key none "f" "The layer" (strip := true) (bare := true)
  | "torch-loss" =>
    let some ci := env.find? c.key | return { c with status := "failed", reason := "missing" }
    unless ← isLossType ci.type do return { c with status := "failed", reason := "not a loss" }
    prepareFixed env c name c.key none "loss" "The loss" (strip := true) (bare := true)
  | _ => prepareFixed env c name c.key none "u" "The update map"

/-! ### Unbundled predicates on a function, a measure or a kernel -/

/-- The source of a `Prop`-valued declaration with an explicit argument (without a default value)
that is a map `α → β` (`predicate`), a measure (`measure-predicate`) or a kernel
(`kernel-predicate`): the first such argument is the object; with its position. The other
explicit arguments become parameters of the generated definition, placed before the object. -/
def predSource (ty : Expr) : Option (String × Nat) :=
  let rec go (e : Expr) (i : Nat) (acc : Array (Expr × Nat)) : Option (Array (Expr × Nat)) :=
    match e with
    | .forallE _ d b bi =>
      let defaulted := d.isOptParam || d.isAutoParam
      go b (i + 1) (if bi == .default && !defaulted then acc.push (d, i) else acc)
    | .sort .zero => some acc
    | _ => none
  let kind (d : Expr) : Option String :=
    match d.getAppFn with
    | .const `MeasureTheory.Measure _ => some "measure-predicate"
    | .const `ProbabilityTheory.Kernel _ => some "kernel-predicate"
    | _ => match d with
      | .forallE _ _ b _ => if b.hasLooseBVar 0 then none else some "predicate"
      | _ => none
  -- the object is the first explicit argument that is a map, a measure or a kernel
  match go ty 0 #[] with
  | some acc => acc.findSome? fun (d, i) => (kind d).map (·, i)
  | none => none

def predCandidates (env : Environment) : Array Cand := Id.run do
  let mut out := #[]
  for (n, ci) in env.constants.map₁.toList do
    let ok := match ci with
      | .defnInfo _ | .opaqueInfo _ | .inductInfo _ => true
      | _ => false
    unless ok && isPublicDecl n do continue
    if isInstanceCore env n then continue
    let m := moduleOf env n
    unless m.startsWith "Mathlib." || m.startsWith "Init." do continue
    if let some (src, i) := predSource ci.type then
      out := out.push { source := src, key := n, argIdx := i }
  return out

def preparePred (env : Environment) (c : Cand) (name : Name) : MetaM Cand := do
  let some ci := env.find? c.key | return { c with status := "failed", reason := "missing" }
  let (us, ty, lvls) := normalizeLevels ci.levelParams (stripDefaults ci.type)
  withCleanTelescope ty [] fun xs _ => do
    let x := xs[c.argIdx]!
    let params := xs.eraseIdx! c.argIdx
    let xTy ← inferType x
    for p in params do
      if (← inferType p).containsFVar x.fvarId! then
        return { c with status := "skipped", reason := "dependent-parameter" }
    if c.source == "predicate" then
      let .forallE _ a b _ := xTy | return { c with status := "skipped", reason := "not-a-map" }
      if b.hasLooseBVars then return { c with status := "skipped", reason := "dependent-codomain" }
      unless (← isTypeLevel a) && (← isTypeLevel b) do
        return { c with status := "skipped", reason := "not-types" }
    let app := mkAppN (.const c.key lvls) xs
    let tel ← mkTelescope us params (fun p => xTy.containsFVar p.fvarId!) #[xTy, app]
    let xName := (← x.fvarId!.getDecl).userName.toString
    let appTxt ← ppStr app
    -- `_root_`: a generated name in an enclosing namespace (`…Generated.Task.IsLinearMap`, the
    -- bundled `LinearMap`) must not capture the Mathlib predicate (`IsLinearMap`)
    let appTxt := if appTxt.startsWith (c.key.toString ++ " ") then "_root_." ++ appTxt else appTxt
    let decl := s!"/-- `{xName}` satisfies `{appTxt}` (generated from `{c.key}`). -/\n" ++
      s!"def {name}{univText tel.universes} {bindersStr tel.binders} ({xName} : {← ppStr xTy}) : Prop :=\n" ++
      s!"  {appTxt}"
    return { c with name, decl, tel, doc := s!"`{xName}` satisfies `{appTxt}`." }

/-- Mathlib lemmas and instances whose conclusion is a predicate of `keys` and with a binder
whose type is one too (cheap syntactic filter). -/
def implicationLemmas (env : Environment) (keys : NameSet) : Array Name := Id.run do
  let mut out := #[]
  for (n, ci) in env.constants.map₁.toList do
    let ok := match ci with
      | .thmInfo _ => true
      | .defnInfo _ => isInstanceCore env n
      | _ => false
    unless ok && isPublicDecl n && !Linter.isDeprecated env n do continue
    let some h := ci.type.getForallBody.getAppFn.constName? | continue
    unless keys.contains h do continue
    let rec hyp : Expr → Bool
      | .forallE _ d b _ => (match d.getAppFn.constName? with
          | some k => keys.contains k
          | none => false) || hyp b
      | _ => false
    if hyp ci.type then out := out.push n
  return out

/-- Mathlib lemmas whose conclusion is a function predicate of `keys` applied to `⇑φ`. -/
def coeLemmas (env : Environment) (keys : NameSet) : Array Name := Id.run do
  let mut out := #[]
  for (n, ci) in env.constants.map₁.toList do
    unless (match ci with | .thmInfo _ => true | _ => false) && isPublicDecl n do continue
    if Linter.isDeprecated env n then continue
    let body := ci.type.getForallBody
    let some h := body.getAppFn.constName? | continue
    unless keys.contains h && body.isApp do continue
    if body.getAppArgs.any (·.getAppFn.isConstOf `DFunLike.coe) then out := out.push n
  return out

/-- In the clean telescope of the lemma `L`: if it states `P … x → Q … x` (one hypothesis on the
object `x`; the other hypotheses are instances or side conditions on the parameters, kept as
hypotheses of the theorem), the text of the theorem `SatP … x → SatQ … x`, proved by `L`, and
the side conditions. -/
def predEdge (env : Environment) (keyMap : Std.HashMap Name Cand) (L : Name) :
    MetaM (Option (Cand × Cand × String × Array String)) := do
  let some ci := env.find? L | return none
  let (us, ty, _) := normalizeLevels ci.levelParams (stripDefaults ci.type)
  withCleanTelescope ty ["h"] fun xs body => do
    let some qk := body.getAppFn.constName? | return none
    let some Q := keyMap[qk]? | return none
    let some x := body.getAppArgs[Q.argIdx]? | return none
    unless x.isFVar do return none
    let mut j? : Option Nat := none
    for h : i in [0:xs.size] do
      let t ← inferType xs[i]
      if let some pk := t.getAppFn.constName? then
        if let some P := keyMap[pk]? then
          if pk != qk && t.getAppArgs[P.argIdx]? == some x && j?.isNone then j? := some i
    let some j := j? | return none
    let hTy ← inferType xs[j]!
    let some P := keyMap[hTy.getAppFn.constName!]? | return none
    -- other hypotheses: instances and side conditions on the parameters, never on the object
    let mut conds : Array Nat := #[]
    for h : i in [0:xs.size] do
      if i == j then continue
      let t ← inferType xs[i]
      if i > j && t.containsFVar xs[j]!.fvarId! then return none
      if ← isProp t then
        if t.containsFVar x.fvarId! then return none
        unless (← xs[i].fvarId!.getDecl).binderInfo.isInstImplicit do conds := conds.push i
    let pArgs := hTy.getAppArgs.eraseIdx! P.argIdx
    let qArgs := body.getAppArgs.eraseIdx! Q.argIdx
    unless pArgs.size == P.tel.binders.size && qArgs.size == Q.tel.binders.size do return none
    let others := (xs.toList.zipIdx.filter (·.2 != j)).map (·.1) |>.toArray
    let otherIdx := ((List.range xs.size).filter (· != j)).toArray
    let tel ← mkTelescope us others (fun _ => true) #[body, hTy]
    let mut binders := #[]
    for h : k in [0:others.size] do
      let txt ← if conds.contains otherIdx[k]! then binderText others[k] true
        else pure tel.implicitBinders[k]!
      binders := binders.push txt
    let pTxt ← P.tel.explicitIdx.mapM fun i => do pure (paren (← ppStr pArgs[i]!))
    let qTxt ← Q.tel.explicitIdx.mapM fun i => do pure (paren (← ppStr qArgs[i]!))
    let xTxt ← ppStr x
    let mut proof := #[]
    for h : i in [0:xs.size] do
      let name := (← xs[i].fvarId!.getDecl).userName.toString
      proof := proof.push (if i == j then "h" else if conds.contains i then name else "_")
    let condTxt ← conds.mapM fun i => do ppStr (← inferType xs[i]!)
    let thm := P.name ++ Name.mkSimple (lowerFirst Q.name.getString!)
    let under := if condTxt.isEmpty then "" else
      s!", when {", ".intercalate (condTxt.toList.map (s!"`{·}`"))}"
    let decl := s!"/-- `{P.key}` implies `{Q.key}`{under} (Mathlib `{L}`). -/\n" ++
      s!"theorem {thm}{univText tel.universes} {bindersStr binders}\n" ++
      s!"    (h : {" ".intercalate ([P.name.toString] ++ pTxt.toList ++ [xTxt])}) :\n" ++
      s!"    {" ".intercalate ([Q.name.toString] ++ qTxt.toList ++ [xTxt])} :=\n" ++
      s!"  @_root_.{L} {" ".intercalate proof.toList}"
    return some (P, Q, decl, condTxt)

/-- In the clean telescope of the bundled-map type `F`: if the lemma `L` states `Q … ⇑φ` for
every `φ : F`, the text of the theorem `IsF … f → SatQ … f`. -/
def homPredEdge (env : Environment) (keyMap : Std.HashMap Name Cand) (c : Cand) (fTxt : String)
    (F α β : Expr) (L : Name) : MetaM (Option (Cand × String)) := do
  let some ci := env.find? L | return none
  withLocalDeclD `φ F fun φ => do
    let lv ← ci.levelParams.mapM fun _ => mkFreshLevelMVar
    let (ys, bis, concl) ← forallMetaTelescope (ci.type.instantiateLevelParams ci.levelParams lv)
    let some Q := keyMap[concl.getAppFn.constName!]? | return none
    let some coe := concl.getAppArgs[Q.argIdx]? | return none
    unless coe.getAppFn.isConstOf `DFunLike.coe do return none
    let φm := coe.appArg!
    unless φm.isMVar do return none
    unless ← isDefEq (← inferType φm) F do return none
    unless ← isDefEq φm φ do return none
    unless ← isDefEq (← inferType coe) (← mkArrow α β) do return none
    for h : i in [0:ys.size] do
      let y := ys[i]
      if (← instantiateMVars y).isMVar then
        let yTy ← instantiateMVars (← inferType y)
        -- instance arguments, also those bound implicitly (class projections bind them `{}`)
        if bis[i]!.isInstImplicit || (← isClass? yTy).isSome then
          let some inst ← synthInstance? yTy | return none
          unless ← isDefEq y inst do return none
        else return none
    let concl ← instantiateMVars concl
    if concl.hasMVar then return none
    let qArgs := concl.getAppArgs.eraseIdx! Q.argIdx
    unless qArgs.size == Q.tel.binders.size do return none
    if qArgs.any (·.containsFVar φ.fvarId!) then return none
    let qTxt ← Q.tel.explicitIdx.mapM fun i => do pure (paren (← ppStr qArgs[i]!))
    let mut proof := #[]
    for y in ys do
      proof := proof.push (if (← instantiateMVars y) == φ then "φ" else "_")
    let thm := c.name ++ Name.mkSimple (lowerFirst Q.name.getString!)
    let decl := s!"/-- A map of type `{c.key}` satisfies `{Q.key}` (Mathlib `{L}`). -/\n" ++
      s!"theorem {thm}{univText c.tel.universes} {bindersStr c.tel.implicitBinders} " ++
      "{f : " ++ fTxt ++ "}\n" ++
      s!"    (h : {" ".intercalate ([c.name.toString] ++ c.tel.explicitNames.toList ++ ["f"])}) :\n" ++
      s!"    {" ".intercalate ([Q.name.toString] ++ qTxt.toList ++ ["f"])} :=\n" ++
      s!"  by obtain ⟨φ, rfl⟩ := h; exact @_root_.{L} {" ".intercalate proof.toList}"
    return some (Q, decl)

/-! ## hom inclusions -/

/-- Run `x` with a fresh heartbeat budget; `none` on any failure. -/
def budget {α : Type} (n : Nat) (x : MetaM α) : MetaM (Option α) := do
  let s ← saveState
  -- `tryCatchRuntimeEx`: a heartbeat timeout is a runtime exception, which `try` does not catch
  tryCatchRuntimeEx
    (do
      let r ← withTheReader Core.Context
        (fun c => { c with maxHeartbeats := n * 1000 }) (withCurrHeartbeats x)
      return some r)
    (fun _ => do
      s.restore
      return none)

/-- Canonical terms tried for an explicit parameter of the target type that unification leaves
open (the identity ring map of a linear map). -/
def canonicalFill (m : Expr) : MetaM Bool := do
  for c in [`RingHom.id, `MonoidHom.id, `AddMonoidHom.id] do
    let s ← saveState
    try
      let t ← mkConstWithFreshMVarLevels c
      let (args, _, _) ← forallMetaTelescopeReducing (← inferType t)
      let e := mkAppN t args
      if ← isDefEq (← inferType m) (← inferType e) then
        if ← isDefEq m e then
          -- remaining arguments must be instances
          for a in args do
            let a ← instantiateMVars a
            if a.isMVar then
              let inst ← synthInstance (← inferType a)
              unless ← isDefEq a inst do throwError "inst"
          return true
      s.restore
    catch _ => s.restore
  return false

/-- In the clean telescope of `F` (fvars `xs`, sides `α β`), test whether every `φ : F` coerces
to the target type `G` (instance type `gTy`, explicit positions `gIdx`) with the same function.
Returns the texts of `G`'s explicit arguments. -/
def edgeArgs (xs : Array Expr) (F α β : Expr) (gTy : Expr) (gEquiv : Bool) (gIdx : Array Nat) :
    MetaM (Option (Array String)) := do
  let ps := (collectLevelParams {} gTy).params.toList
  let gTy := gTy.instantiateLevelParams ps (← ps.mapM fun _ => mkFreshLevelMVar)
  let (ys, bis, concl) ← forallMetaTelescope gTy
  let some (G, α', β') := funLikeSides concl gEquiv | return none
  unless ← isDefEq α' α do return none
  unless ← isDefEq β' β do return none
  -- explicit parameters: from the source telescope, by type
  for i in gIdx do
    let y := ys[i]!
    if (← instantiateMVars y).isMVar then
      let mut done := false
      for x in xs do
        unless done do
          let d ← x.fvarId!.getDecl
          if d.binderInfo.isInstImplicit then continue
          let s ← saveState
          if (← isDefEq (← inferType y) d.type) && (← isDefEq y x) then done := true
          else s.restore
      unless done do
        unless ← canonicalFill y do return none
  for h : i in [0:ys.size] do
    let y := ys[i]
    if (← instantiateMVars y).isMVar then
      if bis[i]!.isInstImplicit then
        let some inst ← synthInstance? (← instantiateMVars (← inferType y)) | return none
        unless ← isDefEq y inst do return none
      else return none
  let G ← instantiateMVars G
  if G.hasMVar then return none
  if ← isDefEq F G then return none
  let ok ← withLocalDeclD `φ F fun φ => do
    match ← coerceSimple? φ G with
    | .some e =>
      let lhs ← mkAppM `DFunLike.coe #[e]
      let rhs ← mkAppM `DFunLike.coe #[φ]
      isDefEq lhs rhs
    | _ => return false
  unless ok do return none
  let args ← gIdx.mapM fun i => do ppStr (← instantiateMVars ys[i]!)
  return some args


/-! ## Main -/

/-- Printing variants, tried in order until the printed declaration elaborates: with notation,
without notation, with explicit universes, fully explicit (`@f` everywhere). -/
def variantOpts : Nat → Options
  | 0 => ppOpts
  | 1 => ppOpts.setBool `pp.notation false
  | 2 => (ppOpts.setBool `pp.notation false).setBool `pp.universes true
  | _ => ((ppOpts.setBool `pp.notation false).setBool `pp.universes true).setBool `pp.explicit true

def runMeta {α : Type} (env : Environment) (x : MetaM α) (variant : Nat := 0) : IO α := do
  let opts := variantOpts variant
  let ctx : Core.Context := { fileName := "<atlas>", fileMap := default,
                              maxHeartbeats := 400000 * 1000, options := opts }
  let (r, _) ← (x.run' {} {}).toIO ctx { env }
  return r

def uniqueName (used : Std.HashSet Name) (n : Name) : Name := Id.run do
  if !used.contains n then return n
  let mut i := 2
  while used.contains (n.appendIndexAfter i) do i := i + 1
  return n.appendIndexAfter i

def roots : Array Import :=
  #[`Mathlib, `Assumptions.Task, `Assumptions.Population].map ({ module := · })

end Atlas

open Atlas in
unsafe def main (args : List String) : IO UInt32 := do
  let out := args.headD "tools/atlas/enumeration.json"
  let extra := (args.drop 1).map (fun m => ({ module := m.toName } : Import))
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let t0 ← IO.monoMsNow
  let env0 ← importModules (roots ++ extra.toArray) {} (loadExts := true)
  IO.eprintln s!"[atlas] imported in {(← IO.monoMsNow) - t0} ms"
  -- 1. find
  let homs := homCandidates env0
  let heads := homs.foldl (fun s c => s.insert c.key) ({} : NameSet)
  let mut cands := homs ++ aliasCandidates env0 heads ++ valueCandidates env0 ++
    torchCandidates env0 ++ predCandidates env0
  cands := cands.qsort fun a b => a.source < b.source || (a.source == b.source &&
    (a.key.toString < b.key.toString || (a.key == b.key && a.inst.toString < b.inst.toString)))
  if let some lim := (← IO.getEnv "ATLAS_LIMIT").bind String.toNat? then
    let srcs := ["hom", "quotient", "law", "kernel", "torch-op", "torch-activation",
      "torch-optimizer", "torch-layer", "torch-loss", "predicate", "measure-predicate", "kernel-predicate"]
    cands := srcs.foldl (fun acc s => acc ++ ((cands.filter (·.source == s)).extract 0 lim)) #[]
  IO.eprintln s!"[atlas] {cands.size} candidates"
  -- 2. name and print
  let mut used : Std.HashSet Name := {}
  let mut prepared := #[]
  let homHeads := cands.filter (·.source == "hom") |>.map (·.key)
  for c in cands do
    let base := match c.source with
      | "hom" =>
        let dup := (homHeads.filter (· == c.key)).size > 1
        genNs ++ `Task ++ Name.mkSimple ("Is" ++ camel c.key ++
          (if dup then "Of" ++ camel (Name.mkSimple (c.inst.components.getLast!.toString)) else ""))
      | "quotient" => genNs ++ `Task ++ Name.mkSimple ("Respects" ++ camel c.key)
      | "kernel" => genNs ++ `Task ++ Name.mkSimple ("Is" ++ camel c.key)
      | "torch-op" => genNs ++ `Architecture ++ Name.mkSimple ("UsesOp" ++ capitalize c.key.getString!)
      | "torch-activation" => genNs ++ `Architecture ++ Name.mkSimple ("IsActivation" ++ capitalize c.key.getString!)
      | "torch-layer" => genNs ++ `Architecture ++ Name.mkSimple ("IsLayer" ++ layerCamel c.key)
      | "torch-loss" => genNs ++ `Objective ++ Name.mkSimple ("IsLoss" ++ layerCamel c.key)
      | "torch-optimizer" => genNs ++ `Algorithm ++ Name.mkSimple ("Is" ++ camel c.key)
      | "predicate" | "kernel-predicate" => genNs ++ `Task ++ Name.mkSimple ("Sat" ++ camel c.key)
      | "measure-predicate" => genNs ++ `Population ++ Name.mkSimple ("Sat" ++ camel c.key)
      | _ => genNs ++ `Population ++ Name.mkSimple ("Is" ++ camel c.key)
    let name := uniqueName used base
    used := used.insert name
    -- a deprecated Mathlib name is superseded by another case: skipped (exclusion rule)
    if Linter.isDeprecated env0 c.key || (!c.inst.isAnonymous && Linter.isDeprecated env0 c.inst) then
      prepared := prepared.push #[{ c with status := "skipped", reason := "deprecated" }]
      continue
    -- a building block of a TorchLean layer is skipped: the layer is generated (exclusion rule)
    if c.source == "torch-layer" then
      if let some (_, layer) := layerBuildingBlocks.find? (·.1 == c.key) then
        let reason := s!"building block of {layer}"
        prepared := prepared.push #[{ c with status := "skipped", reason }]
        continue
    let mut variants := #[]
    for variant in [0, 1, 2, 3] do
      let c' ← try
          runMeta env0 (variant := variant)
            (if c.source == "hom" then prepareHom env0 c name
             else if c.source.startsWith "torch" then prepareTorch env0 c name
             else if c.source.endsWith "predicate" then preparePred env0 c name
             else prepareValue env0 c name)
        catch e => pure { c with status := "failed", reason := s!"print: {e}" }
      let c' := if c'.status == "found" &&
          (c'.decl.contains '✝' || (c'.decl.splitOn "?m.").length > 1) then
        { c' with status := "failed", reason := "inaccessible or metavariable in printed term" } else c'
      variants := variants.push { c' with variant }
    -- an alias without a `FunLike`/`EquivLike` instance is not a bundled-map type, and a
    -- definition that does not map data to data (to the scalar type) is not a layer (a loss):
    -- not a case
    unless variants.all (fun v => v.reason == "no FunLike or EquivLike instance" ||
        v.reason == "not a layer" || v.reason == "not a loss") do
      prepared := prepared.push variants
  -- 3. elaborate the printed text
  let mut env := env0
  let mut done := #[]
  let t1 ← IO.monoMsNow
  for vs in prepared do
    -- the printing variants in order (`variantOpts`)
    let mut result : Option Cand := none
    let mut firstError : Option Cand := none
    for c in vs do
      if c.status != "found" then
        if firstError.isNone then firstError := some c
        continue
      let r ← elabText env c.decl
      if r.ok then
        env := r.env
        result := some { c with status := "generated" }
        break
      else if firstError.isNone then
        firstError := some { c with status := "failed", reason := r.error }
    done := done.push (result.getD (firstError.getD vs[0]!))
  IO.eprintln s!"[atlas] elaborated {done.size} in {(← IO.monoMsNow) - t1} ms; generated {(done.filter (·.status == "generated")).size}"
  -- 4. hom inclusions
  let homs := done.filter fun c => c.source == "hom" && c.status == "generated"
  let mut edges : Array Json := #[]
  let mut nTried := 0
  let t2 ← IO.monoMsNow
  for c in homs do
    let found ← runMeta env0 (variant := c.variant) do
      withCleanTelescope c.instType ["f"] fun xs concl => do
        let some (F, α, β) := funLikeSides concl c.equivLike | return #[]
        let mut acc := #[]
        for g in homs do
          if g.name == c.name then continue
          match ← budget 2000 (edgeArgs xs F α β g.instType g.equivLike g.tel.explicitIdx) with
          | some (some a) => acc := acc.push (g, a)
          | _ => pure ()
        return acc
    for (g, gArgs) in found do
      nTried := nTried + 1
      let thm := c.name ++ Name.mkSimple (lowerFirst g.name.getString!)
      let lhs := " ".intercalate ((c.tel.explicitNames.toList) ++ ["f"])
      let rhs := " ".intercalate ((gArgs.toList.map paren) ++ ["f"])
      let decl := s!"/-- A map of type `{c.key}` is a map of type `{g.key}` (same function). -/\n" ++
        s!"theorem {thm}{univText c.tel.universes} {bindersStr c.tel.implicitBinders} " ++
        "{f : " ++ (← runMeta env0 (variant := c.variant) (withCleanTelescope c.instType ["f"] fun _ concl => do
            let some (_, α, β) := funLikeSides concl c.equivLike | return "_"
            ppStr (← mkArrow α β))) ++ "}\n" ++
        s!"    (h : {c.name} {lhs}) : {g.name} {rhs} :=\n  match h with | ⟨φ, h⟩ => ⟨φ, h⟩"
      let r ← elabText env decl
      if r.ok then
        env := r.env
        edges := edges.push (Json.mkObj [("from", c.name.toString), ("to", g.name.toString),
          ("name", thm.toString), ("decl", decl), ("family", familyOf (moduleOf env0 c.key)),
          ("dir", "HomEdges"), ("modules", Lean.toJson (usedModules env thm))])
      else
        edges := edges.push (Json.mkObj [("from", c.name.toString), ("to", g.name.toString),
          ("name", ""), ("error", r.error)])
  IO.eprintln s!"[atlas] {nTried} inclusions passed the prefilter, {(edges.filter (·.getObjValD "name" != Json.str "")).size} elaborated, in {(← IO.monoMsNow) - t2} ms"
  -- 4b. predicate inclusions: Mathlib lemmas `P … x → Q … x`, and bundled maps to predicates
  let preds := done.filter fun c => c.source.endsWith "predicate" && c.status == "generated"
  let keyMap : Std.HashMap Name Cand := preds.foldl (fun m c => m.insert c.key c) {}
  let keys : NameSet := preds.foldl (fun s c => s.insert c.key) {}
  let t3 ← IO.monoMsNow
  let lemmas := implicationLemmas env0 keys
  let found ← runMeta env0 do
    let mut acc := #[]
    for L in lemmas do
      if let some (some r) ← budget 2000 (predEdge env0 keyMap L) then acc := acc.push r
    -- an unconditional proof of a pair first
    return acc.qsort fun a b => a.2.2.2.size < b.2.2.2.size
  let mut donePairs : Std.HashSet (Name × Name) := {}
  let mut usedThm : Std.HashSet Name := {}
  let mut nPred := 0
  for (P, Q, decl, conds) in found do
    if donePairs.contains (P.name, Q.name) then continue
    let thm := P.name ++ Name.mkSimple (lowerFirst Q.name.getString!)
    if usedThm.contains thm then continue
    let r ← elabText env decl
    if r.ok then
      env := r.env
      donePairs := donePairs.insert (P.name, Q.name)
      usedThm := usedThm.insert thm
      nPred := nPred + 1
      edges := edges.push (Json.mkObj [("from", P.name.toString), ("to", Q.name.toString),
        ("name", thm.toString), ("decl", decl), ("family", familyOf (moduleOf env0 P.key)),
        ("dir", "PredEdges"), ("conditions", Lean.toJson conds),
        ("modules", Lean.toJson (usedModules env thm))])
  IO.eprintln s!"[atlas] {lemmas.size} lemmas scanned, {found.size} implications between predicates, {nPred} kept, in {(← IO.monoMsNow) - t3} ms"
  let t4 ← IO.monoMsNow
  let funKeys : NameSet := preds.foldl (fun s c => if c.source == "predicate" then s.insert c.key else s) {}
  let coes := coeLemmas env0 funKeys
  let mut nHomPred := 0
  for c in homs do
    let res ← runMeta env0 (variant := c.variant) do
      withCleanTelescope c.instType ["f"] fun _ concl => do
        let some (F, α, β) := funLikeSides concl c.equivLike | return #[]
        let fTxt ← ppStr (← mkArrow α β)
        let mut acc := #[]
        for L in coes do
          if let some (some r) ← budget 2000 (homPredEdge env0 keyMap c fTxt F α β L) then
            acc := acc.push r
        return acc
    for (Q, decl) in res do
      if donePairs.contains (c.name, Q.name) then continue
      let thm := c.name ++ Name.mkSimple (lowerFirst Q.name.getString!)
      let r ← elabText env decl
      if r.ok then
        env := r.env
        donePairs := donePairs.insert (c.name, Q.name)
        nHomPred := nHomPred + 1
        edges := edges.push (Json.mkObj [("from", c.name.toString), ("to", Q.name.toString),
          ("name", thm.toString), ("decl", decl), ("family", familyOf (moduleOf env0 c.key)),
          ("dir", "PredEdges"), ("modules", Lean.toJson (usedModules env thm))])
  IO.eprintln s!"[atlas] {coes.size} coercion lemmas, {nHomPred} bundled-map → predicate inclusions, in {(← IO.monoMsNow) - t4} ms"
  -- 5. module import closure, restricted to the modules used
  let usedMods : Std.HashSet String := Id.run do
    let mut s : Std.HashSet String := {}
    for c in done do
      if c.status == "generated" then
        for m in usedModules env c.name do s := s.insert m
    s
  let idxOf : Std.HashMap Name Nat := Id.run do
    let mut m : Std.HashMap Name Nat := {}
    for h : i in [0:env0.header.moduleNames.size] do m := m.insert env0.header.moduleNames[i] i
    m
  let mut closure : Array Json := #[]
  for m in usedMods.toArray.qsort (· < ·) do
    -- all modules transitively imported by `m` that are in `usedMods`
    let mut seen : Std.HashSet Name := {}
    let mut stack := #[m.toName]
    while !stack.isEmpty do
      let cur := stack.back!
      stack := stack.pop
      if let some i := idxOf[cur]? then
        for imp in env0.header.moduleData[i]!.imports do
          unless seen.contains imp.module do
            seen := seen.insert imp.module
            stack := stack.push imp.module
    let below := seen.toArray.filterMap fun n => if usedMods.contains n.toString then some n.toString else none
    closure := closure.push (Json.mkObj [("module", m), ("imports", Lean.toJson (below.qsort (· < ·)))])
  let json := Json.mkObj [
    ("candidates", Json.arr (done.map (·.toJson env))),
    ("edges", Json.arr edges),
    ("module_closure", Json.arr closure)]
  IO.FS.writeFile out json.pretty
  IO.eprintln s!"[atlas] wrote {out}"
  return 0
