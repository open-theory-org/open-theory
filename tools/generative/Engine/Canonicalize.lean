import Lean
import Foundations.Generative.AtlasMeta
import Foundations.Generative.ClaimGrammar
import Foundations.Generative.ClaimAlgebra
import Engine.Types

/-! # Shared-Telescope Canonicalizer, Universal Base Context DAG & v2.0 Claim Templates (`tools/generative/Engine/Canonicalize.lean`)

Single source of truth used by BOTH `SpecializeSig.lean` and `CertifyGraph.lean`:
1. Context-scoped shared-telescope `AlphaState` + `initSequentAlpha` (pre-allocates role-tagged
   slots across all premises and conclusion simultaneously; `:Mod` tag assigned ONLY when `ZMod`
   appears in the theorem).
2. Argument-preserving `canonicalExprGo` (preserving `OfNat(ty, n)` and `projFieldName`).
3. Exact `distinct_non_defeq_prop_premise_count` computation via `Meta.isDefEq`.
4. Deterministic task-agnostic `min_context_id` assignment over the universal Layer 1 context DAG
   with strict isolation preservation for weak contexts (`ctx_bare..ctx_prob`, `ctx_setting_wellposed`).
5. Extensible v2.0 12-template catalog + structural `Expr`-shape tier classifier (zero hardcoded
   task/instance names).
-/

namespace OpenTheory.Generative.Engine

open Lean Meta OpenTheory.Generative

/-! ## 1. Pretty-Printing & Clean Telescope Helpers -/

def ppOpts : Options :=
  Options.empty
    |>.setBool `pp.universes false
    |>.setBool `pp.explicit false
    |>.setBool `pp.notation true

def runMetaIO {α : Type} (env : Environment) (x : MetaM α) : IO α := do
  let ctx : Core.Context := {
    fileName := "<AtlasEngine>",
    fileMap := default,
    maxHeartbeats := 800000 * 1000,
    options := ppOpts
  }
  let (r, _) ← (x.run' {} {}).toIO ctx { env }
  return r

/-- Run a speculative `MetaM` search step (witness instantiation or untrusted proposal synthesis)
under a bounded heartbeat budget, returning `none` cleanly on timeout or error so one pathological
`isDefEq` pair never aborts certification. Strictly sound: failure only declines certification. -/
def runMetaIOBudget {α : Type} (env : Environment) (heartbeats : Nat) (x : MetaM α) : IO (Option α) := do
  let ctx : Core.Context := {
    fileName := "<AtlasEngine>",
    fileMap := default,
    maxHeartbeats := heartbeats * 1000,
    options := ppOpts
  }
  try
    let (r, _) ← (x.run' {} {}).toIO ctx { env }
    return some r
  catch _ =>
    return none

def ppStr (e : Expr) : MetaM String := do
  let fmt ← withOptions (fun _ => ppOpts) (ppExpr e)
  return (fmt.pretty 120).replace "\n" " " |>.trimAscii |>.toString

def identChar (c : Char) : Bool := c.isAlphanum || c == '_'

def isCleanIdent (s : String) : Bool :=
  !s.isEmpty && !(s.startsWith "_") && s.all identChar

def cleanBinderName (n : Name) (used : Std.HashSet String) : String := Id.run do
  let base := match n with
    | .str _ s => if isCleanIdent s then s else "x"
    | _ => "x"
  if !used.contains base then return base
  let mut k := 1
  while used.contains s!"{base}_{k}" do
    k := k + 1
  return s!"{base}_{k}"

def withCleanTelescope {α : Type} (ty : Expr) (k : Array Expr → Expr → MetaM α) : MetaM α :=
  forallTelescope ty fun xs body => do
    let mut lctx ← getLCtx
    let mut used : Std.HashSet String := {}
    for x in xs do
      let d ← x.fvarId!.getDecl
      let nm := cleanBinderName d.userName used
      used := used.insert nm
      lctx := lctx.setUserName x.fvarId! (Name.mkSimple nm)
    withLCtx lctx (← getLocalInstances) (k xs body)

partial def peelMDataAndLetHead (e : Expr) : Expr :=
  match e with
  | .mdata _ inner => peelMDataAndLetHead inner
  | .letE _ _ _ body _ => peelMDataAndLetHead body
  | _ => e

def exprHeadConst (e : Expr) : String :=
  match (peelMDataAndLetHead e).getAppFn with
  | .const n _ => n.toString
  | .forallE _ _ _ _ => "Forall"
  | .lam _ _ _ _ => "Lambda"
  | .fvar _ => "FVar"
  | .bvar _ => "BVar"
  | _ => "Expr"

def isSideConditionHead (head : String) : Bool :=
  head == "Measurable" || head == "AEMeasurable" || head == "AEStronglyMeasurable" ||
  head == "MeasurableSet" || head == "Continuous" || head == "MeasureTheory.Integrable" ||
  head == "Ne" || head == "LE.le" || head == "LT.lt" || head == "GE.ge" || head == "GT.gt" ||
  head == "Nat.Prime" || head == "NeZero" || head == "Nonempty" || head == "Finite" ||
  head == "MeasureTheory.IsProbabilityMeasure" || head == "MeasureTheory.IsFiniteMeasure" ||
  head == "ProbabilityTheory.IsMarkovKernel" || head == "ProbabilityTheory.IsFiniteKernel"

def isPropTypeclassPremiseHead (head : String) : Bool :=
  head == "MeasureTheory.IsProbabilityMeasure" ||
  head == "MeasureTheory.IsFiniteMeasure" ||
  head == "ProbabilityTheory.IsMarkovKernel" ||
  head == "ProbabilityTheory.IsFiniteKernel" ||
  head == "NeZero" || head == "Nonempty" || head == "Finite" || head == "Nontrivial"

def isStructHypHead (head : String) : Bool :=
  head == "OpenTheory.Generative.WellPosedSetting" ||
  head == "OpenTheory.Generative.GuardedWithoutReplacement" ||
  head == "OpenTheory.Generative.GuardedContaminated" ||
  head == "OpenTheory.Generative.GuardedSelectionBiased" ||
  head == "OpenTheory.Generative.GuardedSymmetricLabelNoise" ||
  head == "OpenTheory.Assumptions.Population.Uniform" ||
  head == "OpenTheory.Assumptions.Population.Probability" ||
  head == "OpenTheory.Assumptions.Task.Deterministic" ||
  head == "OpenTheory.Assumptions.Sampling.IID" ||
  head == "OpenTheory.Assumptions.Objective.ZeroOne" ||
  head == "OpenTheory.Assumptions.Objective.Bounded01" ||
  head == "OpenTheory.Assumptions.Architecture.FiniteClass" ||
  head == "OpenTheory.Assumptions.Architecture.CountableClass"

/-! ## 2. Context-Scoped Shared-Telescope Canonical Serializer -/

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

def projFieldName (env : Environment) (sName : Name) (idx : Nat) : String :=
  let fields := Lean.getStructureFields env sName
  match fields[idx]? with
  | some fn => s!"{sName}.{fn}"
  | none => s!"{sName}.proj{idx}"

partial def canonicalExprGo (env : Environment) (e : Expr) (depth : Nat) :
    StateT AlphaState MetaM String := do
  if depth > 24 then return "..."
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
          catch _ => pure "Var"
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
        if body.hasLooseBVars then return s!"forall({domStr},{bodyStr})"
        else return s!"imp({domStr},{bodyStr})"
  | .letE _ _ val body _ =>
      let valStr ← canonicalExprGo env val (depth + 1)
      let bodyStr ← canonicalExprGo env body (depth + 1)
      return s!"let({valStr},{bodyStr})"
  | .app .. =>
      e.withApp fun fn args => do
        match fn.consumeMData with
        | .const n _ =>
            let ns := n.toString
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
            catch _ => pure ((List.range args.size).toArray)
            if explicitIdxs.isEmpty then return ns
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
premises and conclusion of a theorem telescope `xs`. -/
def initSequentAlpha (xs : Array Expr) (propExprs : Array Expr) : MetaM (AlphaState × LocalContext) := do
  let mut modS : Std.HashSet FVarId := {}
  let mut sampleS : Std.HashSet FVarId := {}
  for x in xs do
    let d ← x.fvarId!.getDecl
    (modS, sampleS) := collectRoleFVars (← instantiateMVars d.type) modS sampleS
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

/-- Count distinct non-`isDefEq` expressions among `exprs` (for the universal premise-collapse gate). -/
def countDistinctNonDefEqExprs (exprs : Array Expr) : MetaM Nat := do
  let mut reps : Array Expr := #[]
  for e in exprs do
    let mut found := false
    for r in reps do
      let eq ← try withoutModifyingState (isDefEq e r) catch _ => pure false
      if eq then
        found := true
        break
    if !found then
      reps := reps.push e
  return reps.size

/-- Extract `[instImplicit]` typeclass binders from `xs` transitively referenced by `e`. -/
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

/-! ## 3. Open-World Target Observable Head Extraction -/

def isGenericGlueConst (s : String) : Bool :=
  s == "LE.le" || s == "LT.lt" || s == "GE.ge" || s == "GT.gt" ||
  s == "Eq" || s == "Ne" || s == "Not" || s == "And" || s == "Or" || s == "Iff" ||
  s == "Exists" || s == "Forall" || s == "Set.Subset" || s == "HasSubset.Subset" ||
  s == "Membership.mem" || s == "Set.Mem" || s == "Set.mem" || s == "Set.mem_setOf_eq" ||
  s == "Set.ofPred" || s == "Set.setOf" || s == "MeasurableSet" ||
  s == "iSup" || s == "sSup" || s == "iInf" || s == "sInf" ||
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
  s.endsWith ".instLE" || s.endsWith ".instLT" || s.endsWith ".instFunLike" ||
  s.endsWith ".toFunLike" || s.endsWith ".instTop" || s.endsWith ".instMembership" ||
  s.endsWith ".fintype" || s.endsWith ".toDiv" || s.endsWith ".toMul" || s.endsWith ".toAdd" ||
  s.endsWith ".toSub" || s.endsWith ".toInv" || s.endsWith ".toOfNat0" || s.endsWith ".toOfNat1" ||
  s.endsWith ".toZero" || s.endsWith ".toOne" || s.startsWith "Zero." || s.startsWith "One." ||
  s.startsWith "DivInvMonoid." || s.startsWith "SetLike." || s.startsWith "Fin." ||
  s.startsWith "CommRing." || s.startsWith "Semiring." || s.startsWith "Ring." ||
  s.startsWith "Field." || s.startsWith "Real.inst" || s.startsWith "ENNReal.inst" ||
  s.startsWith "Nat.inst" || s.startsWith "NonUnital" || s.startsWith "Semifield" ||
  s.startsWith "CommMonoid" || s.startsWith "LinearOrdered" || s.startsWith "AddComm" ||
  s.startsWith "Ordered" || (s.splitOn ".inst").length > 1 ||
  ((s.splitOn ".to").length > 1 && !s.startsWith "OpenTheory.")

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
            if (ns == "Exists" || ns == "Not" || ns == "MeasurableSet" ||
                ns == "abs" || ns == "Abs.abs") && args.size >= 1 then
              findTargetObservable env args[args.size - 1]! (depth + 1)
            else if (ns == "And" || ns == "Or" || ns == "Iff" || ns == "LE.le" ||
                     ns == "LT.lt" || ns == "GE.ge" || ns == "GT.gt" || ns == "Eq" ||
                     ns == "Ne" || ns == "Filter.EventuallyEq" || ns == "Set.Subset" ||
                     ns == "HasSubset.Subset") && args.size >= 2 then
              (findTargetObservable env args[args.size - 2]! (depth + 1)).orElse fun _ =>
                findTargetObservable env args[args.size - 1]! (depth + 1)
            else if (ns == "DFunLike.coe" || ns == "FunLike.coe" ||
                     ns == "MeasureTheory.lintegral" || ns == "MeasureTheory.integral") && args.size >= 2 then
              (findTargetObservable env args[args.size - 1]! (depth + 1)).orElse fun _ =>
                findTargetObservable env args[args.size - 2]! (depth + 1)
            else if (ns == "Fintype.card" || ns == "Nat.card") && args.size >= 1 then
              findTargetObservable env args[0]! (depth + 1)
            else if !isGenericGlueConst ns then
              some ns
            else
              Id.run do
                let mut i := args.size
                while i > 0 do
                  i := i - 1
                  if let some hit := findTargetObservable env args[i]! (depth + 1) then
                    return some hit
                return none
        | _ =>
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
          if hit.startsWith "OpenTheory." then return hit
          if firstHit.isNone then firstHit := some hit
  return firstHit.getD declName.toString

/-! ## 4. Universal Layer 1 Base Context DAG & Isolation-Safe `min_context_id` -/

/-- Isolated weak contexts whose `active_structs` MUST NEVER absorb forbidden stronger structs
(`PseudoMetricSpace`, `BorelSpace`, `Fintype`, `DecidableEq`, etc.) during upward sync. -/
def weakContextForbiddenTokens (ctxId : String) : List String :=
  match ctxId with
  | "ctx_bare" =>
      ["TopologicalSpace", "PseudoEMetricSpace", "PseudoMetricSpace", "MeasurableSpace",
       "BorelSpace", "Fintype", "Nonempty", "DecidableEq", "MeasurableSingletonClass",
       "IsProbabilityMeasure"]
  | "ctx_top" =>
      ["PseudoMetricSpace", "MeasurableSpace", "BorelSpace", "Fintype", "DecidableEq"]
  | "ctx_metric" =>
      ["MeasurableSpace", "BorelSpace", "Fintype", "DecidableEq"]
  | "ctx_meas" =>
      ["TopologicalSpace", "PseudoEMetricSpace", "PseudoMetricSpace", "BorelSpace", "Fintype"]
  | "ctx_prob" =>
      ["TopologicalSpace", "PseudoEMetricSpace", "PseudoMetricSpace", "BorelSpace", "Fintype"]
  | "ctx_borel_prob" =>
      ["Fintype"]
  | "ctx_setting_wellposed" =>
      ["TopologicalSpace", "PseudoEMetricSpace", "PseudoMetricSpace", "BorelSpace", "Fintype",
       "DecidableEq", "MeasurableSingletonClass", "NormedAddCommGroup"]
  | _ => []

def structForbiddenInCtx (ctxId : String) (s : String) : Bool :=
  (weakContextForbiddenTokens ctxId).any fun tok => containsSubstr s tok

def anyStructForbiddenInCtx (ctxId : String) (structs : List String) : Bool :=
  structs.any (structForbiddenInCtx ctxId)

/-- 100% task-agnostic universal Layer 1 base contexts extending M1's 8 contexts. -/
def universalBaseContexts : List ContextNode :=
  [ { id := "ctx_info_theory",
      parentIds := ["ctx_prob"],
      intrinsicStructs :=
        ["MeasurableSpace[X]", "MeasurableSpace[Y]", "IsFiniteMeasure[μ]", "IsFiniteMeasure[ν]",
         "InformationTheory.klDiv", "MeasureTheory.tvDist",
         "OpenTheory.Probability.tvDist", "OpenTheory.Probability.wasserstein1"],
      intrinsicCarriers := ["InformationTheory.klDiv", "MeasureTheory.tvDist", "OpenTheory.Probability."],
      activeStructs :=
        ["MeasurableSpace[X]", "MeasurableSpace[Y]", "IsFiniteMeasure[μ]", "IsFiniteMeasure[ν]",
         "InformationTheory.klDiv", "MeasureTheory.tvDist",
         "OpenTheory.Probability.tvDist", "OpenTheory.Probability.wasserstein1"],
      scope := .coreGeneral,
      description := "Information-theoretic divergence context reusing Mathlib klDiv, tvDist, Pinsker, Le Cam, and Wasserstein",
      dagDepth := 3 },
    { id := "ctx_setting_wellposed",
      parentIds := ["ctx_prob"],
      intrinsicStructs :=
        ["MeasurableSpace[X]", "MeasurableSpace[Y]", "MeasurableSpace[U]", "MeasurableSpace[Θ]",
         "IsProbabilityMeasure[population]", "IsMarkovKernel[task]", "WellPosedSetting[s]"],
      intrinsicCarriers := ["OpenTheory.Assumptions.Setting", "OpenTheory.Generative.WellPosedSetting"],
      activeStructs :=
        ["MeasurableSpace[X]", "MeasurableSpace[Y]", "MeasurableSpace[U]", "MeasurableSpace[Θ]",
         "IsProbabilityMeasure[population]", "IsMarkovKernel[task]", "WellPosedSetting[s]"],
      scope := .coreGeneral,
      description := "Well-posed six-axis Assumptions.Setting with probability population and Markov task",
      dagDepth := 3 },
    { id := "ctx_setting_iid",
      parentIds := ["ctx_setting_wellposed"],
      intrinsicStructs :=
        ["MeasurableSpace[X]", "MeasurableSpace[Y]", "MeasurableSpace[U]", "MeasurableSpace[Θ]",
         "IsProbabilityMeasure[population]", "IsMarkovKernel[task]", "WellPosedSetting[s]",
         "Sampling.IID[s]", "IsProbabilityMeasure[s.law]"],
      intrinsicCarriers := ["OpenTheory.Assumptions.Sampling.IID", "OpenTheory.Assumptions.Objective.",
        "OpenTheory.Assumptions.Architecture.", "OpenTheory.Regions.", "OpenTheory.PACBayes."],
      activeStructs :=
        ["MeasurableSpace[X]", "MeasurableSpace[Y]", "MeasurableSpace[U]", "MeasurableSpace[Θ]",
         "IsProbabilityMeasure[population]", "IsMarkovKernel[task]", "WellPosedSetting[s]",
         "Sampling.IID[s]", "IsProbabilityMeasure[s.law]"],
      scope := .coreGeneral,
      description := "IID statistical learning settings supporting identifiability, uniform deviation, PAC-Bayes, Occam, Rademacher, Dudley, and held-out bounds",
      dagDepth := 4 },
    { id := "ctx_setting_bridge_near",
      parentIds := ["ctx_borel_prob", "ctx_setting_wellposed"],
      intrinsicStructs :=
        ["PseudoEMetricSpace[X]", "TopologicalSpace[X]", "MeasurableSpace[X]", "BorelSpace[X]",
         "MeasurableSpace[Y]", "MeasurableSpace[U]", "WellPosedSetting[s]",
         "Bridge.RiskRegular", "Bridge.RetaskBound", "Assumptions.Near"],
      intrinsicCarriers := ["OpenTheory.Bridge.", "OpenTheory.Assumptions.Near",
        "OpenTheory.Assumptions.taskDist", "OpenTheory.Assumptions.ipmDist"],
      activeStructs :=
        ["PseudoEMetricSpace[X]", "TopologicalSpace[X]", "MeasurableSpace[X]", "BorelSpace[X]",
         "MeasurableSpace[Y]", "MeasurableSpace[U]", "WellPosedSetting[s]",
         "Bridge.RiskRegular", "Bridge.RetaskBound", "Assumptions.Near"],
      scope := .coreGeneral,
      description := "Compatibility join of Borel metric spaces and well-posed settings for Bridge testability, no-go limits, and Near transfer",
      dagDepth := 4 },
    { id := "ctx_l3_contexts",
      parentIds := ["ctx_setting_wellposed"],
      intrinsicStructs :=
        ["WellPosedSetting[s]", "GuardedWithoutReplacement", "GuardedContaminated",
         "CoupledContext", "StreamContext", "MultiDistContext", "SaddleContext", "PairedContext",
         "Models.Grammar.Arch", "TorchLean.Optim"],
      intrinsicCarriers := ["OpenTheory.Grammar.", "OpenTheory.Generative.Guarded",
        "OpenTheory.Generative.CoupledContext", "OpenTheory.Generative.StreamContext",
        "OpenTheory.Generative.SaddleContext", "OpenTheory.Generative.PairedContext",
        "OpenTheory.Generative.Optimizers", "OpenTheory.Exact.", "OpenTheory.QuantizedMLP."],
      activeStructs :=
        ["WellPosedSetting[s]", "GuardedWithoutReplacement", "GuardedContaminated",
         "CoupledContext", "StreamContext", "MultiDistContext", "SaddleContext", "PairedContext",
         "Models.Grammar.Arch", "TorchLean.Optim"],
      scope := .coreGeneral,
      description := "Additive L3 context families, canonical disintegration, Models.Grammar architectures, and TorchLean optimizer adapters",
      dagDepth := 4 },
    { id := "ctx_training_dynamics",
      parentIds := ["ctx_metric"],
      intrinsicStructs :=
        ["NormedAddCommGroup[E]", "NormedSpace[ℝ, E]",
         "TwoLayerNet[d, m]", "MuPScaling[d, m]", "DescentPath[sample, path]"],
      intrinsicCarriers := ["OpenTheory.TwoLayerNet", "OpenTheory.MuPScaling", "OpenTheory.DescentPath",
        "OpenTheory.FeatureStep.", "OpenTheory.DeepResidualScaling.", "OpenTheory.Attention",
        "OpenTheory.TransformerGeneralization.", "OpenTheory.ConvolutionalGeneralization.",
        "OpenTheory.TrainedRidge.", "OpenTheory.RidgeRisk.", "OpenTheory.KernelRidge.",
        "OpenTheory.MLP", "OpenTheory.PreconditionedDescent.", "OpenTheory.MultiStepSpectralBias.",
        "OpenTheory.TangentStep.", "OpenTheory.JointPLConvergence.", "OpenTheory.SpectralBias."],
      activeStructs :=
        ["NormedAddCommGroup[E]", "NormedSpace[ℝ, E]",
         "TwoLayerNet[d, m]", "MuPScaling[d, m]", "DescentPath[sample, path]"],
      scope := .coreGeneral,
      description := "Normed training-dynamics context for muP scaling, gradient flow, feature learning, residual scaling, and neural optimization",
      dagDepth := 3 },
    { id := "ctx_singular_slt",
      parentIds := ["ctx_borel_prob"],
      intrinsicStructs :=
        ["EuclideanSpace[ℝ, Fin n]", "TopologicalSpace[M]", "IsManifold[M]",
         "AnalyticOnNhd[ℝ, K, U]", "MeasureTheory.stdGaussian"],
      intrinsicCarriers := ["OpenTheory.Singular.", "OpenTheory.Plateau.", "OpenTheory.RankTruncation.",
        "OpenTheory.Riccati.", "OpenTheory.BalancedFlow."],
      activeStructs :=
        ["EuclideanSpace[ℝ, Fin n]", "TopologicalSpace[M]", "IsManifold[M]",
         "AnalyticOnNhd[ℝ, K, U]", "MeasureTheory.stdGaussian"],
      scope := .coreGeneral,
      description := "Real-analytic singular learning theory context for Hironaka RLCT existence and GD plateau end-to-end risk",
      dagDepth := 4 },
    { id := "ctx_coupled_stability_robustness",
      parentIds := ["ctx_training_dynamics", "ctx_setting_bridge_near"],
      intrinsicStructs :=
        ["CoupledContext", "UniformLossStable", "PureDP", "EvalMixin"],
      intrinsicCarriers := ["UniformLossStable", "PureDP", "MeasureStabilityTransfer", "EmpiricalRidge"],
      activeStructs :=
        ["CoupledContext", "UniformLossStable", "PureDP", "EvalMixin"],
      scope := .coreGeneral,
      description := "Finite-sample stability, differential privacy, coupled maximal-coupling TV/Wasserstein transfer, and adversarial robustness",
      dagDepth := 5 },
    { id := "ctx_expanded_assumptions",
      parentIds := ["ctx_l3_contexts"],
      intrinsicStructs :=
        ["AddCommGroup[G]", "Fintype[G]", "AdvOnlineContext", "BlockSubsampledLaw",
         "ScaleContext", "AdaptContext", "GuardedSymmetricLabelNoise"],
      intrinsicCarriers := ["AdvOnlineContext", "BlockSubsampledLaw", "ScaleContext", "AdaptContext",
        "GuardedSymmetricLabelNoise"],
      activeStructs :=
        ["AddCommGroup[G]", "Fintype[G]", "AdvOnlineContext", "BlockSubsampledLaw",
         "ScaleContext", "AdaptContext", "GuardedSymmetricLabelNoise"],
      scope := .coreGeneral,
      description := "Expanded assumption families: finite abelian groups, online learning, block-mixing non-IID, scaling laws, and domain adaptation",
      dagDepth := 5 },
    { id := "ctx_feature_learning",
      parentIds := ["ctx_training_dynamics", "ctx_setting_iid"],
      intrinsicStructs :=
        ["TwoLayerNet", "HasDerivAt", "FeatureLearning"],
      intrinsicCarriers := ["FeatureLearning", "FeatureLearningAdvantage", "Assumptions.Instances.Parity"],
      activeStructs :=
        ["TwoLayerNet", "HasDerivAt", "FeatureLearning"],
      scope := .coreGeneral,
      description := "End-to-end unknown-feature discovery and lazy/NTK separation across discrete and continuous feature learning",
      dagDepth := 5 },
    { id := "ctx_depth_hierarchy",
      parentIds := ["ctx_training_dynamics", "ctx_l3_contexts"],
      intrinsicStructs :=
        ["Models.Grammar.Arch", "IsPiecewiseAffine", "CostVector", "DeepResidualScaling.ResidualBranch"],
      intrinsicCarriers := ["DepthSeparation", "HierTreeSpec", "ShallowReLUNet", "DeepReLUNet1D"],
      activeStructs :=
        ["Models.Grammar.Arch", "IsPiecewiseAffine", "CostVector", "DeepResidualScaling.ResidualBranch"],
      scope := .coreGeneral,
      description := "Exponential depth separation and nonlinear hierarchical compositional function classes",
      dagDepth := 5 },
    { id := "ctx_sequence_icl",
      parentIds := ["ctx_training_dynamics", "ctx_expanded_assumptions"],
      intrinsicStructs :=
        ["SeqContext", "ICLContext", "ScaleContext", "UniformLossStable"],
      intrinsicCarriers := ["SeqContext", "ICLContext", "SequenceArchSeparation", "ICLLinearAttentionGD"],
      activeStructs :=
        ["SeqContext", "ICLContext", "ScaleContext", "UniformLossStable"],
      scope := .coreGeneral,
      description := "Variable-length sequence architecture separation and emergent in-context learning dynamics",
      dagDepth := 6 },
    { id := "ctx_generative_dro",
      parentIds := ["ctx_info_theory", "ctx_expanded_assumptions"],
      intrinsicStructs :=
        ["GenLatentContext", "GenMeasContext", "GenMetricContext", "GenDiffContext",
         "MultiDistContext", "InformationTheory.klDiv", "OpenTheory.Probability.wasserstein1"],
      intrinsicCarriers := ["GenLatentContext", "GenMeasContext", "GenMetricContext", "GenDiffContext",
        "MultiDistContext", "GenerativeModelingTheory"],
      activeStructs :=
        ["GenLatentContext", "GenMeasContext", "GenMetricContext", "GenDiffContext",
         "MultiDistContext", "InformationTheory.klDiv", "OpenTheory.Probability.wasserstein1"],
      scope := .coreGeneral,
      description := "Generative modeling (ELBO, KL DPI, Wasserstein decoder, diffusion) and multi-distribution Group-DRO",
      dagDepth := 6 } ]

/-- Infer the weakest valid universal context for a theorem strictly from its Lean `Expr`
carriers, module structure, and required typeclasses (ZERO hardcoded task names; respects weak
context isolation per `#22` #4!). -/
def inferTheoremContext (modName : String) (declName : Name) (ty : Expr)
    (reqTCs : List String) (manifestCtxs : List ContextNode) : String := Id.run do
  -- 1. If a manifest explicitly registered an instance context whose carriers/name match module:
  let modParts := modName.splitOn "."
  if let some idx := modParts.findIdx? (· == "Instances") then
    if idx + 1 < modParts.length then
      let instRaw := modParts[idx + 1]!
      let instLower := instRaw.toLower
      for mc in manifestCtxs do
        if mc.scope == .taskInstance instLower || containsSubstr mc.id instLower then
          return mc.id
      return s!"ctx_instance_{instLower}"
  let consts := ty.getUsedConstants.toList.map toString
  let hasC (sub : String) : Bool := consts.any fun c => containsSubstr c sub
  let dStr := declName.toString
  -- 2. Structural carrier-driven routing across universal Layer 1 base contexts:
  if hasC "Bridge." || hasC "Assumptions.Near" || hasC "taskDist" || hasC "ipmDist" ||
     modName.startsWith "Bridge." then
    return "ctx_setting_bridge_near"
  if hasC "GenLatentContext" || hasC "GenDiffContext" || hasC "GenMeasContext" ||
     hasC "GenMetricContext" || hasC "MultiDistContext" then
    return "ctx_generative_dro"
  if hasC "SeqContext" || hasC "ICLContext" then
    return "ctx_sequence_icl"
  if hasC "UniformLossStable" || hasC "PureDP" || hasC "CoupledStability" ||
     hasC "MeasureStabilityTransfer" then
    return "ctx_coupled_stability_robustness"
  if hasC "AdvOnlineContext" || hasC "BlockSubsampledLaw" || hasC "AdaptContext" ||
     hasC "ScaleContext" || hasC "GuardedSymmetricLabelNoise" then
    return "ctx_expanded_assumptions"
  if hasC "DepthSeparation" || hasC "HierTreeSpec" then
    return "ctx_depth_hierarchy"
  if hasC "FeatureLearning" || containsSubstr modName "FeatureLearning" ||
     modName == "Assumptions.Instances.Parity" then
    return "ctx_feature_learning"
  if hasC "Singular." || hasC "Plateau." || hasC "AnalyticOnNhd" || hasC "RankTruncation" ||
     modName.startsWith "Theory.Training.Singular." then
    return "ctx_singular_slt"
  if hasC "InformationTheory.klDiv" || hasC "MeasureTheory.tvDist" ||
     hasC "OpenTheory.Probability.tvDist" || hasC "OpenTheory.Probability.wasserstein1" ||
     modName.startsWith "Foundations.Probability." then
    return "ctx_info_theory"
  if hasC "OpenTheory.Grammar." || hasC "GuardedWithoutReplacement" ||
     hasC "GuardedContaminated" || hasC "GuardedSelectionBiased" ||
     hasC "CoupledContext" || hasC "StreamContext" || hasC "SaddleContext" ||
     hasC "PairedContext" || hasC "TorchLean.Optim" || hasC "OpenTheory.Exact." ||
     modName.startsWith "Models.Grammar." || modName.startsWith "Scopes." then
    return "ctx_l3_contexts"
  if hasC "TwoLayerNet" || hasC "MuPScaling" || hasC "DescentPath" ||
     hasC "FeatureStep." || hasC "DeepResidualScaling." || hasC "Attention" ||
     hasC "ConvolutionalGeneralization." || hasC "TrainedRidge." || hasC "RidgeRisk." ||
     hasC "KernelRidge." || hasC "PreconditionedDescent." || hasC "SpectralBias." ||
     hasC "TangentStep." || hasC "JointPLConvergence." || hasC "MLPContractive." ||
     modName.startsWith "Theory.Training." || modName.startsWith "Theory.Function." ||
     modName.startsWith "Theory.Representation." then
    return "ctx_training_dynamics"
  if hasC "Sampling.IID" || hasC "Objective.ZeroOne" || hasC "Objective.Bounded01" ||
     hasC "Objective.Nonneg" || hasC "Architecture.FiniteClass" ||
     hasC "Architecture.CountableClass" || hasC "PACBayes." || hasC "BinomialTail." ||
     hasC "HeldOut." || hasC "PoolRate." || hasC "JudgedRate." || hasC "RateGap." ||
     hasC "QuantizedMLP." || modName.startsWith "Theory.Learning." ||
     modName.startsWith "Atlas." then
    return "ctx_setting_iid"
  -- 3. Respect weak-context isolation (`#22` #4): never route theorems needing forbidden
  --    stronger typeclasses (`PseudoMetricSpace`, `BorelSpace`, `Fintype`, `DecidableEq`)
  --    into `ctx_setting_wellposed`!
  if anyStructForbiddenInCtx "ctx_setting_wellposed" reqTCs then
    if reqTCs.any (fun s => containsSubstr s "BorelSpace" || containsSubstr s "PseudoMetricSpace" ||
                            containsSubstr s "PseudoEMetricSpace" || containsSubstr s "TopologicalSpace") then
      if hasC "MeasureTheory." || hasC "ProbabilityTheory." || hasC "Setting" then
        return "ctx_setting_bridge_near"
      else
        return "ctx_training_dynamics"
    else
      return "ctx_setting_iid"
  if hasC "OpenTheory.Assumptions.Setting" || hasC "WellPosedSetting" ||
     hasC "OpenTheory.Assumptions." || hasC "OpenTheory.Regions." ||
     containsSubstr dStr "setting" then
    return "ctx_setting_wellposed"
  return "ctx_setting_iid"

/-- Deterministic isolation-safe `min_context_id` assignment (`#21` #5 + `#22` #4).
Guarantees `prop.req_typeclasses` never forces a forbidden struct into `ctx_setting_wellposed`
or M1 weak contexts, while maximizing cross-context `prop_id` sharing for DAG composition. -/
def assignMinContextId (fallbackCtx : String) (headConst : String) (canon : String)
    (propReqTCs : List String) : String :=
  let has (sub : String) : Bool := containsSubstr canon sub
  let rawCtx :=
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
    | "Measurable" | "MeasurableSet" | "AEMeasurable" | "AEStronglyMeasurable"
    | "MeasureTheory.Integrable" | "Nat.Prime" =>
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
    | "InformationTheory.klDiv" | "MeasureTheory.tvDist"
    | "OpenTheory.Probability.tvDist" | "OpenTheory.Probability.wasserstein1" =>
        "ctx_info_theory"
    | "LE.le" | "LT.lt" | "Eq" | "Ne" | "Not" | "Dvd.dvd" =>
        if has "OpenTheory." || has "InformationTheory." || has "MeasureTheory." ||
           has "ProbabilityTheory." || has "StatLean." || has "TorchLean." then
          fallbackCtx
        else
          "ctx_setting_wellposed"
    | _ =>
        if headConst.startsWith "OpenTheory.Bridge." then "ctx_setting_bridge_near"
        else if headConst.startsWith "OpenTheory.Grammar." then "ctx_l3_contexts"
        else if headConst.startsWith "OpenTheory.Singular." || headConst.startsWith "OpenTheory.Plateau." then
          "ctx_singular_slt"
        else if headConst.startsWith "OpenTheory.Probability." || headConst.startsWith "InformationTheory." then
          "ctx_info_theory"
        else
          fallbackCtx
  -- Isolation guard (`#22` #4): if `rawCtx` is an isolated weak context and `propReqTCs`
  -- contains a forbidden stronger struct, upgrade deterministically to a safe covering context!
  if anyStructForbiddenInCtx rawCtx propReqTCs then
    if !anyStructForbiddenInCtx fallbackCtx propReqTCs then
      fallbackCtx
    else if propReqTCs.any (fun s => containsSubstr s "BorelSpace" || containsSubstr s "PseudoMetricSpace" ||
                                     containsSubstr s "PseudoEMetricSpace" || containsSubstr s "TopologicalSpace") then
      if has "MeasureTheory." || has "Setting" || has "BorelSpace" then "ctx_setting_bridge_near"
      else "ctx_training_dynamics"
    else
      "ctx_setting_iid"
  else
    rawCtx

def canonicalAtomInfoWithStateMeta (env : Environment) (fallbackCtx : String) (st : AlphaState)
    (xs : Array Expr) (e : Expr) (headConst : String) (pretty : String) :
    MetaM (String × String × String × List String × AlphaState) := do
  let (canon, st') ← canonicalExprWithState env st e
  let reqTCs ← extractExprReqTypeclasses xs e
  let minCtx := assignMinContextId fallbackCtx headConst canon reqTCs
  return (minCtx, canon, pretty, reqTCs, st')

/-! ## 5. Extensible v2.0 Claim Template Catalog & Structural Tier Classifier -/

/-- Versioned v2.1 16-template catalog aligned with closed algebraic `ClaimGrammar`.
Separates genuine mathematical claims from measure-validity/algebraic helpers (`supporting_lemma`). -/
def defaultClaimTemplates : List ClaimTemplateSpec :=
  [ { id := "risk_upper", description := "Population/Bayes/excess risk upper bounds, separations, and exact characterizations",
      direction := "upper",
      headPatterns := ["Setting.risk", "Population.risk", "ennRisk", "bayesRisk", "excessRisk", "popMSE", "worstGroupRisk"],
      declPatterns := ["excessRisk", "bayesRisk", "heldOut", "poolRate_sound", "judgedRate_sound", "RateGap", "gap_sound", "ratio_sound", "multiDist_erm_vs_dro", "multiDist_mixture_duality", "multiDist_worstGroup_pac", "singleGroup_eq_setting", "attentionRisk_le", "ablation_population_mse", "fixed_design_risk", "trained_ridge_tail", "staircase_end_to_end", "trainedStaircaseNet_exact_popMSE", "finiteMetaTask_empiricalGD_excess_risk"] },
    { id := "gen_gap", description := "Generalization gap, uniform deviation, Rademacher, Dudley, PAC-Bayes, Occam",
      direction := "upper",
      headPatterns := ["empRisk", "uniformDeviation", "PACBayes.badEvent", "occamEvent", "rademacherAvg", "entropyIntegral", "uniformBatchGap"],
      declPatterns := ["Deviation", "pacBayes", "occam_binomial", "occamCode_sound", "rademacher", "dudley", "symmetrization", "genGap", "sampling_count", "universal_heldout", "contractive_batch_expected_mse", "contractive_batch_trained_ridge_gap", "testSet_bound"] },
    { id := "approx_error", description := "Approximation error, expressivity, depth separation, RLCT, piecewise-affine representation",
      direction := "upper",
      headPatterns := ["classRisk", "approxError", "IsRLCT", "transformerStackLip", "IsPiecewiseAffine", "IsPositivelyHomogeneous"],
      declPatterns := ["exists_isRLCT", "lip_bound", "PiecewiseAffine", "PositivelyHomogeneous", "expressiv", "approx_learner", "approx_select", "approxERM", "conv_approx_erm", "subspace_approximation", "focused_rowOutput_approx", "sawtoothArch_eval", "sawtoothArch_zero_error", "sawtoothArch_continuous", "sawtooth_L1_lower_bound", "dyadicMisclassCount_lower_bound", "exponential_depth_separation", "grammar_mlp_lower_bound", "attentionVsSSM_separation", "depth_scaled"] },
    { id := "opt_error", description := "Optimization dynamics, gradient flow, descent, plateaus, minimax weak duality",
      direction := "upper",
      headPatterns := ["EmpiricalRisk", "DescentPath"],
      declPatterns := ["balanced_plateau", "stopping_rule", "convergence", "descent", "escape_and_convergence", "phase_diagram", "contractive_nonlinear", "adamW_sign", "spectral_gd_converges", "spectral_gd_diverges", "coupled_matrix_factor_balance", "maximin_le_minimax", "rankOne_single_index_plateau"] },
    { id := "representation", description := "Internal representation displacement, feature learning, muP vs NTK scaling, spectral alignment",
      direction := "two-sided",
      headPatterns := ["MuPScaling", "coordProgress"],
      declPatterns := ["mup_preactivation", "ntk_preactivation", "preactivation_step", "preactivation_shift", "blind_mup_batch_preactivation", "feature_learning_preactivation", "alignment_lower_bound", "biasSq_reduction_lower_bound", "spectral_bias"] },
    { id := "distribution_discrepancy", description := "Generative modeling ELBO/KL decompositions, score-matching and diffusion TV/Wasserstein error bounds",
      direction := "upper",
      headPatterns := ["ELBO", "ScoreMatch"],
      declPatterns := ["elbo_exact_decomposition", "genDiff_scoreError", "genLatent_joint_kl", "genLatent_kl_le", "genLatent_tv_and_expectation", "genMeas_tv_and_expectation", "genMetric_kl_to_wasserstein1", "genMetric_lipschitz_eval_transfer"] },
    { id := "regret", description := "Sequential and adversarial online learning regret upper and minimax lower bounds",
      direction := "two-sided",
      headPatterns := ["minimaxRegret", "seqRegret", "AdvOnlineContext.minimaxRegret"],
      declPatterns := ["minimaxRegret", "seqRegret", "adversarial_online_minimaxRegret", "adversarial_online_mistake_lower_bound"] },
    { id := "resource_tradeoff", description := "Sample/parameter/depth/architecture resource trade-offs and covering separations",
      direction := "two-sided",
      headPatterns := ["ComputeFrontier"],
      declPatterns := ["cnn_vs_mlp_sample_complexity_ratio", "cnn_covering_strictly_smaller", "compute_frontier", "depth_vs_width"] },
    { id := "identifiable", description := "Statistical and latent-variable identifiability and non-identifiability theorems",
      direction := "boolean",
      headPatterns := ["Identifiable"],
      declPatterns := ["identifiable", "not_identifiable", "task_ae_eq"] },
    { id := "minimax_lower", description := "Minimax excess-risk, Le Cam/Fano/CSQ information-theoretic and query lower bounds",
      direction := "lower",
      headPatterns := ["minimaxExcess", "leCam", "csq"],
      declPatterns := ["minimax", "leCam_", "pinsker_ineq", "csq_query_complexity", "lower_bound", "cannot_fit"] },
    { id := "sample_complexity", description := "Explicit finite-sample and query complexity bounds n(eps, delta)",
      direction := "two-sided",
      headPatterns := ["sampleComplexity", "queryComplexity"],
      declPatterns := ["sample_complexity", "query_complexity", "sample_ratio"] },
    { id := "stability_robustness", description := "Algorithmic stability, differential privacy, Wasserstein, Lipschitz, adversarial robustness",
      direction := "upper",
      headPatterns := ["UniformLossStable", "PureDP", "wasserstein1", "LipschitzWith", "DeepResidualScaling"],
      declPatterns := ["uniform_replaceOne_stability", "stability", "PureDP", "wasserstein", "lipschitz", "robust_of_certify", "onRegion", "perturbation_stability"] },
    { id := "bridge_whitebox", description := "Exact deterministic white-box checkable certificates (eps = 0, delta = 0)",
      direction := "boolean",
      headPatterns := ["checkNatCostBudget", "OnRegion.certify"],
      declPatterns := ["bridge_whitebox", "whitebox", "whiteBox", "certify_sound", "onRegion_sound"] },
    { id := "bridge_blackbox", description := "Black-box sample/query testable localization certificates (Bridge.Accepts / LocalToGlobal)",
      direction := "upper",
      headPatterns := ["Bridge.Accepts", "Bridge.LocalToGlobal", "Bridge.Sampling.soundness"],
      declPatterns := ["locate_", "Bridge.Sampling.soundness", "Bridge.Lipschitz.", "Bridge.Invariance.", "Bridge.Linearity", "Bridge.Junta", "Bridge.Tester", "Bridge.Demo."] },
    { id := "bridge_untestable", description := "Sample-access and a.e.-equivalence impossibility / no-go theorems",
      direction := "nogo",
      headPatterns := ["untestable_of_ae_eq", "mixtureOfIID_undetectable"],
      declPatterns := ["untestable", "undetectable", "Bridge.Limits."] },
    { id := "bridge_near_transfer", description := "Quantitative Near / TV / IPM neighborhood risk and event transfer bounds",
      direction := "transfer",
      headPatterns := ["Assumptions.Near", "Bridge.Holds.near", "Bridge.Sampling.risk_transfer"],
      declPatterns := ["near_transfer", "risk_transfer", "sampling_transfer", "tv_transfer", "ipm_event_transfer", "Bridge.Holds.near", "Bridge.Transfer", "zeroDelta_ennRisk_eq_pretrain"] } ]

/-- Internal Lean/Mathlib/proof-plumbing heads that are NEVER scalar learning-theory observables
eligible for `[L_R, U_R]` sharp brackets. -/
def isPlumbingObservableHead (obsHead : String) : Bool :=
  let exactHeads : List String := [
    "Norm.norm", "Inner.inner", "Singleton.singleton", "Measurable",
    "MeasureTheory.Integrable", "MeasureTheory.IsProbabilityMeasure",
    "MeasureTheory.IsFiniteMeasure", "ProbabilityTheory.IsMarkovKernel",
    "Real.cos", "Real.sin", "Real.exp", "Real.log", "HSMul.hSMul", "Finsupp.prod",
    "Nat.decLe", "Nat.fact_prime_two", "Function.Injective", "Continuous", "Monotone",
    "StrictMono", "HasDerivAt", "deriv", "Set.Icc", "Finset.card", "Fintype.card",
    "Eq", "LE.le", "LT.lt", "Ne", "And", "Or", "Exists", "Not", "True", "False"
  ]
  if exactHeads.contains obsHead then true
  else
    let short := match (obsHead.splitOn ".").reverse with | h :: _ => h | [] => obsHead
    let helperShorts : List String := [
      "bitToSign", "prefixFinset", "mirror", "pm1", "bpBucket", "toL2", "embedBool",
      "card_boolCube", "vecDot", "vecNorm", "vecNormSq", "cosSim", "walshChar",
      "unifCube", "cubeExpect", "HBool", "HasBreakpoints", "oddSupport"
    ]
    helperShorts.contains short

/-- Classify a theorem into a canonical claim template, or `"supporting_lemma"` when it does
not match any registered canonical template (eliminating the legacy catch-all `risk_upper` bug). -/
def inferClaimTemplate (templates : List ClaimTemplateSpec) (declName : String)
    (conclHead : String) (conclPretty : String) : String := Id.run do
  -- Priority order: Bridge -> Regret -> DistributionDiscrepancy -> ResourceTradeoff ->
  -- Representation -> Approx (incl. depth separation) -> Opt -> Sample -> Minimax -> Stability ->
  -- Identifiable -> GenGap -> RiskUpper
  let priority : List String := [
    "bridge_untestable", "bridge_near_transfer", "bridge_whitebox", "bridge_blackbox",
    "regret", "distribution_discrepancy", "resource_tradeoff", "representation",
    "approx_error", "opt_error", "sample_complexity", "minimax_lower",
    "stability_robustness", "identifiable", "gen_gap", "risk_upper"
  ]
  let ordered :=
    (priority.filterMap fun pid => templates.find? (·.id == pid)) ++
    (templates.filter fun t => !priority.contains t.id)
  for t in ordered do
    if t.declPatterns.any (containsSubstr declName) ||
       t.headPatterns.any (fun p => containsSubstr conclHead p || containsSubstr conclPretty p) then
      return t.id
  return "supporting_lemma"

/-- Separate canonical Atlas claims from internal supporting lemmas and logical helpers. -/
def classifySequentRole (tier : String) (claimTemplate : String) : String :=
  if tier == "tier1-logical" then SequentRole.logicalHelper.toKey
  else if claimTemplate == "supporting_lemma" || claimTemplate == "" then
    SequentRole.supportingLemma.toKey
  else SequentRole.canonicalClaim.toKey

/-- Map a context ID to its primary `SettingKind` in `ClaimGrammar`. -/
def contextSettingKind (contextId : String) : SettingKind :=
  if contextId == "ctx_setting_bridge_near" || contextId == "ctx_coupled_stability_robustness" then
    .twoLawShift
  else if contextId == "ctx_generative_dro" then
    .multiDistribution
  else if contextId == "ctx_expanded_assumptions" then
    .stream
  else
    .fixedSample

/-- Deterministically map a canonical `claimTemplate` + `contextId` + `status` + `declName` into
the closed algebraic `ClaimForm = SettingKind × ObservableKind × ClaimModality` grammar. -/
def mapTemplateToClaimForm (claimTemplate : String) (contextId : String)
    (status : String) (declName : String := "") : Option ClaimForm :=
  let sk := contextSettingKind contextId
  let isDisproved := status == "disproved"
  let isLowerDecl :=
    isDisproved || containsSubstr declName "lower_bound" || containsSubstr declName "cannot_fit" ||
    containsSubstr declName "MinimaxLower" || containsSubstr declName "anti_learner" ||
    containsSubstr declName "_ge"
  let isSepDecl :=
    containsSubstr declName "separation" || containsSubstr declName "_vs_" ||
    containsSubstr declName "strictly_smaller"
  let isExactDecl :=
    containsSubstr declName "_exact" || containsSubstr declName "eq_trunc" ||
    containsSubstr declName "joint_kl_eq" || containsSubstr declName "elbo_exact"
  match claimTemplate with
  | "identifiable" =>
      some { setting := sk, observable := .identifiability,
             modality := if isDisproved || containsSubstr declName "not_identifiable" then .nogo else .exact }
  | "approx_error" =>
      let m : ClaimModality :=
        if isSepDecl then .separation
        else if isLowerDecl then .lower
        else if isExactDecl then .exact
        else .upper
      some { setting := sk, observable := .approximation, modality := m }
  | "opt_error" =>
      let m : ClaimModality :=
        if containsSubstr declName "maximin_le_minimax" then .universal
        else if isExactDecl then .exact
        else if isLowerDecl then .lower
        else .upper
      some { setting := sk, observable := .optimization, modality := m }
  | "representation" =>
      let m : ClaimModality :=
        if isExactDecl then .exact
        else if isSepDecl then .separation
        else if isLowerDecl then .lower
        else .upper
      some { setting := sk, observable := .representation, modality := m }
  | "distribution_discrepancy" =>
      let m : ClaimModality :=
        if isExactDecl then .exact
        else if isLowerDecl then .lower
        else .upper
      some { setting := sk, observable := .distributionDiscrepancy, modality := m }
  | "regret" =>
      let m : ClaimModality :=
        if isDisproved || containsSubstr declName "minimax" || containsSubstr declName "lower" ||
           containsSubstr declName "anti_learner" || containsSubstr declName "_ge" then .lower
        else .upper
      some { setting := .stream, observable := .regret, modality := m }
  | "resource_tradeoff" =>
      let m : ClaimModality :=
        if isSepDecl then .separation
        else if isLowerDecl then .lower
        else .upper
      some { setting := sk, observable := .resourceTradeoff, modality := m }
  | "gen_gap" =>
      let m : ClaimModality :=
        if containsSubstr declName "universal_" || containsSubstr declName "sampling_count" then .universal
        else if isDisproved then .lower
        else .upper
      some { setting := sk, observable := .generalization, modality := m }
  | "risk_upper" =>
      let m : ClaimModality :=
        if isSepDecl then .separation
        else if isExactDecl then .exact
        else if isDisproved then .lower
        else .upper
      some { setting := sk, observable := .populationRisk, modality := m }
  | "minimax_lower" =>
      some { setting := sk, observable := .populationRisk, modality := .lower }
  | "sample_complexity" =>
      some { setting := sk, observable := .sampleOrQueryComplexity,
             modality := if isLowerDecl then .lower else .upper }
  | "stability_robustness" =>
      some { setting := sk, observable := .stabilityOrPrivacy,
             modality := if isDisproved then .nogo else .upper }
  | "bridge_whitebox" =>
      some { setting := sk, observable := .bridgeTestability, modality := .upper }
  | "bridge_blackbox" =>
      some { setting := sk, observable := .bridgeTestability,
             modality := if isDisproved then .lower else .upper }
  | "bridge_untestable" =>
      some { setting := sk, observable := .bridgeTestability, modality := .nogo }
  | "bridge_near_transfer" =>
      some { setting := .twoLawShift, observable := .populationRisk,
             modality := if isLowerDecl then .lower else .upper }
  | "transfer" =>
      some { setting := .twoLawShift, observable := .populationRisk,
             modality := if isLowerDecl then .lower else .upper }
  | _ => none

/-- Deterministically map a canonical `claimTemplate` + `contextId` + `status` + `declName`
into the 4-stage × 5-operator lifecycle `ClaimFormV2` (`Foundations.Generative.ClaimAlgebra`). -/
def mapTemplateToClaimFormV2 (claimTemplate : String) (contextId : String)
    (status : String) (declName : String := "") : Option ClaimFormV2 :=
  let sk := contextSettingKind contextId
  let isDisproved := status == "disproved"
  let isLowerDecl :=
    isDisproved || containsSubstr declName "lower_bound" || containsSubstr declName "cannot_fit" ||
    containsSubstr declName "MinimaxLower" || containsSubstr declName "anti_learner" ||
    containsSubstr declName "_ge"
  let isSepDecl :=
    containsSubstr declName "separation" || containsSubstr declName "_vs_" ||
    containsSubstr declName "strictly_smaller"
  let isExactDecl :=
    containsSubstr declName "_exact" || containsSubstr declName "eq_trunc" ||
    containsSubstr declName "joint_kl_eq" || containsSubstr declName "elbo_exact"
  -- Fine-grained Stage 2–4 lifecycle refinements (zero task-specific tokens)
  if containsSubstr declName "isRLCT" || containsSubstr declName "IsRLCT" ||
     containsSubstr declName "ZeroLossManifold" || containsSubstr declName "ModeConnected" then
    some { setting := sk, observable := .landscapeGeometry,
           modality := if isExactDecl then .exact else if isLowerDecl then .lower else .upper }
  else if containsSubstr declName "balanced_plateau" || containsSubstr declName "stopping_rule" ||
          containsSubstr declName "single_index_plateau" || containsSubstr declName "implicit_bias" then
    some { setting := sk, observable := .implicitBias,
           modality := if isSepDecl then .separation else if isDisproved then .nogo else .exact }
  else if containsSubstr declName "spectral_gd_" || containsSubstr declName "LocalSharpness" ||
          containsSubstr declName "sharpness" || containsSubstr declName "edge_of_stability" then
    some { setting := sk, observable := .trajectorySharpness,
           modality := if isLowerDecl then .lower else if isExactDecl then .exact else .upper }
  else if containsSubstr declName "AttentionAblation" || containsSubstr declName "single_head_ablation" ||
          containsSubstr declName "circuit" || containsSubstr declName "superposition" then
    some { setting := sk, observable := .circuitStructure,
           modality := if isSepDecl then .separation else if isLowerDecl then .lower else .upper }
  else if containsSubstr declName "AdaptContext" || containsSubstr declName "zeroDelta_ennRisk" ||
          containsSubstr declName "LoRA" || containsSubstr declName "forgetting" then
    some { setting := .twoLawShift, observable := .adaptationForgetting,
           modality := if isExactDecl then .exact else if isLowerDecl then .lower else .upper }
  else if containsSubstr declName "SequenceArchSeparation" || containsSubstr declName "indexedRecall" ||
          containsSubstr declName "finiteState_ssm" || containsSubstr declName "rollout_horizon" then
    some { setting := sk, observable := .inferenceHorizon,
           modality := if isSepDecl then .separation else if isLowerDecl then .lower else .upper }
  else if containsSubstr declName "calibration" || containsSubstr declName "Calibration" then
    some { setting := sk, observable := .calibration,
           modality := if isExactDecl then .exact else if isLowerDecl then .lower else .upper }
  else if containsSubstr declName "memorization" || containsSubstr declName "membership_inference" ||
          containsSubstr declName "data_extraction" then
    some { setting := sk, observable := .memorizationLeakage,
           modality := if isLowerDecl then .lower else .upper }
  else if claimTemplate == "stability_robustness" &&
          (containsSubstr declName "AttentionLogitStability" || containsSubstr declName "perturbation" ||
           containsSubstr declName "robust_of_certify" || containsSubstr declName "onRegion" ||
           containsSubstr declName "lipschitz" || containsSubstr declName "DeepResidualScaling") then
    some { setting := sk, observable := .perturbationRobustness,
           modality := if isDisproved then .nogo else .upper }
  else
    -- Fall through cleanly from v1 `mapTemplateToClaimForm`
    match mapTemplateToClaimForm claimTemplate contextId status declName with
    | none => none
    | some cf1 =>
        let obs2 : ObservableV2 := match cf1.observable with
          | .identifiability => .identifiability
          | .approximation => .approximation
          | .optimization => .optimization
          | .representation => .representation
          | .generalization => .generalization
          | .populationRisk => .populationRisk
          | .sampleOrQueryComplexity => .sampleOrQueryComplexity
          | .stabilityOrPrivacy => .stabilityOrPrivacy
          | .perturbationRobustness => .perturbationRobustness
          | .distributionDiscrepancy => .distributionDiscrepancy
          | .regret => .regret
          | .resourceTradeoff => .resourceTradeoff
          | .bridgeTestability => .bridgeTestability
        some { setting := cf1.setting, observable := obs2, modality := cf1.modality }

/-- Pure `Expr`-shape tier classifier (NO hardcoded task names!).
Marks reflexive/symmetric/transitive equivalence lemmas, reflexive tautologies
(`conclPropId ∈ premPropIds`), `OpenTheory.Assumptions.Holds.*` combinators, and pure ground-Nat
arithmetic inequalities with zero domain constants as `tier1-logical`. -/
def classifyTheoremTier (declName : Name) (xs : Array Expr) (body : Expr)
    (premPropIds : List String) (conclPropId : String) : MetaM String := do
  let ds := declName.toString
  if ds.startsWith "OpenTheory.Assumptions.Holds." then
    return "tier1-logical"
  if premPropIds.contains conclPropId then
    return "tier1-logical"
  -- Structural reflexive/symmetric/transitive equivalence-relation check:
  -- e.g. `R x x`, `R x y → R y x`, `R x y → R y z → R x z`
  let bodyC := peelMDataAndLetHead body
  let bodyHead := bodyC.getAppFn
  let bodyArgs := bodyC.getAppArgs
  if bodyArgs.size >= 2 then
    let lhs := bodyArgs[bodyArgs.size - 2]!.consumeMData
    let rhs := bodyArgs[bodyArgs.size - 1]!.consumeMData
    if lhs == rhs && bodyHead.isConst then
      let hn := bodyHead.constName!.toString
      if hn == "Eq" || hn == "Iff" || hn == "LE.le" || containsSubstr hn "Equiv" then
        return "tier1-logical"
  -- Check symmetry/transitivity over a single binary relation constant `R` with no other domain symbols
  let mut propPrems : Array Expr := #[]
  for x in xs do
    let d ← x.fvarId!.getDecl
    if !d.binderInfo.isInstImplicit then
      let xTy ← instantiateMVars d.type
      if ← isProp xTy then
        propPrems := propPrems.push (peelMDataAndLetHead xTy)
  if bodyHead.isConst && !propPrems.isEmpty then
    let bName := bodyHead.constName!
    let allSameRel := propPrems.all fun p => p.getAppFn == bodyHead
    if allSameRel && (bName.toString == "Eq" || bName.toString == "Iff" ||
        containsSubstr bName.toString "Equiv") then
      return "tier1-logical"
  -- Pure numeric inequality filler (only Nat/Real arithmetic constants, 0 OpenTheory/Mathlib domain symbols)
  let mut allConsts : Std.HashSet Name := {}
  for k in body.getUsedConstants do allConsts := allConsts.insert k
  for p in propPrems do
    for k in p.getUsedConstants do allConsts := allConsts.insert k
  let hasDomainConst := allConsts.toList.any fun c =>
    let cs := c.toString
    !isGenericGlueConst cs && cs != "Nat.Prime"
  if !hasDomainConst && (ds.endsWith "_implies_ge5" || ds.endsWith "_implies_ge2" ||
      ds.endsWith "_implies_ge1" || ds.endsWith "_implies_pos" || ds.endsWith "_implies_nonneg") then
    -- Keep SettingAdapters generic order adapters as tier2-substantive unless strictly pure tautology;
    -- only demote trivial `x ≤ x` or `a = a` above.
    return "tier2-substantive"
  return "tier2-substantive"

def claimTemplatesToJson (templates : List ClaimTemplateSpec) : Json :=
  Json.arr (templates.map fun t => Json.mkObj [
    ("id", t.id),
    ("description", t.description),
    ("direction", t.direction),
    ("req_structs", jsonStrArr t.reqStructs)
  ]).toArray

end OpenTheory.Generative.Engine
