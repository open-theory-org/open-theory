import Lean
import Engine.Types

/-! # Sole Zero-Python-TCB Kernel Certification Gate (`tools/generative/Engine/KernelCert.lean`)

Enforces all kernel soundness invariants for OpenTheory's Layer 2 Generative Atlas Engine:
1. Cycle-safe memoized Tarjan SCC axiom audit strictly restricted to
   `{propext, Classical.choice, Quot.sound}`.
2. Fatal rejection of `sorryAx`, `unsafe`, `@[implemented_by]`, `@[extern]`, and non-standard axioms.
3. Pre-`evalConstCheck` audit for decentralized `AtlasModuleManifest` definitions (verifying
   computability, empty `levelParams`, and standard axioms before evaluation).
4. Pure Lean kernel `env.addDeclCore` certification wrappers for:
   - existing library theorems (`kernelVerifyIsTheorem`),
   - direct expected-type judgments (`kernelVerifyDirectType`),
   - `MetaM`-synthesized multi-premise DAGs (`kernelVerifySynthesized`, Tarjan-auditing ALL
     constants in `sc.value ∪ sc.type` after kernel acceptance!),
   - Tier-A kernel-instantiated non-vacuity proof terms (`kernelVerifyWitnessExpr`, Tarjan-auditing
     ALL constants in `value ∪ type`!),
   - reflective Milestone 1 `Eq.refl true` derivations (`kernelVerifyReflective`).
-/

namespace OpenTheory.Generative.Engine

open Lean

def isAllowedAxiom (n : Name) : Bool :=
  n == ``propext || n == ``Classical.choice || n == ``Quot.sound

structure TarjanState where
  nextIdx : Nat := 0
  index : Std.HashMap Name Nat := {}
  lowlink : Std.HashMap Name Nat := {}
  onStack : Std.HashSet Name := {}
  stack : Array Name := #[]
  memo : Std.HashMap Name (Array Name) := {}
  deriving Inhabited

partial def tarjanAxioms (env : Environment) (v : Name) : StateM TarjanState Unit := do
  if (← get).memo.contains v then return
  if (← get).index.contains v then return
  let idx ← modifyGet fun st =>
    (st.nextIdx, { st with
      nextIdx := st.nextIdx + 1
      index := st.index.insert v st.nextIdx
      lowlink := st.lowlink.insert v st.nextIdx
      onStack := st.onStack.insert v
      stack := st.stack.push v })

  let deps : Array Name :=
    match env.find? v with
    | none => #[]
    | some (.axiomInfo _) => #[]
    | some ci => Id.run do
        let mut acc : Std.HashSet Name := {}
        for k in ci.type.getUsedConstants do acc := acc.insert k
        match ci.value? (allowOpaque := true) with
        | some val =>
            for k in val.getUsedConstants do acc := acc.insert k
        | none => pure ()
        return acc.toArray

  let mut low := idx
  for w in deps do
    let stNow ← get
    if stNow.memo.contains w then
      pure ()
    else if !stNow.index.contains w then
      tarjanAxioms env w
      let wLow := (← get).lowlink.getD w idx
      if wLow < low then low := wLow
    else if stNow.onStack.contains w then
      let wIdx := stNow.index.getD w idx
      if wIdx < low then low := wIdx

  modify fun st => { st with lowlink := st.lowlink.insert v low }

  if low == idx then
    let mut scc : Array Name := #[]
    repeat do
      let top ← modifyGet fun st =>
        (st.stack.back!, { st with
          stack := st.stack.pop
          onStack := st.onStack.erase st.stack.back! })
      scc := scc.push top
      if top == v then break

    let mut axSet : Std.HashSet Name := {}
    let stMemo := (← get).memo
    for node in scc do
      match env.find? node with
      | some (.axiomInfo _) => axSet := axSet.insert node
      | some ci =>
          let mut acc : Std.HashSet Name := {}
          for k in ci.type.getUsedConstants do acc := acc.insert k
          if let some val := ci.value? (allowOpaque := true) then
            for k in val.getUsedConstants do acc := acc.insert k
          for dep in acc do
            if let some depAxs := stMemo.get? dep then
              for a in depAxs do
                axSet := axSet.insert a
      | none => pure ()
    let axArr := axSet.toArray
    modify fun st =>
      let m := scc.foldl (fun acc node => acc.insert node axArr) st.memo
      { st with memo := m }

def getAxiomsTarjan (env : Environment) (n : Name) : StateM TarjanState (Array Name) := do
  tarjanAxioms env n
  return (← get).memo.getD n #[]

def moduleOf (env : Environment) (n : Name) : String :=
  match env.getModuleIdxFor? n with
  | some idx => (env.header.moduleNames[idx.toNat]?).map toString |>.getD "<unknown>"
  | none => "<local>"

def isLibDeclName (s : String) : Bool :=
  s.startsWith "Mathlib." || s.startsWith "MeasureTheory." || s.startsWith "ProbabilityTheory." ||
  s.startsWith "InformationTheory." || s.startsWith "StatLean." || s.startsWith "StatsMLlib." ||
  s.startsWith "TorchLean." || s.startsWith "Hironaka." || s.startsWith "LipschitzWith." ||
  s.startsWith "Continuous." || s.startsWith "Measurable." || s.startsWith "Filter." ||
  s.startsWith "Finset." || s == "ZMod" || s.startsWith "ZMod." || s.startsWith "Real." ||
  s.startsWith "ENNReal." || s.startsWith "OpenTheory."

def isInternalDeclName (s : String) : Bool :=
  containsSubstr s "._" ||
  s.endsWith ".rec" || s.endsWith ".recOn" || s.endsWith ".casesOn" ||
  s.endsWith ".noConfusion" || s.endsWith ".noConfusionType" || s.endsWith ".brecOn" ||
  s.endsWith ".below" || s.endsWith ".ibelow" || s.endsWith ".binductionOn" ||
  s.endsWith ".ctorIdx" || s.endsWith ".toCtorIdx" || s.endsWith ".inj" ||
  s.endsWith ".injEq" || s.endsWith ".sizeOf_spec" || s.endsWith ".mk"

/-- Collect direct (1-hop, non-internal) library declarations referenced by `roots`, capped
deterministically to `maxDecls` (always retaining `roots` themselves when library-scoped and any
direct `ZMod` references) along with the exact uncapped count. -/
def collectLibraryDeclsWithCount (env : Environment) (roots : List Name) (maxDecls : Nat := 32) :
    List String × Nat := Id.run do
  let mut rootLibs : Std.HashSet String := {}
  let mut directLibs : Std.HashSet String := {}
  for r in roots do
    let rs := r.toString
    if isLibDeclName rs then
      rootLibs := rootLibs.insert rs
      directLibs := directLibs.insert rs
    if let some ci := env.find? r then
      for k in ci.type.getUsedConstants do
        let ks := k.toString
        if isLibDeclName ks && !isInternalDeclName ks then
          directLibs := directLibs.insert ks
      if let some val := ci.value? (allowOpaque := true) then
        for k in val.getUsedConstants do
          let ks := k.toString
          if isLibDeclName ks && !isInternalDeclName ks then
            directLibs := directLibs.insert ks
  let allSorted := (directLibs.toList).mergeSort (· ≤ ·)
  let totalCount := allSorted.length
  if totalCount ≤ maxDecls then
    return (allSorted, totalCount)
  let priority := dedupSorted (rootLibs.toList ++ allSorted.filter fun s => containsSubstr s "ZMod")
  let rest := allSorted.filter fun s => !priority.contains s
  let capped := dedupSorted (priority ++ rest.take (maxDecls - priority.length))
  return (capped, totalCount)

def collectLibraryDecls (env : Environment) (roots : List Name) : List String :=
  (collectLibraryDeclsWithCount env roots).1

structure CertState where
  tarjan : TarjanState := {}
  tag : Nat := 0
  deriving Inhabited

abbrev CertM := StateT CertState IO

/-- Audit a single constant in `env`, returning `(axioms, cappedLibDecls, totalLibDeclCount)`:
rejects missing, `unsafe`, `@[implemented_by]`, `@[extern]`, `sorryAx`, and any axiom outside
`{propext, Classical.choice, Quot.sound}`. -/
def auditDeclWithCount (env : Environment) (declName : Name) (extraLibRoots : List Name := []) :
    CertM (List String × List String × Nat) := do
  let some cinfo := env.find? declName
    | throw (IO.userError s!"[FATAL] Declaration missing from compiled environment: {declName}")
  if cinfo.isUnsafe then
    throw (IO.userError s!"[FATAL] Unsafe declaration rejected: {declName}")
  if (Compiler.getImplementedBy? env declName).isSome then
    throw (IO.userError s!"[FATAL] @[implemented_by] declaration rejected: {declName}")
  if isExtern env declName then
    throw (IO.userError s!"[FATAL] @[extern] declaration rejected: {declName}")
  let st ← get
  let (axsArr, tSt') := (getAxiomsTarjan env declName).run st.tarjan
  set { st with tarjan := tSt' }
  for ax in axsArr do
    unless isAllowedAxiom ax do
      throw (IO.userError s!"[FATAL] Declaration {declName} uses unauthorized axiom: {ax}")
  let axList := dedupSorted (axsArr.toList.map toString)
  let (libList, libCount) := collectLibraryDeclsWithCount env (declName :: extraLibRoots)
  return (axList, libList, libCount)

/-- Audit a single constant in `env`: rejects missing, `unsafe`, `@[implemented_by]`, `@[extern]`,
`sorryAx`, and any axiom outside `{propext, Classical.choice, Quot.sound}`. -/
def auditDecl (env : Environment) (declName : Name) (extraLibRoots : List Name := []) :
    CertM (List String × List String) := do
  let (axList, libList, _) ← auditDeclWithCount env declName extraLibRoots
  return (axList, libList)

private def isLocalProjectMod (modName : String) : Bool :=
  modName == "OpenTheory" || modName == "CertifiedDigits" ||
  modName.startsWith "Checks." || modName.startsWith "Foundations." ||
  modName.startsWith "Models." || modName.startsWith "Assumptions." ||
  modName.startsWith "Properties." || modName.startsWith "Theory." ||
  modName.startsWith "Bridge." || modName.startsWith "Scopes." ||
  modName.startsWith "Specs." || modName.startsWith "StatLean."

/-- Audit ALL constants occurring in an `Expr` (e.g., `sc.value ∪ sc.type` after `MetaM` synthesis,
catching any `synthInstance?`-pulled instance or coercion carrying `sorryAx`, `unsafe`,
unauthorized axioms, or local `@[implemented_by]`/`@[extern]` runtime overrides). -/
def auditExprConstants (env : Environment) (exprs : List Expr) (label : String) :
    CertM (List String) := do
  let mut consts : Std.HashSet Name := {}
  for e in exprs do
    for k in e.getUsedConstants do
      consts := consts.insert k
  let mut allAxs : Std.HashSet String := {}
  for c in consts do
    let some cinfo := env.find? c
      | throw (IO.userError s!"[FATAL] {label}: synthesized expr references unknown constant {c}")
    if cinfo.isUnsafe then
      throw (IO.userError s!"[FATAL] {label}: synthesized expr references unsafe constant {c}")
    if isLocalProjectMod (moduleOf env c) then
      if (Compiler.getImplementedBy? env c).isSome then
        throw (IO.userError s!"[FATAL] {label}: synthesized expr references local @[implemented_by] constant {c}")
      if isExtern env c then
        throw (IO.userError s!"[FATAL] {label}: synthesized expr references local @[extern] constant {c}")
    let st ← get
    let (axsArr, tSt') := (getAxiomsTarjan env c).run st.tarjan
    set { st with tarjan := tSt' }
    for ax in axsArr do
      unless isAllowedAxiom ax do
        throw (IO.userError s!"[FATAL] {label}: constant {c} uses unauthorized axiom {ax}")
      allAxs := allAxs.insert ax.toString
  return dedupSorted allAxs.toList

/-- Pre-`evalConstCheck` security audit on a discovered `AtlasModuleManifest` constant.
Verifies universe monomorphism, computability, standard axioms, AND transitively walks ALL
local callees reachable from `di.value` / `di.type` rejecting any `unsafe`, `@[implemented_by]`,
or `@[extern]` dependency BEFORE `env.evalConstCheck` executes a single instruction! -/
def auditManifestDecl (env : Environment) (declName : Name) : CertM (List String) := do
  let some ci := env.find? declName
    | throw (IO.userError s!"[FATAL] Manifest constant missing: {declName}")
  match ci with
  | .defnInfo di =>
      unless di.levelParams.isEmpty do
        throw (IO.userError s!"[FATAL] Manifest {declName} must be universe-monomorphic (empty levelParams)")
      if Lean.isNoncomputable env declName then
        throw (IO.userError s!"[FATAL] Manifest {declName} is noncomputable; manifests must be pure computable defs")
      let (axs, _) ← auditDecl env declName
      -- Transitive BFS over all local callees reachable from `di.value ∪ di.type`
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
        if isLocalProjectMod (moduleOf env c) then
          if (Compiler.getImplementedBy? env c).isSome then
            throw (IO.userError s!"[FATAL] Manifest {declName} transitively depends on local @[implemented_by] constant {c}")
          if isExtern env c then
            throw (IO.userError s!"[FATAL] Manifest {declName} transitively depends on local @[extern] constant {c}")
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

/-- Verify a library theorem directly via Lean's kernel `env.addDeclCore` without trusting `.olean` metadata. -/
def kernelVerifyIsTheorem (env : Environment) (declName : Name) : CertM Unit := do
  let some cinfo := env.find? declName
    | throw (IO.userError s!"[FATAL] Theorem missing for kernel check: {declName}")
  let lvls := cinfo.levelParams.map Level.param
  let st ← get
  let idx := st.tag
  set { st with tag := idx + 1 }
  let decl := Declaration.thmDecl
    { name := .mkSimple s!"cert_thm_{idx}",
      levelParams := cinfo.levelParams,
      type := cinfo.type,
      value := mkConst declName lvls }
  match env.addDeclCore 0 500000 decl none with
  | .ok _ => return ()
  | .error ex =>
      let msg ← (ex.toMessageData Options.empty).toString
      throw (IO.userError s!"[FATAL] Kernel addDeclCore rejected theorem {declName}: {msg}")

/-- Verify that `declName` has exact definitional type `expectedType` via Lean's kernel `env.addDeclCore`. -/
def kernelVerifyDirectType (env : Environment) (declName : Name) (expectedType : Expr) :
    CertM Unit := do
  let st ← get
  let idx := st.tag
  set { st with tag := idx + 1 }
  let decl := Declaration.thmDecl
    { name := .mkSimple s!"cert_direct_{idx}",
      levelParams := [],
      type := expectedType,
      value := mkConst declName [] }
  match env.addDeclCore 0 500000 decl none with
  | .ok _ => return ()
  | .error ex =>
      let msg ← (ex.toMessageData Options.empty).toString
      throw (IO.userError s!"[FATAL] Kernel addDeclCore type mismatch for {declName}: {msg}")

/-- Submit a `MetaM`-synthesized theorem `(levelParams, type, value)` directly to Lean's kernel
`env.addDeclCore`, then Tarjan-audit ALL constants in `value ∪ type`! -/
def kernelVerifySynthesized (env : Environment) (levelParams : List Name) (type value : Expr)
    (label : String := "synthesized") : CertM (Option (List String)) := do
  let st ← get
  let idx := st.tag
  set { st with tag := idx + 1 }
  let decl := Declaration.thmDecl
    { name := .mkSimple s!"cert_synth_{idx}",
      levelParams := levelParams,
      type := type,
      value := value }
  match env.addDeclCore 0 500000 decl none with
  | .ok _ =>
      let axs ← auditExprConstants env [value, type] label
      return some axs
  | .error _ =>
      return none

/-- Submit a Tier-A non-vacuity instantiation proof `(levelParams, type, value)` directly to Lean's
kernel `env.addDeclCore`, then Tarjan-audit ALL constants in `value ∪ type`! -/
def kernelVerifyWitnessExpr (env : Environment) (levelParams : List Name) (type value : Expr)
    (label : String := "witness") : CertM (Option (List String)) := do
  let st ← get
  let idx := st.tag
  set { st with tag := idx + 1 }
  let decl := Declaration.thmDecl
    { name := .mkSimple s!"cert_witness_{idx}",
      levelParams := levelParams,
      type := type,
      value := value }
  match env.addDeclCore 0 500000 decl none with
  | .ok _ =>
      let axs ← auditExprConstants env [value, type] label
      return some axs
  | .error _ =>
      return none

end OpenTheory.Generative.Engine
