import Lean

open Lean

def isAllowedAxiom (n : Name) : Bool :=
  n == ``Classical.choice || n == ``Quot.sound || n == ``propext || n == ``sorryAx

def isAllowedForCompleted (n : Name) : Bool :=
  isAllowedAxiom n && n != ``sorryAx

/-- Existing research targets only. New declarations are strict by default. A statement that lands
before its proof (AGENTS.md) is listed here until the pull request that proves it. -/
def openTargets : List Name := []

/-- Local project module roots owned by OpenTheory (closed against the `"OpenTheory"`-prefix bypass). -/
def localModuleRoots : List Name :=
  [`OpenTheory, `CertifiedDigits, `Checks, `Foundations, `Models, `Assumptions,
   `Properties, `Theory, `Bridge, `Scopes, `Specs, `FoML, `StatLean, `SLT]

def coreModuleRoots : List Name :=
  [`Checks, `Foundations, `Models, `Assumptions, `Properties, `Theory, `Bridge, `Scopes, `Specs]

def isLocalModule (modName : Name) : Bool :=
  localModuleRoots.contains modName.getRoot

def isCoreModule (modName : Name) : Bool :=
  coreModuleRoots.contains modName.getRoot

structure TarjanState where
  nextIdx : Nat := 0
  index : Std.HashMap Name Nat := {}
  lowlink : Std.HashMap Name Nat := {}
  stack : Array Name := #[]
  onStack : Std.HashSet Name := {}
  memo : Std.HashMap Name (Array Name) := {}

/-- Exact O(V + E) cycle-safe axiom collector via Tarjan's SCC algorithm: mutual/cyclic
definitions are popped together as one SCC and receive the exact union of reachable axioms
without ever caching incomplete `#[]` entries or re-traversing subtrees.
Uses linear `modify`/`modifyGet` destructuring so HashMap/HashSet/Array updates stay RC=1 in-place. -/
partial def tarjanAxioms (env : Environment) (v : Name) : StateM TarjanState Unit := do
  let already ← modifyGet fun st => (st.memo.contains v || st.index.contains v, st)
  if already then
    return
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
safe declaration in `env` (blocks name-spoofing like `unsafe def OpenTheory.evil._boxed` AND
explicitly rejects `._unsafe_rec` produced by `partial def` in `formal/core/`!). -/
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
    -- Only allow internal compiler artifacts (e.g. `_cstage1`/`_cstage2`/`_boxed`/`_closed_`/`_lambda_`/`_jp_`)
    -- when they are genuinely internal or attached to an existing safe parent declaration!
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

/-- Resolve blueprint references against the actual imported Lean environment. -/
def blueprintNames (source : String) : List Name :=
  ((source.splitOn "\\lean{").drop 1).flatMap fun block =>
    ((block.splitOn "}").head!).splitOn "," |>.map fun name => name.trimAscii.toString.toName

/-- Load Lake's `importArts` map from built `.setup.json` files when present, so dependencies
served from Lake's artifact cache (e.g. `hironaka` with `enableArtifactCache = true`) resolve
cleanly under `lake env lean --run`. -/
def loadImportArts (setupPaths : List System.FilePath) : IO (NameMap ImportArtifacts) := do
  let mut arts : NameMap ImportArtifacts := {}
  for p in setupPaths do
    if ← p.pathExists then
      let setup ← ModuleSetup.load p
      for (modName, modArts) in setup.importArts do
        arts := arts.insert modName modArts
  return arts

def main : IO UInt32 := do
  let arts ← loadImportArts
    [".lake/build/ir/OpenTheory.setup.json", ".lake/build/ir/CertifiedDigits.setup.json"]
  let env ← importModules #[{ module := `OpenTheory }, { module := `CertifiedDigits }]
    {} 0 #[] false false .private arts
  let names := blueprintNames (← IO.FS.readFile "blueprint/src/content.tex")
  for name in names do
    if (env.find? name).isNone then
      IO.println s!"[FATAL] Blueprint declaration not found in Lean: {name}"
      return 1
  IO.println s!"[VERIFIED] {names.length} blueprint references resolve in Lean (including imports)."

  let mut tState : TarjanState := {}
  let mut violations : List (Name × Name) := []
  let mut unsafeUserDecls : List (Name × Name) := []
  let mut forbiddenCoreAttrs : List (Name × String × Name) := []
  let mut sorryDecls : List Name := []
  let mut auditedCount : Nat := 0

  for (declName, info) in env.constants.toList do
    let inLocalMod :=
      match env.getModuleIdxFor? declName with
      | some idx =>
        match env.header.moduleNames[idx.toNat]? with
        | some modName => some modName
        | none => none
      | none => none
    let isTarget :=
      declName.toString.startsWith "OpenTheory" ||
      (inLocalMod.map isLocalModule |>.getD false)
    unless isTarget do
      continue

    -- Reject `@[implemented_by]` and `@[extern]` anywhere in `formal/core/`.
    if let some modName := inLocalMod then
      if isCoreModule modName then
        if (Compiler.getImplementedBy? env declName).isSome then
          forbiddenCoreAttrs := (declName, "@[implemented_by]", modName) :: forbiddenCoreAttrs
        if isExtern env declName then
          forbiddenCoreAttrs := (declName, "@[extern]", modName) :: forbiddenCoreAttrs

    -- Reject user-defined `unsafe` declarations in local modules AND `partial` (`._unsafe_rec`)
    -- in `formal/core/` (AGENTS.md Rule 6).
    if info.isUnsafe then
      if let some modName := inLocalMod then
        if isLocalModule modName then
          let allowPartial := !isCoreModule modName
          if !isLegitCompilerUnsafeAux env declName allowPartial then
            unsafeUserDecls := (declName, modName) :: unsafeUserDecls
      continue

    auditedCount := auditedCount + 1
    let (axs, tState') := (getAxiomsTarjan env declName).run tState
    tState := tState'
    for ax in axs do
      if ax == ``sorryAx then
        sorryDecls := declName :: sorryDecls
      if !isAllowedForCompleted ax && !(ax == ``sorryAx && openTargets.contains declName) then
        violations := (declName, ax) :: violations

  let sorryUnique := sorryDecls.eraseDups
  IO.println s!"[INFO] Audited {auditedCount} safe declarations across all local OpenTheory modules."
  IO.println s!"[INFO] Local declarations using sorryAx: {sorryUnique.length}"
  for decl in sorryUnique do
    IO.println s!"  sorry: {decl}"

  if !forbiddenCoreAttrs.isEmpty then
    IO.println "[FATAL] Forbidden runtime-override attributes detected in formal/core/:"
    for (decl, attr, modName) in forbiddenCoreAttrs do
      IO.println s!"  Declaration: {decl} ({attr} in {modName})"
    return 1

  if !unsafeUserDecls.isEmpty then
    IO.println "[FATAL] User-defined unsafe/partial declarations detected in local modules:"
    for (decl, modName) in unsafeUserDecls do
      IO.println s!"  Declaration: {decl} (module {modName})"
    return 1

  if !violations.isEmpty then
    IO.println "[FATAL] Unauthorized axioms detected:"
    for (decl, ax) in violations do
      IO.println s!"  Declaration: {decl} -> Illegal Axiom: {ax}"
    return 1

  IO.println "[VERIFIED] All safe local declarations use only standard axioms; zero user unsafe/partial/implemented_by/extern in formal/core/; sorryAx is confined to named open targets."
  return 0
