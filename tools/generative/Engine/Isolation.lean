import Lean
import Engine.Types
import Engine.Canonicalize

/-! # Isolated `LocalContext` Typeclass Probes & Weak-Context Guards (`tools/generative/Engine/Isolation.lean`)

Proves mechanically in Lean `MetaM` (`withLCtx {} {}` + `resetSynthInstanceCache` +
`synthInstance?` + `isDefEq` + `Meta.check`) that stronger typeclasses (`PseudoMetricSpace`,
`BorelSpace`, `Fintype`, `Nonempty`, `DecidableEq`) CANNOT synthesize in weaker contexts
(`ctx_bare`, `ctx_top`, `ctx_metric`, `ctx_prob`, `ctx_setting_wellposed`).

Also enforces the `#22` #4 isolation invariant on computed `ContextNode.activeStructs` so upward
struct synchronization can NEVER leak stronger structs into isolated weak contexts.
-/

namespace OpenTheory.Generative.Engine

open Lean Meta

structure IsolationProbeResult where
  contextId : String
  synthesized : List String
  blocked : List String
  defEqVerified : Bool
  passed : Bool
  deriving Inhabited

private def withLocalInst {α : Type} (name : Name) (type : Expr) (k : Expr → MetaM α) : MetaM α :=
  withLocalDecl name .instImplicit type fun fvar => do
    resetSynthInstanceCache
    k fvar

def runIsolatedProbes (ctxId : String) (x y : Expr) (pOpt : Option Expr) :
    MetaM IsolationProbeResult := do
  let mkTopGoal : MetaM (Option Expr) :=
    try some <$> mkAppM `TopologicalSpace #[x] catch _ => pure none
  let mkMeasGoal : MetaM (Option Expr) :=
    try some <$> mkAppM `MeasurableSpace #[x] catch _ => pure none
  let mkBorelGoal : MetaM (Option Expr) := do
    let some tg ← mkTopGoal | return none
    let some mg ← mkMeasGoal | return none
    let some tInst ← (try synthInstance? tg catch _ => pure none) | return none
    let some mInst ← (try synthInstance? mg catch _ => pure none) | return none
    try some <$> mkAppOptM `BorelSpace #[some x, some tInst, some mInst] catch _ => pure none
  let mkSingGoal : MetaM (Option Expr) := do
    let some mg ← mkMeasGoal | return none
    let some mInst ← (try synthInstance? mg catch _ => pure none) | return none
    try some <$> mkAppOptM `MeasurableSingletonClass #[some x, some mInst] catch _ => pure none

  let probeDefs : List (String × MetaM (Option Expr)) := [
    ("TopologicalSpace X", mkTopGoal),
    ("PseudoEMetricSpace X", try some <$> mkAppM `PseudoEMetricSpace #[x] catch _ => pure none),
    ("PseudoMetricSpace X", try some <$> mkAppM `PseudoMetricSpace #[x] catch _ => pure none),
    ("MeasurableSpace X", mkMeasGoal),
    ("BorelSpace X", mkBorelGoal),
    ("Fintype X", try some <$> mkAppM `Fintype #[x] catch _ => pure none),
    ("Nonempty X", try some <$> mkAppM `Nonempty #[x] catch _ => pure none),
    ("DecidableEq Y", try some <$> mkAppM `DecidableEq #[y] catch _ => pure none),
    ("MeasurableSingletonClass X", mkSingGoal),
    ("IsProbabilityMeasure P", match pOpt with
      | some p => try some <$> mkAppM `MeasureTheory.IsProbabilityMeasure #[p] catch _ => pure none
      | none => pure none)
  ]
  let mut synth : List String := []
  let mut blocked : List String := []
  let mut allDefEq : Bool := true
  for (lbl, mkGoal) in probeDefs do
    let goalOpt ← mkGoal
    match goalOpt with
    | none => blocked := blocked ++ [lbl]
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
        | none => blocked := blocked ++ [lbl]
  return {
    contextId := ctxId
    synthesized := synth
    blocked := blocked
    defEqVerified := allDefEq
    passed := allDefEq
  }

/-- Execute full empty-`LocalContext` typeclass synthesis isolation probes across weak and strong
contexts. Throws fatal error on any ambient instance leak! -/
def checkContextIsolation : MetaM (List IsolationProbeResult) := do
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
        withLocalInst `instTopX (← mkAppM `TopologicalSpace #[x]) fun _ =>
          runIsolatedProbes "ctx_top" x y none
      unless rTop.synthesized.contains "TopologicalSpace X" &&
             rTop.blocked.contains "PseudoMetricSpace X" &&
             rTop.blocked.contains "MeasurableSpace X" &&
             rTop.blocked.contains "BorelSpace X" &&
             rTop.blocked.contains "Fintype X" do
        throwError "[FATAL] Context isolation breach in ctx_top! synth={rTop.synthesized} blocked={rTop.blocked}"

      -- 3. `ctx_metric`: ONLY `[PseudoMetricSpace X]`
      let rMetric ←
        withLocalInst `instMetX (← mkAppM `PseudoMetricSpace #[x]) fun _ =>
          runIsolatedProbes "ctx_metric" x y none
      unless rMetric.synthesized.contains "PseudoMetricSpace X" &&
             rMetric.synthesized.contains "TopologicalSpace X" &&
             rMetric.blocked.contains "MeasurableSpace X" &&
             rMetric.blocked.contains "BorelSpace X" &&
             rMetric.blocked.contains "Fintype X" do
        throwError "[FATAL] Context isolation breach in ctx_metric!"

      -- 4. `ctx_prob`: ONLY `[MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]`
      let rProb ←
        withLocalInst `instMeasX (← mkAppM `MeasurableSpace #[x]) fun instMeasX => do
        let measTy ← mkAppOptM `MeasureTheory.Measure #[some x, some instMeasX]
        withLocalDeclD `P measTy fun p => do
        withLocalInst `instProbP (← mkAppM `MeasureTheory.IsProbabilityMeasure #[p]) fun _ =>
          runIsolatedProbes "ctx_prob" x y (some p)
      unless rProb.synthesized.contains "MeasurableSpace X" &&
             rProb.synthesized.contains "IsProbabilityMeasure P" &&
             rProb.blocked.contains "TopologicalSpace X" &&
             rProb.blocked.contains "PseudoMetricSpace X" &&
             rProb.blocked.contains "BorelSpace X" &&
             rProb.blocked.contains "Fintype X" do
        throwError "[FATAL] Context isolation breach in ctx_prob!"

      -- 5. `ctx_borel_prob`: join `[PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] [IsProbabilityMeasure P]`
      let rBorel ←
        withLocalInst `instMetX (← mkAppM `PseudoMetricSpace #[x]) fun _ => do
        withLocalInst `instMeasX (← mkAppM `MeasurableSpace #[x]) fun instMeasX => do
        let topInst ← synthInstance (← mkAppM `TopologicalSpace #[x])
        let borelTy ← mkAppOptM `BorelSpace #[some x, some topInst, some instMeasX]
        withLocalInst `instBorelX borelTy fun _ => do
        let measTy ← mkAppOptM `MeasureTheory.Measure #[some x, some instMeasX]
        withLocalDeclD `P measTy fun p => do
        withLocalInst `instProbP (← mkAppM `MeasureTheory.IsProbabilityMeasure #[p]) fun _ =>
          runIsolatedProbes "ctx_borel_prob" x y (some p)
      unless rBorel.synthesized.contains "PseudoMetricSpace X" &&
             rBorel.synthesized.contains "MeasurableSpace X" &&
             rBorel.synthesized.contains "BorelSpace X" &&
             rBorel.synthesized.contains "IsProbabilityMeasure P" &&
             rBorel.blocked.contains "Fintype X" do
        throwError "[FATAL] Context isolation breach in ctx_borel_prob!"

      -- 6. `ctx_setting_wellposed`: `[MeasurableSpace X/Y] [IsProbabilityMeasure P]`
      let rSettingWP ←
        withLocalInst `instMeasX (← mkAppM `MeasurableSpace #[x]) fun instMeasX => do
        withLocalInst `instMeasY (← mkAppM `MeasurableSpace #[y]) fun _ => do
        let measTy ← mkAppOptM `MeasureTheory.Measure #[some x, some instMeasX]
        withLocalDeclD `P measTy fun p => do
        withLocalInst `instProbP (← mkAppM `MeasureTheory.IsProbabilityMeasure #[p]) fun _ =>
          runIsolatedProbes "ctx_setting_wellposed" x y (some p)
      unless rSettingWP.synthesized.contains "MeasurableSpace X" &&
             rSettingWP.synthesized.contains "IsProbabilityMeasure P" &&
             rSettingWP.blocked.contains "PseudoMetricSpace X" &&
             rSettingWP.blocked.contains "BorelSpace X" &&
             rSettingWP.blocked.contains "Fintype X" do
        throwError "[FATAL] Context isolation breach in ctx_setting_wellposed!"

      -- 7. `ctx_setting_bridge_near`: full Borel metric + DecidableEq + MeasurableSingletonClass
      let rBridge ←
        withLocalInst `instMetX (← mkAppM `PseudoMetricSpace #[x]) fun _ => do
        withLocalInst `instMeasX (← mkAppM `MeasurableSpace #[x]) fun instMeasX => do
        let topInst ← synthInstance (← mkAppM `TopologicalSpace #[x])
        let borelTy ← mkAppOptM `BorelSpace #[some x, some topInst, some instMeasX]
        withLocalInst `instBorelX borelTy fun _ => do
        let singTy ← mkAppOptM `MeasurableSingletonClass #[some x, some instMeasX]
        withLocalInst `instSingX singTy fun _ => do
        withLocalInst `instDecY (← mkAppM `DecidableEq #[y]) fun _ => do
        let measTy ← mkAppOptM `MeasureTheory.Measure #[some x, some instMeasX]
        withLocalDeclD `P measTy fun p => do
        withLocalInst `instProbP (← mkAppM `MeasureTheory.IsProbabilityMeasure #[p]) fun _ =>
          runIsolatedProbes "ctx_setting_bridge_near" x y (some p)
      unless rBridge.synthesized.contains "PseudoMetricSpace X" &&
             rBridge.synthesized.contains "BorelSpace X" &&
             rBridge.synthesized.contains "DecidableEq Y" &&
             rBridge.synthesized.contains "MeasurableSingletonClass X" &&
             rBridge.blocked.contains "Fintype X" do
        throwError "[FATAL] Context isolation breach in ctx_setting_bridge_near!"

      return [rBare, rTop, rMetric, rProb, rBorel, rSettingWP, rBridge]

/-- Hard isolation assertion (`#22` #4): verifies that upward struct synchronization NEVER injected
stronger structs (`PseudoMetricSpace`, `BorelSpace`, `Fintype`, `DecidableEq`, etc.) into isolated
weak contexts (`ctx_bare`..`ctx_prob`, `ctx_setting_wellposed`). -/
def verifyWeakContextStructsIsolated (ctxs : List ContextNode) : IO Unit := do
  for c in ctxs do
    for s in c.activeStructs do
      if structForbiddenInCtx c.id s then
        throw (IO.userError s!"[FATAL] Isolation leak (#22 #4): forbidden struct '{s}' injected into weak context '{c.id}'!")

def isolationResultsToJson (results : List IsolationProbeResult) : Json :=
  Json.arr (results.map fun ir => Json.mkObj [
    ("context_id", ir.contextId),
    ("synthesized", jsonStrArr ir.synthesized),
    ("blocked", jsonStrArr ir.blocked),
    ("def_eq_verified", ir.defEqVerified),
    ("passed", ir.passed)
  ]).toArray

end OpenTheory.Generative.Engine
