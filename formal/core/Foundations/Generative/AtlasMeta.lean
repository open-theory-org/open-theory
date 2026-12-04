/-! # Layer 2 Generative Atlas Metadata Schema (`Foundations/Generative/AtlasMeta.lean`)

Pure Lean (`Init`-only) declarative data schema for OpenTheory's modular, task-agnostic
Layer 2 Generative Atlas Engine (`tools/generative/Engine/`).

Design invariants:
1. Imports ONLY Lean `Init` (Layer 1 `Foundations`, zero Mathlib, zero `MetaM`, zero `unsafe`,
   zero `partial`, zero `native_decide`, zero `sorry`, parser-safe for `lean_source.py` and
   `lake comparator --paranoid`).
2. Any module across `Foundations..Specs` (core general theory, Bridge, Specs, or pluggable
   Layer 3 task instances) may export a computable `def atlasManifest : AtlasModuleManifest`.
3. Manifests are **100% untrusted hints**: `tools/generative/Engine/Discover.lean` audits every
   manifest constant via `KernelCert.auditDecl` BEFORE `env.evalConstCheck`, and every referenced
   theorem, witness, countermodel, open frontier, bridge rule, transfer, spec claim, bracket, or
   recipe declaration is independently verified via Lean's kernel (`env.addDeclCore` + Tarjan SCC
   axiom audit strictly `{propext, Classical.choice, Quot.sound}`).
-/

namespace OpenTheory.Generative

/-- Scope classification for contexts and module manifests (zero hardcoded task lists). -/
inductive AtlasScope where
  | coreGeneral
  | m1Frozen
  | taskInstance (name : String)
  deriving DecidableEq, Repr

/-- Access model under which an empirical system or task is inspected by the Bridge layer. -/
inductive AtlasAccessModel where
  | whiteBox
  | samples
  | queries
  | adaptive
  | coupled
  deriving DecidableEq, Repr

/-- Systematic Bridge status classification for an equivalence class `[A]`. -/
inductive AtlasBridgeStatus where
  | whiteBoxCheckable
  | blackBoxTestable
  | provablyUntestable
  | bridgeOpen
  deriving DecidableEq, Repr

/-- Quantitative transfer scope separating fixed-parameter from trained-learner channels. -/
inductive AtlasTransferScope where
  | fixedParam
  | trainedStability
  | datasetDist
  | heldoutPosttrain
  deriving DecidableEq, Repr

/-- Extensible claim template specification (v2.0 catalog + manifest additions). -/
structure ClaimTemplateSpec where
  id : String
  description : String
  direction : String
  reqStructs : List String := []
  headPatterns : List String := []
  declPatterns : List String := []
  deriving DecidableEq, Repr

/-- Additive structural context node grafting cleanly onto the universal Layer 1 context DAG. -/
structure AtlasContextDecl where
  id : String
  parentIds : List String
  activeStructs : List String
  intrinsicCarriers : List String := []
  scope : AtlasScope := .coreGeneral
  description : String
  deriving DecidableEq, Repr

/-- Hint registering a Lean non-vacuity witness theorem for Tier-A kernel instantiation. -/
structure AtlasWitnessMeta where
  witnessDecl : String
  contextId : String
  targetDecls : List String := []
  notes : String := ""
  deriving DecidableEq, Repr

/-- Hint linking a formal Lean countermodel theorem to a proved theorem with one dropped premise. -/
structure AtlasCountermodelMeta where
  id : String
  counterDecl : String
  contextId : String
  targetSequentDecl : String
  droppedPremiseHead : String := ""
  droppedPremiseIdx : Option Nat := none
  witnessSummary : String := ""
  deriving DecidableEq, Repr

/-- Hint registering an explicit `Prop`-valued open conjecture (`OpenFrontier_*` definition). -/
structure AtlasOpenFrontierMeta where
  id : String
  propDecl : String
  contextId : String
  claimTemplate : String
  assumptionDecls : List String := []
  description : String := ""
  deriving DecidableEq, Repr

/-- Metadata entry indexing a Bridge certificate or `atlas/bridge/*.md` card. -/
structure AtlasBridgeCertMeta where
  entryId : String
  bridgeModule : String
  cardId : Option String := none
  axis : String
  targetPrimitives : List String
  againstPrimitives : List String := []
  accessModel : AtlasAccessModel
  status : AtlasBridgeStatus
  distanceMetric : String
  localToGlobalConst : Option String := none
  leanDecls : List String
  notes : String := ""
  deriving DecidableEq, Repr

/-- Declarative Bridge lattice propagation rule backed by a mandatory kernel-verified `leanDecl`
whose `Expr` conclusion shape and premise requirements are checked in `MetaM`. -/
structure AtlasBridgePropagationRule where
  ruleId : String
  leanDecl : String
  accessModel : AtlasAccessModel
  bridgeStatus : AtlasBridgeStatus
  distanceMetric : String
  sampleQueryComplexity : String
  regionAlignment : String := "specialized-fiber"
  domainSpecialization : String := ""
  requiredHeadSubstrs : List String := []
  contextIds : List String := []
  deriving DecidableEq, Repr

/-- Metadata entry indexing a quantitative `NearTransfer` or coupled transfer channel. -/
structure AtlasBridgeTransferMeta where
  transferId : String
  bridgeModule : String
  cardId : Option String := none
  axis : String
  scope : AtlasTransferScope
  distanceMetric : String
  degradationRate : String
  residualAssumptions : List String
  leanDecls : List String
  targetSettingClass : String := ""
  deriving DecidableEq, Repr

/-- Metadata entry indexing a formal specification claim card (`specs/claims/*.md`). -/
structure AtlasSpecClaimMeta where
  id : String
  cardPath : String
  observable : String
  domain : String
  aggregate : String
  assuranceLevel : String
  region : List String
  regionLean : String
  atlasCards : List String := []
  soundLeanDecls : List String := []
  leanDecls : List String
  sequentDecls : List String := []
  deriving DecidableEq, Repr

/-- Metadata entry enriching an automatically propagated `[L_R, U_R]` sharp-rate bracket. -/
structure AtlasBracketMeta where
  id : String
  contextId : String
  anchorDecl : String
  regionLabel : String
  observableHead : String
  sealedRate : Option String := none
  upperDecls : List String := []
  lowerDecls : List String := []
  upperRate : String := ""
  lowerRate : String := ""
  gapNote : String := ""
  openFrontierIds : List String := []
  deriving DecidableEq, Repr

/-- Metadata entry indexing a verified structural composition recipe (`seq`, `par`, `scan`, `reparam`). -/
structure AtlasRecipeMeta where
  id : String
  contextId : String
  compositionAxis : String
  combinatorExpr : String
  combinators : List String
  inputAtoms : List String
  composedOutput : String
  preservedProperty : String
  leanDecls : List String
  notes : String := ""
  deriving DecidableEq, Repr

/-- Decentralized per-module manifest auto-discovered from compiled `.olean`s by `Engine/Discover.lean`.
All referenced declarations are independently verified by `Engine/KernelCert.lean`. -/
structure AtlasModuleManifest where
  manifestId : String
  scope : AtlasScope := .coreGeneral
  coveredModules : List String := []
  contexts : List AtlasContextDecl := []
  claimTemplates : List ClaimTemplateSpec := []
  witnesses : List AtlasWitnessMeta := []
  countermodels : List AtlasCountermodelMeta := []
  openFrontiers : List AtlasOpenFrontierMeta := []
  bridgeCerts : List AtlasBridgeCertMeta := []
  bridgeRules : List AtlasBridgePropagationRule := []
  bridgeTransfers : List AtlasBridgeTransferMeta := []
  specClaims : List AtlasSpecClaimMeta := []
  sharpBrackets : List AtlasBracketMeta := []
  recipes : List AtlasRecipeMeta := []
  deriving DecidableEq, Repr

/-- Canonical JSON scope tag string for `AtlasScope`. -/
def AtlasScope.toKey : AtlasScope → String
  | .coreGeneral => "core_general"
  | .m1Frozen => "m1_frozen"
  | .taskInstance _ => "task_instance"

/-- Optional task instance name extracted from `AtlasScope`. -/
def AtlasScope.instanceName? : AtlasScope → Option String
  | .taskInstance name => some name
  | _ => none

/-- Canonical JSON string for `AtlasAccessModel`. -/
def AtlasAccessModel.toKey : AtlasAccessModel → String
  | .whiteBox => "white-box"
  | .samples => "samples"
  | .queries => "queries"
  | .adaptive => "adaptive"
  | .coupled => "coupled"

/-- Canonical JSON string for `AtlasBridgeStatus`. -/
def AtlasBridgeStatus.toKey : AtlasBridgeStatus → String
  | .whiteBoxCheckable => "white-box-checkable"
  | .blackBoxTestable => "black-box-testable"
  | .provablyUntestable => "provably-untestable"
  | .bridgeOpen => "bridge-open"

/-- Canonical JSON string for `AtlasTransferScope`. -/
def AtlasTransferScope.toKey : AtlasTransferScope → String
  | .fixedParam => "fixed-param"
  | .trainedStability => "trained-stability"
  | .datasetDist => "dataset-dist"
  | .heldoutPosttrain => "heldout-posttrain"

end OpenTheory.Generative
