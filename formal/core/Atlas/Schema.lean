import Problems.Taxonomy

/-! # Layer 6 Pure-Lean 3-Zoom Atlas Manifest Schema (`Atlas/Schema.lean`)

Pure `Init` + `Problems.Taxonomy` declarative schema for OpenTheory's Lean-certified 3-zoom Atlas.
Zero Mathlib, zero `MetaM`, zero `unsafe`/`partial`/`native_decide`, zero `sorry`, zero axioms.

Every manifest definition in `formal/core/Atlas/**` is treated as an untrusted hint until
`tools/atlas_engine/CertifyAtlas.lean` audits its computability, universe monomorphism, and
axioms BEFORE `env.evalConstCheck`, and kernel-verifies every referenced Lean declaration via
`env.addDeclCore` + cycle-safe Tarjan SCC axiom audit.
-/

namespace OpenTheory.Atlas

open OpenTheory.Problems

/-- Core general theory vs. pluggable task-instance scope (zero hardcoded task lists). -/
inductive AtlasScope where
  | coreGeneral
  | taskInstance (name : String)
  deriving DecidableEq, Repr

/-- The 6 canonical assumption axes plus cross-axis joint assumptions. -/
inductive AtlasAxis where
  | population
  | task
  | sampling
  | architecture
  | optimizer
  | objective
  | joint
  deriving DecidableEq, Repr

/-- Pure-`Init` mirror of `Problems.AccessModel` (verified against the 6-element poset in
`tools/atlas_engine/CertifyAtlas.lean`). -/
inductive AtlasAccess where
  | fixedDesign
  | samples
  | twoSamples
  | queries
  | adaptive
  | whiteBox
  deriving DecidableEq, Repr

/-- Exact 6-element simulation partial order matching `Problems.AccessModel.leBool`:
* `fixedDesign ≤ queries ≤ adaptive ≤ whiteBox`
* `samples ≤ queries ≤ adaptive ≤ whiteBox`
* `samples ≤ twoSamples ≤ whiteBox`
with `whiteBox` as unique top element. -/
def AtlasAccess.leBool : AtlasAccess → AtlasAccess → Bool
  | .fixedDesign, .fixedDesign | .fixedDesign, .queries | .fixedDesign, .adaptive
  | .fixedDesign, .whiteBox => true
  | .samples, .samples | .samples, .twoSamples | .samples, .queries | .samples, .adaptive
  | .samples, .whiteBox => true
  | .twoSamples, .twoSamples | .twoSamples, .whiteBox => true
  | .queries, .queries | .queries, .adaptive | .queries, .whiteBox => true
  | .adaptive, .adaptive | .adaptive, .whiteBox => true
  | .whiteBox, .whiteBox => true
  | _, _ => false

/-- Pure-`Init` mirror of `Problems.BridgeStatus`. -/
inductive AtlasBridgeStatus where
  | whiteBox
  | testable
  | untestable
  | openGap
  deriving DecidableEq, Repr

/-- Pure-`Init` mirror of `Problems.TransferChannel`. -/
inductive AtlasTransferChannel where
  | fixedParam
  | trainedStability
  | trainedPureDP
  | datasetDistribution
  | surrogateCalibration
  | heldoutPosttrain
  deriving DecidableEq, Repr

/-- World or input-perturbation metric governing a Bridge testability / transfer cell. -/
inductive AtlasMetric where
  | exact
  | tv
  | taskDist
  | kernelTaskDist
  | ipm
  | wasserstein1
  | kl
  | datasetTV
  | ballPerturb
  | none
  deriving DecidableEq, Repr

/-- Dominance relation kind matching `Problems.{Dominates,StrictlyDominates,DominatesVia,DomEquiv}`. -/
inductive DominanceKind where
  | dominates
  | strictlyDominates
  | dominatesVia
  | domEquiv
  deriving DecidableEq, Repr

/-- Expected Lean certificate head type for a Bridge matrix cell. -/
inductive BridgeCertKind where
  | whiteBoxCert
  | localToGlobalCert
  | blackBoxTesterCert
  | untestableCert
  | nearTransferContract
  | coupledEmpiricalContract
  | theorem
  deriving DecidableEq, Repr

/-- The 4 canonical Open-Problem Frontier categories surfaced in Zoom 2. -/
inductive OpenProblemCategory where
  | openConjecture
  | quantifierGap
  | rateBracketGap
  | bridgeGap
  deriving DecidableEq, Repr

/-- Curated Pareto frontier (or dominated lineage milestone) entry bound to a real
`Problems.TheoremFamily` declaration. -/
structure FrontierEntry where
  id : String
  decl : String
  headlineDecl : Option String := none
  family : ProblemFamily
  signature : GuaranteeSignature
  setting : SettingKind := .batch
  scope : AtlasScope := .coreGeneral
  regionPrimitives : List String := []
  witnessDecl : Option String := none
  countermodelDecls : List String := []
  pareto : Bool := true
  statementSummary : String
  deriving DecidableEq, Repr

/-- Kernel-checked dominance edge (`T₁ ⪰ T₂`, `T₁ ≻ T₂`, pullback `DominatesVia`, or `DomEquiv`). -/
structure DominanceEdge where
  id : String
  strongerId : String
  weakerId : String
  proofDecl : String
  kind : DominanceKind
  family : ProblemFamily
  scope : AtlasScope := .coreGeneral
  notes : String := ""
  deriving DecidableEq, Repr

/-- Systematic Quantitative Bridge Matrix cell indexed by `(Axis × Primitive × Access × Metric)`. -/
structure BridgeMatrixEntry where
  id : String
  axis : AtlasAxis
  primitive : String
  access : AtlasAccess
  metric : AtlasMetric
  status : AtlasBridgeStatus
  certDecl : Option String := none
  certKind : Option BridgeCertKind := none
  transferDecl : Option String := none
  transferChannel : Option AtlasTransferChannel := none
  residualAssumptions : List String := []
  complexity : String := ""
  scope : AtlasScope := .coreGeneral
  notes : String := ""
  deriving DecidableEq, Repr

/-- First-class zero-`sorry` `Problems.OpenClaim` frontier entry (mandatory Tier-A non-vacuity). -/
structure OpenClaimEntry where
  id : String
  decl : String
  family : ProblemFamily
  signature : GuaranteeSignature
  setting : SettingKind := .batch
  scope : AtlasScope := .coreGeneral
  relatedFrontierIds : List String := []
  statementSummary : String
  deriving DecidableEq, Repr

/-- Quantitative `[L_R, U_R]` sharp-rate (or open-gap) bracket pairing proved lower & upper bounds. -/
structure RateBracketEntry where
  id : String
  family : ProblemFamily
  observable : Observable
  scope : AtlasScope := .coreGeneral
  regionLabel : String
  lowerDecl : Option String := none
  lowerRate : String
  upperDecl : Option String := none
  upperRate : String
  sharp : Bool
  gapNote : String := ""
  deriving DecidableEq, Repr

/-- Explicit quantifier gap: proved in `provedQuantifier`, open in stronger `targetQuantifier`. -/
structure QuantifierGapEntry where
  id : String
  family : ProblemFamily
  frontierId : String
  provedQuantifier : Quantifier
  targetQuantifier : Quantifier
  scope : AtlasScope := .coreGeneral
  gapSummary : String
  deriving DecidableEq, Repr

/-- Top-level computable manifest discovered automatically by `tools/atlas_engine/CertifyAtlas.lean`.
Additional task-instance manifests (`formal/core/Atlas/Instances/<Task>.lean`) plug in automatically
with zero edits to `tools/atlas_engine/`. -/
structure AtlasManifest where
  manifestId : String
  schemaVersion : String := "atlas-v3"
  scope : AtlasScope := .coreGeneral
  frontiers : List FrontierEntry := []
  dominanceEdges : List DominanceEdge := []
  bridgeMatrix : List BridgeMatrixEntry := []
  openClaims : List OpenClaimEntry := []
  rateBrackets : List RateBracketEntry := []
  quantifierGaps : List QuantifierGapEntry := []
  deriving DecidableEq, Repr

/-! ### Canonical Enumerations, Encoders & Poset Laws -/

def allAtlasFamilies : List ProblemFamily :=
  [ .identifiability, .approximation, .landscape, .optimization,
    .representation, .generalization, .robustness, .limits, .bridge ]

def allAtlasAxes : List AtlasAxis :=
  [ .population, .task, .sampling, .architecture, .optimizer, .objective, .joint ]

def allAtlasAccesses : List AtlasAccess :=
  [ .fixedDesign, .samples, .twoSamples, .queries, .adaptive, .whiteBox ]

def allAtlasQuantifiers : List Quantifier :=
  [ .deterministic, .highProb, .expectation, .asymptotic, .minimax, .existential ]

def AtlasScope.toKey : AtlasScope → String
  | .coreGeneral => "core-general"
  | .taskInstance name => s!"task-instance:{name}"

def AtlasAxis.toKey : AtlasAxis → String
  | .population => "population"
  | .task => "task"
  | .sampling => "sampling"
  | .architecture => "architecture"
  | .optimizer => "optimizer"
  | .objective => "objective"
  | .joint => "joint"

def AtlasAccess.toKey : AtlasAccess → String
  | .fixedDesign => "fixedDesign"
  | .samples => "samples"
  | .twoSamples => "twoSamples"
  | .queries => "queries"
  | .adaptive => "adaptive"
  | .whiteBox => "whiteBox"

def AtlasBridgeStatus.toKey : AtlasBridgeStatus → String
  | .whiteBox => "whiteBox"
  | .testable => "testable"
  | .untestable => "untestable"
  | .openGap => "openGap"

def AtlasTransferChannel.toKey : AtlasTransferChannel → String
  | .fixedParam => "fixedParam"
  | .trainedStability => "trainedStability"
  | .trainedPureDP => "trainedPureDP"
  | .datasetDistribution => "datasetDistribution"
  | .surrogateCalibration => "surrogateCalibration"
  | .heldoutPosttrain => "heldoutPosttrain"

/-- True for trained-learner / dataset / held-out transfer channels that MUST carry explicit
non-empty `residualAssumptions` (Honesty Invariant #8). -/
def AtlasTransferChannel.requiresExplicitResiduals : AtlasTransferChannel → Bool
  | .trainedStability | .trainedPureDP | .datasetDistribution | .heldoutPosttrain => true
  | .fixedParam | .surrogateCalibration => false

def AtlasMetric.toKey : AtlasMetric → String
  | .exact => "exact"
  | .tv => "tv"
  | .taskDist => "taskDist"
  | .kernelTaskDist => "kernelTaskDist"
  | .ipm => "ipm"
  | .wasserstein1 => "wasserstein1"
  | .kl => "kl"
  | .datasetTV => "datasetTV"
  | .ballPerturb => "ballPerturb"
  | .none => "none"

def DominanceKind.toKey : DominanceKind → String
  | .dominates => "dominates"
  | .strictlyDominates => "strictlyDominates"
  | .dominatesVia => "dominatesVia"
  | .domEquiv => "domEquiv"

def BridgeCertKind.toKey : BridgeCertKind → String
  | .whiteBoxCert => "whiteBoxCert"
  | .localToGlobalCert => "localToGlobalCert"
  | .blackBoxTesterCert => "blackBoxTesterCert"
  | .untestableCert => "untestableCert"
  | .nearTransferContract => "nearTransferContract"
  | .coupledEmpiricalContract => "coupledEmpiricalContract"
  | .theorem => "theorem"

def OpenProblemCategory.toKey : OpenProblemCategory → String
  | .openConjecture => "openConjecture"
  | .quantifierGap => "quantifierGap"
  | .rateBracketGap => "rateBracketGap"
  | .bridgeGap => "bridgeGap"

/-- Canonical human-readable title for each of the 9 Problem Families. -/
def familyLabel : ProblemFamily → String
  | .identifiability => "Identifiability"
  | .approximation => "Approximation"
  | .landscape => "Landscape"
  | .optimization => "Optimization"
  | .representation => "Representation"
  | .generalization => "Generalization"
  | .robustness => "Robustness"
  | .limits => "Limits"
  | .bridge => "Bridge"

/-- Canonical camelCase JSON key for `Problems.Quantifier` matching `atlas/strategic.json`
and `atlas/families/*.json`. -/
def quantifierJsonKey : Quantifier → String
  | .deterministic => "deterministic"
  | .highProb => "highProb"
  | .expectation => "expectation"
  | .asymptotic => "asymptotic"
  | .minimax => "minimax"
  | .existential => "existential"

/-- Canonical camelCase JSON key for `Problems.Observable`. -/
def observableJsonKey : Observable → String
  | .identifiability => "identifiability"
  | .bridgeTestability => "bridgeTestability"
  | .approximation => "approximation"
  | .landscapeGeometry => "landscapeGeometry"
  | .resourceTradeoff => "resourceTradeoff"
  | .optimization => "optimization"
  | .implicitBias => "implicitBias"
  | .trajectorySharpness => "trajectorySharpness"
  | .representation => "representation"
  | .circuitStructure => "circuitStructure"
  | .adaptationForgetting => "adaptationForgetting"
  | .generalization => "generalization"
  | .populationRisk => "populationRisk"
  | .sampleOrQueryComplexity => "sampleOrQueryComplexity"
  | .calibration => "calibration"
  | .inferenceHorizon => "inferenceHorizon"
  | .stabilityOrPrivacy => "stabilityOrPrivacy"
  | .memorizationLeakage => "memorizationLeakage"
  | .perturbationRobustness => "perturbationRobustness"
  | .distributionDiscrepancy => "distributionDiscrepancy"
  | .regret => "regret"

/-- Canonical camelCase JSON key for `Problems.ClaimOperator`. -/
def operatorJsonKey : ClaimOperator → String
  | .valueBound => "valueBound"
  | .limitEndpoint => "limitEndpoint"
  | .sensitivityShift => "sensitivityShift"
  | .pairedSeparation => "pairedSeparation"
  | .testabilityNoGo => "testabilityNoGo"

/-- Canonical camelCase JSON key for `Problems.Modality`. -/
def modalityJsonKey : Modality → String
  | .upper => "upper"
  | .lower => "lower"
  | .exact => "exact"
  | .universal => "universal"
  | .separation => "separation"
  | .nogo => "nogo"

/-- Canonical camelCase JSON key for `Problems.SettingKind`. -/
def settingJsonKey : SettingKind → String
  | .batch => "batch"
  | .stream => "stream"
  | .randomSize => "randomSize"
  | .adaptiveInteractive => "adaptiveInteractive"
  | .adversarialOnline => "adversarialOnline"
  | .generative => "generative"
  | .oracleQuery => "oracleQuery"

instance : Inhabited AtlasScope := ⟨.coreGeneral⟩
instance : Inhabited AtlasAxis := ⟨.population⟩
instance : Inhabited AtlasAccess := ⟨.samples⟩
instance : Inhabited AtlasBridgeStatus := ⟨.openGap⟩
instance : Inhabited AtlasTransferChannel := ⟨.fixedParam⟩
instance : Inhabited AtlasMetric := ⟨.none⟩
instance : Inhabited DominanceKind := ⟨.dominates⟩
instance : Inhabited BridgeCertKind := ⟨.theorem⟩
instance : Inhabited OpenProblemCategory := ⟨.openConjecture⟩
instance : Inhabited AtlasManifest := ⟨{ manifestId := "" }⟩

end OpenTheory.Atlas
