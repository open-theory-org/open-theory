import Atlas.Schema
import Theorems.Frontiers
import Theorems.Witnesses.Minimality

/-! # Pluggable Task-Instance Layer 6 Atlas Manifest: Sparse Parity (`Atlas/Instances/SparseParity.lean`)

Zero-engine-edit pluggable `OpenTheory.Atlas.AtlasManifest` for the Sparse Parity & Hierarchical
Staircase research instance lab (`Theorems.Instances.SparseParity.{FeatureLearning, Bridge}`).
Discovered automatically by `tools/atlas_engine/CertifyAtlas.lean` with ZERO edits to
`tools/atlas_engine/`, keeping `task-instance:SparseParity` cleanly separated from `core-general`.

Registers:
* Curated `SparseParity` Pareto Frontiers & dominated lineage entries;
* Cross-manifest upward-lift & intra-instance kernel-checked `DominanceEdge`s connecting Core
  General DL (`Limits.CSQAndFixedFeature`, `Bridge.EndToEndChain`, `Bridge.AdaptiveThresholds`)
  directly into `SparseParity`;
* `SparseParity` Systematic Bridge Matrix cells (BLR fixed-threshold and adaptive coupled chains);
* Open Claim 11 / 11 (`openClaim_unrestrictedRandomInitSGD_pureSparseParity`);
* Sharp staircase vs fixed-feature separation bracket & pure-parity open-gap bracket.
-/

namespace OpenTheory.Atlas.Instances.SparseParity

open OpenTheory.Problems OpenTheory.Atlas

private def dname (n : Lean.Name) : String := n.toString

private def spScope : AtlasScope := .taskInstance "SparseParity"

/-- Curated `SparseParity` Pareto frontier & dominated lineage entries. -/
def sparseParityFrontiers : List FrontierEntry := [
  { id := "sp.rep.staircase_tail"
    decl := dname ``OpenTheory.Theorems.Instances.SparseParity.FeatureLearning.staircase_tail_theoremFamily
    headlineDecl := some (dname ``OpenTheory.Theorems.Instances.SparseParity.FeatureLearning.staircase_sample_complexity_generalization)
    family := .representation
    signature := ⟨.populationRisk, .valueBound, .highProb, .upper⟩
    setting := .batch
    scope := spScope
    regionPrimitives := ["Instances.SparseParity.Staircase", "AlgoEquivariant", "TwoLayerGD"]
    witnessDecl := some (dname ``OpenTheory.Theorems.Instances.SparseParity.FeatureLearning.witness_d32_k3_feature_learning_vs_lazy_separation)
    pareto := true
    statementSummary := "Permutation-equivariant layerwise GD recovers k-sparse staircase targets in O(d log(d/δ)) samples, exponentially beating fixed features." },
  { id := "sp.rep.staircase_sample_complexity"
    decl := dname ``OpenTheory.Theorems.Instances.SparseParity.FeatureLearning.staircase_sampleComplexity_theoremFamily
    family := .representation
    signature := ⟨.populationRisk, .valueBound, .highProb, .upper⟩
    setting := .batch
    scope := spScope
    regionPrimitives := ["Instances.SparseParity.Staircase", "SampleComplexityThreshold"]
    pareto := false
    statementSummary := "Sample-complexity corollary of staircase tail bound (dominated via pullback by staircase_tail)." },
  { id := "sp.limits.staircase_fixed_feature"
    decl := dname ``OpenTheory.Theorems.Instances.SparseParity.FeatureLearning.staircase_fixedFeature_theoremFamily
    headlineDecl := some (dname ``OpenTheory.Theorems.Instances.SparseParity.FeatureLearning.fixed_feature_staircase_worstCase_mse_lower_bound)
    family := .limits
    signature := ⟨.approximation, .valueBound, .minimax, .lower⟩
    setting := .batch
    scope := spScope
    regionPrimitives := ["Instances.SparseParity.Staircase", "FixedFeatureSubspace", "WalshOrthonormal"]
    countermodelDecls := [dname ``OpenTheory.Theorems.Witnesses.Minimality.cm_mvPolynomial_parity_drop_deg_lt]
    pareto := false
    statementSummary := "Fixed-feature worst-case MSE lower bound on k-sparse staircases (dominated via pullback by general orthonormal fixed-feature bound)." },
  { id := "sp.bridge.chain"
    decl := dname ``OpenTheory.Theorems.Instances.SparseParity.Bridge.sparseParity_chain_theoremFamily
    headlineDecl := some (dname ``OpenTheory.Theorems.Instances.SparseParity.Bridge.sparseParity_chain)
    family := .bridge
    signature := ⟨.populationRisk, .valueBound, .highProb, .upper⟩
    setting := .oracleQuery
    scope := spScope
    regionPrimitives := ["Instances.SparseParity", "Access.queries", "BLRLinearity", "IsERM"]
    witnessDecl := some (dname ``OpenTheory.Theorems.Instances.SparseParity.Bridge.sparseParityBridgeRegion_witnessed)
    pareto := false
    statementSummary := "Fixed-threshold BLR linearity → NearDetTask → ERM sparse-parity chain (dominated by general Bridge.EndToEndChain)." },
  { id := "sp.bridge.chain_adaptive"
    decl := dname ``OpenTheory.Theorems.Instances.SparseParity.Bridge.sparseParity_chain_adaptive_theoremFamily
    headlineDecl := some (dname ``OpenTheory.Theorems.Instances.SparseParity.Bridge.sparseParity_chain_adaptive)
    family := .bridge
    signature := ⟨.populationRisk, .valueBound, .highProb, .upper⟩
    setting := .oracleQuery
    scope := spScope
    regionPrimitives := ["Instances.SparseParity", "Access.queries", "AdaptiveThresholdGrid", "IsERM"]
    pareto := false
    statementSummary := "Adaptive-threshold BLR sparse-parity chain (dominated by general Bridge.AdaptiveThresholds and singleton fixed-threshold)." }
]

/-- Kernel-checked `SparseParity` dominance edges (including upward lifts from Core General DL!). -/
def sparseParityDominanceEdges : List DominanceEdge := [
  { id := "dom.sp.staircase_tail_via_sample"
    strongerId := "sp.rep.staircase_tail"
    weakerId := "sp.rep.staircase_sample_complexity"
    proofDecl := dname ``OpenTheory.Theorems.Instances.SparseParity.FeatureLearning.staircase_tail_dominatesVia_sampleComplexity
    kind := .dominatesVia
    family := .representation
    scope := spScope
    notes := "Explicit staircase tail bound dominates its sample-complexity threshold specialization via pullback." },
  { id := "dom.sp.lift_fixed_feature"
    strongerId := "limits.orthonormal_fixed_feature"
    weakerId := "sp.limits.staircase_fixed_feature"
    proofDecl := dname ``OpenTheory.Theorems.Instances.SparseParity.FeatureLearning.orthonormal_fixedFeature_dominatesVia_staircase
    kind := .dominatesVia
    family := .limits
    scope := spScope
    notes := "Upward lift: general Limits.CSQAndFixedFeature orthonormal fixed-feature bound dominates SparseParity staircase lower bound." },
  { id := "dom.sp.lift_general_chain"
    strongerId := "bridge.erm_chain"
    weakerId := "sp.bridge.chain"
    proofDecl := dname ``OpenTheory.Theorems.Instances.SparseParity.Bridge.generalChain_dominates_sparseParityChain
    kind := .dominates
    family := .bridge
    scope := spScope
    notes := "Upward lift: general Bridge.EndToEndChain dominates the BLR sparse-parity fixed-threshold chain." },
  { id := "dom.sp.lift_general_adaptive"
    strongerId := "bridge.erm_chain_adaptive"
    weakerId := "sp.bridge.chain_adaptive"
    proofDecl := dname ``OpenTheory.Theorems.Instances.SparseParity.Bridge.generalAdaptiveChain_dominates_sparseParityAdaptive
    kind := .dominates
    family := .bridge
    scope := spScope
    notes := "Upward lift: general Bridge.AdaptiveThresholds dominates the BLR sparse-parity adaptive chain." },
  { id := "dom.sp.fixed_singleton_adaptive"
    strongerId := "sp.bridge.chain"
    weakerId := "sp.bridge.chain_adaptive"
    proofDecl := dname ``OpenTheory.Theorems.Instances.SparseParity.Bridge.sparseParity_fixedThreshold_dominates_singletonAdaptive
    kind := .dominates
    family := .bridge
    scope := spScope
    notes := "Fixed-threshold max(exp, δ) dominates singleton-grid adaptive additive exp + δ on SparseParity." },
  { id := "dom.sp.general_chain_singleton_adaptive_trans"
    strongerId := "bridge.erm_chain"
    weakerId := "sp.bridge.chain_adaptive"
    proofDecl := dname ``OpenTheory.Theorems.Frontiers.Bridge.generalChain_dominates_sparseParity_singletonAdaptive
    kind := .dominates
    family := .bridge
    scope := spScope
    notes := "2-step transitive dominance from general Bridge.EndToEndChain down to singleton-grid adaptive SparseParity." }
]

/-- `SparseParity` Systematic Bridge Matrix cells. -/
def sparseParityBridgeMatrix : List BridgeMatrixEntry := [
  { id := "bm.sp.blr_fixed_coupled"
    axis := .task
    primitive := "SparseParity.BLRLinearityChain"
    access := .queries
    metric := .taskDist
    status := .testable
    certDecl := some (dname ``OpenTheory.Theorems.Instances.SparseParity.Bridge.sparseParity_coupledContract)
    certKind := some .coupledEmpiricalContract
    transferDecl := some (dname ``OpenTheory.Theorems.Instances.SparseParity.Bridge.sparseParity_chain)
    transferChannel := some .datasetDistribution
    residualAssumptions := ["independent-query-and-train-samples", "iid-training-sample", "uniform-f2-inputs", "zero-one-loss"]
    complexity := "O(log(1/δ)/t²) BLR queries + O(d log(2/δ)/ε²) samples"
    scope := spScope
    notes := "End-to-end BLR linearity query tester coupled with parity-architecture ERM." },
  { id := "bm.sp.blr_adaptive_coupled"
    axis := .task
    primitive := "SparseParity.BLRAdaptiveGridChain"
    access := .queries
    metric := .taskDist
    status := .testable
    certDecl := some (dname ``OpenTheory.Theorems.Instances.SparseParity.Bridge.sparseParity_adaptiveCoupledContract)
    certKind := some .coupledEmpiricalContract
    transferDecl := some (dname ``OpenTheory.Theorems.Instances.SparseParity.Bridge.sparseParity_chain_adaptive)
    transferChannel := some .datasetDistribution
    residualAssumptions := ["independent-query-and-train-samples", "iid-training-sample", "uniform-f2-inputs", "finite-adaptive-threshold-grid"]
    complexity := "O(log(K/δ)/t²) BLR queries + O(d log(2/δ)/ε²) samples"
    scope := spScope
    notes := "Adaptive K-threshold grid BLR sparse-parity coupled empirical bridge certificate." },
  { id := "bm.sp.open_gap_sample_only_parity"
    axis := .task
    primitive := "SparseParity.SampleOnlySupportCert"
    access := .samples
    metric := .taskDist
    status := .openGap
    complexity := "Open: sample-only parity testing vs CSQ Ω(d^k) barrier"
    scope := spScope
    notes := "Query access certifies additive/parity structure in O(1/t²) queries via BLR; sample-only testing without queries remains an open bridge gap." }
]

/-- Open Claim 11 / 11 (Sparse Parity): unrestricted random-init joint GD on pure `k`-sparse parity. -/
def sparseParityOpenClaims : List OpenClaimEntry := [
  { id := "oc.sp.pure_sparse_parity_sgd"
    decl := dname ``OpenTheory.Theorems.Instances.SparseParity.FeatureLearning.openClaim_unrestrictedRandomInitSGD_pureSparseParity
    family := .representation
    signature := ⟨.populationRisk, .valueBound, .highProb, .upper⟩
    setting := .batch
    scope := spScope
    relatedFrontierIds := ["sp.rep.staircase_tail", "limits.orthonormal_csq"]
    statementSummary := "Whether unrestricted joint empirical GD from S-blind permutation-invariant random initialization on poly(d)-width smooth 2-layer MLPs learns pure k-sparse parity (k ≥ 2) in O(d^(k-1) log(d/δ) / ε) samples, strictly beating the Ω(d^k) CSQ barrier." }
]

/-- `SparseParity` sharp separation & open-gap `[L_R, U_R]` rate brackets. -/
def sparseParityRateBrackets : List RateBracketEntry := [
  { id := "rb.sp.staircase_vs_fixed_feature"
    family := .representation
    observable := .approximation
    scope := spScope
    regionLabel := "k-sparse staircase on 𝔽₂ᵈ: feature-learning GD vs fixed-feature subspaces"
    lowerDecl := some (dname ``OpenTheory.Theorems.Instances.SparseParity.FeatureLearning.fixed_feature_staircase_worstCase_mse_lower_bound)
    lowerRate := "Ω(d^k) fixed-feature dimension barrier"
    upperDecl := some (dname ``OpenTheory.Theorems.Instances.SparseParity.FeatureLearning.staircase_sample_complexity_generalization)
    upperRate := "O(d log(d / δ)) layerwise GD samples"
    sharp := true
    gapNote := "Exponential separation witnessed concretely at d = 32, k = 3." },
  { id := "rb.sp.pure_parity_csq_vs_sgd"
    family := .limits
    observable := .sampleOrQueryComplexity
    scope := spScope
    regionLabel := "Pure k-sparse parity (leap k ≥ 2) on 𝔽₂ᵈ"
    lowerDecl := some (dname ``OpenTheory.Theorems.Limits.CSQAndFixedFeature.walsh_csq_family)
    lowerRate := "Ω(d^k) CSQ query complexity lower bound"
    upperDecl := none
    upperRate := "Open: O(d^(k-1) log(d / δ) / ε) unrestricted random-init GD"
    sharp := false
    gapNote := "CSQ lower bound is kernel-proved; unrestricted random-init GD upper bound is tracked in oc.sp.pure_sparse_parity_sgd." }
]

/-- `SparseParity` explicit quantifier gap. -/
def sparseParityQuantifierGaps : List QuantifierGapEntry := [
  { id := "qgap.sp.staircase_to_pure_parity"
    family := .representation
    frontierId := "sp.rep.staircase_tail"
    provedQuantifier := .highProb
    targetQuantifier := .minimax
    scope := spScope
    gapSummary := "High-probability O(d log(d/δ)) recovery is proved for leap-1 staircases; closing the minimax gap for pure leap-k (k ≥ 2) parities without stagewise structure remains open." }
]

/-- **Pluggable `SparseParity` `AtlasManifest`**: discovered automatically by
`tools/atlas_engine/CertifyAtlas.lean` with ZERO edits to `tools/atlas_engine/`. -/
def sparseParityManifest : AtlasManifest where
  manifestId := "instance-sparse-parity"
  schemaVersion := "atlas-v3"
  scope := spScope
  frontiers := sparseParityFrontiers
  dominanceEdges := sparseParityDominanceEdges
  bridgeMatrix := sparseParityBridgeMatrix
  openClaims := sparseParityOpenClaims
  rateBrackets := sparseParityRateBrackets
  quantifierGaps := sparseParityQuantifierGaps

end OpenTheory.Atlas.Instances.SparseParity
