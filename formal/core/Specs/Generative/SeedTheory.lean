import Checks.MLP
import Theory.Generative.Milestone1
import Checks.MLP
import Bridge.Generative.Rules
import Assumptions.Generative.WellPosed
import Assumptions.Generative.Isolation
import Assumptions.Logic
import Assumptions.Architecture
import Models.Grammar.Properties
import Theory.Regions.ZeroOne
import Theory.Regions.Identifiability
import Theory.Regions.Statistics
import Theory.Regions.Complexity
import Theory.Regions.Limits
import Theory.Regions.Universality
import Theory.Learning.PACBayes
import Theory.Learning.FiniteClass
import Theory.Learning.Rademacher
import Theory.Learning.TransformerGeneralization
import Theory.Learning.TrainedRidge
import Theory.Learning.RidgeRisk
import Theory.Learning.ConvolutionalGeneralization
import Theory.Function.AttentionAblation
import Theory.Function.AttentionLogitStability
import Theory.Function.Expressivity
import Theory.Training.Parameterization.MuP
import Theory.Representation.FeatureLearningAdvantage
import Theory.Training.Optimization.GradientFlow
import Theory.Training.Optimization.Convergence
import Theory.Training.Dynamics.FeatureStep
import Theory.Training.Dynamics.DeepResidualScaling
import Theory.Training.Dynamics.InContextRetrieval
import Theory.Training.Dynamics.JointPLConvergence
import Theory.Training.Dynamics.SpectralBias
import Theory.Training.Singular.AnalyticRLCT
import Theory.Training.Singular.PlateauEndToEnd
import Bridge.Transfer
import Bridge.Lipschitz
import Bridge.Limits
import Bridge.Sampling
import Bridge.Demo.GroupLaw
import Scopes.OnRegion
import Models.Exact.MLP
import Specs.Regions
import Specs.Instances
import Specs.HeldOut
import Specs.PoolRate
import Specs.JudgedRate
import Specs.RateGap
import Specs.QuantizedMLP.Occam
import Specs.QuantizedMLP.PACBayes
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Foundations.Probability.TotalVariation
import Foundations.Probability.Pinsker
import Foundations.Probability.Wasserstein
import Assumptions.Generative.Guarded
import Assumptions.Generative.Contexts
import Assumptions.Generative.Optimizers
import Assumptions.Instances.RelabelledModularAddition
import Assumptions.Instances.FoldedModularAddition
import Theory.Generative.FiniteWithoutReplacement
import Theory.Generative.RelabelledModAdd
import Theory.Generative.RelabelledModAddSampling
import Theory.Generative.RelabelledModAddNeural
import Theory.Generative.ModArithArchitectures
import Theory.Generative.FoldedModAdd
import Theory.Generative.ModArithDynamics
import Theory.Generative.ModArithWitnesses
import Theory.Generative.Witnesses
import Theory.Generative.Countermodels
import Theory.Generative.MinimalityCountermodels
import Bridge.Generative.GroupLawTester
import Bridge.Generative.FoldedModTester
import Bridge.Generative.Registry
import Specs.Generative.ModArithMaster
import Theory.Generative.ModArithSOTAArchs
import Theory.Generative.Task2TightAndNoise
import Theory.Generative.ModArithPredictiveDynamics
import Theory.Generative.CoupledStabilityAndRobustness
import Theory.Generative.ExpandedAssumptionsTheory
import Theory.Generative.ExpandedWitnesses
import Theory.Generative.SparseParityFeatureLearning
import Theory.Generative.ContinuousFeatureLearning
import Theory.Generative.MeasureStabilityTransfer
import Theory.Generative.SequenceArchSeparation
import Theory.Generative.ICLLinearAttentionGD
import Theory.Generative.DepthSeparationAndHierarchy
import Theory.Generative.GenerativeModelingTheory
import Bridge.Generative.TrainedTransferBridge
import Bridge.Generative.EmpiricalBridgeCert
import Bridge.Generative.BridgePropagation
import Assumptions.Canonical
import Assumptions.Generative.ContextCanonical
import Theory.Generative.CoreDLWitnesses
import Theory.Training.Dynamics.MLPTrajectory
import Theory.Training.Dynamics.MLPComparison
import Theory.Training.Dynamics.MLPEndpoint
import Theory.Training.Dynamics.MLPResidual
import Theory.Training.Dynamics.MLPBatchBounds
import Theory.Training.Dynamics.MLPBatchTrajectory
import Theory.Training.Dynamics.MLPContractive
import Theory.Training.Dynamics.LocalSharpnessDescent
import Theory.Training.Dynamics.MLPLocalSharpness
import Theory.Training.Dynamics.TangentStep
import Theory.Training.Dynamics.PreconditionedDescent
import Theory.Training.Dynamics.MultiStepSpectralBias
import Theory.Training.Dynamics.Contraction
import Theory.Learning.MLPFixedDesign
import Theory.Learning.MLPRisk
import Theory.Learning.MLPBatchRisk
import Theory.Learning.TrajectoryGeneralization
import Theory.Learning.KernelRidge
import Theory.Learning.Covering
import Theory.Learning.BallCover
import Theory.Learning.FiniteLearning
import Theory.Learning.PredictionGap
import Theory.Learning.AttentionRisk
import Theory.Learning.OperatorNorm
import Theory.Learning.Bounds
import Theory.Learning.OccamBinomial
import Theory.Learning.PACBayesCodes
import Theory.Learning.PopulationBounds
import Theory.Learning.StatisticalBridge
import Theory.Representation.Alignment
import Theory.Representation.Features
import Assumptions.Instances.ModularAddition
import Assumptions.Instances.Parity
import Bridge.Demo.Chain
import Bridge.Demo.ModularAddition
import Bridge.Demo.RealWorld
import Bridge.Demo.SparseParity
import Bridge.Demo.Thresholds
import Specs.Generative.ModArithExpandedMaster
import Specs.Generative.PredictiveTheoryMaster

/-! # Top-Layer Generative Seed Registry (`Specs/Generative/SeedTheory.lean`)

Top-layer aggregator (`Specs` layer) unifying:
1. Frozen Milestone 1 generative modules across the layering DAG (`Foundations.Generative` →
   `Assumptions.Generative` → `Theory.Generative` → `Bridge.Generative` → `Specs.Generative`).
2. Active **Native Lean + Systematic Templates** seed registry, claim template taxonomy,
   native ML structural context metadata, Mathlib KL/TV adapters on `Assumptions.Setting`,
   composable native setting derivations, and genuine non-vacuity witness theorems for
   `tools/generative/SpecializeSig.lean` and `tools/generative/CertifyGraph.lean`.
-/

namespace OpenTheory.Specs.Generative

open OpenTheory.Generative
open MeasureTheory ProbabilityTheory OpenTheory.Assumptions
open scoped ENNReal

/-- Canonical list of all Milestone 1 structural extension DAG contexts rooted at `ctxBare`. -/
def m1Contexts : List (Ctx sig₀) :=
  [ ctxBare, ctxTop, ctxMetric, ctxMeas, ctxProb, ctxCost, ctxBorelProb, ctxFull ]

/-- Canonical list of Milestone 1 distinguished propositions on `ctxFull`. -/
def m1CorePropositions : List (String × RawNode sig₀.nSorts) :=
  [ ("formContF", formContF),
    ("formContG", formContG),
    ("formContGF", formContGF),
    ("formLipF", formLipF),
    ("formLipG", formLipG),
    ("formLipGF", formLipGF),
    ("formMeasF", formMeasF),
    ("formMeasGF", formMeasGF),
    ("formProbE1", formProbE1),
    ("formProbE2", formProbE2),
    ("formProbUnion", formProbUnion),
    ("formCostF", formCostF),
    ("formCostG", formCostG),
    ("formCostGF", formCostGF) ]

/-- Every Milestone 1 distinguished proposition is kernel-checked well-formed on `ctxFull`. -/
theorem m1CorePropositions_all_wf :
    ∀ p ∈ m1CorePropositions, FormWF sig₀ ctxFull.activeStructs ctxFull.freeTys p.2 := by
  intro p hp
  simp only [m1CorePropositions, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hwf_formContF
  · exact hwf_formContG
  · exact hwf_formContGF
  · exact hwf_formLipF
  · exact hwf_formLipG
  · exact hwf_formLipGF
  · exact hwf_formMeasF
  · exact hwf_formMeasGF
  · exact hwf_formProbE1
  · exact hwf_formProbE2
  · exact hwf_formProbUnion
  · exact hwf_formCostF
  · exact hwf_formCostG
  · exact hwf_formCostGF

/-! ## Native Lean + Systematic Templates Metadata & Seed Index -/

/-- Systematic native Lean claim template IDs over core statistical and ML observables. -/
inductive ClaimTemplateId where
  | riskUpper
  | approxError
  | optError
  | genGap
  | identifiable
  | minimaxLower
  | bridgeTestable
  | bridgeUntestable
  | bridgeNearTransfer
  deriving DecidableEq, Repr

/-- Canonical snake_case template key used in `atlas/graph.json` and `native_catalog.json`. -/
def ClaimTemplateId.toKey : ClaimTemplateId → String
  | .riskUpper => "risk_upper"
  | .approxError => "approx_error"
  | .optError => "opt_error"
  | .genGap => "gen_gap"
  | .identifiable => "identifiable"
  | .minimaxLower => "minimax_lower"
  | .bridgeTestable => "bridge_testable"
  | .bridgeUntestable => "bridge_untestable"
  | .bridgeNearTransfer => "bridge_near_transfer"

/-- Metadata describing a native Lean ML context extending the M1 structural DAG. -/
structure NativeCtxMeta where
  id : String
  parentIds : List String
  activeStructs : List String
  description : String
  deriving DecidableEq, Repr

/-- Metadata indexing a real native Lean theorem into OpenTheory's Systematic Templates catalog.
Consumed directly by BOTH `SpecializeSig.lean` and `CertifyGraph.lean` via `MetaM` `Expr` extraction
(eliminating manual `"NativeAtom(...)"` duplication). -/
structure NativeSeedEntry where
  id : String
  leanDeclName : String
  contextId : String
  template : ClaimTemplateId
  tier : String
  tags : List String
  nonVacuousDecl : Option String := none
  usedSeqIds : List String := []
  deriving DecidableEq, Repr

/-- Metadata indexing one formal specification claim card (`specs/claims/*.md`) for Lean-audited
serialization into `atlas/graph.json`'s `spec_claims[]`. -/
structure SpecClaimEntry where
  id : String
  cardPath : String
  observable : String
  domain : String
  aggregate : String
  assuranceLevel : String
  region : List String
  regionLean : String
  atlasCards : List String
  soundLeanDecls : List String
  leanDecls : List String
  sequentIds : List String
  deriving DecidableEq, Repr

/-- Canonical catalog of all 9 specification claim cards in `specs/claims/*.md`,
audited directly against compiled `.olean`s by `tools/generative/CertifyGraph.lean`. -/
def specClaimsCatalog : List SpecClaimEntry :=
  [ { id := "heldout-error"
      cardPath := "specs/claims/heldout-error.md"
      observable := "wrong"
      domain := "distribution"
      aggregate := "meanLe"
      assuranceLevel := "verified"
      region := ["iid"]
      regionLean := "statement"
      atlasCards := ["demo-heldout-certificate"]
      soundLeanDecls := ["OpenTheory.heldOut_sound", "OpenTheory.heldOut_sound_setting"]
      leanDecls :=
        [ "OpenTheory.HeldOut.Claim", "OpenTheory.HeldOut.Claim.of_tail",
          "OpenTheory.heldOut_sound", "OpenTheory.heldOut_sound_setting" ]
      sequentIds := ["native_heldOut_sound_setting", "native_spec_heldOut_sound"] },
    { id := "judged-rate"
      cardPath := "specs/claims/judged-rate.md"
      observable := "event"
      domain := "pool"
      aggregate := "meanLe"
      assuranceLevel := "verified"
      region := ["design-based"]
      regionLean := "informal"
      atlasCards := ["design-judged-rate"]
      soundLeanDecls := ["OpenTheory.judgedRate_sound", "OpenTheory.judgedRate_alarms_sound"]
      leanDecls :=
        [ "OpenTheory.JudgedRate.Claim", "OpenTheory.JudgedRate.Claim.sound",
          "OpenTheory.JudgedRate.Claim.sound_alarms", "OpenTheory.JudgedRate.bad_frac",
          "OpenTheory.judgedRate_sound", "OpenTheory.judgedRate_alarms_sound" ]
      sequentIds := ["native_spec_judgedRate_sound", "native_spec_judgedRate_alarms_sound"] },
    { id := "mlp-exact"
      cardPath := "specs/claims/mlp-exact.md"
      observable := "exact-output"
      domain := "region"
      aggregate := "all"
      assuranceLevel := "experimental"
      region := []
      regionLean := "statement"
      atlasCards := []
      soundLeanDecls := []
      leanDecls := ["OpenTheory.Checks.MLP.check"]
      sequentIds := [] },
    { id := "occam-code-error"
      cardPath := "specs/claims/occam-code-error.md"
      observable := "wrong"
      domain := "distribution"
      aggregate := "meanLe"
      assuranceLevel := "verified"
      region := ["iid"]
      regionLean := "informal"
      atlasCards := ["occam-binomial"]
      soundLeanDecls := []
      leanDecls := ["OpenTheory.QuantizedMLP.selected_code_certificate"]
      sequentIds := ["native_spec_selected_code_cert"] },
    { id := "pacbayes-error"
      cardPath := "specs/claims/pacbayes-error.md"
      observable := "wrong"
      domain := "distribution"
      aggregate := "meanLe"
      assuranceLevel := "verified"
      region := ["iid"]
      regionLean := "informal"
      atlasCards := ["catoni-pac-bayes"]
      soundLeanDecls := []
      leanDecls := ["OpenTheory.PACBayes.catoni_pacBayes", "OpenTheory.QuantizedMLP.mlp_pacBayes"]
      sequentIds := ["native_pacBayes_catoni", "native_spec_mlp_pacBayes"] },
    { id := "pool-rate"
      cardPath := "specs/claims/pool-rate.md"
      observable := "event"
      domain := "pool"
      aggregate := "meanLe"
      assuranceLevel := "verified"
      region := ["design-based"]
      regionLean := "informal"
      atlasCards := ["design-pool-rate"]
      soundLeanDecls := ["OpenTheory.poolRate_sound"]
      leanDecls :=
        [ "OpenTheory.PoolRate.Claim", "OpenTheory.PoolRate.Claim.of_poolCheck",
          "OpenTheory.DesignSampling.rate_sound", "OpenTheory.poolRate_sound" ]
      sequentIds := ["native_spec_poolRate_sound", "native_spec_designSampling_rate_sound"] },
    { id := "rate-gap"
      cardPath := "specs/claims/rate-gap.md"
      observable := "event"
      domain := "pool × pool"
      aggregate := "gapLe"
      assuranceLevel := "verified"
      region := ["design-based"]
      regionLean := "informal"
      atlasCards := []
      soundLeanDecls := ["OpenTheory.RateGap.gap_sound"]
      leanDecls :=
        [ "OpenTheory.RateGap.Claim", "OpenTheory.RateGap.target_gap",
          "OpenTheory.PoolRate.Claim.of_poolCheck", "OpenTheory.RateGap.gap_sound" ]
      sequentIds := ["native_spec_rateGap_gap_sound"] },
    { id := "rate-ratio"
      cardPath := "specs/claims/rate-ratio.md"
      observable := "event"
      domain := "pool × pool"
      aggregate := "ratioGe"
      assuranceLevel := "verified"
      region := ["design-based"]
      regionLean := "informal"
      atlasCards := []
      soundLeanDecls := ["OpenTheory.RateGap.ratio_sound"]
      leanDecls :=
        [ "OpenTheory.RateGap.Claim", "OpenTheory.RateGap.target_ratio",
          "OpenTheory.PoolRate.Claim.of_poolCheck", "OpenTheory.RateGap.ratio_sound" ]
      sequentIds := ["native_spec_rateGap_ratio_sound"] },
    { id := "robust-region"
      cardPath := "specs/claims/robust-region.md"
      observable := "predicts"
      domain := "region"
      aggregate := "all"
      assuranceLevel := "theorem"
      region := []
      regionLean := "statement"
      atlasCards := []
      soundLeanDecls := ["OpenTheory.onRegion_sound"]
      leanDecls :=
        [ "OpenTheory.OnRegion.certify", "OpenTheory.OnRegion.certify_sound",
          "OpenTheory.OnRegion.robust_of_certify", "OpenTheory.onRegion_sound" ]
      sequentIds := ["native_spec_onRegion_sound", "native_spec_onRegion_certify_sound"] } ]

/-- Native Lean ML structural contexts linking cleanly into the M1 structural extension DAG. -/
def nativeContexts : List NativeCtxMeta :=
  [ { id := "ctx_setting_wellposed",
      parentIds := ["ctx_prob"],
      activeStructs := [
        "MeasurableSpace[X]", "MeasurableSpace[Y]", "MeasurableSpace[U]", "MeasurableSpace[Θ]",
        "IsProbabilityMeasure[population]", "IsMarkovKernel[task]", "WellPosedSetting[s]"
      ],
      description := "Well-posed six-axis Assumptions.Setting with probability population and Markov task" },
    { id := "ctx_setting_iid",
      parentIds := ["ctx_setting_wellposed"],
      activeStructs := [
        "MeasurableSpace[X]", "MeasurableSpace[Y]", "MeasurableSpace[U]", "MeasurableSpace[Θ]",
        "IsProbabilityMeasure[population]", "IsMarkovKernel[task]", "WellPosedSetting[s]",
        "Sampling.IID[s]", "IsProbabilityMeasure[s.law]"
      ],
      description := "IID statistical learning settings supporting identifiability, uniform deviation, PAC-Bayes, Occam, and held-out bounds" },
    { id := "ctx_setting_bridge_near",
      parentIds := ["ctx_borel_prob", "ctx_setting_wellposed"],
      activeStructs := [
        "PseudoEMetricSpace[X]", "TopologicalSpace[X]", "MeasurableSpace[X]", "BorelSpace[X]",
        "MeasurableSpace[Y]", "MeasurableSpace[U]", "WellPosedSetting[s]",
        "Bridge.RiskRegular", "Bridge.RetaskBound", "Assumptions.Near"
      ],
      description := "Compatibility join of Borel metric spaces and well-posed settings for Bridge testability, no-go limits, and Near transfer" },
    { id := "ctx_training_dynamics",
      parentIds := ["ctx_metric"],
      activeStructs := [
        "NormedAddCommGroup[E]", "NormedSpace[ℝ, E]",
        "TwoLayerNet[d, m]", "MuPScaling[d, m]", "DescentPath[sample, path]"
      ],
      description := "Normed training-dynamics context for µP scaling, gradient-flow descent, feature learning advantage, ICL retrieval, and residual Transformers" },
    { id := "ctx_singular_slt",
      parentIds := ["ctx_borel_prob"],
      activeStructs := [
        "EuclideanSpace[ℝ, Fin n]", "TopologicalSpace[M]", "IsManifold[M]",
        "AnalyticOnNhd[ℝ, K, U]", "MeasureTheory.stdGaussian"
      ],
      description := "Real-analytic singular learning theory context for Hironaka RLCT existence and GD plateau end-to-end risk" },
    { id := "ctx_info_theory",
      parentIds := ["ctx_prob"],
      activeStructs := [
        "MeasurableSpace[X]", "MeasurableSpace[Y]", "IsFiniteMeasure[μ]", "IsFiniteMeasure[ν]",
        "InformationTheory.klDiv", "MeasureTheory.tvDist",
        "OpenTheory.Probability.tvDist", "OpenTheory.Probability.wasserstein1"
      ],
      description := "Information-theoretic divergence context reusing Mathlib klDiv, tvDist, Pinsker, Le Cam, and Wasserstein" },
    { id := "ctx_relabelled_modadd",
      parentIds := ["ctx_setting_wellposed"],
      activeStructs := [
        "NeZero[p]", "Equiv.Perm[ZMod p]", "Population.Uniform[ZMod p × ZMod p]",
        "Sampling.WithoutReplacement", "Sampling.IID",
        "GuardedContaminated", "GuardedSelectionBiased",
        "Objective.ZeroOne", "OneHotMLP",
        "QuadMLP", "DeepReLUMLP", "OneLayerAttention", "DepthLTransformer",
        "SelectiveSSM", "LTISSM", "TwoLayerFactorState"
      ],
      description := "Milestone 3 Task 1 research laboratory: relabelled modular addition (Orbit-Stabilizer, all 4 guarded samplings & minimax lower bounds, 6 neural architectures + p-rank lower bounds, all-4-optimizer gauge equivariance, Fourier vs lookup & NTK failure, frozen-backbone spectral GD + non-uniform balanced 2-layer Fourier emergence, pi-invariant GroupLawTester + 2-query local commCheck)" },
    { id := "ctx_folded_modadd",
      parentIds := ["ctx_relabelled_modadd"],
      activeStructs := [
        "NeZero[p]", "NeZero[q]", "Nat.Prime[p]", "Nat.Prime[q]", "LT[q < p]",
        "Equiv.Perm[ZMod p]", "Equiv.Perm[ZMod q]",
        "Population.Uniform[ZMod p × ZMod p]",
        "GuardedWithoutReplacement", "Sampling.IID",
        "GuardedContaminated", "GuardedSelectionBiased",
        "Objective.ZeroOne", "FoldedOneHotMLP", "Models.Grammar.Arch.seq",
        "FoldedModTester"
      ],
      description := "Milestone 3 Task 2 compositional laboratory: folded modular addition ((a + b) mod p) mod q for distinct primes q < p (order-2 seam stabilizer collapse, 2-stage composition across 6 architectures, all-4-sampling open-gap brackets + non-vacuous PAC WoR + naive global-Delta vacuity, all-4-optimizer gauge equivariance, decoupled 2-stage oracle-supervised emergence, full-table FoldedModTester + 2-query local foldedCommCheck)" },
    { id := "ctx_l3_contexts",
      parentIds := ["ctx_setting_wellposed"],
      activeStructs := [
        "WellPosedSetting[s]", "GuardedWithoutReplacement", "GuardedContaminated",
        "CoupledContext", "StreamContext", "MultiDistContext", "SaddleContext", "PairedContext",
        "TorchLean.Optim"
      ],
      description := "Additive L3 context families closing COLT misfits and TorchLean optimizer adapters" },
    { id := "ctx_sota_architectures",
      parentIds := ["ctx_folded_modadd"],
      activeStructs := [
        "NeZero[p]", "NeZero[q]", "CostVector", "SOTAArch",
        "SoftmaxTransformer", "GLUNet", "SwiGLUNet", "SparseMoE",
        "ScaledResNet", "CircularConvNet", "CayleyGNN", "IsValidTopKRouter"
      ],
      description := "12-architecture SOTA expressivity, cost hierarchy, RoPE softmax attention, GLU/SwiGLU, top-1 SparseMoE, 1/L-ScaledResNet, CircularConvNet DFT diagonalization, and CayleyGNN" },
    { id := "ctx_coupled_stability_robustness",
      parentIds := ["ctx_training_dynamics", "ctx_setting_bridge_near"],
      activeStructs := [
        "NeZero[p]", "NeZero[q]", "CoupledContext", "UniformLossStable", "PureDP",
        "EvalMixin", "TwoLayerFactorState", "QuadMLP",
        "empRidgeGDTrajectory", "matrixFactorGDTrajectory"
      ],
      description := "Finite-sample empirical ridge GD, 3-axis (eta, wd, a_0) phase diagrams, coupled 2-layer matrix factorization Noether conservation, Bousquet-Elisseeff stability & trained-learner NearTransfer, pure DP, Softmax CE calibration, and certified l_2/l_inf adversarial robustness" },
    { id := "ctx_expanded_assumptions",
      parentIds := ["ctx_folded_modadd", "ctx_l3_contexts"],
      activeStructs := [
        "NeZero[p]", "NeZero[q]", "AddCommGroup[G]", "Fintype[G]",
        "AdvOnlineContext", "BlockSubsampledLaw", "ScaleContext", "AdaptContext",
        "GuardedSymmetricLabelNoise"
      ],
      description := "Expanded assumption families: general finite abelian groups (XOR hypercube, ZMod p1 x ZMod p2), adversarial online Halving & minimax lower bound, block/beta-mixing non-IID PAC, asymptotic Filter.Tendsto scaling-law phase transition, Task 1 -> Task 2 AdaptContext transfer, and symmetric label noise" },
    { id := "ctx_feature_learning",
      parentIds := ["ctx_training_dynamics", "ctx_setting_iid"],
      activeStructs := [
        "BoolCube", "WalshChar", "TwoLayerNet", "HasDerivAt",
        "SparseParityFeatureLearning", "PermEquivariant"
      ],
      description := "Rung 2 end-to-end unknown-feature discovery & lazy/NTK separation: S-blind finite-sample GD on hypercube sparse staircase parity, polynomial/additive/fixed-feature/CSQ lower bounds, and continuous feature learning" },
    { id := "ctx_generative_dro",
      parentIds := ["ctx_info_theory", "ctx_expanded_assumptions"],
      activeStructs := [
        "GenLatentContext", "GenMeasContext", "GenMetricContext", "GenDiffContext",
        "MultiDistContext", "InformationTheory.klDiv", "OpenTheory.Probability.wasserstein1"
      ],
      description := "Rung 5 generative modeling (ELBO exact decomposition, KL DPI, Wasserstein-1 pushforward/decoder bounds, reverse-chain diffusion telescoping) and multi-distribution Group-DRO duality, factor-K ERM-vs-DRO separation, and worst-group PAC" },
    { id := "ctx_depth_hierarchy",
      parentIds := ["ctx_training_dynamics", "ctx_l3_contexts"],
      activeStructs := [
        "Models.Grammar.Arch", "Models.Grammar.Zoo.mlp", "IsPiecewiseAffine",
        "ShallowReLUNet", "DeepReLUNet1D", "HierTreeSpec", "CostVector",
        "DeepResidualScaling.ResidualBranch"
      ],
      description := "Rung 4 exponential ReLU depth separation (Telgarsky O(D) vs Omega(2^D) discrete & L_1 lower bounds via Models.Grammar.Arch) and nonlinear hierarchical compositional trees (layerwise error propagation, Walsh flat/shallow MSE >= 1 barrier, Hoeffding bottom-up GD recovery)" },
    { id := "ctx_sequence_icl",
      parentIds := ["ctx_training_dynamics", "ctx_expanded_assumptions"],
      activeStructs := [
        "SeqContext", "ICLContext", "ScaleContext", "TwoLayerCausalAttention",
        "CausalRecurrentModel", "LinearReadoutSSM", "IsotropicICLMeasure",
        "ICLRegime", "BoundedPromptSpace", "UniformLossStable"
      ],
      description := "Rung 3 variable-length sequence architecture separation (2-layer causal softmax Induction Head O(K^2) params vs Omega(M) SSM/recurrent bottleneck via pigeonhole & orthant shattering) and emergent linear-attention ICL GD (exact Bochner MSE, HasDerivAt, O(1/N) scaling law, finite-B empirical ridge stability)" } ]

/-- Curated native Lean seed catalog referencing proved OpenTheory declarations across
`Assumptions.*`, `Theory.Regions.*`, `Theory.Learning.*`, `Theory.Training.*`,
`Theory.Representation.*`, `Bridge.*`, and `Specs.*`. -/
def nativeSeedEntries : List NativeSeedEntry :=
  [ -- Six-axis Assumption & Region implications (forming genuine composable native chains!)
    { id := "native_zeroOne_bounded01",
      leanDeclName := "OpenTheory.Assumptions.Objective.ZeroOne.bounded01",
      contextId := "ctx_setting_iid", template := .riskUpper, tier := "tier2-substantive",
      tags := ["objective", "zero-one", "bounded01"] },
    { id := "native_bounded01_nonneg",
      leanDeclName := "OpenTheory.Assumptions.Objective.Bounded01.nonneg",
      contextId := "ctx_setting_iid", template := .riskUpper, tier := "tier2-substantive",
      tags := ["objective", "bounded01", "nonneg"] },
    { id := "native_finiteClass_countableClass",
      leanDeclName := "OpenTheory.Assumptions.Architecture.FiniteClass.countableClass",
      contextId := "ctx_setting_iid", template := .genGap, tier := "tier2-substantive",
      tags := ["architecture", "finite-class", "countable-class"] },
    { id := "native_uniform_probability",
      leanDeclName := "OpenTheory.Assumptions.Population.Uniform.probability",
      contextId := "ctx_setting_wellposed", template := .identifiable, tier := "tier2-substantive",
      tags := ["population", "uniform", "typeclass-guarded"] },
    { id := "native_deterministic_isMarkovKernel",
      leanDeclName := "OpenTheory.Assumptions.Task.Deterministic.isMarkovKernel",
      contextId := "ctx_setting_wellposed", template := .identifiable, tier := "tier2-substantive",
      tags := ["task", "deterministic", "markov"] },
    { id := "native_isProbabilityMeasure_law",
      leanDeclName := "OpenTheory.Regions.isProbabilityMeasure_law",
      contextId := "ctx_setting_wellposed", template := .identifiable, tier := "tier2-substantive",
      tags := ["law", "probability", "shared-prop"] },
    -- Composed native setting rules proved below in SeedTheory
    { id := "native_zeroOne_nonneg_setting",
      leanDeclName := "OpenTheory.Specs.Generative.zeroOne_nonneg_of_setting",
      contextId := "ctx_setting_iid", template := .riskUpper, tier := "tier2-substantive",
      tags := ["objective", "composed-chain"] },
    { id := "native_deterministic_uniform_law_prob",
      leanDeclName := "OpenTheory.Specs.Generative.deterministic_uniform_law_prob",
      contextId := "ctx_setting_wellposed", template := .identifiable, tier := "tier2-substantive",
      tags := ["law", "composed-chain", "typeclass-guarded"] },
    { id := "native_uniformDeviation_of_zeroOne_finite",
      leanDeclName := "OpenTheory.Specs.Generative.uniformDeviation_of_zeroOne_finite",
      contextId := "ctx_setting_iid", template := .genGap, tier := "tier2-substantive",
      tags := ["statistics", "composed-chain", "generalization"] },
    { id := "native_occam_binomial_of_finite",
      leanDeclName := "OpenTheory.Specs.Generative.occam_binomial_of_finite",
      contextId := "ctx_setting_iid", template := .genGap, tier := "tier2-substantive",
      tags := ["statistics", "composed-chain", "occam"] },
    -- Regions: Identifiability, Statistics, Limits, Universality, ZeroOne, Specs.Regions
    { id := "native_identifiable_law",
      leanDeclName := "OpenTheory.Regions.identifiable_law",
      contextId := "ctx_setting_iid", template := .identifiable, tier := "tier2-substantive",
      tags := ["identifiability", "iid"] },
    { id := "native_identifiable_population",
      leanDeclName := "OpenTheory.Regions.identifiable_population",
      contextId := "ctx_setting_iid", template := .identifiable, tier := "tier2-substantive",
      tags := ["identifiability", "population"] },
    { id := "native_task_ae_eq_of_sampling_eq",
      leanDeclName := "OpenTheory.Regions.task_ae_eq_of_sampling_eq",
      contextId := "ctx_setting_iid", template := .identifiable, tier := "tier2-substantive",
      tags := ["identifiability", "task", "typeclass-guarded"] },
    { id := "native_identifiable_task_of_uniform",
      leanDeclName := "OpenTheory.Regions.identifiable_task_of_uniform",
      contextId := "ctx_setting_iid", template := .identifiable, tier := "tier2-substantive",
      tags := ["identifiability", "uniform", "typeclass-guarded"] },
    { id := "native_uniformDeviation_le",
      leanDeclName := "OpenTheory.Regions.uniformDeviation_le",
      contextId := "ctx_setting_iid", template := .genGap, tier := "tier2-substantive",
      tags := ["statistics", "hoeffding", "finite-class"] },
    { id := "native_regions_catoni_pacBayes",
      leanDeclName := "OpenTheory.Regions.catoni_pacBayes",
      contextId := "ctx_setting_iid", template := .genGap, tier := "tier2-substantive",
      tags := ["statistics", "pac-bayes"] },
    { id := "native_regions_occam_binomial",
      leanDeclName := "OpenTheory.Regions.occam_binomial",
      contextId := "ctx_setting_iid", template := .genGap, tier := "tier2-substantive",
      tags := ["statistics", "occam", "countable-class"] },
    { id := "native_regions_rademacher_uniformDeviation_tail",
      leanDeclName := "OpenTheory.Regions.rademacher_uniformDeviation_tail",
      contextId := "ctx_setting_iid", template := .genGap, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Regions.rademacher_uniformDeviation_tail_witness",
      tags := ["statistics", "rademacher", "countable-class", "statsmllib"] },
    { id := "native_regions_dudley_uniformDeviation_tail",
      leanDeclName := "OpenTheory.Regions.dudley_uniformDeviation_tail",
      contextId := "ctx_setting_iid", template := .genGap, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Regions.dudley_uniformDeviation_tail_witness",
      tags := ["statistics", "dudley", "entropy-integral", "countable-class", "statsmllib"] },
    { id := "native_regions_approxERM_excessRisk_tail",
      leanDeclName := "OpenTheory.Regions.approxERM_excessRisk_tail",
      contextId := "ctx_setting_iid", template := .riskUpper, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Regions.approxERM_excessRisk_tail_witness",
      tags := ["statistics", "erm", "excess-risk", "rademacher", "statsmllib"] },
    { id := "native_regions_sampling_count_le",
      leanDeclName := "OpenTheory.Regions.sampling_count_le",
      contextId := "ctx_setting_iid", template := .genGap, tier := "tier2-substantive",
      tags := ["statistics", "binomial"] },
    { id := "native_universal_heldout_errors",
      leanDeclName := "OpenTheory.Regions.universal_heldout_errors",
      contextId := "ctx_setting_iid", template := .genGap, tier := "tier2-substantive",
      tags := ["universality", "heldout"] },
    { id := "native_minimaxExcess_ge_of_sampling_eq",
      leanDeclName := "OpenTheory.Regions.minimaxExcess_ge_of_sampling_eq",
      contextId := "ctx_setting_wellposed", template := .minimaxLower, tier := "tier2-substantive",
      tags := ["limits", "minimax", "two-point"] },
    { id := "native_minimaxExcess_ge_extrapolation",
      leanDeclName := "OpenTheory.Regions.minimaxExcess_ge_extrapolation",
      contextId := "ctx_setting_wellposed", template := .minimaxLower, tier := "tier2-substantive",
      tags := ["limits", "minimax", "extrapolation"] },
    { id := "native_setting_risk_eq_taskDist",
      leanDeclName := "OpenTheory.Assumptions.Setting.risk_eq_taskDist",
      contextId := "ctx_setting_wellposed", template := .riskUpper, tier := "tier2-substantive",
      tags := ["zero-one", "risk"] },
    { id := "native_setting_risk_le_excessRisk",
      leanDeclName := "OpenTheory.Assumptions.Setting.risk_le_excessRisk",
      contextId := "ctx_setting_wellposed", template := .riskUpper, tier := "tier2-substantive",
      tags := ["zero-one", "excess-risk"] },
    { id := "native_heldOut_sound_setting",
      leanDeclName := "OpenTheory.heldOut_sound_setting",
      contextId := "ctx_setting_iid", template := .riskUpper, tier := "tier2-substantive",
      tags := ["specs", "heldout", "certificate"] },
    -- Learning: PACBayes, FiniteClass, Rademacher, TransformerGeneralization
    { id := "native_pacBayes_catoni",
      leanDeclName := "OpenTheory.PACBayes.catoni_pacBayes",
      contextId := "ctx_setting_iid", template := .genGap, tier := "tier2-substantive",
      tags := ["learning", "pac-bayes"] },
    { id := "native_pacBayes_occam",
      leanDeclName := "OpenTheory.PACBayes.occam_catoni",
      contextId := "ctx_setting_iid", template := .genGap, tier := "tier2-substantive",
      tags := ["learning", "occam"] },
    { id := "native_population_finiteClass_deviation",
      leanDeclName := "OpenTheory.Population.finiteClass_deviation_le",
      contextId := "ctx_setting_iid", template := .genGap, tier := "tier2-substantive",
      tags := ["learning", "finite-class"] },
    { id := "native_rademacher_symmetrization",
      leanDeclName := "OpenTheory.symmetrization_two_mul_bound",
      contextId := "ctx_setting_iid", template := .genGap, tier := "tier2-substantive",
      tags := ["learning", "rademacher"] },
    { id := "native_rademacher_twoLayer",
      leanDeclName := "OpenTheory.twoLayer_rademacher_avg_le",
      contextId := "ctx_setting_iid", template := .genGap, tier := "tier2-substantive",
      tags := ["learning", "rademacher", "two-layer"] },
    { id := "native_transformer_depth_scaled_lip",
      leanDeclName := "OpenTheory.TransformerGeneralization.transformer_depth_scaled_lip_bound",
      contextId := "ctx_training_dynamics", template := .approxError, tier := "tier2-substantive",
      tags := ["transformer", "residual", "lipschitz"] },
    { id := "native_transformer_uniform_deviation_tail",
      leanDeclName := "OpenTheory.TransformerGeneralization.transformer_uniform_deviation_tail",
      contextId := "ctx_training_dynamics", template := .genGap, tier := "tier2-substantive",
      tags := ["transformer", "covering", "generalization"] },
    { id := "native_transformer_icl_end_to_end",
      leanDeclName := "OpenTheory.TransformerGeneralization.icl_end_to_end_excess_risk_bound",
      contextId := "ctx_training_dynamics", template := .riskUpper, tier := "tier2-substantive",
      tags := ["transformer", "icl", "risk"] },
    -- Training, Optimization, Representation: MuP, GradientFlow/Convergence, FeatureLearning, ICL
    { id := "native_mup_width_pos",
      leanDeclName := "OpenTheory.MuPScaling.width_pos",
      contextId := "ctx_training_dynamics", template := .optError, tier := "tier2-substantive",
      tags := ["mup", "parameterization"] },
    { id := "native_gradientFlow_exp_approach",
      leanDeclName := "OpenTheory.risk_exponential_approach",
      contextId := "ctx_training_dynamics", template := .optError, tier := "tier2-substantive",
      tags := ["gradient-flow", "mup", "convergence"] },
    { id := "native_featureLearning_shift_exact",
      leanDeclName := "OpenTheory.FeatureLearningAdvantage.feature_learning_preactivation_shift_exact",
      contextId := "ctx_training_dynamics", template := .optError, tier := "tier2-substantive",
      tags := ["feature-learning", "mup", "representation"] },
    { id := "native_standard_lr_shift_suppressed",
      leanDeclName := "OpenTheory.FeatureLearningAdvantage.standard_lr_preactivation_shift_suppressed",
      contextId := "ctx_training_dynamics", template := .optError, tier := "tier2-substantive",
      tags := ["feature-learning", "ntk", "representation"] },
    { id := "native_ridge_mse_strict_improvement",
      leanDeclName := "OpenTheory.FeatureLearningAdvantage.ridge_mse_strict_improvement_of_weighted_snr",
      contextId := "ctx_training_dynamics", template := .riskUpper, tier := "tier2-substantive",
      tags := ["feature-learning", "ridge", "risk"] },
    { id := "native_alignment_residual_decrease",
      leanDeclName := "OpenTheory.FeatureLearningAdvantage.residual_projection_strict_decrease_of_alignment_growth",
      contextId := "ctx_training_dynamics", template := .approxError, tier := "tier2-substantive",
      tags := ["feature-learning", "alignment", "representation"] },
    { id := "native_icl_population_risk_bound",
      leanDeclName := "OpenTheory.InContextRetrieval.icl_population_risk_bound",
      contextId := "ctx_training_dynamics", template := .riskUpper, tier := "tier2-substantive",
      tags := ["icl", "attention", "dynamics"] },
    -- Singular Learning Theory: AnalyticRLCT & PlateauEndToEnd
    { id := "native_singular_exists_isRLCT",
      leanDeclName := "OpenTheory.Singular.exists_isRLCT",
      contextId := "ctx_singular_slt", template := .approxError, tier := "tier2-substantive",
      tags := ["singular", "rlct", "hironaka"] },
    { id := "native_plateau_gd_end_to_end",
      leanDeclName := "OpenTheory.Plateau.gd_plateau_end_to_end",
      contextId := "ctx_singular_slt", template := .optError, tier := "tier2-substantive",
      tags := ["singular", "plateau", "gradient-flow"] },
    { id := "native_plateau_stopping_rule",
      leanDeclName := "OpenTheory.Plateau.stopping_rule_end_to_end",
      contextId := "ctx_singular_slt", template := .optError, tier := "tier2-substantive",
      tags := ["singular", "plateau", "stopping-rule"] },
    -- Bridge: Transfer, Lipschitz, Limits, Sampling, GroupLaw
    { id := "native_bridge_holds_near",
      leanDeclName := "OpenTheory.Bridge.Holds.near",
      contextId := "ctx_setting_bridge_near", template := .bridgeNearTransfer, tier := "tier2-substantive",
      tags := ["bridge", "near-transfer", "fixed-param"] },
    { id := "native_bridge_holds_near_compare",
      leanDeclName := "OpenTheory.Bridge.Holds.near_compare",
      contextId := "ctx_setting_bridge_near", template := .bridgeNearTransfer, tier := "tier2-substantive",
      tags := ["bridge", "near-transfer", "compare"] },
    { id := "native_bridge_near_lipschitz_transfer",
      leanDeclName := "OpenTheory.Bridge.Generative.bridge_near_lipschitz_transfer",
      contextId := "ctx_setting_bridge_near", template := .bridgeNearTransfer, tier := "tier2-substantive",
      tags := ["bridge", "lipschitz", "borel"] },
    { id := "native_bridge_locate_lipschitz",
      leanDeclName := "OpenTheory.Bridge.Lipschitz.locate_lipschitz",
      contextId := "ctx_setting_bridge_near", template := .bridgeTestable, tier := "tier2-substantive",
      tags := ["bridge", "tester", "lipschitz"] },
    { id := "native_bridge_untestable_ae_eq",
      leanDeclName := "OpenTheory.Bridge.Limits.untestable_of_ae_eq",
      contextId := "ctx_setting_bridge_near", template := .bridgeUntestable, tier := "tier2-substantive",
      tags := ["bridge", "limits", "untestable"] },
    { id := "native_bridge_mixtureOfIID_undetectable",
      leanDeclName := "OpenTheory.Bridge.Limits.mixtureOfIID_undetectable'",
      contextId := "ctx_setting_bridge_near", template := .bridgeUntestable, tier := "tier2-substantive",
      tags := ["bridge", "limits", "mixture"] },
    { id := "native_bridge_sampling_soundness",
      leanDeclName := "OpenTheory.Bridge.Sampling.soundness",
      contextId := "ctx_setting_bridge_near", template := .bridgeTestable, tier := "tier2-substantive",
      tags := ["bridge", "sampling", "ipm"] },
    { id := "native_bridge_sampling_risk_transfer",
      leanDeclName := "OpenTheory.Bridge.Sampling.risk_transfer",
      contextId := "ctx_setting_bridge_near", template := .bridgeNearTransfer, tier := "tier2-substantive",
      tags := ["bridge", "sampling", "risk-transfer"] },
    { id := "native_bridge_locate_groupLaw",
      leanDeclName := "OpenTheory.Bridge.Demo.locate_groupLaw",
      contextId := "ctx_setting_bridge_near", template := .bridgeTestable, tier := "tier2-substantive",
      tags := ["bridge", "group-law", "modular-addition"] },
    { id := "native_bridge_modularAddition_chain",
      leanDeclName := "OpenTheory.Bridge.Demo.modularAddition_chain_exact",
      contextId := "ctx_setting_bridge_near", template := .riskUpper, tier := "tier2-substantive",
      tags := ["bridge", "group-law", "end-to-end"] },
    -- Mathlib Information Theory & Total Variation adapters on Setting
    { id := "native_setting_klDiv_map_le",
      leanDeclName := "OpenTheory.Specs.Generative.setting_klDiv_map_le",
      contextId := "ctx_info_theory", template := .minimaxLower, tier := "tier2-substantive",
      tags := ["information-theory", "kl-div", "dpi"] },
    { id := "native_setting_klDiv_comp_right_le",
      leanDeclName := "OpenTheory.Specs.Generative.setting_klDiv_comp_right_le",
      contextId := "ctx_info_theory", template := .minimaxLower, tier := "tier2-substantive",
      tags := ["information-theory", "kl-div", "markov-dpi"] },
    { id := "native_setting_tvDist_eq_rnDeriv",
      leanDeclName := "OpenTheory.Specs.Generative.setting_tvDist_eq_rnDeriv",
      contextId := "ctx_info_theory", template := .minimaxLower, tier := "tier2-substantive",
      tags := ["information-theory", "total-variation", "radon-nikodym"] },
    -- Track B: Probability divergences (Pinsker, Le Cam TV/KL, Wasserstein) & L3 Contexts/Optimizers
    { id := "native_pinsker_ineq",
      leanDeclName := "OpenTheory.Probability.pinsker_ineq",
      contextId := "ctx_info_theory", template := .minimaxLower, tier := "tier2-substantive",
      tags := ["information-theory", "pinsker", "kl-div", "tv"] },
    { id := "native_leCam_two_point_tv",
      leanDeclName := "OpenTheory.Probability.leCam_two_point_tv",
      contextId := "ctx_info_theory", template := .minimaxLower, tier := "tier2-substantive",
      tags := ["information-theory", "le-cam", "tv", "minimax"] },
    { id := "native_leCam_two_point_kl",
      leanDeclName := "OpenTheory.Probability.leCam_two_point_kl",
      contextId := "ctx_info_theory", template := .minimaxLower, tier := "tier2-substantive",
      tags := ["information-theory", "le-cam", "kl-div", "minimax"] },
    { id := "native_wasserstein1_kr_duality",
      leanDeclName := "OpenTheory.Probability.abs_integral_sub_le_lipschitz_mul_wasserstein1_toReal",
      contextId := "ctx_info_theory", template := .riskUpper, tier := "tier2-substantive",
      tags := ["wasserstein", "kantorovich-rubinstein", "lipschitz"] },
    { id := "native_guarded_withoutReplacement_prob",
      leanDeclName := "OpenTheory.Generative.GuardedWithoutReplacement.isProbabilityMeasure",
      contextId := "ctx_l3_contexts", template := .identifiable, tier := "tier2-substantive",
      tags := ["guarded", "without-replacement", "well-posed"] },
    { id := "native_guarded_contaminated_prob",
      leanDeclName := "OpenTheory.Generative.GuardedContaminated.isProbabilityMeasure",
      contextId := "ctx_l3_contexts", template := .identifiable, tier := "tier2-substantive",
      tags := ["guarded", "contaminated", "well-posed"] },
    { id := "native_saddle_maximin_le_minimax",
      leanDeclName := "OpenTheory.Generative.SaddleContext.maximin_le_minimax",
      contextId := "ctx_l3_contexts", template := .optError, tier := "tier2-substantive",
      tags := ["l3-context", "saddle", "minimax"] },
    { id := "native_paired_withAlgorithm_left",
      leanDeclName := "OpenTheory.Generative.PairedContext.ofSettingWithAlgorithm_left",
      contextId := "ctx_l3_contexts", template := .optError, tier := "tier2-substantive",
      tags := ["l3-context", "paired", "comparison"] },
    { id := "native_sgd_algorithm_eq_gd",
      leanDeclName := "OpenTheory.Generative.sgdAlgorithm_step_eq_gd",
      contextId := "ctx_l3_contexts", template := .optError, tier := "tier2-substantive",
      tags := ["optimizer", "torchlean", "sgd"] },
    { id := "native_adamW_zero_wd_eq_adam",
      leanDeclName := "OpenTheory.Generative.adamWAlgorithm_zero_wd_eq_adam_params",
      contextId := "ctx_l3_contexts", template := .optError, tier := "tier2-substantive",
      tags := ["optimizer", "torchlean", "adamw"] },
    -- Track C: Milestone 3 Relabelled Modular Addition Research Laboratory
    { id := "native_relabel_card_hypothesisClass",
      leanDeclName := "OpenTheory.Assumptions.Instances.RelabelledModularAddition.card_hypothesisClass",
      contextId := "ctx_relabelled_modadd", template := .identifiable, tier := "tier2-substantive",
      tags := ["m3", "orbit-stabilizer", "relabelled-modadd"] },
    { id := "native_relabel_not_identifiable_perm",
      leanDeclName := "OpenTheory.Assumptions.Instances.RelabelledModularAddition.not_identifiable_perm",
      contextId := "ctx_relabelled_modadd", template := .identifiable, tier := "tier2-substantive",
      tags := ["m3", "non-identifiable", "relabelled-modadd"] },
    { id := "native_relabel_row_identifies_prime",
      leanDeclName := "OpenTheory.Assumptions.Instances.RelabelledModularAddition.row_nonIdentity_identifies_relabelTarget_prime",
      contextId := "ctx_relabelled_modadd", template := .identifiable, tier := "tier2-substantive",
      tags := ["m3", "fixed-design", "identifiability"] },
    { id := "native_wor_finite_class_bound",
      leanDeclName := "OpenTheory.Generative.FiniteWithoutReplacement.withoutReplacement_finite_class_zero_empRisk_bound",
      contextId := "ctx_relabelled_modadd", template := .genGap, tier := "tier2-substantive",
      tags := ["m3", "without-replacement", "hypergeometric"] },
    { id := "native_relabel_naive_vacuous",
      leanDeclName := "OpenTheory.Generative.RelabelledModAdd.naive_union_bound_vacuous_full_table",
      contextId := "ctx_relabelled_modadd", template := .genGap, tier := "tier2-substantive",
      tags := ["m3", "vacuity", "relabelled-modadd"] },
    { id := "native_relabel_stratified_recovery",
      leanDeclName := "OpenTheory.Generative.RelabelledModAdd.distance_stratified_recovery_bound",
      contextId := "ctx_relabelled_modadd", template := .genGap, tier := "tier2-substantive",
      tags := ["m3", "recovery", "p-log-p"] },
    { id := "native_relabel_erm_exact_recovery",
      leanDeclName := "OpenTheory.Generative.RelabelledModAdd.erm_exact_recovery_bound",
      contextId := "ctx_relabelled_modadd", template := .riskUpper, tier := "tier2-substantive",
      tags := ["m3", "erm", "p-log-p"] },
    { id := "native_relabel_lower_bound_missing",
      leanDeclName := "OpenTheory.Generative.RelabelledModAdd.relabel_recovery_lower_bound_missing_symbol",
      contextId := "ctx_relabelled_modadd", template := .minimaxLower, tier := "tier2-substantive",
      tags := ["m3", "lower-bound", "p-log-p"] },
    { id := "native_relabel_gd_gauge_equivariance",
      leanDeclName := "OpenTheory.Generative.RelabelledModAddNeural.gd_oneHot_gauge_equivariance",
      contextId := "ctx_relabelled_modadd", template := .optError, tier := "tier2-substantive",
      tags := ["m3", "neural", "gauge-equivariance"] },
    { id := "native_relabel_adamW_gauge_equivariance",
      leanDeclName := "OpenTheory.Generative.RelabelledModAddNeural.adamW_oneHot_gauge_equivariance",
      contextId := "ctx_relabelled_modadd", template := .optError, tier := "tier2-substantive",
      tags := ["m3", "neural", "adamw", "gauge-equivariance"] },
    { id := "native_relabel_fourier_mlp_exact",
      leanDeclName := "OpenTheory.Generative.RelabelledModAddNeural.fourier_mlp_exact_relabelTarget",
      contextId := "ctx_relabelled_modadd", template := .approxError, tier := "tier2-substantive",
      tags := ["m3", "neural", "fourier-mlp", "expressivity"] },
    { id := "native_relabel_blr_fails",
      leanDeclName := "OpenTheory.Bridge.Generative.GroupLawTester.blr_linearityCheck_fails_under_relabel",
      contextId := "ctx_setting_bridge_near", template := .bridgeUntestable, tier := "tier2-substantive",
      tags := ["m3", "bridge", "blr-failure"] },
    { id := "native_relabel_locate_group_prime",
      leanDeclName := "OpenTheory.Bridge.Generative.GroupLawTester.locate_relabelGroup_prime",
      contextId := "ctx_setting_bridge_near", template := .bridgeTestable, tier := "tier2-substantive",
      tags := ["m3", "bridge", "group-law-tester", "pi-invariant"] },
    { id := "native_relabel_near_risk_transfer",
      leanDeclName := "OpenTheory.Bridge.Generative.GroupLawTester.relabelGroup_near_risk_transfer",
      contextId := "ctx_setting_bridge_near", template := .bridgeNearTransfer, tier := "tier2-substantive",
      tags := ["m3", "bridge", "near-transfer"] },
    -- Track E: Native Non-Vacuity & Systematic Bridge Registry
    { id := "native_bridge_iid_vs_mixture_untestable",
      leanDeclName := "OpenTheory.Bridge.Generative.bridge_iid_vs_mixture_untestable",
      contextId := "ctx_setting_bridge_near", template := .bridgeUntestable, tier := "tier2-substantive",
      tags := ["bridge", "limits", "mixture-untestable"] },
    { id := "native_bridge_coupled_union_bound",
      leanDeclName := "OpenTheory.Bridge.Generative.bridge_coupled_union_bound",
      contextId := "ctx_setting_bridge_near", template := .bridgeNearTransfer, tier := "tier2-substantive",
      tags := ["bridge", "coupled", "union-bound"] },
    { id := "native_bridge_dataset_tv_transfer",
      leanDeclName := "OpenTheory.Bridge.Generative.bridge_dataset_tv_transfer",
      contextId := "ctx_setting_bridge_near", template := .bridgeNearTransfer, tier := "tier2-substantive",
      tags := ["bridge", "dataset-tv", "transfer"] },
    { id := "native_bridge_arch_numParams_whitebox",
      leanDeclName := "OpenTheory.Bridge.Generative.bridge_arch_numParams_whitebox_checkable",
      contextId := "ctx_setting_bridge_near", template := .bridgeTestable, tier := "tier2-substantive",
      tags := ["bridge", "white-box", "architecture"] },
    -- Phase 2: Task 1 all-4-sampling regimes & minimax risk lower bounds (`RelabelledModAddSampling`)
    { id := "native_relabel_wor_lt_iid",
      leanDeclName := "OpenTheory.Generative.RelabelledModAddSampling.withoutReplacement_lt_iid_zero_empErr",
      contextId := "ctx_relabelled_modadd", template := .genGap, tier := "tier2-substantive",
      tags := ["m3", "sampling", "without-replacement", "iid"] },
    { id := "native_relabel_iid_recovery",
      leanDeclName := "OpenTheory.Generative.RelabelledModAddSampling.iid_distance_stratified_recovery_bound",
      contextId := "ctx_relabelled_modadd", template := .genGap, tier := "tier2-substantive",
      tags := ["m3", "sampling", "iid", "p-log-p"] },
    { id := "native_relabel_iid_lower_bound",
      leanDeclName := "OpenTheory.Generative.RelabelledModAddSampling.iid_recovery_lower_bound_missing_symbol",
      contextId := "ctx_relabelled_modadd", template := .minimaxLower, tier := "tier2-substantive",
      tags := ["m3", "sampling", "iid", "lower-bound"] },
    { id := "native_relabel_contaminated_recovery",
      leanDeclName := "OpenTheory.Generative.RelabelledModAddSampling.contaminated_minEmpErr_recovery_bound",
      contextId := "ctx_relabelled_modadd", template := .riskUpper, tier := "tier2-substantive",
      tags := ["m3", "sampling", "contaminated", "robust"] },
    { id := "native_relabel_contaminated_breakdown",
      leanDeclName := "OpenTheory.Generative.RelabelledModAddSampling.contaminated_breakdown_leCam_lower_bound",
      contextId := "ctx_relabelled_modadd", template := .minimaxLower, tier := "tier2-substantive",
      tags := ["m3", "sampling", "contaminated", "breakdown"] },
    { id := "native_relabel_selectionBiased_recovery",
      leanDeclName := "OpenTheory.Generative.RelabelledModAddSampling.selectionBiased_recovery_bound",
      contextId := "ctx_relabelled_modadd", template := .genGap, tier := "tier2-substantive",
      tags := ["m3", "sampling", "selection-biased"] },
    { id := "native_relabel_selectionBiased_blindSpot",
      leanDeclName := "OpenTheory.Generative.RelabelledModAddSampling.selectionBiased_blindSpot_lower_bound",
      contextId := "ctx_relabelled_modadd", template := .minimaxLower, tier := "tier2-substantive",
      tags := ["m3", "sampling", "selection-biased", "blind-spot"] },
    { id := "native_relabel_wor_minimax_risk",
      leanDeclName := "OpenTheory.Generative.RelabelledModAddSampling.withoutReplacement_minimax_risk_lower_bound",
      contextId := "ctx_relabelled_modadd", template := .minimaxLower, tier := "tier2-substantive",
      tags := ["m3", "sampling", "without-replacement", "minimax"] },
    { id := "native_relabel_iid_minimax_risk",
      leanDeclName := "OpenTheory.Generative.RelabelledModAddSampling.iid_minimax_risk_lower_bound",
      contextId := "ctx_relabelled_modadd", template := .minimaxLower, tier := "tier2-substantive",
      tags := ["m3", "sampling", "iid", "minimax"] },
    -- Phase 2: Multi-architecture expressivity, CostVector & p-rank capacity lower bounds (`ModArithArchitectures`)
    { id := "native_relabel_linear_readout_width_lb",
      leanDeclName := "OpenTheory.Generative.ModArithArchitectures.linear_readout_width_lower_bound_oneHot",
      contextId := "ctx_relabelled_modadd", template := .minimaxLower, tier := "tier2-substantive",
      tags := ["m3", "architecture", "rank-lower-bound"] },
    { id := "native_relabel_quadMLP_exact",
      leanDeclName := "OpenTheory.Generative.ModArithArchitectures.quadMLP_exact_relabelTarget",
      contextId := "ctx_relabelled_modadd", template := .approxError, tier := "tier2-substantive",
      tags := ["m3", "architecture", "quad-mlp"] },
    { id := "native_relabel_quadMLP_width_lb",
      leanDeclName := "OpenTheory.Generative.ModArithArchitectures.quadMLP_width_lower_bound",
      contextId := "ctx_relabelled_modadd", template := .minimaxLower, tier := "tier2-substantive",
      tags := ["m3", "architecture", "quad-mlp", "lower-bound"] },
    { id := "native_relabel_deepReLUMLP_exact",
      leanDeclName := "OpenTheory.Generative.ModArithArchitectures.deepReLUMLP_exact_relabelTarget",
      contextId := "ctx_relabelled_modadd", template := .approxError, tier := "tier2-substantive",
      tags := ["m3", "architecture", "deep-relu-mlp"] },
    { id := "native_relabel_deepReLUMLP_pwAffine",
      leanDeclName := "OpenTheory.Generative.ModArithArchitectures.deepReLUMLP_piecewiseAffine_and_continuous",
      contextId := "ctx_relabelled_modadd", template := .approxError, tier := "tier2-substantive",
      tags := ["m3", "architecture", "piecewise-affine"] },
    { id := "native_relabel_oneLayerAttn_exact",
      leanDeclName := "OpenTheory.Generative.ModArithArchitectures.transformer_exact_relabelTarget",
      contextId := "ctx_relabelled_modadd", template := .approxError, tier := "tier2-substantive",
      tags := ["m3", "architecture", "transformer"] },
    { id := "native_relabel_depthLTransformer_exact",
      leanDeclName := "OpenTheory.Generative.ModArithArchitectures.depthL_transformer_exact_relabelTarget",
      contextId := "ctx_relabelled_modadd", template := .approxError, tier := "tier2-substantive",
      tags := ["m3", "architecture", "transformer", "depth-L"] },
    { id := "native_relabel_transformer_dim_lb",
      leanDeclName := "OpenTheory.Generative.ModArithArchitectures.transformer_dim_lower_bound",
      contextId := "ctx_relabelled_modadd", template := .minimaxLower, tier := "tier2-substantive",
      tags := ["m3", "architecture", "transformer", "lower-bound"] },
    { id := "native_relabel_selectiveSSM_exact",
      leanDeclName := "OpenTheory.Generative.ModArithArchitectures.selectiveSSM_exact_relabelTarget",
      contextId := "ctx_relabelled_modadd", template := .approxError, tier := "tier2-substantive",
      tags := ["m3", "architecture", "ssm", "selective"] },
    { id := "native_relabel_ltiSSM_exact",
      leanDeclName := "OpenTheory.Generative.ModArithArchitectures.ltiSSM_exact_relabelTarget",
      contextId := "ctx_relabelled_modadd", template := .approxError, tier := "tier2-substantive",
      tags := ["m3", "architecture", "ssm", "lti"] },
    { id := "native_relabel_ssm_state_dim_lb",
      leanDeclName := "OpenTheory.Generative.ModArithArchitectures.ssm_state_dim_lower_bound",
      contextId := "ctx_relabelled_modadd", template := .minimaxLower, tier := "tier2-substantive",
      tags := ["m3", "architecture", "ssm", "lower-bound"] },
    { id := "native_relabel_arch_lower_bounds_summary",
      leanDeclName := "OpenTheory.Generative.ModArithArchitectures.arch_family_lower_bounds_summary",
      contextId := "ctx_relabelled_modadd", template := .minimaxLower, tier := "tier2-substantive",
      tags := ["m3", "architecture", "capacity-lower-bound"] },
    { id := "native_folded_quadMLP_exact",
      leanDeclName := "OpenTheory.Generative.ModArithArchitectures.quadMLP_foldMod_exact",
      contextId := "ctx_folded_modadd", template := .approxError, tier := "tier2-substantive",
      tags := ["m3", "task2", "architecture", "quad-mlp"] },
    { id := "native_folded_oneLayerAttn_exact",
      leanDeclName := "OpenTheory.Generative.ModArithArchitectures.oneLayerAttn_foldMod_exact",
      contextId := "ctx_folded_modadd", template := .approxError, tier := "tier2-substantive",
      tags := ["m3", "task2", "architecture", "transformer"] },
    { id := "native_folded_depthLTransformer_exact",
      leanDeclName := "OpenTheory.Generative.ModArithArchitectures.depthLTransformer_foldMod_exact",
      contextId := "ctx_folded_modadd", template := .approxError, tier := "tier2-substantive",
      tags := ["m3", "task2", "architecture", "transformer"] },
    { id := "native_folded_selectiveSSM_exact",
      leanDeclName := "OpenTheory.Generative.ModArithArchitectures.selectiveSSM_foldMod_exact",
      contextId := "ctx_folded_modadd", template := .approxError, tier := "tier2-substantive",
      tags := ["m3", "task2", "architecture", "ssm"] },
    { id := "native_folded_ltiSSM_exact",
      leanDeclName := "OpenTheory.Generative.ModArithArchitectures.ltiSSM_foldMod_exact",
      contextId := "ctx_folded_modadd", template := .approxError, tier := "tier2-substantive",
      tags := ["m3", "task2", "architecture", "ssm"] },
    { id := "native_folded_deepReLUMLP_grammar_exact",
      leanDeclName := "OpenTheory.Generative.ModArithArchitectures.deepReLUMLP_foldMod_grammar_exact",
      contextId := "ctx_folded_modadd", template := .approxError, tier := "tier2-substantive",
      tags := ["m3", "task2", "architecture", "grammar"] },
    { id := "native_folded_foldModMatrix_nnz",
      leanDeclName := "OpenTheory.Generative.ModArithArchitectures.foldModMatrix_nnz",
      contextId := "ctx_folded_modadd", template := .approxError, tier := "tier2-substantive",
      tags := ["m3", "task2", "sparsity", "composition"] },
    { id := "native_folded_compositional_vs_flat_params",
      leanDeclName := "OpenTheory.Generative.ModArithArchitectures.compositional_vs_flat_param_bound",
      contextId := "ctx_folded_modadd", template := .approxError, tier := "tier2-substantive",
      tags := ["m3", "task2", "modularity", "parameter-savings"] },
    -- Phase 2: Task 2 algebraic symmetry collapse & identifiability (`FoldedModularAddition`)
    { id := "native_folded_stabilizer_prime",
      leanDeclName := "OpenTheory.Assumptions.Instances.FoldedModularAddition.card_foldedTargetStabilizer_prime",
      contextId := "ctx_folded_modadd", template := .identifiable, tier := "tier2-substantive",
      tags := ["m3", "task2", "stabilizer", "order-2"] },
    { id := "native_folded_stabilizer_collapse",
      leanDeclName := "OpenTheory.Assumptions.Instances.FoldedModularAddition.card_foldedTargetStabilizer_lt_relabelTargetStabilizer",
      contextId := "ctx_folded_modadd", template := .identifiable, tier := "tier2-substantive",
      tags := ["m3", "task2", "symmetry-collapse"] },
    { id := "native_folded_card_hypothesisClass",
      leanDeclName := "OpenTheory.Assumptions.Instances.FoldedModularAddition.card_foldedHypothesisClass_prime",
      contextId := "ctx_folded_modadd", template := .identifiable, tier := "tier2-substantive",
      tags := ["m3", "task2", "orbit-stabilizer"] },
    { id := "native_folded_not_isAddHom",
      leanDeclName := "OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd_not_isAddHom",
      contextId := "ctx_folded_modadd", template := .identifiable, tier := "tier2-substantive",
      tags := ["m3", "task2", "carry-seam", "non-homomorphism"] },
    { id := "native_folded_not_left_cancel",
      leanDeclName := "OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd_not_left_cancel",
      contextId := "ctx_folded_modadd", template := .identifiable, tier := "tier2-substantive",
      tags := ["m3", "task2", "non-cancellative"] },
    { id := "native_folded_aperiodic",
      leanDeclName := "OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod_aperiodic",
      contextId := "ctx_folded_modadd", template := .identifiable, tier := "tier2-substantive",
      tags := ["m3", "task2", "aperiodic"] },
    { id := "native_folded_identifiable_up_to_seam",
      leanDeclName := "OpenTheory.Assumptions.Instances.FoldedModularAddition.identifiableUpTo_foldedPerm_region",
      contextId := "ctx_folded_modadd", template := .identifiable, tier := "tier2-substantive",
      tags := ["m3", "task2", "identifiability"] },
    { id := "native_folded_setting_wellPosed",
      leanDeclName := "OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAddSetting_wellPosed",
      contextId := "ctx_folded_modadd", template := .identifiable, tier := "tier2-substantive",
      tags := ["m3", "task2", "well-posed"] },
    -- Phase 2: Task 2 all-4-sampling PAC/recovery, naive global-Δ vacuity & minimax risk (`FoldedModAdd`)
    { id := "native_folded_wor_pac",
      leanDeclName := "OpenTheory.Generative.FoldedModAdd.folded_withoutReplacement_pac_bound",
      contextId := "ctx_folded_modadd", template := .genGap, tier := "tier2-substantive",
      tags := ["m3", "task2", "sampling", "without-replacement", "pac"] },
    { id := "native_folded_naive_wor_vacuous",
      leanDeclName := "OpenTheory.Generative.FoldedModAdd.folded_naive_wor_exact_recovery_vacuous",
      contextId := "ctx_folded_modadd", template := .genGap, tier := "tier2-substantive",
      tags := ["m3", "task2", "vacuity", "without-replacement"] },
    { id := "native_folded_wor_lower_bound",
      leanDeclName := "OpenTheory.Generative.FoldedModAdd.folded_withoutReplacement_recovery_lower_bound",
      contextId := "ctx_folded_modadd", template := .minimaxLower, tier := "tier2-substantive",
      tags := ["m3", "task2", "sampling", "without-replacement", "lower-bound"] },
    { id := "native_folded_wor_minimax_risk",
      leanDeclName := "OpenTheory.Generative.FoldedModAdd.folded_withoutReplacement_minimax_risk_lower_bound",
      contextId := "ctx_folded_modadd", template := .minimaxLower, tier := "tier2-substantive",
      tags := ["m3", "task2", "sampling", "without-replacement", "minimax"] },
    { id := "native_folded_iid_uniform_bound",
      leanDeclName := "OpenTheory.Generative.FoldedModAdd.folded_iid_uniform_bound",
      contextId := "ctx_folded_modadd", template := .genGap, tier := "tier2-substantive",
      tags := ["m3", "task2", "sampling", "iid"] },
    { id := "native_folded_iid_recovery",
      leanDeclName := "OpenTheory.Generative.FoldedModAdd.folded_iid_exact_recovery_bound",
      contextId := "ctx_folded_modadd", template := .genGap, tier := "tier2-substantive",
      tags := ["m3", "task2", "sampling", "iid", "recovery"] },
    { id := "native_folded_iid_lower_bound",
      leanDeclName := "OpenTheory.Generative.FoldedModAdd.folded_iid_recovery_lower_bound",
      contextId := "ctx_folded_modadd", template := .minimaxLower, tier := "tier2-substantive",
      tags := ["m3", "task2", "sampling", "iid", "lower-bound"] },
    { id := "native_folded_iid_minimax_risk",
      leanDeclName := "OpenTheory.Generative.FoldedModAdd.folded_iid_minimax_risk_lower_bound",
      contextId := "ctx_folded_modadd", template := .minimaxLower, tier := "tier2-substantive",
      tags := ["m3", "task2", "sampling", "iid", "minimax"] },
    { id := "native_folded_contaminated_recovery",
      leanDeclName := "OpenTheory.Generative.FoldedModAdd.folded_contaminated_minEmpErr_recovery_bound",
      contextId := "ctx_folded_modadd", template := .riskUpper, tier := "tier2-substantive",
      tags := ["m3", "task2", "sampling", "contaminated"] },
    { id := "native_folded_contaminated_breakdown",
      leanDeclName := "OpenTheory.Generative.FoldedModAdd.folded_contaminated_breakdown_leCam_lower_bound",
      contextId := "ctx_folded_modadd", template := .minimaxLower, tier := "tier2-substantive",
      tags := ["m3", "task2", "sampling", "contaminated", "breakdown"] },
    { id := "native_folded_selectionBiased_recovery",
      leanDeclName := "OpenTheory.Generative.FoldedModAdd.folded_selectionBiased_recovery_bound",
      contextId := "ctx_folded_modadd", template := .genGap, tier := "tier2-substantive",
      tags := ["m3", "task2", "sampling", "selection-biased"] },
    { id := "native_folded_selectionBiased_blindSpot",
      leanDeclName := "OpenTheory.Generative.FoldedModAdd.folded_selectionBiased_blindSpot_lower_bound",
      contextId := "ctx_folded_modadd", template := .minimaxLower, tier := "tier2-substantive",
      tags := ["m3", "task2", "sampling", "selection-biased", "blind-spot"] },
    -- Phase 2: All-4-optimizer gauge equivariance, implicit bias, NTK failure & dynamics (`ModArithDynamics`)
    { id := "native_relabel_all_four_optimizers_gauge",
      leanDeclName := "OpenTheory.Generative.ModArithDynamics.all_four_optimizers_gauge_equivariant",
      contextId := "ctx_relabelled_modadd", template := .optError, tier := "tier2-substantive",
      tags := ["m3", "optimizer", "gauge-equivariance"] },
    { id := "native_folded_all_four_optimizers_gauge",
      leanDeclName := "OpenTheory.Generative.ModArithDynamics.folded_all_four_optimizers_gauge_equivariant",
      contextId := "ctx_folded_modadd", template := .optError, tier := "tier2-substantive",
      tags := ["m3", "task2", "optimizer", "gauge-equivariance"] },
    { id := "native_relabel_fourier_beats_lookup_allScales",
      leanDeclName := "OpenTheory.Generative.ModArithDynamics.fourier_unitMargin_l2NormSq_lt_lookup_allScales",
      contextId := "ctx_relabelled_modadd", template := .approxError, tier := "tier2-substantive",
      tags := ["m3", "implicit-bias", "fourier"] },
    { id := "native_folded_fourier_beats_lookup",
      leanDeclName := "OpenTheory.Generative.ModArithDynamics.folded_fourier_l2NormSq_lt_lookup_l2NormSq",
      contextId := "ctx_folded_modadd", template := .approxError, tier := "tier2-substantive",
      tags := ["m3", "task2", "implicit-bias", "fourier"] },
    { id := "native_relabel_ntk_additive_failure",
      leanDeclName := "OpenTheory.Generative.ModArithDynamics.ntk_additive_cannot_fit_modAdd",
      contextId := "ctx_relabelled_modadd", template := .minimaxLower, tier := "tier2-substantive",
      tags := ["m3", "ntk-failure", "feature-learning"] },
    { id := "native_folded_ntk_additive_failure",
      leanDeclName := "OpenTheory.Generative.ModArithDynamics.ntk_additive_cannot_fit_foldedModAdd",
      contextId := "ctx_folded_modadd", template := .minimaxLower, tier := "tier2-substantive",
      tags := ["m3", "task2", "ntk-failure", "feature-learning"] },
    { id := "native_relabel_quadMLP_gd_conv",
      leanDeclName := "OpenTheory.Generative.ModArithDynamics.quadMLP_gd_exact_convergence_task1",
      contextId := "ctx_relabelled_modadd", template := .optError, tier := "tier2-substantive",
      tags := ["m3", "dynamics", "quad-mlp"] },
    { id := "native_relabel_transformer_gd_conv",
      leanDeclName := "OpenTheory.Generative.ModArithDynamics.transformer_gd_exact_convergence_task1",
      contextId := "ctx_relabelled_modadd", template := .optError, tier := "tier2-substantive",
      tags := ["m3", "dynamics", "transformer"] },
    { id := "native_relabel_selectiveSSM_gd_conv",
      leanDeclName := "OpenTheory.Generative.ModArithDynamics.selectiveSSM_gd_exact_convergence_task1",
      contextId := "ctx_relabelled_modadd", template := .optError, tier := "tier2-substantive",
      tags := ["m3", "dynamics", "ssm"] },
    { id := "native_folded_quadMLP_gd_conv",
      leanDeclName := "OpenTheory.Generative.ModArithDynamics.quadMLP_gd_exact_convergence_task2",
      contextId := "ctx_folded_modadd", template := .optError, tier := "tier2-substantive",
      tags := ["m3", "task2", "dynamics", "quad-mlp"] },
    { id := "native_relabel_spectral_momentum_conv",
      leanDeclName := "OpenTheory.Generative.ModArithDynamics.spectral_momentum_multiStep_convergence",
      contextId := "ctx_relabelled_modadd", template := .optError, tier := "tier2-substantive",
      tags := ["m3", "dynamics", "momentum"] },
    { id := "native_relabel_adamW_spurious_decay",
      leanDeclName := "OpenTheory.Generative.ModArithDynamics.adamW_spurious_mode_decay",
      contextId := "ctx_relabelled_modadd", template := .optError, tier := "tier2-substantive",
      tags := ["m3", "dynamics", "adamw"] },
    { id := "native_relabel_adam_spurious_persistence",
      leanDeclName := "OpenTheory.Generative.ModArithDynamics.adam_spurious_mode_persistence",
      contextId := "ctx_relabelled_modadd", template := .optError, tier := "tier2-substantive",
      tags := ["m3", "dynamics", "adam"] },
    { id := "native_relabel_balanced_escape_time",
      leanDeclName := "OpenTheory.Generative.ModArithDynamics.balanced_twoLayer_escape_and_convergence_time",
      contextId := "ctx_relabelled_modadd", template := .optError, tier := "tier2-substantive",
      tags := ["m3", "dynamics", "saddle-escape"] },
    { id := "native_relabel_nonUniform_fourier_emergence",
      leanDeclName := "OpenTheory.Generative.ModArithDynamics.nonUniform_internal_fourier_rep_emergence_task1",
      contextId := "ctx_relabelled_modadd", template := .optError, tier := "tier2-substantive",
      tags := ["m3", "dynamics", "internal-rep", "fourier", "non-uniform"] },
    { id := "native_relabel_internal_fourier_emergence",
      leanDeclName := "OpenTheory.Generative.ModArithDynamics.internal_fourier_rep_emergence_task1",
      contextId := "ctx_relabelled_modadd", template := .optError, tier := "tier2-substantive",
      tags := ["m3", "dynamics", "internal-rep", "fourier"] },
    { id := "native_folded_internal_twoStage_emergence",
      leanDeclName := "OpenTheory.Generative.ModArithDynamics.internal_twoStage_folded_rep_emergence_task2",
      contextId := "ctx_folded_modadd", template := .optError, tier := "tier2-substantive",
      tags := ["m3", "task2", "dynamics", "internal-rep", "two-stage"] },
    -- Phase 2: Bridge sharp commutativity & Task 2 `FoldedModTester`
    { id := "native_relabel_locate_comm_sharp",
      leanDeclName := "OpenTheory.Bridge.Generative.GroupLawTester.locate_comm_sharp_query_complexity",
      contextId := "ctx_setting_bridge_near", template := .bridgeTestable, tier := "tier2-substantive",
      tags := ["m3", "bridge", "commutativity", "sharp"] },
    { id := "native_folded_groupLawTester_rejects",
      leanDeclName := "OpenTheory.Bridge.Generative.FoldedModTester.groupLawTester_rejects_foldedModAdd",
      contextId := "ctx_setting_bridge_near", template := .bridgeUntestable, tier := "tier2-substantive",
      tags := ["m3", "task2", "bridge", "separation"] },
    { id := "native_folded_structuralCheck_iff",
      leanDeclName := "OpenTheory.Bridge.Generative.FoldedModTester.mem_foldedHypothesisClass_iff_forall_foldedStructuralCheck",
      contextId := "ctx_setting_bridge_near", template := .bridgeTestable, tier := "tier2-substantive",
      tags := ["m3", "task2", "bridge", "folded-tester"] },
    { id := "native_folded_locate_prime",
      leanDeclName := "OpenTheory.Bridge.Generative.FoldedModTester.locate_foldedMod_prime",
      contextId := "ctx_setting_bridge_near", template := .bridgeTestable, tier := "tier2-substantive",
      tags := ["m3", "task2", "bridge", "folded-tester"] },
    { id := "native_folded_locate_comm",
      leanDeclName := "OpenTheory.Bridge.Generative.FoldedModTester.locate_foldedMod_comm",
      contextId := "ctx_setting_bridge_near", template := .bridgeTestable, tier := "tier2-substantive",
      tags := ["m3", "task2", "bridge", "commutativity"] },
    { id := "native_folded_near_risk_transfer",
      leanDeclName := "OpenTheory.Bridge.Generative.FoldedModTester.foldedMod_near_risk_transfer",
      contextId := "ctx_setting_bridge_near", template := .bridgeNearTransfer, tier := "tier2-substantive",
      tags := ["m3", "task2", "bridge", "near-transfer"] },
    { id := "native_folded_composed_arch_whitebox",
      leanDeclName := "OpenTheory.Bridge.Generative.FoldedModTester.foldedMod_composed_arch_whitebox_checkable",
      contextId := "ctx_setting_bridge_near", template := .bridgeTestable, tier := "tier2-substantive",
      tags := ["m3", "task2", "bridge", "white-box"] },
    { id := "native_folded_iid_vs_mixture_untestable",
      leanDeclName := "OpenTheory.Bridge.Generative.FoldedModTester.foldedMod_iid_vs_mixture_untestable",
      contextId := "ctx_setting_bridge_near", template := .bridgeUntestable, tier := "tier2-substantive",
      tags := ["m3", "task2", "bridge", "limits"] },
    -- Phase 2: Exact-threshold witnesses, drop-one countermodels & unified predictive theorems (`ModArithWitnesses` & `ModArithMaster`)
    { id := "native_witness_singular_analytic_rlct",
      leanDeclName := "OpenTheory.Generative.ModArithWitnesses.witness_singular_analytic_rlct",
      contextId := "ctx_singular_slt", template := .approxError, tier := "tier2-substantive",
      tags := ["witness", "singular", "rlct"] },
    { id := "native_witness_relabelModAdd_p17",
      leanDeclName := "OpenTheory.Generative.ModArithWitnesses.witness_relabelModAdd_p17",
      contextId := "ctx_relabelled_modadd", template := .identifiable, tier := "tier2-substantive",
      tags := ["witness", "m3", "p17"] },
    { id := "native_witness_relabelModAdd_naive_vacuous",
      leanDeclName := "OpenTheory.Generative.ModArithWitnesses.witness_relabelModAdd_naive_vacuous",
      contextId := "ctx_relabelled_modadd", template := .genGap, tier := "tier2-substantive",
      tags := ["witness", "m3", "vacuity"] },
    { id := "native_witness_foldedModAdd_17_3",
      leanDeclName := "OpenTheory.Generative.ModArithWitnesses.witness_foldedModAdd_17_3",
      contextId := "ctx_folded_modadd", template := .identifiable, tier := "tier2-substantive",
      tags := ["witness", "m3", "task2"] },
    { id := "native_witness_modArith_all_architectures",
      leanDeclName := "OpenTheory.Generative.ModArithWitnesses.witness_modArith_all_architectures",
      contextId := "ctx_folded_modadd", template := .approxError, tier := "tier2-substantive",
      tags := ["witness", "m3", "architecture"] },
    { id := "native_witness_relabelModAdd_p67",
      leanDeclName := "OpenTheory.Generative.ModArithWitnesses.witness_relabelModAdd_p67",
      contextId := "ctx_relabelled_modadd", template := .genGap, tier := "tier2-substantive",
      tags := ["witness", "m3", "p67"] },
    { id := "native_witness_relabel_contaminated_recovery",
      leanDeclName := "OpenTheory.Generative.ModArithWitnesses.witness_relabel_contaminated_recovery",
      contextId := "ctx_relabelled_modadd", template := .riskUpper, tier := "tier2-substantive",
      tags := ["witness", "m3", "contaminated"] },
    { id := "native_witness_relabel_contaminated_breakdown",
      leanDeclName := "OpenTheory.Generative.ModArithWitnesses.witness_relabel_contaminated_breakdown",
      contextId := "ctx_relabelled_modadd", template := .minimaxLower, tier := "tier2-substantive",
      tags := ["witness", "m3", "contaminated", "breakdown"] },
    { id := "native_witness_relabel_selectionBiased_recovery",
      leanDeclName := "OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_recovery",
      contextId := "ctx_relabelled_modadd", template := .genGap, tier := "tier2-substantive",
      tags := ["witness", "m3", "selection-biased"] },
    { id := "native_witness_relabel_selectionBiased_blindSpot",
      leanDeclName := "OpenTheory.Generative.ModArithWitnesses.witness_relabel_selectionBiased_blindSpot",
      contextId := "ctx_relabelled_modadd", template := .minimaxLower, tier := "tier2-substantive",
      tags := ["witness", "m3", "selection-biased", "blind-spot"] },
    { id := "native_witness_folded_stabilizer_collapse_p5",
      leanDeclName := "OpenTheory.Generative.ModArithWitnesses.witness_folded_stabilizer_collapse_p5",
      contextId := "ctx_folded_modadd", template := .identifiable, tier := "tier2-substantive",
      tags := ["witness", "m3", "task2", "stabilizer"] },
    { id := "native_witness_folded_contaminated_recovery",
      leanDeclName := "OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_recovery",
      contextId := "ctx_folded_modadd", template := .riskUpper, tier := "tier2-substantive",
      tags := ["witness", "m3", "task2", "contaminated"] },
    { id := "native_witness_folded_contaminated_breakdown",
      leanDeclName := "OpenTheory.Generative.ModArithWitnesses.witness_folded_contaminated_breakdown",
      contextId := "ctx_folded_modadd", template := .minimaxLower, tier := "tier2-substantive",
      tags := ["witness", "m3", "task2", "contaminated", "breakdown"] },
    { id := "native_witness_folded_selectionBiased_blindSpot",
      leanDeclName := "OpenTheory.Generative.ModArithWitnesses.witness_folded_selectionBiased_blindSpot",
      contextId := "ctx_folded_modadd", template := .minimaxLower, tier := "tier2-substantive",
      tags := ["witness", "m3", "task2", "selection-biased", "blind-spot"] },
    { id := "native_witness_folded_pac_nonvacuous",
      leanDeclName := "OpenTheory.Generative.ModArithWitnesses.witness_folded_pac_nonvacuous",
      contextId := "ctx_folded_modadd", template := .genGap, tier := "tier2-substantive",
      tags := ["witness", "m3", "task2", "pac"] },
    { id := "native_witness_task1_task2_p67",
      leanDeclName := "OpenTheory.Specs.Generative.ModArithMaster.task1_and_task2_nonvacuous_p67_witness",
      contextId := "ctx_folded_modadd", template := .riskUpper, tier := "tier2-substantive",
      tags := ["witness", "m3", "p67", "non-vacuous"] },
    { id := "native_countermodel_task2_drop_q_lt_p",
      leanDeclName := "OpenTheory.Generative.ModArithWitnesses.countermodel_task2_drop_q_lt_p",
      contextId := "ctx_folded_modadd", template := .identifiable, tier := "tier2-substantive",
      tags := ["countermodel", "minimality", "task2"] },
    { id := "native_countermodel_task2_drop_coprime",
      leanDeclName := "OpenTheory.Generative.ModArithWitnesses.countermodel_task2_drop_coprime",
      contextId := "ctx_folded_modadd", template := .identifiable, tier := "tier2-substantive",
      tags := ["countermodel", "minimality", "task2"] },
    { id := "native_countermodel_task1_drop_oneHot",
      leanDeclName := "OpenTheory.Generative.ModArithWitnesses.countermodel_task1_drop_oneHot",
      contextId := "ctx_relabelled_modadd", template := .optError, tier := "tier2-substantive",
      tags := ["countermodel", "minimality", "m3"] },
    { id := "native_countermodel_task1_drop_wor_le_card",
      leanDeclName := "OpenTheory.Generative.ModArithWitnesses.countermodel_task1_drop_withoutReplacement_le_card",
      contextId := "ctx_l3_contexts", template := .identifiable, tier := "tier2-substantive",
      tags := ["countermodel", "minimality", "without-replacement"] },
    { id := "native_countermodel_task1_drop_contam_small",
      leanDeclName := "OpenTheory.Generative.ModArithWitnesses.countermodel_task1_drop_contamination_small",
      contextId := "ctx_relabelled_modadd", template := .riskUpper, tier := "tier2-substantive",
      tags := ["countermodel", "minimality", "contaminated"] },
    { id := "native_countermodel_arch_drop_width_ge_p",
      leanDeclName := "OpenTheory.Generative.ModArithWitnesses.countermodel_arch_drop_width_ge_p",
      contextId := "ctx_relabelled_modadd", template := .approxError, tier := "tier2-substantive",
      tags := ["countermodel", "minimality", "architecture"] },
    { id := "native_tractableArch_param_ordering",
      leanDeclName := "OpenTheory.Specs.Generative.ModArithMaster.tractableArch_param_ordering",
      contextId := "ctx_relabelled_modadd", template := .approxError, tier := "tier2-substantive",
      tags := ["m3", "architecture", "cost-ordering"] },
    { id := "native_task1_predictive_theorem",
      leanDeclName := "OpenTheory.Specs.Generative.ModArithMaster.task1_predictive_theorem",
      contextId := "ctx_relabelled_modadd", template := .riskUpper, tier := "tier2-substantive",
      tags := ["m3", "task1", "predictive-end-to-end"] },
    { id := "native_task2_predictive_theorem",
      leanDeclName := "OpenTheory.Specs.Generative.ModArithMaster.task2_predictive_theorem",
      contextId := "ctx_folded_modadd", template := .riskUpper, tier := "tier2-substantive",
      tags := ["m3", "task2", "predictive-end-to-end"] },
    -- Goal Wave 1–2: 12 SOTA Architectures (`ModArithSOTAArchs`) & Unified Master (`ModArithExpandedMaster`)
    { id := "native_sota_softmaxTransformer_exact_task1",
      leanDeclName := "OpenTheory.Generative.ModArithSOTAArchs.softmaxTransformer_exact_task1",
      contextId := "ctx_sota_architectures", template := .approxError, tier := "tier2-substantive",
      tags := ["sota", "architecture", "softmax-transformer", "rope"] },
    { id := "native_sota_softmaxTransformer_exact_task2",
      leanDeclName := "OpenTheory.Generative.ModArithSOTAArchs.softmaxTransformer_exact_task2",
      contextId := "ctx_sota_architectures", template := .approxError, tier := "tier2-substantive",
      tags := ["sota", "task2", "architecture", "softmax-transformer"] },
    { id := "native_sota_rope_orthogonal_relative",
      leanDeclName := "OpenTheory.Generative.ModArithSOTAArchs.ropeRotate2D_orthogonal_and_relative",
      contextId := "ctx_sota_architectures", template := .approxError, tier := "tier2-substantive",
      tags := ["sota", "architecture", "rope"] },
    { id := "native_sota_glu_half_width",
      leanDeclName := "OpenTheory.Generative.ModArithSOTAArchs.gluNet_half_width_of_quadMLP",
      contextId := "ctx_sota_architectures", template := .approxError, tier := "tier2-substantive",
      tags := ["sota", "architecture", "glu"] },
    { id := "native_sota_swiglu_exact_task1",
      leanDeclName := "OpenTheory.Generative.ModArithSOTAArchs.swiGLUNet_exact_argmax_task1",
      contextId := "ctx_sota_architectures", template := .approxError, tier := "tier2-substantive",
      tags := ["sota", "architecture", "swiglu"] },
    { id := "native_sota_sparseMoE_flops_advantage",
      leanDeclName := "OpenTheory.Generative.ModArithSOTAArchs.sparseMoE_active_flops_strictly_less_than_dense",
      contextId := "ctx_sota_architectures", template := .approxError, tier := "tier2-substantive",
      tags := ["sota", "architecture", "sparse-moe", "flops"] },
    { id := "native_sota_scaledResNet_simultaneous_gd",
      leanDeclName := "OpenTheory.Generative.ModArithSOTAArchs.scaledResNet_all_layers_simultaneous_gd_convergence",
      contextId := "ctx_sota_architectures", template := .optError, tier := "tier2-substantive",
      tags := ["sota", "architecture", "scaled-resnet", "dynamics"] },
    { id := "native_sota_circularConv_fourier_diag",
      leanDeclName := "OpenTheory.Generative.ModArithSOTAArchs.circularConv_fourier_diagonalization",
      contextId := "ctx_sota_architectures", template := .approxError, tier := "tier2-substantive",
      tags := ["sota", "architecture", "circular-conv", "fourier"] },
    { id := "native_sota_circularConv_param_sep",
      leanDeclName := "OpenTheory.Generative.ModArithSOTAArchs.circularConvNet_param_separation_vs_dense_mlp",
      contextId := "ctx_sota_architectures", template := .approxError, tier := "tier2-substantive",
      tags := ["sota", "architecture", "circular-conv", "separation"] },
    { id := "native_sota_cayleyGNN_exact_task1",
      leanDeclName := "OpenTheory.Generative.ModArithSOTAArchs.cayleyGNN_exact_task1",
      contextId := "ctx_sota_architectures", template := .approxError, tier := "tier2-substantive",
      tags := ["sota", "architecture", "cayley-gnn"] },
    { id := "native_sota_twelve_arch_comparison",
      leanDeclName := "OpenTheory.Generative.ModArithSOTAArchs.sota_twelve_arch_comparison",
      contextId := "ctx_sota_architectures", template := .approxError, tier := "tier2-substantive",
      tags := ["sota", "architecture", "cost-ordering"] },
    { id := "native_sota_twelve_arch_predictive",
      leanDeclName := "OpenTheory.Specs.Generative.ModArithExpandedMaster.sota_twelve_arch_predictive_theorem",
      contextId := "ctx_sota_architectures", template := .riskUpper, tier := "tier2-substantive",
      tags := ["sota", "architecture", "predictive-end-to-end"] },
    { id := "native_expanded_modArith_predictive",
      leanDeclName := "OpenTheory.Specs.Generative.ModArithExpandedMaster.expanded_modArith_predictive_theorem",
      contextId := "ctx_sota_architectures", template := .riskUpper, tier := "tier2-substantive",
      tags := ["sota", "task1", "task2", "predictive-end-to-end"] },
    -- Task 2 Sharp Lower Bounds & Symmetric Label Noise (`Task2TightAndNoise`)
    { id := "native_folded_contaminated_sharp_breakdown",
      leanDeclName := "OpenTheory.Generative.Task2TightAndNoise.folded_contaminated_sharp_breakdown_leCam_lower_bound",
      contextId := "ctx_folded_modadd", template := .minimaxLower, tier := "tier2-substantive",
      tags := ["task2", "contaminated", "breakdown", "sharp"] },
    { id := "native_folded_contaminated_sep_vs_task1",
      leanDeclName := "OpenTheory.Generative.Task2TightAndNoise.folded_contaminated_separation_vs_task1",
      contextId := "ctx_folded_modadd", template := .minimaxLower, tier := "tier2-substantive",
      tags := ["task2", "contaminated", "separation"] },
    { id := "native_folded_wor_twoPoint_sharp_lb",
      leanDeclName := "OpenTheory.Generative.Task2TightAndNoise.folded_wor_twoPoint_sharp_swap0q_lower_bound",
      contextId := "ctx_folded_modadd", template := .minimaxLower, tier := "tier2-substantive",
      tags := ["task2", "without-replacement", "minimax", "sharp"] },
    { id := "native_folded_iid_twoPoint_sharp_lb",
      leanDeclName := "OpenTheory.Generative.Task2TightAndNoise.folded_iid_twoPoint_sharp_swap0q_lower_bound",
      contextId := "ctx_folded_modadd", template := .minimaxLower, tier := "tier2-substantive",
      tags := ["task2", "iid", "minimax", "sharp"] },
    { id := "native_folded_iid_multiSwap_minimax_log_lb",
      leanDeclName := "OpenTheory.Generative.Task2TightAndNoise.folded_iid_multiSwap_minimax_log_lower_bound",
      contextId := "ctx_folded_modadd", template := .minimaxLower, tier := "tier2-substantive",
      tags := ["task2", "iid", "hypercube", "minimax"] },
    { id := "native_task2_strictly_harder_than_task1",
      leanDeclName := "OpenTheory.Generative.Task2TightAndNoise.task2_strictly_harder_than_task1_exact_recovery",
      contextId := "ctx_folded_modadd", template := .minimaxLower, tier := "tier2-substantive",
      tags := ["task2", "task1", "separation", "exact-recovery"] },
    { id := "native_task1_symLabelNoise_exact_excess",
      leanDeclName := "OpenTheory.Generative.Task2TightAndNoise.task1_symLabelNoise_exact_excessRisk",
      contextId := "ctx_expanded_assumptions", template := .riskUpper, tier := "tier2-substantive",
      tags := ["task1", "label-noise", "excess-risk"] },
    { id := "native_task1_symLabelNoise_erm_pac",
      leanDeclName := "OpenTheory.Generative.Task2TightAndNoise.task1_symLabelNoise_erm_pac_bound",
      contextId := "ctx_expanded_assumptions", template := .genGap, tier := "tier2-substantive",
      tags := ["task1", "label-noise", "pac"] },
    { id := "native_task1_symLabelNoise_leCam_lb",
      leanDeclName := "OpenTheory.Generative.Task2TightAndNoise.task1_symLabelNoise_leCam_lower_bound",
      contextId := "ctx_expanded_assumptions", template := .minimaxLower, tier := "tier2-substantive",
      tags := ["task1", "label-noise", "le-cam", "minimax"] },
    { id := "native_task2_symLabelNoise_exact_excess",
      leanDeclName := "OpenTheory.Generative.Task2TightAndNoise.task2_symLabelNoise_exact_excessRisk",
      contextId := "ctx_expanded_assumptions", template := .riskUpper, tier := "tier2-substantive",
      tags := ["task2", "label-noise", "excess-risk"] },
    { id := "native_task2_symLabelNoise_erm_pac",
      leanDeclName := "OpenTheory.Generative.Task2TightAndNoise.task2_symLabelNoise_erm_pac_bound",
      contextId := "ctx_expanded_assumptions", template := .genGap, tier := "tier2-substantive",
      tags := ["task2", "label-noise", "pac"] },
    { id := "native_task2_symLabelNoise_leCam_lb",
      leanDeclName := "OpenTheory.Generative.Task2TightAndNoise.task2_symLabelNoise_leCam_lower_bound",
      contextId := "ctx_expanded_assumptions", template := .minimaxLower, tier := "tier2-substantive",
      tags := ["task2", "label-noise", "le-cam", "minimax"] },
    -- Finite-Sample Ridge GD, Phase Diagrams, Coupled MF, Stability, DP, Calibration & Robustness
    { id := "native_empRidge_gd_finiteSample_conv",
      leanDeclName := "OpenTheory.Generative.ModArithPredictiveDynamics.empRidge_gd_exact_finiteSample_convergence",
      contextId := "ctx_coupled_stability_robustness", template := .optError, tier := "tier2-substantive",
      tags := ["dynamics", "ridge", "finite-sample"] },
    { id := "native_empRidge_replaceOne_stability",
      leanDeclName := "OpenTheory.Generative.ModArithPredictiveDynamics.empRidge_uniform_replaceOne_stability",
      contextId := "ctx_coupled_stability_robustness", template := .genGap, tier := "tier2-substantive",
      tags := ["dynamics", "ridge", "stability"] },
    { id := "native_finiteSample_gd_endToEnd_task1",
      leanDeclName := "OpenTheory.Generative.ModArithPredictiveDynamics.finiteSample_gd_endToEnd_task1",
      contextId := "ctx_coupled_stability_robustness", template := .riskUpper, tier := "tier2-substantive",
      tags := ["dynamics", "task1", "finite-sample", "end-to-end"] },
    { id := "native_finiteSample_gd_endToEnd_task2",
      leanDeclName := "OpenTheory.Generative.ModArithPredictiveDynamics.finiteSample_gd_endToEnd_task2",
      contextId := "ctx_coupled_stability_robustness", template := .riskUpper, tier := "tier2-substantive",
      tags := ["dynamics", "task2", "finite-sample", "end-to-end"] },
    { id := "native_lr_phase_diagram",
      leanDeclName := "OpenTheory.Generative.ModArithPredictiveDynamics.lr_phase_diagram",
      contextId := "ctx_coupled_stability_robustness", template := .optError, tier := "tier2-substantive",
      tags := ["dynamics", "phase-diagram", "learning-rate"] },
    { id := "native_wd_three_regime_phase_diagram",
      leanDeclName := "OpenTheory.Generative.ModArithPredictiveDynamics.wd_three_regime_phase_diagram",
      contextId := "ctx_coupled_stability_robustness", template := .optError, tier := "tier2-substantive",
      tags := ["dynamics", "phase-diagram", "weight-decay"] },
    { id := "native_wd_goldilocks_zero_error",
      leanDeclName := "OpenTheory.Generative.ModArithPredictiveDynamics.wd_goldilocks_zero_error_task1_task2",
      contextId := "ctx_coupled_stability_robustness", template := .riskUpper, tier := "tier2-substantive",
      tags := ["dynamics", "phase-diagram", "weight-decay", "goldilocks"] },
    { id := "native_init_scale_phase_diagram",
      leanDeclName := "OpenTheory.Generative.ModArithPredictiveDynamics.init_scale_phase_diagram",
      contextId := "ctx_coupled_stability_robustness", template := .optError, tier := "tier2-substantive",
      tags := ["dynamics", "phase-diagram", "init-scale"] },
    { id := "native_coupled_matrix_factor_balance_conv",
      leanDeclName := "OpenTheory.Generative.ModArithPredictiveDynamics.coupled_matrix_factor_balance_and_convergence",
      contextId := "ctx_coupled_stability_robustness", template := .optError, tier := "tier2-substantive",
      tags := ["dynamics", "matrix-factorization", "noether"] },
    { id := "native_uniformStability_expected_genGap",
      leanDeclName := "OpenTheory.Generative.CoupledStabilityAndRobustness.uniformStability_expected_genGap_le",
      contextId := "ctx_coupled_stability_robustness", template := .genGap, tier := "tier2-substantive",
      tags := ["stability", "bousquet-elisseeff", "generalization"] },
    { id := "native_coupledContext_uniformStability",
      leanDeclName := "OpenTheory.Generative.CoupledStabilityAndRobustness.coupledContext_uniformStability_expected_genGap_le",
      contextId := "ctx_coupled_stability_robustness", template := .genGap, tier := "tier2-substantive",
      tags := ["stability", "coupled-context", "generalization"] },
    { id := "native_trained_learner_stability_near_transfer",
      leanDeclName := "OpenTheory.Generative.CoupledStabilityAndRobustness.trained_learner_stability_near_transfer",
      contextId := "ctx_coupled_stability_robustness", template := .bridgeNearTransfer, tier := "tier2-substantive",
      tags := ["stability", "near-transfer", "maximal-coupling"] },
    { id := "native_ridge_n_independent_near_transfer",
      leanDeclName := "OpenTheory.Generative.CoupledStabilityAndRobustness.ridge_trained_learner_n_independent_near_transfer",
      contextId := "ctx_coupled_stability_robustness", template := .bridgeNearTransfer, tier := "tier2-substantive",
      tags := ["stability", "ridge", "near-transfer", "n-independent"] },
    { id := "native_pureDP_expected_genGap",
      leanDeclName := "OpenTheory.Generative.CoupledStabilityAndRobustness.pureDP_expected_genGap_le",
      contextId := "ctx_coupled_stability_robustness", template := .genGap, tier := "tier2-substantive",
      tags := ["differential-privacy", "generalization"] },
    { id := "native_pureDP_trained_learner_transfer",
      leanDeclName := "OpenTheory.Generative.CoupledStabilityAndRobustness.pureDP_trained_learner_near_transfer",
      contextId := "ctx_coupled_stability_robustness", template := .bridgeNearTransfer, tier := "tier2-substantive",
      tags := ["differential-privacy", "near-transfer"] },
    { id := "native_softmaxCE_to_zeroOne_calibration",
      leanDeclName := "OpenTheory.Generative.CoupledStabilityAndRobustness.popZeroOneRisk_le_popSoftmaxCE_div_log2_fintype",
      contextId := "ctx_coupled_stability_robustness", template := .riskUpper, tier := "tier2-substantive",
      tags := ["calibration", "softmax-ce", "zero-one"] },
    { id := "native_adv_robust_bracket_task1",
      leanDeclName := "OpenTheory.Generative.CoupledStabilityAndRobustness.fourier_circuit_robustness_bracket_task1",
      contextId := "ctx_coupled_stability_robustness", template := .riskUpper, tier := "tier2-substantive",
      tags := ["adversarial", "robustness", "task1"] },
    { id := "native_adv_robust_bracket_task2",
      leanDeclName := "OpenTheory.Generative.CoupledStabilityAndRobustness.fourier_circuit_robustness_bracket_task2",
      contextId := "ctx_coupled_stability_robustness", template := .riskUpper, tier := "tier2-substantive",
      tags := ["adversarial", "robustness", "task2"] },
    -- Expanded Assumptions (`ExpandedAssumptionsTheory`)
    { id := "native_abelian_card_hypothesisClass",
      leanDeclName := "OpenTheory.Generative.ExpandedAssumptionsTheory.card_groupHypothesisClass_div",
      contextId := "ctx_expanded_assumptions", template := .identifiable, tier := "tier2-substantive",
      tags := ["abelian-group", "orbit-stabilizer"] },
    { id := "native_abelian_xorHypercube_aut",
      leanDeclName := "OpenTheory.Generative.ExpandedAssumptionsTheory.xorHypercube_aut_card_ge_factorial",
      contextId := "ctx_expanded_assumptions", template := .identifiable, tier := "tier2-substantive",
      tags := ["abelian-group", "xor-hypercube"] },
    { id := "native_abelian_prodZMod_class_bound",
      leanDeclName := "OpenTheory.Generative.ExpandedAssumptionsTheory.card_prodZMod_hypothesisClass_mul_le",
      contextId := "ctx_expanded_assumptions", template := .identifiable, tier := "tier2-substantive",
      tags := ["abelian-group", "product-group"] },
    { id := "native_abelian_group_wor_pac",
      leanDeclName := "OpenTheory.Generative.ExpandedAssumptionsTheory.group_withoutReplacement_pac_bound",
      contextId := "ctx_expanded_assumptions", template := .genGap, tier := "tier2-substantive",
      tags := ["abelian-group", "without-replacement", "pac"] },
    { id := "native_online_task1_halving_bound",
      leanDeclName := "OpenTheory.Generative.ExpandedAssumptionsTheory.task1_online_adversarial_mistake_bound",
      contextId := "ctx_expanded_assumptions", template := .riskUpper, tier := "tier2-substantive",
      tags := ["online", "adversarial", "halving", "task1"] },
    { id := "native_online_task2_halving_bound",
      leanDeclName := "OpenTheory.Generative.ExpandedAssumptionsTheory.task2_online_adversarial_mistake_bound",
      contextId := "ctx_expanded_assumptions", template := .riskUpper, tier := "tier2-substantive",
      tags := ["online", "adversarial", "halving", "task2"] },
    { id := "native_online_task1_minimax_lb",
      leanDeclName := "OpenTheory.Generative.ExpandedAssumptionsTheory.task1_advOnline_minimaxRegret_ge",
      contextId := "ctx_expanded_assumptions", template := .minimaxLower, tier := "tier2-substantive",
      tags := ["online", "adversarial", "minimax"] },
    { id := "native_blockMixing_task1_pac",
      leanDeclName := "OpenTheory.Generative.ExpandedAssumptionsTheory.task1_blockMixing_pac_bound",
      contextId := "ctx_expanded_assumptions", template := .genGap, tier := "tier2-substantive",
      tags := ["non-iid", "block-mixing", "pac", "task1"] },
    { id := "native_blockMixing_task2_pac",
      leanDeclName := "OpenTheory.Generative.ExpandedAssumptionsTheory.task2_blockMixing_pac_bound",
      contextId := "ctx_expanded_assumptions", template := .genGap, tier := "tier2-substantive",
      tags := ["non-iid", "block-mixing", "pac", "task2"] },
    { id := "native_scaling_phase_transition",
      leanDeclName := "OpenTheory.Generative.ExpandedAssumptionsTheory.task1_scaleContext_phase_transition",
      contextId := "ctx_expanded_assumptions", template := .minimaxLower, tier := "tier2-substantive",
      tags := ["scaling-law", "phase-transition", "asymptotic"] },
    { id := "native_transfer_beats_scratch_task2",
      leanDeclName := "OpenTheory.Generative.ExpandedAssumptionsTheory.transfer_beats_scratch_task2",
      contextId := "ctx_expanded_assumptions", template := .riskUpper, tier := "tier2-substantive",
      tags := ["transfer", "adapt-context", "task2"] },
    { id := "native_transfer_beats_scratch_unbounded",
      leanDeclName := "OpenTheory.Generative.ExpandedAssumptionsTheory.transfer_beats_scratch_unbounded_ratio",
      contextId := "ctx_expanded_assumptions", template := .minimaxLower, tier := "tier2-substantive",
      tags := ["transfer", "adapt-context", "separation"] },
    -- Trained-Learner Bridge (`TrainedTransferBridge`)
    { id := "native_bridge_trained_stability_near",
      leanDeclName := "OpenTheory.Bridge.Generative.TrainedTransferBridge.bridge_trained_learner_stability_near_transfer",
      contextId := "ctx_setting_bridge_near", template := .bridgeNearTransfer, tier := "tier2-substantive",
      tags := ["bridge", "trained-learner", "stability", "near-transfer"] },
    { id := "native_bridge_trained_near_region",
      leanDeclName := "OpenTheory.Bridge.Generative.TrainedTransferBridge.bridge_trained_learner_near_region_transfer",
      contextId := "ctx_setting_bridge_near", template := .bridgeNearTransfer, tier := "tier2-substantive",
      tags := ["bridge", "trained-learner", "near-region"] },
    { id := "native_bridge_trained_kl_transfer",
      leanDeclName := "OpenTheory.Bridge.Generative.TrainedTransferBridge.bridge_trained_learner_kl_transfer",
      contextId := "ctx_setting_bridge_near", template := .bridgeNearTransfer, tier := "tier2-substantive",
      tags := ["bridge", "trained-learner", "kl-div", "pinsker"] },
    { id := "native_bridge_ridge_n_indep_transfer",
      leanDeclName := "OpenTheory.Bridge.Generative.TrainedTransferBridge.bridge_ridge_trained_learner_n_independent_transfer",
      contextId := "ctx_setting_bridge_near", template := .bridgeNearTransfer, tier := "tier2-substantive",
      tags := ["bridge", "ridge", "n-independent", "near-transfer"] },
    { id := "native_bridge_fourier_ridge_transfer_task1",
      leanDeclName := "OpenTheory.Bridge.Generative.TrainedTransferBridge.bridge_fourier_ridge_n_independent_transfer_task1",
      contextId := "ctx_setting_bridge_near", template := .bridgeNearTransfer, tier := "tier2-substantive",
      tags := ["bridge", "ridge", "fourier", "task1"] },
    { id := "native_bridge_fourier_ridge_transfer_task2",
      leanDeclName := "OpenTheory.Bridge.Generative.TrainedTransferBridge.bridge_fourier_ridge_n_independent_transfer_task2",
      contextId := "ctx_setting_bridge_near", template := .bridgeNearTransfer, tier := "tier2-substantive",
      tags := ["bridge", "ridge", "fourier", "task2"] },
    { id := "native_bridge_pureDP_transfer",
      leanDeclName := "OpenTheory.Bridge.Generative.TrainedTransferBridge.bridge_pureDP_trained_learner_transfer",
      contextId := "ctx_setting_bridge_near", template := .bridgeNearTransfer, tier := "tier2-substantive",
      tags := ["bridge", "differential-privacy", "near-transfer"] },
    { id := "native_bridge_softmaxCE_calibration",
      leanDeclName := "OpenTheory.Bridge.Generative.TrainedTransferBridge.bridge_softmaxCE_to_zeroOne_calibration_transfer",
      contextId := "ctx_setting_bridge_near", template := .bridgeTestable, tier := "tier2-substantive",
      tags := ["bridge", "white-box", "calibration", "softmax-ce"] },
    { id := "native_bridge_adv_robust_cert_task1",
      leanDeclName := "OpenTheory.Bridge.Generative.TrainedTransferBridge.bridge_adversarial_robustness_cert_task1",
      contextId := "ctx_setting_bridge_near", template := .bridgeTestable, tier := "tier2-substantive",
      tags := ["bridge", "white-box", "adversarial", "task1"] },
    { id := "native_bridge_adv_robust_cert_task2",
      leanDeclName := "OpenTheory.Bridge.Generative.TrainedTransferBridge.bridge_adversarial_robustness_cert_task2",
      contextId := "ctx_setting_bridge_near", template := .bridgeTestable, tier := "tier2-substantive",
      tags := ["bridge", "white-box", "adversarial", "task2"] },
    -- Composable Setting-level six-axis implications (creating real multi-hop shared concl/prem chains!)
    { id := "native_zeroOne_bounded01_setting",
      leanDeclName := "OpenTheory.Specs.Generative.zeroOne_bounded01_of_setting",
      contextId := "ctx_setting_iid", template := .riskUpper, tier := "tier2-substantive",
      tags := ["objective", "shared-prop"] },
    { id := "native_bounded01_nonneg_setting",
      leanDeclName := "OpenTheory.Specs.Generative.bounded01_nonneg_of_setting",
      contextId := "ctx_setting_iid", template := .riskUpper, tier := "tier2-substantive",
      tags := ["objective", "shared-prop"] },
    { id := "native_finiteClass_countableClass_setting",
      leanDeclName := "OpenTheory.Specs.Generative.finiteClass_countableClass_of_setting",
      contextId := "ctx_setting_iid", template := .genGap, tier := "tier2-substantive",
      tags := ["architecture", "shared-prop"] },
    { id := "native_uniform_probability_setting",
      leanDeclName := "OpenTheory.Specs.Generative.uniform_probability_of_setting",
      contextId := "ctx_setting_wellposed", template := .identifiable, tier := "tier2-substantive",
      tags := ["population", "shared-prop"] },
    { id := "native_deterministic_markov_setting",
      leanDeclName := "OpenTheory.Specs.Generative.deterministic_markov_of_setting",
      contextId := "ctx_setting_wellposed", template := .identifiable, tier := "tier2-substantive",
      tags := ["task", "shared-prop"] },
    { id := "native_wellPosed_probPop_setting",
      leanDeclName := "OpenTheory.Specs.Generative.wellPosed_probPop_of_setting",
      contextId := "ctx_setting_wellposed", template := .identifiable, tier := "tier2-substantive",
      tags := ["well-posed", "shared-prop"] },
    { id := "native_wellPosed_markovTask_setting",
      leanDeclName := "OpenTheory.Specs.Generative.wellPosed_markovTask_of_setting",
      contextId := "ctx_setting_wellposed", template := .identifiable, tier := "tier2-substantive",
      tags := ["well-posed", "shared-prop"] },
    { id := "native_wellPosed_probLaw_setting",
      leanDeclName := "OpenTheory.Specs.Generative.wellPosed_probLaw_of_setting",
      contextId := "ctx_setting_wellposed", template := .identifiable, tier := "tier2-substantive",
      tags := ["well-posed", "shared-prop"] },
    { id := "native_wellPosed_probSampling_setting",
      leanDeclName := "OpenTheory.Specs.Generative.wellPosed_probSampling_of_setting",
      contextId := "ctx_setting_wellposed", template := .identifiable, tier := "tier2-substantive",
      tags := ["well-posed", "shared-prop"] },
    { id := "native_setting_iid_probSampling",
      leanDeclName := "OpenTheory.Specs.Generative.setting_iid_probSampling_of_law",
      contextId := "ctx_setting_iid", template := .identifiable, tier := "tier2-substantive",
      tags := ["iid", "shared-prop"] },
    { id := "native_setting_bayesRisk_le_zero",
      leanDeclName := "OpenTheory.Assumptions.Setting.bayesRisk_le_zero",
      contextId := "ctx_setting_iid", template := .riskUpper, tier := "tier2-substantive",
      tags := ["zero-one", "bayes-risk"] },
    { id := "native_ennRisk_eq_ofReal_risk",
      leanDeclName := "OpenTheory.Generative.ennRisk_eq_ofReal_risk",
      contextId := "ctx_setting_iid", template := .riskUpper, tier := "tier2-substantive",
      tags := ["well-posed", "enn-risk"] },
    -- Region Logic (`Assumptions.Logic`)
    { id := "native_holds_and",
      leanDeclName := "OpenTheory.Assumptions.Holds.and",
      contextId := "ctx_setting_wellposed", template := .riskUpper, tier := "tier2-substantive",
      tags := ["logic", "holds", "shared-prop"] },
    { id := "native_holds_imp",
      leanDeclName := "OpenTheory.Assumptions.Holds.imp",
      contextId := "ctx_setting_wellposed", template := .riskUpper, tier := "tier2-substantive",
      tags := ["logic", "holds", "shared-prop"] },
    { id := "native_holds_diff",
      leanDeclName := "OpenTheory.Assumptions.Holds.diff",
      contextId := "ctx_setting_wellposed", template := .riskUpper, tier := "tier2-substantive",
      tags := ["logic", "holds", "shared-prop"] },
    { id := "native_holds_pullback",
      leanDeclName := "OpenTheory.Assumptions.Holds.pullback",
      contextId := "ctx_setting_wellposed", template := .riskUpper, tier := "tier2-substantive",
      tags := ["logic", "holds", "shared-prop"] },
    -- Models.Grammar.Properties preservation laws (sharing `IsPiecewiseAffine` & `IsPositivelyHomogeneous`!)
    { id := "native_grammar_linear_pwAffine",
      leanDeclName := "OpenTheory.Grammar.Properties.linearSpec_isPiecewiseAffine",
      contextId := "ctx_l3_contexts", template := .approxError, tier := "tier2-substantive",
      tags := ["grammar", "piecewise-affine", "shared-prop"] },
    { id := "native_grammar_relu_pwAffine",
      leanDeclName := "OpenTheory.Grammar.Properties.reluSpec_isPiecewiseAffine",
      contextId := "ctx_l3_contexts", template := .approxError, tier := "tier2-substantive",
      tags := ["grammar", "piecewise-affine", "shared-prop"] },
    { id := "native_grammar_comp_pwAffine",
      leanDeclName := "OpenTheory.Grammar.Properties.isPiecewiseAffine_comp",
      contextId := "ctx_l3_contexts", template := .approxError, tier := "tier2-substantive",
      tags := ["grammar", "piecewise-affine", "composition", "shared-prop"] },
    { id := "native_grammar_add_pwAffine",
      leanDeclName := "OpenTheory.Grammar.Properties.isPiecewiseAffine_add",
      contextId := "ctx_l3_contexts", template := .approxError, tier := "tier2-substantive",
      tags := ["grammar", "piecewise-affine", "residual", "shared-prop"] },
    { id := "native_grammar_mlp_pwAffine",
      leanDeclName := "OpenTheory.Grammar.Properties.mlp_isPiecewiseAffine",
      contextId := "ctx_l3_contexts", template := .approxError, tier := "tier2-substantive",
      tags := ["grammar", "piecewise-affine", "mlp"] },
    { id := "native_grammar_deepReluMlpHead_pwAffine",
      leanDeclName := "OpenTheory.Grammar.Properties.deepReluMlpHead_isPiecewiseAffine",
      contextId := "ctx_l3_contexts", template := .approxError, tier := "tier2-substantive",
      tags := ["grammar", "piecewise-affine", "deep-mlp"] },
    { id := "native_grammar_residualMlp_pwAffine",
      leanDeclName := "OpenTheory.Grammar.Properties.residualMlp_isPiecewiseAffine",
      contextId := "ctx_l3_contexts", template := .approxError, tier := "tier2-substantive",
      tags := ["grammar", "piecewise-affine", "residual"] },
    { id := "native_grammar_comp_posHom",
      leanDeclName := "OpenTheory.Grammar.Properties.isPositivelyHomogeneous_comp",
      contextId := "ctx_l3_contexts", template := .approxError, tier := "tier2-substantive",
      tags := ["grammar", "homogeneous", "composition", "shared-prop"] },
    { id := "native_grammar_relu_posHom",
      leanDeclName := "OpenTheory.Grammar.Properties.reluSpec_isPositivelyHomogeneous",
      contextId := "ctx_l3_contexts", template := .approxError, tier := "tier2-substantive",
      tags := ["grammar", "homogeneous", "shared-prop"] },
    { id := "native_grammar_mlp_posHom",
      leanDeclName := "OpenTheory.Grammar.Properties.mlp_isPositivelyHomogeneous",
      contextId := "ctx_l3_contexts", template := .approxError, tier := "tier2-substantive",
      tags := ["grammar", "homogeneous", "mlp"] },
    -- Stability, Privacy, Calibration & Wave 1/2 composable intermediate theorems
    { id := "native_pureDP_implies_uniformLossStable",
      leanDeclName := "OpenTheory.Generative.CoupledStabilityAndRobustness.pureDP_implies_uniformLossStable",
      contextId := "ctx_coupled_stability_robustness", template := .genGap, tier := "tier2-substantive",
      tags := ["differential-privacy", "stability", "shared-prop"] },
    { id := "native_trained_learner_naive_tv_transfer",
      leanDeclName := "OpenTheory.Generative.CoupledStabilityAndRobustness.trained_learner_naive_tv_transfer",
      contextId := "ctx_coupled_stability_robustness", template := .bridgeNearTransfer, tier := "tier2-substantive",
      tags := ["stability", "near-transfer", "baseline"] },
    { id := "native_tvDist_det_dataLaw_le_taskDist",
      leanDeclName := "OpenTheory.Generative.CoupledStabilityAndRobustness.tvDist_deterministic_dataLaw_le_taskDist",
      contextId := "ctx_coupled_stability_robustness", template := .bridgeNearTransfer, tier := "tier2-substantive",
      tags := ["stability", "task-dist", "tv"] },
    { id := "native_softmaxCE_controls_margin",
      leanDeclName := "OpenTheory.Generative.CoupledStabilityAndRobustness.softmaxCE_controls_zeroOne_margin",
      contextId := "ctx_coupled_stability_robustness", template := .riskUpper, tier := "tier2-substantive",
      tags := ["calibration", "softmax-ce"] },
    { id := "native_zeroOne_le_softmaxCE_div_log2",
      leanDeclName := "OpenTheory.Generative.CoupledStabilityAndRobustness.zeroOne_le_softmaxCE_div_log2",
      contextId := "ctx_coupled_stability_robustness", template := .riskUpper, tier := "tier2-substantive",
      tags := ["calibration", "softmax-ce"] },
    { id := "native_adv_certified_robust_task1",
      leanDeclName := "OpenTheory.Generative.CoupledStabilityAndRobustness.fourier_circuit_certified_robust_radius_task1",
      contextId := "ctx_coupled_stability_robustness", template := .riskUpper, tier := "tier2-substantive",
      tags := ["adversarial", "robustness", "task1"] },
    { id := "native_folded_not_dvd_of_prime_lt",
      leanDeclName := "OpenTheory.Assumptions.Instances.FoldedModularAddition.not_dvd_of_prime_lt",
      contextId := "ctx_folded_modadd", template := .identifiable, tier := "tier2-substantive",
      tags := ["task2", "prime", "shared-prop"] },
    { id := "native_sota_moe_valid_top1",
      leanDeclName := "OpenTheory.Generative.ModArithSOTAArchs.tokenRoutedMoE_valid_top1",
      contextId := "ctx_sota_architectures", template := .approxError, tier := "tier2-substantive",
      tags := ["sota", "sparse-moe", "shared-prop"] },
    { id := "native_sota_softmaxAttn_weights_prob",
      leanDeclName := "OpenTheory.Generative.ModArithSOTAArchs.softmaxAttn_weights_prob",
      contextId := "ctx_sota_architectures", template := .approxError, tier := "tier2-substantive",
      tags := ["sota", "softmax-transformer"] },
    { id := "native_sota_scaledResNet_all_active",
      leanDeclName := "OpenTheory.Generative.ModArithSOTAArchs.scaledResNet_all_layers_active",
      contextId := "ctx_sota_architectures", template := .approxError, tier := "tier2-substantive",
      tags := ["sota", "scaled-resnet"] },
    { id := "native_sota_scaledResNet_depth_lip",
      leanDeclName := "OpenTheory.Generative.ModArithSOTAArchs.scaledResNet_depth_independent_lipschitz",
      contextId := "ctx_sota_architectures", template := .approxError, tier := "tier2-substantive",
      tags := ["sota", "scaled-resnet", "lipschitz"] },
    { id := "native_sota_circularConv_shift_equiv",
      leanDeclName := "OpenTheory.Generative.ModArithSOTAArchs.circularConvNet_shift_equivariant",
      contextId := "ctx_sota_architectures", template := .approxError, tier := "tier2-substantive",
      tags := ["sota", "circular-conv"] },
    { id := "native_sota_cayleyGNN_perm_symm",
      leanDeclName := "OpenTheory.Generative.ModArithSOTAArchs.cayleyGNN_permutation_symmetric",
      contextId := "ctx_sota_architectures", template := .approxError, tier := "tier2-substantive",
      tags := ["sota", "cayley-gnn"] },
    { id := "native_scaling_supercritical_tendsto_zero",
      leanDeclName := "OpenTheory.Generative.ExpandedAssumptionsTheory.task1_scaling_law_supercritical_tendsto_zero",
      contextId := "ctx_expanded_assumptions", template := .riskUpper, tier := "tier2-substantive",
      tags := ["scaling-law", "supercritical"] },
    { id := "native_scaling_subcritical_lower_bound",
      leanDeclName := "OpenTheory.Generative.ExpandedAssumptionsTheory.task1_scaling_law_subcritical_lower_bound",
      contextId := "ctx_expanded_assumptions", template := .minimaxLower, tier := "tier2-substantive",
      tags := ["scaling-law", "subcritical"] },
    { id := "native_blockMixing_task1_exact_recovery",
      leanDeclName := "OpenTheory.Generative.ExpandedAssumptionsTheory.task1_blockMixing_exact_recovery_bound",
      contextId := "ctx_expanded_assumptions", template := .genGap, tier := "tier2-substantive",
      tags := ["non-iid", "block-mixing", "exact-recovery"] },
    { id := "native_transfer_adaptContext_zero_risk",
      leanDeclName := "OpenTheory.Generative.ExpandedAssumptionsTheory.transfer_adaptContext_zero_risk",
      contextId := "ctx_expanded_assumptions", template := .riskUpper, tier := "tier2-substantive",
      tags := ["transfer", "adapt-context"] },
    -- Systematic Bridge LocalToGlobal -> locate -> Near & White-Box family
    { id := "native_bridge_locate",
      leanDeclName := "OpenTheory.Bridge.locate",
      contextId := "ctx_setting_bridge_near", template := .bridgeTestable, tier := "tier2-substantive",
      tags := ["bridge", "tester", "shared-prop"] },
    { id := "native_bridge_locate_near",
      leanDeclName := "OpenTheory.Bridge.locate_near",
      contextId := "ctx_setting_bridge_near", template := .bridgeTestable, tier := "tier2-substantive",
      tags := ["bridge", "tester", "near", "shared-prop"] },
    { id := "native_bridge_linearity_localToGlobal",
      leanDeclName := "OpenTheory.Bridge.linearity_localToGlobal",
      contextId := "ctx_setting_bridge_near", template := .bridgeTestable, tier := "tier2-substantive",
      tags := ["bridge", "linearity", "local-to-global", "shared-prop"] },
    { id := "native_bridge_locate_linearity",
      leanDeclName := "OpenTheory.Bridge.locate_linearity",
      contextId := "ctx_setting_bridge_near", template := .bridgeTestable, tier := "tier2-substantive",
      tags := ["bridge", "linearity", "tester"] },
    { id := "native_bridge_zmod_localToGlobal",
      leanDeclName := "OpenTheory.Bridge.localToGlobal_zmod_of_lt",
      contextId := "ctx_setting_bridge_near", template := .bridgeTestable, tier := "tier2-substantive",
      tags := ["bridge", "additivity", "local-to-global"] },
    { id := "native_bridge_locate_zmod",
      leanDeclName := "OpenTheory.Bridge.locate_zmod",
      contextId := "ctx_setting_bridge_near", template := .bridgeTestable, tier := "tier2-substantive",
      tags := ["bridge", "additivity", "tester"] },
    { id := "native_bridge_junta_localToGlobal",
      leanDeclName := "OpenTheory.Bridge.junta_localToGlobal",
      contextId := "ctx_setting_bridge_near", template := .bridgeTestable, tier := "tier2-substantive",
      tags := ["bridge", "junta", "local-to-global", "shared-prop"] },
    { id := "native_bridge_locate_junta",
      leanDeclName := "OpenTheory.Bridge.locate_junta",
      contextId := "ctx_setting_bridge_near", template := .bridgeTestable, tier := "tier2-substantive",
      tags := ["bridge", "junta", "tester"] },
    { id := "native_bridge_invariance_localToGlobal",
      leanDeclName := "OpenTheory.Bridge.Invariance.invariance_localToGlobal",
      contextId := "ctx_setting_bridge_near", template := .bridgeTestable, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Bridge.Generative.BridgePropagation.witness_bridgeProp_shift_invariance",
      tags := ["bridge", "invariance", "local-to-global", "shared-prop"] },
    { id := "native_bridge_locate_invariance",
      leanDeclName := "OpenTheory.Bridge.Invariance.locate_invariance",
      contextId := "ctx_setting_bridge_near", template := .bridgeTestable, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Bridge.Generative.BridgePropagation.witness_bridgeProp_shift_invariance",
      tags := ["bridge", "invariance", "tester"] },
    { id := "native_bridge_symmetry_localToGlobal",
      leanDeclName := "OpenTheory.Bridge.symmetry_localToGlobal",
      contextId := "ctx_setting_bridge_near", template := .bridgeTestable, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Bridge.Generative.BridgePropagation.witness_bridgeProp_shift_invariance",
      tags := ["bridge", "symmetry", "local-to-global", "shared-prop"] },
    { id := "native_bridge_locate_symmetry",
      leanDeclName := "OpenTheory.Bridge.locate_symmetry",
      contextId := "ctx_setting_bridge_near", template := .bridgeTestable, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Bridge.Generative.BridgePropagation.witness_bridgeProp_shift_invariance",
      tags := ["bridge", "symmetry", "tester"] },
    { id := "native_bridge_lipschitz_localToGlobal",
      leanDeclName := "OpenTheory.Bridge.Lipschitz.lipschitz_localToGlobal",
      contextId := "ctx_setting_bridge_near", template := .bridgeTestable, tier := "tier2-substantive",
      tags := ["bridge", "lipschitz", "local-to-global", "shared-prop"] },
    { id := "native_relabel_localToGlobal_prime",
      leanDeclName := "OpenTheory.Bridge.Generative.GroupLawTester.relabelGroupCheck_localToGlobal_prime",
      contextId := "ctx_setting_bridge_near", template := .bridgeTestable, tier := "tier2-substantive",
      tags := ["bridge", "group-law", "local-to-global", "shared-prop"] },
    { id := "native_relabel_comm_localToGlobal_half",
      leanDeclName := "OpenTheory.Bridge.Generative.GroupLawTester.commCheck_localToGlobal_half",
      contextId := "ctx_setting_bridge_near", template := .bridgeTestable, tier := "tier2-substantive",
      tags := ["bridge", "commutativity", "local-to-global", "shared-prop"] },
    { id := "native_folded_localToGlobal",
      leanDeclName := "OpenTheory.Bridge.Generative.FoldedModTester.foldedModTester_localToGlobal",
      contextId := "ctx_setting_bridge_near", template := .bridgeTestable, tier := "tier2-substantive",
      tags := ["bridge", "task2", "local-to-global", "shared-prop"] },
    { id := "native_folded_comm_localToGlobal_half",
      leanDeclName := "OpenTheory.Bridge.Generative.FoldedModTester.foldedCommCheck_localToGlobal_half",
      contextId := "ctx_setting_bridge_near", template := .bridgeTestable, tier := "tier2-substantive",
      tags := ["bridge", "task2", "commutativity", "local-to-global", "shared-prop"] },
    { id := "native_bridge_arch_depth_width_whitebox",
      leanDeclName := "OpenTheory.Bridge.Generative.bridge_arch_depth_width_whitebox_checkable",
      contextId := "ctx_setting_bridge_near", template := .bridgeTestable, tier := "tier2-substantive",
      tags := ["bridge", "white-box", "architecture"] },
    { id := "native_bridge_bounded01_finite_whitebox",
      leanDeclName := "OpenTheory.Bridge.Generative.bridge_bounded01_finite_whitebox_checkable",
      contextId := "ctx_setting_bridge_near", template := .bridgeTestable, tier := "tier2-substantive",
      tags := ["bridge", "white-box", "objective"] },
    { id := "native_bridge_coupled_conjunction",
      leanDeclName := "OpenTheory.Bridge.Generative.bridge_coupled_conjunction_bound",
      contextId := "ctx_setting_bridge_near", template := .bridgeNearTransfer, tier := "tier2-substantive",
      tags := ["bridge", "coupled", "conjunction"] },
    { id := "native_bridge_near_lattice_inheritance",
      leanDeclName := "OpenTheory.Bridge.Generative.bridge_near_lattice_inheritance",
      contextId := "ctx_setting_bridge_near", template := .bridgeNearTransfer, tier := "tier2-substantive",
      tags := ["bridge", "near", "inheritance"] },
    -- Pre-existing Deep Learning Core: FeatureStep, DeepResidualScaling, Attention, Ridge, CNN, JointPL, SpectralBias, Expressivity, PACBayes, Rademacher, Plateau
    { id := "native_featureStep_inputEnergy_nonneg",
      leanDeclName := "OpenTheory.FeatureStep.inputEnergy_nonneg",
      contextId := "ctx_training_dynamics", template := .optError, tier := "tier2-substantive",
      tags := ["feature-step", "mup", "shared-prop"] },
    { id := "native_featureStep_ntk_le",
      leanDeclName := "OpenTheory.FeatureStep.ntk_preactivation_step_le",
      contextId := "ctx_training_dynamics", template := .optError, tier := "tier2-substantive",
      tags := ["feature-step", "ntk"] },
    { id := "native_featureStep_mup_le",
      leanDeclName := "OpenTheory.FeatureStep.mup_preactivation_step_le",
      contextId := "ctx_training_dynamics", template := .optError, tier := "tier2-substantive",
      tags := ["feature-step", "mup"] },
    { id := "native_featureStep_fl_le",
      leanDeclName := "OpenTheory.FeatureStep.feature_learning_preactivation_step_le",
      contextId := "ctx_training_dynamics", template := .optError, tier := "tier2-substantive",
      tags := ["feature-step", "feature-learning"] },
    { id := "native_featureStep_fl_ge",
      leanDeclName := "OpenTheory.FeatureStep.feature_learning_preactivation_step_ge",
      contextId := "ctx_training_dynamics", template := .optError, tier := "tier2-substantive",
      tags := ["feature-step", "feature-learning"] },
    { id := "native_deepResidual_l2Norm_le",
      leanDeclName := "OpenTheory.DeepResidualScaling.deepResidual_l2Norm_le",
      contextId := "ctx_training_dynamics", template := .approxError, tier := "tier2-substantive",
      tags := ["residual", "depth-scaling"] },
    { id := "native_deepResidual_depth_indep_exp",
      leanDeclName := "OpenTheory.DeepResidualScaling.deepResidualChain_depth_independent_exp_bound",
      contextId := "ctx_training_dynamics", template := .approxError, tier := "tier2-substantive",
      tags := ["residual", "depth-scaling", "lipschitz"] },
    { id := "native_deepResidual_norm_window",
      leanDeclName := "OpenTheory.DeepResidualScaling.deepResidual_norm_window",
      contextId := "ctx_training_dynamics", template := .approxError, tier := "tier2-substantive",
      tags := ["residual", "depth-scaling"] },
    { id := "native_attn_logit_margin_focused",
      leanDeclName := "OpenTheory.AttentionLogitStability.logit_margin_implies_focused",
      contextId := "ctx_training_dynamics", template := .approxError, tier := "tier2-substantive",
      tags := ["attention", "softmax", "shared-prop"] },
    { id := "native_attn_logit_margin_stability",
      leanDeclName := "OpenTheory.AttentionLogitStability.logit_margin_output_stability",
      contextId := "ctx_training_dynamics", template := .approxError, tier := "tier2-substantive",
      tags := ["attention", "softmax", "stability"] },
    { id := "native_attn_ablation_mse",
      leanDeclName := "OpenTheory.AttentionAblation.ablation_population_mse_le",
      contextId := "ctx_training_dynamics", template := .riskUpper, tier := "tier2-substantive",
      tags := ["attention", "ablation", "bridge"] },
    { id := "native_attn_single_head_ablation_mse",
      leanDeclName := "OpenTheory.AttentionAblation.single_head_ablation_population_mse_le",
      contextId := "ctx_training_dynamics", template := .riskUpper, tier := "tier2-substantive",
      tags := ["attention", "ablation", "bridge"] },
    { id := "native_icl_logitMargin_trajectory",
      leanDeclName := "OpenTheory.InContextRetrieval.logitMargin_trajectory_ge",
      contextId := "ctx_training_dynamics", template := .optError, tier := "tier2-substantive",
      tags := ["icl", "attention", "dynamics"] },
    { id := "native_icl_bilinear_margin_growth",
      leanDeclName := "OpenTheory.InContextRetrieval.bilinearQueryStep_margin_growth",
      contextId := "ctx_training_dynamics", template := .optError, tier := "tier2-substantive",
      tags := ["icl", "attention", "dynamics"] },
    { id := "native_transformer_loss_lip_nonneg",
      leanDeclName := "OpenTheory.TransformerGeneralization.transformerLossLipConst_nonneg",
      contextId := "ctx_training_dynamics", template := .approxError, tier := "tier2-substantive",
      tags := ["transformer", "lipschitz", "shared-prop"] },
    { id := "native_transformer_approx_erm_excess",
      leanDeclName := "OpenTheory.TransformerGeneralization.transformer_approx_erm_excess_risk_tail",
      contextId := "ctx_training_dynamics", template := .riskUpper, tier := "tier2-substantive",
      tags := ["transformer", "erm", "generalization"] },
    { id := "native_transformer_icl_target_acc",
      leanDeclName := "OpenTheory.TransformerGeneralization.icl_end_to_end_target_accuracy",
      contextId := "ctx_training_dynamics", template := .riskUpper, tier := "tier2-substantive",
      tags := ["transformer", "icl", "risk"] },
    { id := "native_transformer_safety_tradeoff",
      leanDeclName := "OpenTheory.TransformerGeneralization.safety_intervention_tradeoff_bound",
      contextId := "ctx_training_dynamics", template := .riskUpper, tier := "tier2-substantive",
      tags := ["transformer", "safety", "ablation"] },
    { id := "native_trainedRidge_tail",
      leanDeclName := "OpenTheory.TrainedRidge.trained_ridge_tail",
      contextId := "ctx_training_dynamics", template := .genGap, tier := "tier2-substantive",
      tags := ["ridge", "generalization"] },
    { id := "native_ridgeRisk_fixed_design_mse",
      leanDeclName := "OpenTheory.RidgeRisk.fixed_design_mse",
      contextId := "ctx_training_dynamics", template := .riskUpper, tier := "tier2-substantive",
      tags := ["ridge", "mse"] },
    { id := "native_ridgeRisk_fixed_design_mse_rank",
      leanDeclName := "OpenTheory.RidgeRisk.fixed_design_mse_of_rank",
      contextId := "ctx_training_dynamics", template := .riskUpper, tier := "tier2-substantive",
      tags := ["ridge", "mse", "rank"] },
    { id := "native_cnn_shift_invariant",
      leanDeclName := "OpenTheory.ConvolutionalGeneralization.convForward_shift_invariant",
      contextId := "ctx_training_dynamics", template := .approxError, tier := "tier2-substantive",
      tags := ["cnn", "invariance"] },
    { id := "native_cnn_uniform_deviation_tail",
      leanDeclName := "OpenTheory.ConvolutionalGeneralization.conv_uniform_deviation_tail",
      contextId := "ctx_training_dynamics", template := .genGap, tier := "tier2-substantive",
      tags := ["cnn", "generalization"] },
    { id := "native_cnn_covering_lt_mlp",
      leanDeclName := "OpenTheory.ConvolutionalGeneralization.cnn_covering_strictly_smaller_than_mlp",
      contextId := "ctx_training_dynamics", template := .approxError, tier := "tier2-substantive",
      tags := ["cnn", "mlp", "separation"] },
    { id := "native_cnn_vs_mlp_sample_ratio",
      leanDeclName := "OpenTheory.ConvolutionalGeneralization.cnn_vs_mlp_sample_complexity_ratio",
      contextId := "ctx_training_dynamics", template := .genGap, tier := "tier2-substantive",
      tags := ["cnn", "mlp", "separation"] },
    { id := "native_jointPL_two_layer_pl",
      leanDeclName := "OpenTheory.JointPLConvergence.joint_two_layer_pl_inequality",
      contextId := "ctx_training_dynamics", template := .optError, tier := "tier2-substantive",
      tags := ["pl", "convergence", "two-layer"] },
    { id := "native_jointPL_global_geometric_conv",
      leanDeclName := "OpenTheory.JointPLConvergence.mlp_global_geometric_convergence_to_zero_loss",
      contextId := "ctx_training_dynamics", template := .optError, tier := "tier2-substantive",
      tags := ["pl", "convergence", "two-layer"] },
    { id := "native_jointPL_fl_strict_improvement",
      leanDeclName := "OpenTheory.JointPLConvergence.feature_learning_contraction_rate_strict_improvement",
      contextId := "ctx_training_dynamics", template := .optError, tier := "tier2-substantive",
      tags := ["pl", "feature-learning"] },
    { id := "native_spectralBias_mup_cont",
      leanDeclName := "OpenTheory.spectral_bias_mup_gap_alignment_cont",
      contextId := "ctx_training_dynamics", template := .optError, tier := "tier2-substantive",
      tags := ["spectral-bias", "mup"] },
    { id := "native_spectralBias_mup_disc",
      leanDeclName := "OpenTheory.spectral_bias_mup_gap_alignment_disc",
      contextId := "ctx_training_dynamics", template := .optError, tier := "tier2-substantive",
      tags := ["spectral-bias", "mup"] },
    { id := "native_expressivity_subspace_lift",
      leanDeclName := "OpenTheory.empiricalApproxError_subspaceLiftNet",
      contextId := "ctx_training_dynamics", template := .approxError, tier := "tier2-substantive",
      tags := ["expressivity", "two-layer"] },
    { id := "native_pacBayes_loss_integrable",
      leanDeclName := "OpenTheory.PACBayes.loss_integrable",
      contextId := "ctx_setting_iid", template := .genGap, tier := "tier2-substantive",
      tags := ["pac-bayes", "shared-prop"] },
    { id := "native_pacBayes_risk_mem",
      leanDeclName := "OpenTheory.PACBayes.risk_mem",
      contextId := "ctx_setting_iid", template := .riskUpper, tier := "tier2-substantive",
      tags := ["pac-bayes", "shared-prop"] },
    { id := "native_pacBayes_expect_le_kl",
      leanDeclName := "OpenTheory.PACBayes.expect_le_kl_add_log",
      contextId := "ctx_setting_iid", template := .genGap, tier := "tier2-substantive",
      tags := ["pac-bayes", "donsker-varadhan"] },
    { id := "native_rademacher_linear_avg_le",
      leanDeclName := "OpenTheory.linear_rademacher_avg_le",
      contextId := "ctx_setting_iid", template := .genGap, tier := "tier2-substantive",
      tags := ["rademacher", "linear"] },
    { id := "native_plateau_good_event",
      leanDeclName := "OpenTheory.Plateau.good_event",
      contextId := "ctx_singular_slt", template := .optError, tier := "tier2-substantive",
      tags := ["singular", "plateau"] },
    -- Formal Specification Claim Soundness Theorems (`specs/claims/*.md`)
    { id := "native_spec_heldOut_sound",
      leanDeclName := "OpenTheory.heldOut_sound",
      contextId := "ctx_setting_iid", template := .riskUpper, tier := "tier2-substantive",
      tags := ["specs", "heldout"] },
    { id := "native_spec_poolRate_sound",
      leanDeclName := "OpenTheory.poolRate_sound",
      contextId := "ctx_setting_iid", template := .riskUpper, tier := "tier2-substantive",
      tags := ["specs", "pool-rate", "design-based"] },
    { id := "native_spec_designSampling_rate_sound",
      leanDeclName := "OpenTheory.DesignSampling.rate_sound",
      contextId := "ctx_setting_iid", template := .genGap, tier := "tier2-substantive",
      tags := ["specs", "pool-rate", "design-based"] },
    { id := "native_spec_judgedRate_sound",
      leanDeclName := "OpenTheory.judgedRate_sound",
      contextId := "ctx_setting_iid", template := .riskUpper, tier := "tier2-substantive",
      tags := ["specs", "judged-rate", "design-based"] },
    { id := "native_spec_judgedRate_alarms_sound",
      leanDeclName := "OpenTheory.judgedRate_alarms_sound",
      contextId := "ctx_setting_iid", template := .riskUpper, tier := "tier2-substantive",
      tags := ["specs", "judged-rate", "design-based"] },
    { id := "native_spec_rateGap_gap_sound",
      leanDeclName := "OpenTheory.RateGap.gap_sound",
      contextId := "ctx_setting_iid", template := .riskUpper, tier := "tier2-substantive",
      tags := ["specs", "rate-gap", "design-based"] },
    { id := "native_spec_rateGap_ratio_sound",
      leanDeclName := "OpenTheory.RateGap.ratio_sound",
      contextId := "ctx_setting_iid", template := .riskUpper, tier := "tier2-substantive",
      tags := ["specs", "rate-ratio", "design-based"] },
    { id := "native_spec_onRegion_sound",
      leanDeclName := "OpenTheory.onRegion_sound",
      contextId := "ctx_l3_contexts", template := .approxError, tier := "tier2-substantive",
      tags := ["specs", "robust-region"] },
    { id := "native_spec_onRegion_certify_sound",
      leanDeclName := "OpenTheory.OnRegion.certify_sound",
      contextId := "ctx_l3_contexts", template := .approxError, tier := "tier2-substantive",
      tags := ["specs", "robust-region"] },
    { id := "native_spec_selected_code_cert",
      leanDeclName := "OpenTheory.QuantizedMLP.selected_code_certificate",
      contextId := "ctx_setting_iid", template := .genGap, tier := "tier2-substantive",
      tags := ["specs", "occam", "quantized-mlp"] },
    { id := "native_spec_mlp_pacBayes",
      leanDeclName := "OpenTheory.QuantizedMLP.mlp_pacBayes",
      contextId := "ctx_setting_iid", template := .genGap, tier := "tier2-substantive",
      tags := ["specs", "pac-bayes", "quantized-mlp"] },
    -- Core structural, topological/measurable, probabilistic, stability & modulus implications
    { id := "native_lipschitz_implies_continuous",
      leanDeclName := "OpenTheory.Specs.Generative.lipschitz_implies_continuous",
      contextId := "ctx_setting_wellposed", template := .approxError, tier := "tier2-substantive",
      tags := ["topology", "lipschitz", "continuous", "shared-prop"] },
    { id := "native_continuous_implies_measurable",
      leanDeclName := "OpenTheory.Specs.Generative.continuous_implies_measurable",
      contextId := "ctx_setting_wellposed", template := .approxError, tier := "tier2-substantive",
      tags := ["topology", "borel", "measurable", "shared-prop"] },
    { id := "native_measurable_implies_aemeasurable",
      leanDeclName := "OpenTheory.Specs.Generative.measurable_implies_aemeasurable",
      contextId := "ctx_setting_wellposed", template := .approxError, tier := "tier2-substantive",
      tags := ["measure", "measurable", "shared-prop"] },
    { id := "native_integrable_implies_aesm",
      leanDeclName := "OpenTheory.Specs.Generative.integrable_implies_aestronglyMeasurable",
      contextId := "ctx_setting_wellposed", template := .riskUpper, tier := "tier2-substantive",
      tags := ["measure", "integrable", "shared-prop"] },
    { id := "native_probMeasure_implies_finiteMeasure",
      leanDeclName := "OpenTheory.Specs.Generative.probMeasure_implies_finiteMeasure",
      contextId := "ctx_info_theory", template := .riskUpper, tier := "tier2-substantive",
      tags := ["probability", "measure", "shared-prop"] },
    { id := "native_setting_probPop_implies_finitePop",
      leanDeclName := "OpenTheory.Specs.Generative.setting_probPop_implies_finitePop",
      contextId := "ctx_setting_wellposed", template := .riskUpper, tier := "tier2-substantive",
      tags := ["setting", "population", "shared-prop"] },
    { id := "native_setting_probSampling_implies_finiteSampling",
      leanDeclName := "OpenTheory.Specs.Generative.setting_probSampling_implies_finiteSampling",
      contextId := "ctx_setting_wellposed", template := .riskUpper, tier := "tier2-substantive",
      tags := ["setting", "sampling", "shared-prop"] },
    { id := "native_uniformLossStable_mono",
      leanDeclName := "OpenTheory.Specs.Generative.uniformLossStable_mono",
      contextId := "ctx_coupled_stability_robustness", template := .genGap, tier := "tier2-substantive",
      tags := ["stability", "monotonicity", "shared-prop"] },
    { id := "native_localToGlobal_mono",
      leanDeclName := "OpenTheory.Specs.Generative.localToGlobal_mono",
      contextId := "ctx_setting_bridge_near", template := .bridgeTestable, tier := "tier2-substantive",
      tags := ["bridge", "local-to-global", "monotonicity", "shared-prop"] },
    { id := "native_junta_mono_of_subset",
      leanDeclName := "OpenTheory.Specs.Generative.junta_mono_of_subset",
      contextId := "ctx_setting_bridge_near", template := .identifiable, tier := "tier2-substantive",
      tags := ["task", "junta", "monotonicity", "shared-prop"] },
    { id := "native_pacBayes_isDist_of_nonneg_sum_one",
      leanDeclName := "OpenTheory.Specs.Generative.pacBayes_isDist_of_nonneg_sum_one",
      contextId := "ctx_setting_iid", template := .genGap, tier := "tier2-substantive",
      tags := ["pac-bayes", "shared-prop"] },
    { id := "native_prime_implies_ge2",
      leanDeclName := "OpenTheory.Specs.Generative.prime_implies_ge2",
      contextId := "ctx_relabelled_modadd", template := .identifiable, tier := "tier1-logical",
      tags := ["modulus", "prime", "shared-prop"] },
    { id := "native_ge17_implies_ge5",
      leanDeclName := "OpenTheory.Specs.Generative.ge17_implies_ge5",
      contextId := "ctx_relabelled_modadd", template := .identifiable, tier := "tier1-logical",
      tags := ["modulus", "order", "shared-prop"] },
    { id := "native_ge5_implies_ge2",
      leanDeclName := "OpenTheory.Specs.Generative.ge5_implies_ge2",
      contextId := "ctx_relabelled_modadd", template := .identifiable, tier := "tier1-logical",
      tags := ["modulus", "order", "shared-prop"] },
    { id := "native_ge2_implies_ge1",
      leanDeclName := "OpenTheory.Specs.Generative.ge2_implies_ge1",
      contextId := "ctx_relabelled_modadd", template := .identifiable, tier := "tier1-logical",
      tags := ["modulus", "order", "shared-prop"] },
    { id := "native_ge1_implies_pos",
      leanDeclName := "OpenTheory.Specs.Generative.ge1_implies_pos",
      contextId := "ctx_setting_wellposed", template := .identifiable, tier := "tier1-logical",
      tags := ["sample-size", "order", "shared-prop"] },
    { id := "native_pos_real_implies_nonneg",
      leanDeclName := "OpenTheory.Specs.Generative.pos_real_implies_nonneg",
      contextId := "ctx_setting_wellposed", template := .identifiable, tier := "tier1-logical",
      tags := ["real", "order", "shared-prop"] },
    { id := "native_folded_ge17_implies_ge5",
      leanDeclName := "OpenTheory.Specs.Generative.folded_ge17_implies_ge5",
      contextId := "ctx_folded_modadd", template := .identifiable, tier := "tier1-logical",
      tags := ["task2", "modulus", "order", "shared-prop"] },
    { id := "native_folded_ge5_implies_ge2",
      leanDeclName := "OpenTheory.Specs.Generative.folded_ge5_implies_ge2",
      contextId := "ctx_folded_modadd", template := .identifiable, tier := "tier1-logical",
      tags := ["task2", "modulus", "order", "shared-prop"] },
    -- Rung 2A: End-to-End Unknown-Feature Discovery on Sparse Staircase Parity (`SparseParityFeatureLearning`)
    { id := "native_r2_walshChar_eq_parity_target",
      leanDeclName := "OpenTheory.Generative.SparseParityFeatureLearning.walshChar_eq_parity_target",
      contextId := "ctx_feature_learning", template := .identifiable, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeSparseParityWitness",
      tags := ["rung2", "parity", "walsh-fourier"] },
    { id := "native_r2_walshChar_orthonormal",
      leanDeclName := "OpenTheory.Generative.SparseParityFeatureLearning.walshChar_orthonormal",
      contextId := "ctx_feature_learning", template := .identifiable, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeSparseParityWitness",
      tags := ["rung2", "parity", "walsh-fourier"] },
    { id := "native_r2_empLoss_hasDerivAt_W1",
      leanDeclName := "OpenTheory.Generative.SparseParityFeatureLearning.empLoss_hasDerivAt_W1",
      contextId := "ctx_feature_learning", template := .optError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeSparseParityWitness",
      tags := ["rung2", "feature-learning", "gradient"] },
    { id := "native_r2_empLoss_hasDerivAt_W2",
      leanDeclName := "OpenTheory.Generative.SparseParityFeatureLearning.empLoss_hasDerivAt_W2",
      contextId := "ctx_feature_learning", template := .optError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeSparseParityWitness",
      tags := ["rung2", "feature-learning", "gradient"] },
    { id := "native_r2_probeNet_preactivation_shift",
      leanDeclName := "OpenTheory.Generative.SparseParityFeatureLearning.probeNet_singleSample_preactivation_shift",
      contextId := "ctx_feature_learning", template := .optError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeSparseParityWitness",
      tags := ["rung2", "feature-learning", "mup"] },
    { id := "native_r2_trainedStaircaseNet_permute_equivariant",
      leanDeclName := "OpenTheory.Generative.SparseParityFeatureLearning.trainedStaircaseNet_permute_equivariant",
      contextId := "ctx_feature_learning", template := .identifiable, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeSparseParityWitness",
      tags := ["rung2", "feature-learning", "s-blind", "equivariance"] },
    { id := "native_r2_raw_oneStep_gd_support_sep",
      leanDeclName := "OpenTheory.Generative.SparseParityFeatureLearning.raw_oneStep_gd_support_separation",
      contextId := "ctx_feature_learning", template := .optError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeSparseParityWitness",
      tags := ["rung2", "feature-learning", "one-step-gd"] },
    { id := "native_r2_staircase_e2e_tail",
      leanDeclName := "OpenTheory.Generative.SparseParityFeatureLearning.staircase_end_to_end_feature_learning_tail",
      contextId := "ctx_feature_learning", template := .riskUpper, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeSparseParityWitness",
      tags := ["rung2", "feature-learning", "end-to-end"] },
    { id := "native_r2_staircase_sample_complexity",
      leanDeclName := "OpenTheory.Generative.SparseParityFeatureLearning.staircase_sample_complexity_generalization",
      contextId := "ctx_feature_learning", template := .riskUpper, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeSparseParityWitness",
      tags := ["rung2", "feature-learning", "generalization", "end-to-end"] },
    { id := "native_r2_mvPolynomial_lt_parity_lb",
      leanDeclName := "OpenTheory.Generative.SparseParityFeatureLearning.mvPolynomial_lt_parity_mse_lower_bound",
      contextId := "ctx_feature_learning", template := .minimaxLower, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeSparseParityWitness",
      tags := ["rung2", "parity", "lower-bound", "polynomial"] },
    { id := "native_r2_degree_lt_kernel_parity_lb",
      leanDeclName := "OpenTheory.Generative.SparseParityFeatureLearning.degree_lt_kernel_parity_mse_lower_bound",
      contextId := "ctx_feature_learning", template := .minimaxLower, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeSparseParityWitness",
      tags := ["rung2", "parity", "lower-bound", "kernel"] },
    { id := "native_r2_additive_staircase_lb",
      leanDeclName := "OpenTheory.Generative.SparseParityFeatureLearning.additive_model_staircase_mse_lower_bound",
      contextId := "ctx_feature_learning", template := .minimaxLower, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeSparseParityWitness",
      tags := ["rung2", "staircase", "lower-bound", "additive"] },
    { id := "native_r2_fixed_feature_parity_worst_lb",
      leanDeclName := "OpenTheory.Generative.SparseParityFeatureLearning.fixed_feature_parity_worstCase_mse_lower_bound",
      contextId := "ctx_feature_learning", template := .minimaxLower, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeSparseParityWitness",
      tags := ["rung2", "parity", "lower-bound", "lazy-ntk"] },
    { id := "native_r2_fixed_feature_staircase_worst_lb",
      leanDeclName := "OpenTheory.Generative.SparseParityFeatureLearning.fixed_feature_staircase_worstCase_mse_lower_bound",
      contextId := "ctx_feature_learning", template := .minimaxLower, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeSparseParityWitness",
      tags := ["rung2", "staircase", "lower-bound", "lazy-ntk"] },
    { id := "native_r2_csq_query_lb",
      leanDeclName := "OpenTheory.Generative.SparseParityFeatureLearning.csq_query_complexity_lower_bound",
      contextId := "ctx_feature_learning", template := .minimaxLower, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeSparseParityWitness",
      tags := ["rung2", "parity", "lower-bound", "csq"] },
    { id := "native_r2_witness_d32_k3_separation",
      leanDeclName := "OpenTheory.Generative.SparseParityFeatureLearning.witness_d32_k3_feature_learning_vs_lazy_separation",
      contextId := "ctx_feature_learning", template := .riskUpper, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeSparseParityWitness",
      tags := ["rung2", "feature-learning", "witness", "separation"] },
    -- Rung 5B: Generative Modeling (ELBO / Diffusion / W_1) & Group-DRO (`GenerativeModelingTheory`)
    { id := "native_r5_genLatent_kl_le_joint",
      leanDeclName := "OpenTheory.Generative.GenerativeModelingTheory.genLatent_kl_le_joint_kl",
      contextId := "ctx_generative_dro", template := .riskUpper, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.GenerativeModelingTheory.witness_genLatent_elbo_pinsker_zmod2",
      tags := ["rung5", "generative", "kl-dpi"] },
    { id := "native_r5_genLatent_joint_kl_decomp",
      leanDeclName := "OpenTheory.Generative.GenerativeModelingTheory.genLatent_joint_kl_eq_marginal_add_posterior_kl",
      contextId := "ctx_generative_dro", template := .identifiable, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.GenerativeModelingTheory.witness_genLatent_elbo_pinsker_zmod2",
      tags := ["rung5", "generative", "chain-rule"] },
    { id := "native_r5_elbo_exact_decomposition",
      leanDeclName := "OpenTheory.Generative.GenerativeModelingTheory.elbo_exact_decomposition",
      contextId := "ctx_generative_dro", template := .riskUpper, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.GenerativeModelingTheory.witness_genLatent_elbo_pinsker_zmod2",
      tags := ["rung5", "generative", "elbo"] },
    { id := "native_r5_genMeas_tv_and_expect",
      leanDeclName := "OpenTheory.Generative.GenerativeModelingTheory.genMeas_tv_and_expectation_bound",
      contextId := "ctx_generative_dro", template := .riskUpper, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.GenerativeModelingTheory.witness_genLatent_elbo_pinsker_zmod2",
      tags := ["rung5", "generative", "pinsker"] },
    { id := "native_r5_genLatent_tv_and_expect",
      leanDeclName := "OpenTheory.Generative.GenerativeModelingTheory.genLatent_tv_and_expectation_bound",
      contextId := "ctx_generative_dro", template := .riskUpper, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.GenerativeModelingTheory.witness_genLatent_elbo_pinsker_zmod2",
      tags := ["rung5", "generative", "elbo", "pinsker"] },
    { id := "native_r5_w1_pushforward_lip",
      leanDeclName := "OpenTheory.Generative.GenerativeModelingTheory.wasserstein1_pushforward_lipschitz_le",
      contextId := "ctx_generative_dro", template := .approxError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.GenerativeModelingTheory.witness_metric_reverseChain_diffusion_zmod2",
      tags := ["rung5", "generative", "wasserstein"] },
    { id := "native_r5_w1_decoder_and_prior",
      leanDeclName := "OpenTheory.Generative.GenerativeModelingTheory.wasserstein1_decoder_error_and_prior_shift",
      contextId := "ctx_generative_dro", template := .riskUpper, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.GenerativeModelingTheory.witness_metric_reverseChain_diffusion_zmod2",
      tags := ["rung5", "generative", "wasserstein"] },
    { id := "native_r5_genMetric_lipschitz_eval",
      leanDeclName := "OpenTheory.Generative.GenerativeModelingTheory.genMetric_lipschitz_eval_transfer",
      contextId := "ctx_generative_dro", template := .riskUpper, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.GenerativeModelingTheory.witness_metric_reverseChain_diffusion_zmod2",
      tags := ["rung5", "generative", "wasserstein"] },
    { id := "native_r5_reverseChain_kl_sum",
      leanDeclName := "OpenTheory.Generative.GenerativeModelingTheory.reverseChain_klDiv_le_sum",
      contextId := "ctx_generative_dro", template := .riskUpper, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.GenerativeModelingTheory.witness_metric_reverseChain_diffusion_zmod2",
      tags := ["rung5", "diffusion", "kl-telescoping"] },
    { id := "native_r5_reverseChain_tv_sqrt_sum",
      leanDeclName := "OpenTheory.Generative.GenerativeModelingTheory.reverseChain_tvDist_le_sqrt_sum",
      contextId := "ctx_generative_dro", template := .riskUpper, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.GenerativeModelingTheory.witness_metric_reverseChain_diffusion_zmod2",
      tags := ["rung5", "diffusion", "pinsker"] },
    { id := "native_r5_genDiff_scoreError_tv",
      leanDeclName := "OpenTheory.Generative.GenerativeModelingTheory.genDiff_scoreError_tv_and_expectation_bound",
      contextId := "ctx_generative_dro", template := .riskUpper, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.GenerativeModelingTheory.witness_metric_reverseChain_diffusion_zmod2",
      tags := ["rung5", "diffusion", "score-error"] },
    { id := "native_r5_genMetric_kl_to_w1",
      leanDeclName := "OpenTheory.Generative.GenerativeModelingTheory.genMetric_kl_to_wasserstein1_bound",
      contextId := "ctx_generative_dro", template := .riskUpper, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.GenerativeModelingTheory.witness_metric_reverseChain_diffusion_zmod2",
      tags := ["rung5", "generative", "wasserstein", "kl"] },
    { id := "native_r5_multiDist_mixture_duality",
      leanDeclName := "OpenTheory.Generative.GenerativeModelingTheory.multiDist_mixture_duality_real",
      contextId := "ctx_generative_dro", template := .identifiable, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.GenerativeModelingTheory.witness_multiDist_factorK_sharp_fin2",
      tags := ["rung5", "group-dro", "duality"] },
    { id := "native_r5_multiDist_worst_le_card_avg",
      leanDeclName := "OpenTheory.Generative.GenerativeModelingTheory.multiDist_worstGroup_le_card_mul_avg",
      contextId := "ctx_generative_dro", template := .riskUpper, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.GenerativeModelingTheory.witness_multiDist_factorK_sharp_fin2",
      tags := ["rung5", "group-dro", "worst-group"] },
    { id := "native_r5_multiDist_erm_vs_dro_sep",
      leanDeclName := "OpenTheory.Generative.GenerativeModelingTheory.multiDist_erm_vs_dro_factorK_separation",
      contextId := "ctx_generative_dro", template := .minimaxLower, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.GenerativeModelingTheory.witness_multiDist_factorK_sharp_fin2",
      tags := ["rung5", "group-dro", "separation"] },
    { id := "native_r5_multiDist_worstGroup_unifDev",
      leanDeclName := "OpenTheory.Generative.GenerativeModelingTheory.multiDist_worstGroup_uniformDeviation_le",
      contextId := "ctx_generative_dro", template := .genGap, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.GenerativeModelingTheory.witness_multiDist_groupDRO_pac_fin2",
      tags := ["rung5", "group-dro", "concentration"] },
    { id := "native_r5_multiDist_worstGroup_pac",
      leanDeclName := "OpenTheory.Generative.GenerativeModelingTheory.multiDist_worstGroup_pac_bound",
      contextId := "ctx_generative_dro", template := .genGap, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.GenerativeModelingTheory.witness_multiDist_groupDRO_pac_fin2",
      tags := ["rung5", "group-dro", "pac"] },
    -- Rung 5A: Empirical Bridge End-to-End Certification (`EmpiricalBridgeCert`)
    { id := "native_r5_finite_mcdiarmid_tail",
      leanDeclName := "OpenTheory.Bridge.Generative.EmpiricalBridgeCert.finite_mcdiarmid_upper_tail",
      contextId := "ctx_setting_bridge_near", template := .genGap, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeEmpiricalBridgeMod17Witness",
      tags := ["rung5", "bridge", "mcdiarmid"] },
    { id := "native_r5_uniformLossStable_risk_conc",
      leanDeclName := "OpenTheory.Bridge.Generative.EmpiricalBridgeCert.uniformLossStable_risk_concentration",
      contextId := "ctx_setting_bridge_near", template := .genGap, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeEmpiricalBridgeMod17Witness",
      tags := ["rung5", "bridge", "stability", "concentration"] },
    { id := "native_r5_ridge_stability_risk_conc",
      leanDeclName := "OpenTheory.Bridge.Generative.EmpiricalBridgeCert.ridge_stability_risk_concentration",
      contextId := "ctx_setting_bridge_near", template := .genGap, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeEmpiricalBridgeMod17Witness",
      tags := ["rung5", "bridge", "ridge", "concentration"] },
    { id := "native_r5_empirical_bridge_expected_risk",
      leanDeclName := "OpenTheory.Bridge.Generative.EmpiricalBridgeCert.empirical_bridge_expected_risk_guarantee",
      contextId := "ctx_setting_bridge_near", template := .bridgeNearTransfer, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeEmpiricalBridgeMod17Witness",
      tags := ["rung5", "bridge", "empirical", "near-transfer"] },
    { id := "native_r5_empirical_bridge_coupled_union",
      leanDeclName := "OpenTheory.Bridge.Generative.EmpiricalBridgeCert.empirical_bridge_coupled_union_bound",
      contextId := "ctx_setting_bridge_near", template := .bridgeNearTransfer, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeEmpiricalBridgeMod17Witness",
      tags := ["rung5", "bridge", "coupled"] },
    { id := "native_r5_empirical_bridge_e2e_guarantee",
      leanDeclName := "OpenTheory.Bridge.Generative.EmpiricalBridgeCert.empirical_bridge_end_to_end_guarantee",
      contextId := "ctx_setting_bridge_near", template := .bridgeNearTransfer, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeEmpiricalBridgeMod17Witness",
      tags := ["rung5", "bridge", "empirical", "end-to-end"] },
    { id := "native_r5_ridge_vs_naive_tv_sep",
      leanDeclName := "OpenTheory.Bridge.Generative.EmpiricalBridgeCert.ridge_vs_naive_tv_strict_separation",
      contextId := "ctx_setting_bridge_near", template := .minimaxLower, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeEmpiricalBridgeMod17Witness",
      tags := ["rung5", "bridge", "tightness", "separation"] },
    { id := "native_r5_ridge_vs_naive_tv_ratio",
      leanDeclName := "OpenTheory.Bridge.Generative.EmpiricalBridgeCert.ridge_vs_naive_tv_ratio_tendsto_atTop",
      contextId := "ctx_setting_bridge_near", template := .minimaxLower, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeEmpiricalBridgeMod17Witness",
      tags := ["rung5", "bridge", "tightness", "asymptotic"] },
    { id := "native_r5_perturbedModAdd17_e2e_cert",
      leanDeclName := "OpenTheory.Bridge.Generative.EmpiricalBridgeCert.perturbedModAdd17_end_to_end_cert",
      contextId := "ctx_setting_bridge_near", template := .bridgeNearTransfer, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeEmpiricalBridgeMod17Witness",
      tags := ["rung5", "bridge", "mod17", "end-to-end"] },
    { id := "native_r5_perturbedModAdd17_comm_cert",
      leanDeclName := "OpenTheory.Bridge.Generative.EmpiricalBridgeCert.perturbedModAdd17_comm_sharp_end_to_end_cert",
      contextId := "ctx_setting_bridge_near", template := .bridgeNearTransfer, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeEmpiricalBridgeMod17Witness",
      tags := ["rung5", "bridge", "mod17", "commutativity"] },
    { id := "native_r5_empirical_dataset_ipm_transfer",
      leanDeclName := "OpenTheory.Bridge.Generative.EmpiricalBridgeCert.empirical_dataset_ipm_soundness_and_transfer",
      contextId := "ctx_setting_bridge_near", template := .bridgeTestable, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeEmpiricalBridgeDigitsWitness",
      tags := ["rung5", "bridge", "ipm", "real-data"] },
    { id := "native_r5_coupled_heldout_ipm_transfer",
      leanDeclName := "OpenTheory.Bridge.Generative.EmpiricalBridgeCert.coupled_heldout_binomial_and_ipm_transfer",
      contextId := "ctx_setting_bridge_near", template := .bridgeNearTransfer, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeEmpiricalBridgeDigitsWitness",
      tags := ["rung5", "bridge", "heldout", "ipm"] },
    { id := "native_r5_empirical_dataset_untestable",
      leanDeclName := "OpenTheory.Bridge.Generative.EmpiricalBridgeCert.empirical_dataset_iid_vs_mixture_untestable",
      contextId := "ctx_setting_bridge_near", template := .bridgeUntestable, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeEmpiricalBridgeDigitsWitness",
      tags := ["rung5", "bridge", "untestable"] },
    { id := "native_r5_digits8x8_bridge_cert",
      leanDeclName := "OpenTheory.Bridge.Generative.EmpiricalBridgeCert.digits8x8_bridge_cert_nonvacuous",
      contextId := "ctx_setting_bridge_near", template := .bridgeNearTransfer, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeEmpiricalBridgeDigitsWitness",
      tags := ["rung5", "bridge", "digits-8x8", "real-data"] },
    -- Rung 2B: Continuous-Space w*-Blind μP Feature Learning vs NTK / Fixed-Rank Lower Bounds (`ContinuousFeatureLearning`)
    { id := "native_r2_cont_batchLoss_hasDerivAt",
      leanDeclName := "OpenTheory.Generative.ContinuousFeatureLearning.batchLoss_hasDerivAt_entry",
      contextId := "ctx_feature_learning", template := .optError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeContinuousFLWitness",
      tags := ["rung2", "continuous", "feature-learning", "gradient"] },
    { id := "native_r2_cont_blind_mup_step_exact",
      leanDeclName := "OpenTheory.Generative.ContinuousFeatureLearning.blind_mup_batch_step_weight_exact",
      contextId := "ctx_feature_learning", template := .optError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeContinuousFLWitness",
      tags := ["rung2", "continuous", "mup", "w-blind"] },
    { id := "native_r2_cont_mup_vs_standard_preact",
      leanDeclName := "OpenTheory.Generative.ContinuousFeatureLearning.blind_mup_batch_preactivation_vs_standard",
      contextId := "ctx_feature_learning", template := .optError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeContinuousFLWitness",
      tags := ["rung2", "continuous", "mup", "scaling"] },
    { id := "native_r2_cont_batch_ntk_preact_le",
      leanDeclName := "OpenTheory.Generative.ContinuousFeatureLearning.batch_ntk_preactivation_step_le",
      contextId := "ctx_feature_learning", template := .optError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeContinuousFLWitness",
      tags := ["rung2", "continuous", "ntk", "lazy"] },
    { id := "native_r2_cont_batch_ntk_tendsto_zero",
      leanDeclName := "OpenTheory.Generative.ContinuousFeatureLearning.batch_ntk_preactivation_bound_tendsto_zero",
      contextId := "ctx_feature_learning", template := .optError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeContinuousFLWitness",
      tags := ["rung2", "continuous", "ntk", "asymptotic"] },
    { id := "native_r2_cont_empCrossCov_l2_err",
      leanDeclName := "OpenTheory.Generative.ContinuousFeatureLearning.empCrossCov_expected_l2_error_le",
      contextId := "ctx_feature_learning", template := .genGap, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeContinuousFLWitness",
      tags := ["rung2", "continuous", "concentration"] },
    { id := "native_r2_cont_empCrossCov_tail",
      leanDeclName := "OpenTheory.Generative.ContinuousFeatureLearning.empCrossCov_vector_concentration_tail",
      contextId := "ctx_feature_learning", template := .genGap, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeContinuousFLWitness",
      tags := ["rung2", "continuous", "concentration"] },
    { id := "native_r2_cont_mup_alignment_prob",
      leanDeclName := "OpenTheory.Generative.ContinuousFeatureLearning.mup_one_step_continuous_alignment_prob",
      contextId := "ctx_feature_learning", template := .riskUpper, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeContinuousFLWitness",
      tags := ["rung2", "continuous", "mup", "alignment", "end-to-end"] },
    { id := "native_r2_cont_lipschitz_link_mse",
      leanDeclName := "OpenTheory.Generative.ContinuousFeatureLearning.learned_direction_lipschitz_link_excess_mse",
      contextId := "ctx_feature_learning", template := .riskUpper, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeContinuousFLWitness",
      tags := ["rung2", "continuous", "single-index", "mse"] },
    { id := "native_r2_cont_quadratic_link_mse",
      leanDeclName := "OpenTheory.Generative.ContinuousFeatureLearning.learned_direction_quadratic_link_excess_mse",
      contextId := "ctx_feature_learning", template := .riskUpper, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeContinuousFLWitness",
      tags := ["rung2", "continuous", "single-index", "quadratic"] },
    { id := "native_r2_cont_twoStage_ridge_tail",
      leanDeclName := "OpenTheory.Generative.ContinuousFeatureLearning.two_stage_learned_feature_trained_ridge_tail",
      contextId := "ctx_feature_learning", template := .riskUpper, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeContinuousFLWitness",
      tags := ["rung2", "continuous", "trained-ridge", "end-to-end"] },
    { id := "native_r2_cont_fl_advantage_bridge",
      leanDeclName := "OpenTheory.Generative.ContinuousFeatureLearning.continuous_feature_learning_advantage_bridge",
      contextId := "ctx_feature_learning", template := .riskUpper, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeContinuousFLWitness",
      tags := ["rung2", "continuous", "feature-learning-advantage"] },
    { id := "native_r2_cont_linear_fails_quad",
      leanDeclName := "OpenTheory.Generative.ContinuousFeatureLearning.linear_predictor_fails_quadratic_single_index",
      contextId := "ctx_feature_learning", template := .minimaxLower, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeContinuousFLWitness",
      tags := ["rung2", "continuous", "lower-bound", "linear"] },
    { id := "native_r2_cont_fixed_rank_subspace_lb",
      leanDeclName := "OpenTheory.Generative.ContinuousFeatureLearning.fixed_rank_subspace_worst_case_lower_bound",
      contextId := "ctx_feature_learning", template := .minimaxLower, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeContinuousFLWitness",
      tags := ["rung2", "continuous", "lower-bound", "lazy-ntk"] },
    { id := "native_r2_cont_plateau_e2e_bridge",
      leanDeclName := "OpenTheory.Generative.ContinuousFeatureLearning.rankOne_single_index_plateau_end_to_end",
      contextId := "ctx_singular_slt", template := .optError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeContinuousFLWitness",
      tags := ["rung2", "continuous", "plateau", "singular"] },
    { id := "native_r2_cont_r8_witness",
      leanDeclName := "OpenTheory.Generative.ContinuousFeatureLearning.continuous_r8_feature_learning_witness",
      contextId := "ctx_feature_learning", template := .riskUpper, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeContinuousFLWitness",
      tags := ["rung2", "continuous", "witness"] },
    -- Rung 4B: General Measurable-Space (Zero-Fintype) Stability, PureDP, Hahn-Coupling TV/KL/W_1 Transfer (`MeasureStabilityTransfer`)
    { id := "native_r4_gen_uniformStability_genGap",
      leanDeclName := "OpenTheory.Generative.MeasureStabilityTransfer.uniformStability_expected_genGap_le_general",
      contextId := "ctx_coupled_stability_robustness", template := .genGap, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeMeasureStabilityWitness",
      tags := ["rung4", "continuous", "stability", "bousquet-elisseeff"] },
    { id := "native_r4_gen_coupled_uniformStability",
      leanDeclName := "OpenTheory.Generative.MeasureStabilityTransfer.coupledContext_uniformStability_expected_genGap_le_general",
      contextId := "ctx_coupled_stability_robustness", template := .genGap, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeMeasureStabilityWitness",
      tags := ["rung4", "continuous", "stability", "coupled-context"] },
    { id := "native_r4_gen_pureDPKernel_implies_stab",
      leanDeclName := "OpenTheory.Generative.MeasureStabilityTransfer.pureDPKernel_implies_uniformLossStable",
      contextId := "ctx_coupled_stability_robustness", template := .genGap, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeMeasurePureDPWitness",
      tags := ["rung4", "continuous", "pure-dp", "shared-prop"] },
    { id := "native_r4_gen_pureDPKernel_genGap",
      leanDeclName := "OpenTheory.Generative.MeasureStabilityTransfer.pureDPKernel_expected_genGap_le_general",
      contextId := "ctx_coupled_stability_robustness", template := .genGap, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeMeasurePureDPWitness",
      tags := ["rung4", "continuous", "pure-dp", "generalization"] },
    { id := "native_r4_gen_maximal_tv_coupling",
      leanDeclName := "OpenTheory.Generative.MeasureStabilityTransfer.exists_maximal_tv_coupling_decomp",
      contextId := "ctx_info_theory", template := .identifiable, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeMeasureStabilityWitness",
      tags := ["rung4", "continuous", "hahn-coupling", "tv"] },
    { id := "native_r4_gen_tv_near_transfer",
      leanDeclName := "OpenTheory.Generative.MeasureStabilityTransfer.trained_learner_stability_tv_near_transfer_general",
      contextId := "ctx_coupled_stability_robustness", template := .bridgeNearTransfer, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeMeasureStabilityWitness",
      tags := ["rung4", "continuous", "near-transfer", "tv"] },
    { id := "native_r4_gen_ridge_n_indep_tv_transfer",
      leanDeclName := "OpenTheory.Generative.MeasureStabilityTransfer.ridge_trained_learner_n_independent_near_transfer_general",
      contextId := "ctx_coupled_stability_robustness", template := .bridgeNearTransfer, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeMeasureStabilityWitness",
      tags := ["rung4", "continuous", "near-transfer", "ridge", "tv"] },
    { id := "native_r4_gen_kl_near_transfer",
      leanDeclName := "OpenTheory.Generative.MeasureStabilityTransfer.trained_learner_stability_kl_near_transfer_general",
      contextId := "ctx_coupled_stability_robustness", template := .bridgeNearTransfer, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeMeasureStabilityWitness",
      tags := ["rung4", "continuous", "near-transfer", "kl"] },
    { id := "native_r4_gen_taskDist_near_transfer",
      leanDeclName := "OpenTheory.Generative.MeasureStabilityTransfer.trained_learner_stability_taskDist_near_transfer_general",
      contextId := "ctx_setting_bridge_near", template := .bridgeNearTransfer, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeMeasureStabilityWitness",
      tags := ["rung4", "continuous", "near-transfer", "task-dist"] },
    { id := "native_r4_gen_pureDPKernel_transfer",
      leanDeclName := "OpenTheory.Generative.MeasureStabilityTransfer.pureDPKernel_trained_learner_near_transfer_general",
      contextId := "ctx_coupled_stability_robustness", template := .bridgeNearTransfer, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeMeasurePureDPWitness",
      tags := ["rung4", "continuous", "near-transfer", "pure-dp"] },
    { id := "native_r4_gen_w1_near_transfer",
      leanDeclName := "OpenTheory.Generative.MeasureStabilityTransfer.trained_learner_wasserstein1_near_transfer",
      contextId := "ctx_coupled_stability_robustness", template := .bridgeNearTransfer, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeMeasureStabilityWitness",
      tags := ["rung4", "continuous", "near-transfer", "wasserstein"] },
    { id := "native_r4_gen_ridge_w1_n_indep_transfer",
      leanDeclName := "OpenTheory.Generative.MeasureStabilityTransfer.ridge_trained_learner_wasserstein1_n_independent_transfer",
      contextId := "ctx_coupled_stability_robustness", template := .bridgeNearTransfer, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeMeasureStabilityWitness",
      tags := ["rung4", "continuous", "near-transfer", "wasserstein", "ridge"] },
    { id := "native_r4_gen_real_witness",
      leanDeclName := "OpenTheory.Generative.MeasureStabilityTransfer.continuous_real_stability_and_transfer_witness",
      contextId := "ctx_coupled_stability_robustness", template := .bridgeNearTransfer, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeMeasureStabilityWitness",
      tags := ["rung4", "continuous", "witness"] },
    { id := "native_r4_gen_r8_witness",
      leanDeclName := "OpenTheory.Generative.MeasureStabilityTransfer.continuous_r8_stability_witness",
      contextId := "ctx_coupled_stability_robustness", template := .genGap, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeMeasureStabilityWitness",
      tags := ["rung4", "continuous", "witness"] },
    -- Rung 4A: Telgarsky Exponential Depth Separation & Hierarchical Composition (`DepthSeparationAndHierarchy`)
    { id := "native_r4_sawtooth_zero_error_cost",
      leanDeclName := "OpenTheory.Generative.DepthSeparationAndHierarchy.sawtoothArch_zero_error_and_cost",
      contextId := "ctx_depth_hierarchy", template := .approxError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeTelgarskyWitness",
      tags := ["rung4", "depth-separation", "telgarsky", "grammar-arch"] },
    { id := "native_r4_sawtooth_shared_exact",
      leanDeclName := "OpenTheory.Generative.DepthSeparationAndHierarchy.sawtoothSharedArch_eval_exact",
      contextId := "ctx_depth_hierarchy", template := .approxError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeTelgarskyWitness",
      tags := ["rung4", "depth-separation", "weight-sharing"] },
    { id := "native_r4_sawtooth_cont_pwAffine",
      leanDeclName := "OpenTheory.Generative.DepthSeparationAndHierarchy.sawtoothArch_continuous_and_piecewiseAffine",
      contextId := "ctx_depth_hierarchy", template := .approxError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeTelgarskyWitness",
      tags := ["rung4", "depth-separation", "piecewise-affine"] },
    { id := "native_r4_dyadic_misclass_quarter",
      leanDeclName := "OpenTheory.Generative.DepthSeparationAndHierarchy.dyadicMisclass_quarter_bound",
      contextId := "ctx_depth_hierarchy", template := .minimaxLower, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeTelgarskyWitness",
      tags := ["rung4", "depth-separation", "lower-bound"] },
    { id := "native_r4_sawtooth_L1_lb",
      leanDeclName := "OpenTheory.Generative.DepthSeparationAndHierarchy.sawtooth_L1_lower_bound",
      contextId := "ctx_depth_hierarchy", template := .minimaxLower, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeTelgarskyWitness",
      tags := ["rung4", "depth-separation", "l1-lower-bound"] },
    { id := "native_r4_telgarsky_shallow_sep",
      leanDeclName := "OpenTheory.Generative.DepthSeparationAndHierarchy.telgarsky_exponential_depth_separation_shallow",
      contextId := "ctx_depth_hierarchy", template := .minimaxLower, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeTelgarskyWitness",
      tags := ["rung4", "depth-separation", "telgarsky", "shallow"] },
    { id := "native_r4_telgarsky_grammar_mlp_lb",
      leanDeclName := "OpenTheory.Generative.DepthSeparationAndHierarchy.telgarsky_grammar_mlp_lower_bound",
      contextId := "ctx_depth_hierarchy", template := .minimaxLower, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeTelgarskyWitness",
      tags := ["rung4", "depth-separation", "grammar-mlp"] },
    { id := "native_r4_telgarsky_deep_sep",
      leanDeclName := "OpenTheory.Generative.DepthSeparationAndHierarchy.telgarsky_exponential_depth_separation_deep",
      contextId := "ctx_depth_hierarchy", template := .minimaxLower, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeTelgarskyWitness",
      tags := ["rung4", "depth-separation", "telgarsky", "deep"] },
    { id := "native_r4_hierTree_comp_upper",
      leanDeclName := "OpenTheory.Generative.DepthSeparationAndHierarchy.hierTree_compositional_upper_bound",
      contextId := "ctx_depth_hierarchy", template := .approxError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeHierTreeWitness",
      tags := ["rung4", "hierarchy", "composition"] },
    { id := "native_r4_comp_err_prop",
      leanDeclName := "OpenTheory.Generative.DepthSeparationAndHierarchy.compositional_error_propagation",
      contextId := "ctx_depth_hierarchy", template := .approxError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeHierTreeWitness",
      tags := ["rung4", "hierarchy", "error-propagation"] },
    { id := "native_r4_comp_err_prop_deepRes",
      leanDeclName := "OpenTheory.Generative.DepthSeparationAndHierarchy.compositional_error_propagation_deepResidual",
      contextId := "ctx_depth_hierarchy", template := .approxError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeHierTreeWitness",
      tags := ["rung4", "hierarchy", "deep-residual"] },
    { id := "native_r4_hierTree_lowdeg_mse",
      leanDeclName := "OpenTheory.Generative.DepthSeparationAndHierarchy.hierTree_low_degree_orthogonality_and_mse",
      contextId := "ctx_depth_hierarchy", template := .minimaxLower, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeHierTreeWitness",
      tags := ["rung4", "hierarchy", "walsh-lower-bound"] },
    { id := "native_r4_hierTree_linear_mse_ge1",
      leanDeclName := "OpenTheory.Generative.DepthSeparationAndHierarchy.hierTree_linear_mse_ge_one",
      contextId := "ctx_depth_hierarchy", template := .minimaxLower, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeHierTreeWitness",
      tags := ["rung4", "hierarchy", "linear-lower-bound"] },
    { id := "native_r4_hierTree_additive_mse_ge1",
      leanDeclName := "OpenTheory.Generative.DepthSeparationAndHierarchy.hierTree_additive_mse_ge_one",
      contextId := "ctx_depth_hierarchy", template := .minimaxLower, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeHierTreeWitness",
      tags := ["rung4", "hierarchy", "additive-lower-bound"] },
    { id := "native_r4_hierTree_vs_flat_doubly_exp",
      leanDeclName := "OpenTheory.Generative.DepthSeparationAndHierarchy.hierTree_vs_flatLookup_doubly_exponential",
      contextId := "ctx_depth_hierarchy", template := .minimaxLower, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeHierTreeWitness",
      tags := ["rung4", "hierarchy", "doubly-exponential"] },
    { id := "native_r4_hierTree_multiscale_gd",
      leanDeclName := "OpenTheory.Generative.DepthSeparationAndHierarchy.hierTree_multiscale_layerwise_gd_recovery",
      contextId := "ctx_depth_hierarchy", template := .riskUpper, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeHierTreeWitness",
      tags := ["rung4", "hierarchy", "layerwise-gd"] },
    { id := "native_r4_hierTree_scalar_staircase_gd",
      leanDeclName := "OpenTheory.Generative.DepthSeparationAndHierarchy.hierTree_scalar_staircase_layerwise_gd_recovery",
      contextId := "ctx_depth_hierarchy", template := .riskUpper, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeHierTreeWitness",
      tags := ["rung4", "hierarchy", "staircase-gd"] },
    { id := "native_r4_hierTree_poly_sample_complexity",
      leanDeclName := "OpenTheory.Generative.DepthSeparationAndHierarchy.hierTree_multiscale_gd_poly_sample_complexity",
      contextId := "ctx_depth_hierarchy", template := .riskUpper, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeHierTreeWitness",
      tags := ["rung4", "hierarchy", "sample-complexity"] },
    { id := "native_r4_witness_telgarsky_d6_w10",
      leanDeclName := "OpenTheory.Generative.DepthSeparationAndHierarchy.witness_telgarsky_depth6_width10",
      contextId := "ctx_depth_hierarchy", template := .minimaxLower, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeTelgarskyWitness",
      tags := ["rung4", "depth-separation", "witness"] },
    { id := "native_r4_witness_hierTree_d3_gd",
      leanDeclName := "OpenTheory.Generative.DepthSeparationAndHierarchy.witness_hierTree_depth3_dim8_gd_recovery",
      contextId := "ctx_depth_hierarchy", template := .riskUpper, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeHierTreeWitness",
      tags := ["rung4", "hierarchy", "witness"] },
    -- Rung 3A: Variable-Length Sequence Architecture Separation (`SequenceArchSeparation`)
    { id := "native_r3_twoLayerAttn_strictly_causal",
      leanDeclName := "OpenTheory.Generative.SequenceArchSeparation.twoLayerAttn_strictly_causal",
      contextId := "ctx_sequence_icl", template := .approxError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeSequenceArchWitness",
      tags := ["rung3", "attention", "causal"] },
    { id := "native_r3_inductionHead_params_indep_M",
      leanDeclName := "OpenTheory.Generative.SequenceArchSeparation.inductionHeadAttn_params_independent_of_M",
      contextId := "ctx_sequence_icl", template := .approxError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeSequenceArchWitness",
      tags := ["rung3", "attention", "induction-head", "cost"] },
    { id := "native_r3_inductionHead_retrieval_err",
      leanDeclName := "OpenTheory.Generative.SequenceArchSeparation.inductionHead_retrieval_error_bound",
      contextId := "ctx_sequence_icl", template := .approxError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeSequenceArchWitness",
      tags := ["rung3", "attention", "induction-head", "retrieval"] },
    { id := "native_r3_inductionHead_zero_class_err",
      leanDeclName := "OpenTheory.Generative.SequenceArchSeparation.inductionHead_zero_classification_error",
      contextId := "ctx_sequence_icl", template := .riskUpper, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeSequenceArchWitness",
      tags := ["rung3", "attention", "induction-head", "associative-recall"] },
    { id := "native_r3_finiteState_ssm_card_lb",
      leanDeclName := "OpenTheory.Generative.SequenceArchSeparation.finiteState_ssm_card_lower_bound",
      contextId := "ctx_sequence_icl", template := .minimaxLower, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeSequenceArchWitness",
      tags := ["rung3", "ssm", "pigeonhole", "lower-bound"] },
    { id := "native_r3_linearReadout_ssm_argmax_lb",
      leanDeclName := "OpenTheory.Generative.SequenceArchSeparation.linearReadout_ssm_argmax_dim_lower_bound",
      contextId := "ctx_sequence_icl", template := .minimaxLower, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeSequenceArchWitness",
      tags := ["rung3", "ssm", "orthant-shattering", "lower-bound"] },
    { id := "native_r3_linearReadout_ssm_exact_lb",
      leanDeclName := "OpenTheory.Generative.SequenceArchSeparation.linearReadout_ssm_exact_dim_lower_bound",
      contextId := "ctx_sequence_icl", template := .minimaxLower, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeSequenceArchWitness",
      tags := ["rung3", "ssm", "dimension", "lower-bound"] },
    { id := "native_r3_attn_vs_ssm_fixed_alpha",
      leanDeclName := "OpenTheory.Generative.SequenceArchSeparation.attentionVsSSM_separation_fixed_alphabet",
      contextId := "ctx_sequence_icl", template := .minimaxLower, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeSequenceArchWitness",
      tags := ["rung3", "attention", "ssm", "separation", "asymptotic"] },
    { id := "native_r3_attn_vs_ssm_growing_alpha",
      leanDeclName := "OpenTheory.Generative.SequenceArchSeparation.attentionVsSSM_separation_growing_alphabet",
      contextId := "ctx_sequence_icl", template := .minimaxLower, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeSequenceArchWitness",
      tags := ["rung3", "attention", "ssm", "separation", "asymptotic"] },
    { id := "native_r3_indexedRecall_scale_tendsto",
      leanDeclName := "OpenTheory.Generative.SequenceArchSeparation.indexedRecallScaleContext_classRisk_tendsto_zero",
      contextId := "ctx_sequence_icl", template := .riskUpper, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeSequenceArchWitness",
      tags := ["rung3", "scale-context", "asymptotic"] },
    { id := "native_r3_ar_witness_8_8",
      leanDeclName := "OpenTheory.Generative.SequenceArchSeparation.associative_recall_concrete_witness_8_8",
      contextId := "ctx_sequence_icl", template := .minimaxLower, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeSequenceArchWitness",
      tags := ["rung3", "attention", "ssm", "witness"] },
    -- Rung 3B: Emergent In-Context Learning via Linear Self-Attention GD (`ICLLinearAttentionGD`)
    { id := "native_r3_linAttnPQ_eq_linAttn",
      leanDeclName := "OpenTheory.Generative.ICLLinearAttentionGD.linAttnPQPred_eq_linAttnPred",
      contextId := "ctx_sequence_icl", template := .approxError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeICLLinearAttnWitness",
      tags := ["rung3", "icl", "linear-attention"] },
    { id := "native_r3_scalar_linAttn_oneStep_gd",
      leanDeclName := "OpenTheory.Generative.ICLLinearAttentionGD.scalar_linAttn_eq_oneStepInContextGD",
      contextId := "ctx_sequence_icl", template := .optError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeICLLinearAttnWitness",
      tags := ["rung3", "icl", "one-step-gd"] },
    { id := "native_r3_iclPopMSE_eq_quadLoss",
      leanDeclName := "OpenTheory.Generative.ICLLinearAttentionGD.iclPopMSE_eq_quadLoss",
      contextId := "ctx_sequence_icl", template := .identifiable, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeICLLinearAttnWitness",
      tags := ["rung3", "icl", "bochner-integral"] },
    { id := "native_r3_iclPopMSE_unique_min",
      leanDeclName := "OpenTheory.Generative.ICLLinearAttentionGD.iclPopMSE_completion_and_unique_minimizer",
      contextId := "ctx_sequence_icl", template := .optError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeICLLinearAttnWitness",
      tags := ["rung3", "icl", "bayes-optimal"] },
    { id := "native_r3_iclPopMSE_gaussian_min",
      leanDeclName := "OpenTheory.Generative.ICLLinearAttentionGD.iclPopMSE_gaussian_kurtosis_minimizer",
      contextId := "ctx_sequence_icl", template := .optError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeICLLinearAttnWitness",
      tags := ["rung3", "icl", "gaussian"] },
    { id := "native_r3_iclPopMSE_hasDerivAt",
      leanDeclName := "OpenTheory.Generative.ICLLinearAttentionGD.iclPopMSE_hasDerivAt_entry",
      contextId := "ctx_sequence_icl", template := .optError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeICLLinearAttnWitness",
      tags := ["rung3", "icl", "gradient"] },
    { id := "native_r3_icl_popGD_convergence",
      leanDeclName := "OpenTheory.Generative.ICLLinearAttentionGD.popGDTraj_convergence",
      contextId := "ctx_sequence_icl", template := .optError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeICLLinearAttnWitness",
      tags := ["rung3", "icl", "gd-convergence"] },
    { id := "native_r3_icl_emergent_scaling_law",
      leanDeclName := "OpenTheory.Generative.ICLLinearAttentionGD.icl_emergent_scaling_law",
      contextId := "ctx_sequence_icl", template := .riskUpper, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeICLLinearAttnWitness",
      tags := ["rung3", "icl", "scaling-law", "asymptotic"] },
    { id := "native_r3_icl_empRidge_hasDerivAt",
      leanDeclName := "OpenTheory.Generative.ICLLinearAttentionGD.empRidgeLoss_hasDerivAt_entry",
      contextId := "ctx_sequence_icl", template := .optError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeICLLinearAttnWitness",
      tags := ["rung3", "icl", "empirical-ridge"] },
    { id := "native_r3_icl_empRidgeGD_conv",
      leanDeclName := "OpenTheory.Generative.ICLLinearAttentionGD.empRidgeGDTraj_convergence",
      contextId := "ctx_sequence_icl", template := .optError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeICLLinearAttnWitness",
      tags := ["rung3", "icl", "empirical-ridge", "gd"] },
    { id := "native_r3_icl_empRidge_uniformStable",
      leanDeclName := "OpenTheory.Generative.ICLLinearAttentionGD.empRidgeMinimizer_uniformLossStable",
      contextId := "ctx_sequence_icl", template := .genGap, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeICLLinearAttnWitness",
      tags := ["rung3", "icl", "stability", "shared-prop"] },
    { id := "native_r3_icl_finiteMetaTask_excess",
      leanDeclName := "OpenTheory.Generative.ICLLinearAttentionGD.finiteMetaTask_empiricalGD_excess_risk_bound",
      contextId := "ctx_sequence_icl", template := .riskUpper, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeICLLinearAttnWitness",
      tags := ["rung3", "icl", "generalization", "end-to-end"] },
    { id := "native_r3_icl_witness_d4_N16",
      leanDeclName := "OpenTheory.Generative.ICLLinearAttentionGD.icl_concrete_witness_d4_N16",
      contextId := "ctx_sequence_icl", template := .riskUpper, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeICLLinearAttnWitness",
      tags := ["rung3", "icl", "witness"] },
    -- Unified Multi-Rung Predictive Master Theorem (`Specs.Generative.PredictiveTheoryMaster`)
    { id := "native_master_rung1_discrete_group",
      leanDeclName := "OpenTheory.Specs.Generative.PredictiveTheoryMaster.rung1_discrete_group_theorem",
      contextId := "ctx_folded_modadd", template := .riskUpper, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeFullPredictiveDLWitness",
      tags := ["master", "rung1", "predictive-theory"] },
    { id := "native_master_rung2_feature_learning",
      leanDeclName := "OpenTheory.Specs.Generative.PredictiveTheoryMaster.rung2_feature_learning_theorem",
      contextId := "ctx_feature_learning", template := .riskUpper, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeFullPredictiveDLWitness",
      tags := ["master", "rung2", "feature-learning"] },
    { id := "native_master_rung3_sequences_icl",
      leanDeclName := "OpenTheory.Specs.Generative.PredictiveTheoryMaster.rung3_sequences_icl_theorem",
      contextId := "ctx_sequence_icl", template := .riskUpper, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeFullPredictiveDLWitness",
      tags := ["master", "rung3", "sequences", "icl"] },
    { id := "native_master_rung4_depth_continuous",
      leanDeclName := "OpenTheory.Specs.Generative.PredictiveTheoryMaster.rung4_depth_and_continuous_transfer_theorem",
      contextId := "ctx_depth_hierarchy", template := .riskUpper, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeFullPredictiveDLWitness",
      tags := ["master", "rung4", "depth-separation", "continuous-transfer"] },
    { id := "native_master_rung5_generative_bridge",
      leanDeclName := "OpenTheory.Specs.Generative.PredictiveTheoryMaster.rung5_generative_dro_and_bridge_theorem",
      contextId := "ctx_generative_dro", template := .riskUpper, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeFullPredictiveDLWitness",
      tags := ["master", "rung5", "generative", "group-dro", "empirical-bridge"] },
    { id := "native_master_full_predictive_dl",
      leanDeclName := "OpenTheory.Specs.Generative.PredictiveTheoryMaster.full_predictive_dl_theorem",
      contextId := "ctx_generative_dro", template := .riskUpper, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeFullPredictiveDLWitness",
      usedSeqIds := ["native_master_rung1_discrete_group", "native_master_rung2_feature_learning", "native_master_rung3_sequences_icl", "native_master_rung4_depth_continuous", "native_master_rung5_generative_bridge"],
      tags := ["master", "unified", "rungs1-5", "predictive-theory"] },
    { id := "native_master_full_nonvacuous_witness",
      leanDeclName := "OpenTheory.Specs.Generative.PredictiveTheoryMaster.full_predictive_dl_nonvacuous_witness",
      contextId := "ctx_generative_dro", template := .identifiable, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeFullPredictiveDLWitness",
      tags := ["master", "unified", "witness", "nonvacuous"] },
    -- Wave 1–2 Remediation: Single-Purpose Dynamics/Noise Theorems, Same-Observable Contamination Bracket,
    -- Equivariance Impossibility, Sample-Only Transfer Separation & EmpRidge Transfer
    { id := "native_sota_circularConv_cannot_relabel",
      leanDeclName := "OpenTheory.Generative.ModArithSOTAArchs.circularConvNet_cannot_solve_arbitrary_relabel",
      contextId := "ctx_sota_architectures", template := .approxError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.ExpandedWitnesses.witness_circularConv_cannot_solve_arbitrary_relabel",
      tags := ["sota", "architecture", "circular-conv", "impossibility", "relabel"] },
    { id := "native_sota_twelve_arch_flops_crossover",
      leanDeclName := "OpenTheory.Generative.ModArithSOTAArchs.sota_twelve_arch_flops_and_moe_crossover",
      contextId := "ctx_sota_architectures", template := .approxError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.ExpandedWitnesses.witness_sota_twelve_arch_comparison",
      tags := ["sota", "architecture", "cost-ordering", "flops", "sparse-moe"] },
    { id := "native_task2_contaminated_expected_risk_upper",
      leanDeclName := "OpenTheory.Generative.Task2TightAndNoise.folded_contaminated_expected_risk_upper_q_div_psq",
      contextId := "ctx_folded_modadd", template := .riskUpper, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.ExpandedWitnesses.witness_folded_contaminated_expected_risk_upper_293_2",
      tags := ["task2", "contaminated", "expected-risk", "upper-bound", "sharp"] },
    { id := "native_task2_contaminated_sharp_theta_bracket",
      leanDeclName := "OpenTheory.Generative.Task2TightAndNoise.folded_contaminated_sharp_theta_q_div_psq_bracket",
      contextId := "ctx_folded_modadd", template := .minimaxLower, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.ExpandedWitnesses.witness_task2_contaminated_theta_q_div_psq_bracket",
      tags := ["task2", "contaminated", "sharp-bracket", "expected-risk"] },
    { id := "native_spectral_gd_lr_stable_conv",
      leanDeclName := "OpenTheory.Generative.ModArithPredictiveDynamics.spectral_gd_converges_of_lr_stable",
      contextId := "ctx_coupled_stability_robustness", template := .optError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.ExpandedWitnesses.witness_spectral_gd_lr_stable_conv",
      tags := ["dynamics", "phase-diagram", "learning-rate", "convergence"] },
    { id := "native_spectral_gd_lr_unstable_div",
      leanDeclName := "OpenTheory.Generative.ModArithPredictiveDynamics.spectral_gd_diverges_of_lr_unstable",
      contextId := "ctx_coupled_stability_robustness", template := .minimaxLower, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.ExpandedWitnesses.witness_spectral_gd_lr_unstable_div",
      tags := ["dynamics", "phase-diagram", "learning-rate", "divergence"] },
    { id := "native_spectral_gd_wd_pos_nullspace_decay",
      leanDeclName := "OpenTheory.Generative.ModArithPredictiveDynamics.spectral_gd_nullspace_decays_of_wd_pos",
      contextId := "ctx_coupled_stability_robustness", template := .optError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.ExpandedWitnesses.witness_spectral_gd_wd_pos_nullspace_decay",
      tags := ["dynamics", "phase-diagram", "weight-decay", "nullspace"] },
    { id := "native_wd_large_signal_collapse",
      leanDeclName := "OpenTheory.Generative.ModArithPredictiveDynamics.wd_signal_margin_collapses_of_large_wd",
      contextId := "ctx_coupled_stability_robustness", template := .minimaxLower, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.ExpandedWitnesses.witness_wd_large_signal_collapse",
      tags := ["dynamics", "phase-diagram", "weight-decay", "signal-collapse"] },
    { id := "native_symLabelNoise_task1_identifiable",
      leanDeclName := "OpenTheory.Generative.ExpandedWitnesses.task1_symLabelNoise_identifiable_of_lt_one",
      contextId := "ctx_expanded_assumptions", template := .identifiable, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.ExpandedWitnesses.witness_task1_symLabelNoise_erm_pac",
      tags := ["task1", "label-noise", "identifiability"] },
    { id := "native_transfer_beats_scratch_sample_sep",
      leanDeclName := "OpenTheory.Generative.ExpandedAssumptionsTheory.transfer_beats_scratch_sample_separation",
      contextId := "ctx_expanded_assumptions", template := .riskUpper, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.ExpandedWitnesses.witness_transfer_beats_scratch_sample_sep",
      tags := ["transfer", "adapt-context", "task2", "sample-separation"] },
    { id := "native_bridge_empRidge_sqLoss_n_indep_transfer",
      leanDeclName := "OpenTheory.Bridge.Generative.TrainedTransferBridge.bridge_empRidge_sqLoss_n_independent_transfer",
      contextId := "ctx_setting_bridge_near", template := .bridgeNearTransfer, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Bridge.Generative.TrainedTransferBridge.witness_bridge_fourier_ridge_transfer_task1",
      tags := ["bridge", "ridge", "emp-ridge", "n-independent", "near-transfer"] },

    -- =========================================================================
    -- Core Nonlinear 2-Layer MLP Trajectory, Sharpness, Contractive & Risk Stack
    -- =========================================================================
    { id := "native_mlpTraj_forward_remainder",
      leanDeclName := "OpenTheory.MLPTrajectory.forward_remainder_le",
      contextId := "ctx_training_dynamics", template := .approxError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_mlp_contractive_and_sharpness",
      tags := ["mlp", "trajectory", "remainder"] },
    { id := "native_mlpTraj_iterate_remainder",
      leanDeclName := "OpenTheory.MLPTrajectory.iterate_remainder_le",
      contextId := "ctx_training_dynamics", template := .optError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_mlp_contractive_and_sharpness",
      usedSeqIds := ["native_mlpTraj_forward_remainder"],
      tags := ["mlp", "trajectory", "iterate"] },
    { id := "native_mlpComp_nonlinear_linearized_gap",
      leanDeclName := "OpenTheory.MLPComparison.nonlinear_linearized_gap",
      contextId := "ctx_training_dynamics", template := .approxError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_mlp_contractive_and_sharpness",
      usedSeqIds := ["native_mlpTraj_iterate_remainder"],
      tags := ["mlp", "comparison", "linearized"] },
    { id := "native_mlpComp_explicit_gap",
      leanDeclName := "OpenTheory.MLPComparison.explicit_nonlinear_linearized_gap",
      contextId := "ctx_training_dynamics", template := .approxError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_mlp_contractive_and_sharpness",
      usedSeqIds := ["native_mlpComp_nonlinear_linearized_gap"],
      tags := ["mlp", "comparison", "explicit"] },
    { id := "native_mlpEndpoint_is_ridge",
      leanDeclName := "OpenTheory.MLPEndpoint.endpoint_is_ridge_prediction",
      contextId := "ctx_training_dynamics", template := .optError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_mlp_batch_risk_and_ridge",
      tags := ["mlp", "endpoint", "ridge"] },
    { id := "native_mlpEndpoint_nonlinear_gap",
      leanDeclName := "OpenTheory.MLPEndpoint.nonlinear_endpoint_gap",
      contextId := "ctx_training_dynamics", template := .optError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_mlp_batch_risk_and_ridge",
      usedSeqIds := ["native_mlpEndpoint_is_ridge", "native_mlpComp_explicit_gap"],
      tags := ["mlp", "endpoint", "ridge"] },
    { id := "native_mlpResidual_residual_le",
      leanDeclName := "OpenTheory.MLPResidual.residual_le",
      contextId := "ctx_training_dynamics", template := .optError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_mlp_contractive_and_sharpness",
      tags := ["mlp", "residual"] },
    { id := "native_mlpBatchBounds_output_remainder",
      leanDeclName := "OpenTheory.MLPBatchBounds.output_remainder_le",
      contextId := "ctx_training_dynamics", template := .approxError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_mlp_contractive_and_sharpness",
      tags := ["mlp", "batch", "remainder"] },
    { id := "native_mlpBatchBounds_design_drift",
      leanDeclName := "OpenTheory.MLPBatchBounds.design_drift_le",
      contextId := "ctx_training_dynamics", template := .approxError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_mlp_contractive_and_sharpness",
      tags := ["mlp", "batch", "design-drift"] },
    { id := "native_mlpBatchBounds_adjoint_gap",
      leanDeclName := "OpenTheory.MLPBatchBounds.adjoint_residual_gap_le",
      contextId := "ctx_training_dynamics", template := .approxError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_mlp_contractive_and_sharpness",
      usedSeqIds := ["native_mlpBatchBounds_output_remainder", "native_mlpBatchBounds_design_drift"],
      tags := ["mlp", "batch", "adjoint"] },
    { id := "native_mlpBatchTraj_norm_le",
      leanDeclName := "OpenTheory.MLPBatchTrajectory.batch_norm_le",
      contextId := "ctx_training_dynamics", template := .optError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_mlp_contractive_and_sharpness",
      usedSeqIds := ["native_mlpBatchBounds_adjoint_gap"],
      tags := ["mlp", "batch", "trajectory"] },
    { id := "native_mlpBatchTraj_output_gap",
      leanDeclName := "OpenTheory.MLPBatchTrajectory.nonlinear_linear_output_gap",
      contextId := "ctx_training_dynamics", template := .approxError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_mlp_contractive_and_sharpness",
      usedSeqIds := ["native_mlpBatchTraj_norm_le"],
      tags := ["mlp", "batch", "output-gap"] },
    { id := "native_mlpBatchTraj_ridge_gap",
      leanDeclName := "OpenTheory.MLPBatchTrajectory.batch_trained_ridge_gap",
      contextId := "ctx_training_dynamics", template := .optError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_mlp_batch_risk_and_ridge",
      usedSeqIds := ["native_mlpBatchTraj_output_gap", "native_mlpFixedDesign_gd_to_ridge"],
      tags := ["mlp", "batch", "ridge-gap"] },
    { id := "native_mlpContractive_rate_lt_one",
      leanDeclName := "OpenTheory.MLPContractive.nonlinearRate_lt_one_of_lt_lam",
      contextId := "ctx_training_dynamics", template := .optError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_mlp_contractive_and_sharpness",
      tags := ["mlp", "contractive", "rate"] },
    { id := "native_mlpContractive_norm_le",
      leanDeclName := "OpenTheory.MLPContractive.contractive_norm_le",
      contextId := "ctx_training_dynamics", template := .optError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_mlp_contractive_and_sharpness",
      usedSeqIds := ["native_mlpContractive_rate_lt_one", "native_mlpBatchTraj_norm_le"],
      tags := ["mlp", "contractive", "horizon-free"] },
    { id := "native_mlpContractive_ridge_gap",
      leanDeclName := "OpenTheory.MLPContractive.contractive_batch_trained_ridge_gap",
      contextId := "ctx_training_dynamics", template := .optError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_mlp_batch_risk_and_ridge",
      usedSeqIds := ["native_mlpContractive_norm_le", "native_mlpBatchTraj_ridge_gap"],
      tags := ["mlp", "contractive", "ridge-gap"] },
    { id := "native_mlpContractive_expected_mse",
      leanDeclName := "OpenTheory.MLPContractive.contractive_batch_expected_mse",
      contextId := "ctx_training_dynamics", template := .riskUpper, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_mlp_batch_risk_and_ridge",
      usedSeqIds := ["native_mlpContractive_ridge_gap", "native_predictionGap_near_ridge"],
      tags := ["mlp", "contractive", "risk", "horizon-free"] },
    { id := "native_mlpContractive_expected_mse_rank",
      leanDeclName := "OpenTheory.MLPContractive.contractive_batch_expected_mse_of_rank",
      contextId := "ctx_training_dynamics", template := .riskUpper, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_mlp_batch_risk_and_ridge",
      usedSeqIds := ["native_mlpContractive_expected_mse"],
      tags := ["mlp", "contractive", "risk", "rank"] },
    { id := "native_localSharpness_descent",
      leanDeclName := "OpenTheory.LocalSharpnessDescent.local_sharpness_descent",
      contextId := "ctx_training_dynamics", template := .optError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_mlp_contractive_and_sharpness",
      tags := ["sharpness", "descent", "local"] },
    { id := "native_localSharpness_adaptive_drop",
      leanDeclName := "OpenTheory.LocalSharpnessDescent.adaptive_step_optimal_drop",
      contextId := "ctx_training_dynamics", template := .optError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_mlp_contractive_and_sharpness",
      usedSeqIds := ["native_localSharpness_descent"],
      tags := ["sharpness", "adaptive-step"] },
    { id := "native_localSharpness_beats_conservative",
      leanDeclName := "OpenTheory.LocalSharpnessDescent.adaptive_step_strictly_beats_conservative",
      contextId := "ctx_training_dynamics", template := .optError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_mlp_contractive_and_sharpness",
      usedSeqIds := ["native_localSharpness_adaptive_drop"],
      tags := ["sharpness", "speedup"] },
    { id := "native_localSharpness_pl_geometric",
      leanDeclName := "OpenTheory.LocalSharpnessDescent.pl_trajectory_geometric_convergence",
      contextId := "ctx_training_dynamics", template := .optError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_mlp_contractive_and_sharpness",
      usedSeqIds := ["native_localSharpness_adaptive_drop"],
      tags := ["sharpness", "pl", "convergence"] },
    { id := "native_mlpLocalSharpness_step_descent",
      leanDeclName := "OpenTheory.MLPLocalSharpness.mlp_local_sharpness_step_descent",
      contextId := "ctx_training_dynamics", template := .optError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_mlp_contractive_and_sharpness",
      usedSeqIds := ["native_localSharpness_descent"],
      tags := ["mlp", "local-sharpness", "descent"] },
    { id := "native_mlpLocalSharpness_adaptive_drop",
      leanDeclName := "OpenTheory.MLPLocalSharpness.mlp_adaptive_step_optimal_drop",
      contextId := "ctx_training_dynamics", template := .optError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_mlp_contractive_and_sharpness",
      usedSeqIds := ["native_mlpLocalSharpness_step_descent", "native_localSharpness_adaptive_drop"],
      tags := ["mlp", "local-sharpness", "adaptive-step"] },
    { id := "native_mlpLocalSharpness_safe_descent",
      leanDeclName := "OpenTheory.MLPLocalSharpness.mlp_safe_step_objective_descent",
      contextId := "ctx_training_dynamics", template := .optError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_mlp_contractive_and_sharpness",
      usedSeqIds := ["native_mlpLocalSharpness_step_descent"],
      tags := ["mlp", "local-sharpness", "safe-step"] },
    { id := "native_mlpLocalSharpness_min_grad_norm",
      leanDeclName := "OpenTheory.MLPLocalSharpness.mlp_adaptive_step_min_grad_norm",
      contextId := "ctx_training_dynamics", template := .optError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_mlp_contractive_and_sharpness",
      usedSeqIds := ["native_mlpLocalSharpness_adaptive_drop"],
      tags := ["mlp", "local-sharpness", "stationarity"] },
    { id := "native_tangentStep_ntk_gap",
      leanDeclName := "OpenTheory.TangentStep.ntk_tangent_gap",
      contextId := "ctx_training_dynamics", template := .approxError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_tangent_step_and_pl",
      tags := ["mlp", "ntk", "tangent"] },
    { id := "native_tangentStep_mup_gap",
      leanDeclName := "OpenTheory.TangentStep.mup_tangent_gap",
      contextId := "ctx_training_dynamics", template := .approxError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_tangent_step_and_pl",
      tags := ["mlp", "mup", "tangent"] },
    { id := "native_mlpFixedDesign_gd_to_ridge",
      leanDeclName := "OpenTheory.MLPFixedDesign.gd_to_ridge",
      contextId := "ctx_training_dynamics", template := .optError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_mlp_batch_risk_and_ridge",
      tags := ["mlp", "fixed-design", "ridge"] },
    { id := "native_mlpFixedDesign_ridge_mse",
      leanDeclName := "OpenTheory.MLPFixedDesign.ridge_expected_mse",
      contextId := "ctx_training_dynamics", template := .riskUpper, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_mlp_batch_risk_and_ridge",
      usedSeqIds := ["native_mlpFixedDesign_gd_to_ridge"],
      tags := ["mlp", "fixed-design", "risk"] },
    { id := "native_mlpRisk_expected_mse",
      leanDeclName := "OpenTheory.MLPRisk.expected_mse",
      contextId := "ctx_training_dynamics", template := .riskUpper, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_mlp_batch_risk_and_ridge",
      usedSeqIds := ["native_mlpEndpoint_nonlinear_gap", "native_predictionGap_near_ridge"],
      tags := ["mlp", "risk", "nonlinear"] },
    { id := "native_mlpBatchRisk_expected_mse",
      leanDeclName := "OpenTheory.MLPBatchRisk.batch_trained_expected_mse",
      contextId := "ctx_training_dynamics", template := .riskUpper, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_mlp_batch_risk_and_ridge",
      usedSeqIds := ["native_mlpBatchTraj_ridge_gap", "native_predictionGap_near_ridge"],
      tags := ["mlp", "batch-risk", "nonlinear"] },
    { id := "native_mlpBatchRisk_expected_mse_rank",
      leanDeclName := "OpenTheory.MLPBatchRisk.batch_trained_expected_mse_of_rank",
      contextId := "ctx_training_dynamics", template := .riskUpper, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_mlp_batch_risk_and_ridge",
      usedSeqIds := ["native_mlpBatchRisk_expected_mse"],
      tags := ["mlp", "batch-risk", "rank"] },
    { id := "native_trajGen_loss_cover",
      leanDeclName := "OpenTheory.TrajectoryGeneralization.trajectoryBall_loss_cover",
      contextId := "ctx_training_dynamics", template := .genGap, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_trajectory_generalization_and_covering",
      usedSeqIds := ["native_ballCover_euclidean_net", "native_covering_compact_loss_cover"],
      tags := ["mlp", "covering", "trajectory-ball"] },
    { id := "native_trajGen_uniform_tail",
      leanDeclName := "OpenTheory.TrajectoryGeneralization.trajectory_uniform_deviation_tail",
      contextId := "ctx_training_dynamics", template := .genGap, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_trajectory_generalization_and_covering",
      usedSeqIds := ["native_trajGen_loss_cover", "native_covering_uniform_tail"],
      tags := ["mlp", "generalization", "trajectory-ball"] },
    { id := "native_trajGen_contractive_tail",
      leanDeclName := "OpenTheory.TrajectoryGeneralization.contractive_trajectory_generalization_tail",
      contextId := "ctx_training_dynamics", template := .genGap, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_trajectory_generalization_and_covering",
      usedSeqIds := ["native_mlpContractive_norm_le", "native_trajGen_uniform_tail"],
      tags := ["mlp", "generalization", "contractive", "horizon-free"] },
    { id := "native_trajGen_approx_erm_tail",
      leanDeclName := "OpenTheory.TrajectoryGeneralization.approx_erm_trajectory_excess_risk_tail",
      contextId := "ctx_training_dynamics", template := .riskUpper, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_trajectory_generalization_and_covering",
      usedSeqIds := ["native_trajGen_loss_cover", "native_covering_approx_learner_tail"],
      tags := ["mlp", "excess-risk", "approx-erm"] },

    -- =========================================================================
    -- Preconditioned Descent, Multi-Step Spectral Bias, Kernel Ridge & Covering
    -- =========================================================================
    { id := "native_precond_anisotropic_descent",
      leanDeclName := "OpenTheory.PreconditionedDescent.anisotropic_sharpness_descent",
      contextId := "ctx_training_dynamics", template := .optError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_preconditioned_descent_anisotropic",
      tags := ["preconditioned", "anisotropic", "descent"] },
    { id := "native_precond_optimal_diag_drop",
      leanDeclName := "OpenTheory.PreconditionedDescent.optimal_diagonal_descent_drop",
      contextId := "ctx_training_dynamics", template := .optError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_preconditioned_descent_anisotropic",
      usedSeqIds := ["native_precond_anisotropic_descent"],
      tags := ["preconditioned", "diagonal", "adam-proxy"] },
    { id := "native_precond_signGD_descent",
      leanDeclName := "OpenTheory.PreconditionedDescent.signGD_descent",
      contextId := "ctx_training_dynamics", template := .optError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_preconditioned_descent_anisotropic",
      tags := ["preconditioned", "sign-gd", "descent"] },
    { id := "native_precond_signGD_beats_sgd",
      leanDeclName := "OpenTheory.PreconditionedDescent.signGD_strictly_beats_scalar_sgd",
      contextId := "ctx_training_dynamics", template := .optError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_preconditioned_descent_anisotropic",
      usedSeqIds := ["native_precond_signGD_descent"],
      tags := ["preconditioned", "sign-gd", "speedup"] },
    { id := "native_precond_pl_geometric",
      leanDeclName := "OpenTheory.PreconditionedDescent.preconditioned_pl_geometric_convergence",
      contextId := "ctx_training_dynamics", template := .optError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_preconditioned_descent_anisotropic",
      usedSeqIds := ["native_precond_optimal_diag_drop"],
      tags := ["preconditioned", "pl", "convergence"] },
    { id := "native_multiStepSpec_cont_alignment",
      leanDeclName := "OpenTheory.MultiStepSpectralBias.spectral_bias_alignment_cont_ge",
      contextId := "ctx_training_dynamics", template := .optError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_multistep_spectral_bias",
      tags := ["spectral-bias", "multi-step", "continuous"] },
    { id := "native_multiStepSpec_disc_alignment",
      leanDeclName := "OpenTheory.MultiStepSpectralBias.spectral_bias_alignment_disc_ge",
      contextId := "ctx_training_dynamics", template := .optError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_multistep_spectral_bias",
      tags := ["spectral-bias", "multi-step", "discrete"] },
    { id := "native_multiStepSpec_spiked_alignment",
      leanDeclName := "OpenTheory.MultiStepSpectralBias.spiked_model_alignment_cont_ge",
      contextId := "ctx_training_dynamics", template := .optError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_multistep_spectral_bias",
      usedSeqIds := ["native_multiStepSpec_cont_alignment"],
      tags := ["spectral-bias", "spiked-model"] },
    { id := "native_multiStepSpec_kernel_growth_mse",
      leanDeclName := "OpenTheory.MultiStepSpectralBias.multistep_kernel_growth_improves_ridge_mse",
      contextId := "ctx_training_dynamics", template := .riskUpper, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_multistep_spectral_bias",
      usedSeqIds := ["native_multiStepSpec_disc_alignment"],
      tags := ["spectral-bias", "feature-learning", "ridge-mse"] },
    { id := "native_resnet_step_contraction",
      leanDeclName := "OpenTheory.resnet_step_contraction_le",
      contextId := "ctx_training_dynamics", template := .approxError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_resnet_contraction_and_attention_risk",
      tags := ["resnet", "contraction", "lipschitz"] },
    { id := "native_resnet_rep_contraction",
      leanDeclName := "OpenTheory.resnet_representation_contraction_lipschitz",
      contextId := "ctx_training_dynamics", template := .approxError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_resnet_contraction_and_attention_risk",
      usedSeqIds := ["native_resnet_step_contraction"],
      tags := ["resnet", "contraction", "representation"] },
    { id := "native_kernelRidge_equiv",
      leanDeclName := "OpenTheory.KernelRidge.prediction_eq_kernelRidge",
      contextId := "ctx_training_dynamics", template := .approxError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_kernel_ridge_and_prediction_gap",
      tags := ["kernel-ridge", "duality"] },
    { id := "native_kernelRidge_fixed_design_mse",
      leanDeclName := "OpenTheory.KernelRidge.fixed_design_kernel_mse",
      contextId := "ctx_training_dynamics", template := .riskUpper, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_kernel_ridge_and_prediction_gap",
      usedSeqIds := ["native_kernelRidge_equiv"],
      tags := ["kernel-ridge", "risk", "fixed-design"] },
    { id := "native_predictionGap_near_ridge",
      leanDeclName := "OpenTheory.PredictionGap.expected_mse_of_near_ridge",
      contextId := "ctx_training_dynamics", template := .riskUpper, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_kernel_ridge_and_prediction_gap",
      tags := ["prediction-gap", "ridge", "risk"] },
    { id := "native_ballCover_euclidean_net",
      leanDeclName := "OpenTheory.BallCover.euclideanBall_net",
      contextId := "ctx_training_dynamics", template := .approxError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_trajectory_generalization_and_covering",
      tags := ["covering", "ball-cover", "metric-entropy"] },
    { id := "native_covering_compact_loss_cover",
      leanDeclName := "OpenTheory.Covering.compact_loss_cover",
      contextId := "ctx_training_dynamics", template := .approxError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_trajectory_generalization_and_covering",
      tags := ["covering", "metric-entropy"] },
    { id := "native_covering_uniform_tail",
      leanDeclName := "OpenTheory.Covering.uniform_deviation_tail",
      contextId := "ctx_training_dynamics", template := .genGap, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_trajectory_generalization_and_covering",
      usedSeqIds := ["native_covering_compact_loss_cover"],
      tags := ["covering", "generalization", "uniform-deviation"] },
    { id := "native_covering_approx_learner_tail",
      leanDeclName := "OpenTheory.Covering.approx_learner_tail",
      contextId := "ctx_training_dynamics", template := .riskUpper, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_trajectory_generalization_and_covering",
      usedSeqIds := ["native_covering_uniform_tail"],
      tags := ["covering", "excess-risk", "approx-erm"] },
    { id := "native_finiteLearning_approx_select_tail",
      leanDeclName := "OpenTheory.FiniteLearning.approx_select_tail",
      contextId := "ctx_training_dynamics", template := .riskUpper, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_trajectory_generalization_and_covering",
      tags := ["finite-learning", "erm", "excess-risk"] },
    { id := "native_finiteLearning_select_tail",
      leanDeclName := "OpenTheory.FiniteLearning.select_tail",
      contextId := "ctx_training_dynamics", template := .riskUpper, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_trajectory_generalization_and_covering",
      usedSeqIds := ["native_finiteLearning_approx_select_tail"],
      tags := ["finite-learning", "erm", "risk"] },
    { id := "native_attentionRisk_le",
      leanDeclName := "OpenTheory.Population.attentionRisk_le",
      contextId := "ctx_training_dynamics", template := .riskUpper, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_resnet_contraction_and_attention_risk",
      tags := ["attention", "risk", "population"] },
    { id := "native_opNorm_frobenius",
      leanDeclName := "OpenTheory.matVec_l2Norm_le_frobenius",
      contextId := "ctx_training_dynamics", template := .approxError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_kernel_ridge_and_prediction_gap",
      tags := ["operator-norm", "frobenius"] },
    { id := "native_opNorm_subGaussian_mono",
      leanDeclName := "OpenTheory.subGaussianOpTail_mono",
      contextId := "ctx_training_dynamics", template := .genGap, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_opNorm_subGaussian",
      tags := ["operator-norm", "sub-gaussian"] },

    -- =========================================================================
    -- L3 Canonical Representation Completeness & Model Unification Bridges
    -- =========================================================================
    { id := "native_canonical_population",
      leanDeclName := "OpenTheory.Assumptions.Canonical.population_canonical",
      contextId := "ctx_l3_contexts", template := .identifiable, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_context_canonical_and_model_bridge",
      tags := ["canonical", "representation", "population"] },
    { id := "native_canonical_task",
      leanDeclName := "OpenTheory.Assumptions.Canonical.task_canonical",
      contextId := "ctx_l3_contexts", template := .identifiable, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_context_canonical_and_model_bridge",
      tags := ["canonical", "representation", "task"] },
    { id := "native_canonical_sampling",
      leanDeclName := "OpenTheory.Assumptions.Canonical.sampling_canonical",
      contextId := "ctx_l3_contexts", template := .identifiable, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_context_canonical_and_model_bridge",
      tags := ["canonical", "representation", "sampling"] },
    { id := "native_canonical_iid_iff_chain",
      leanDeclName := "OpenTheory.Assumptions.Canonical.iid_iff_chainLaw",
      contextId := "ctx_l3_contexts", template := .identifiable, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_context_canonical_and_model_bridge",
      usedSeqIds := ["native_canonical_sampling"],
      tags := ["canonical", "iid", "chain"] },
    { id := "native_ctxCanonical_genMeas",
      leanDeclName := "OpenTheory.Generative.genMeas_canonical",
      contextId := "ctx_l3_contexts", template := .identifiable, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_context_canonical_and_model_bridge",
      usedSeqIds := ["native_canonical_population"],
      tags := ["canonical", "l3-context", "generative"] },
    { id := "native_ctxCanonical_genLatent_marginal",
      leanDeclName := "OpenTheory.Generative.genLatent_reparam_marginal",
      contextId := "ctx_l3_contexts", template := .identifiable, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_context_canonical_and_model_bridge",
      usedSeqIds := ["native_canonical_population", "native_canonical_task"],
      tags := ["canonical", "l3-context", "latent-generative"] },
    { id := "native_ctxCanonical_multiDist",
      leanDeclName := "OpenTheory.Generative.multiDist_canonical",
      contextId := "ctx_l3_contexts", template := .identifiable, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_context_canonical_and_model_bridge",
      usedSeqIds := ["native_canonical_population", "native_canonical_task", "native_canonical_sampling"],
      tags := ["canonical", "l3-context", "group-dro"] },
    { id := "native_ctxCanonical_seqRollout",
      leanDeclName := "OpenTheory.Generative.seqRollout_canonical",
      contextId := "ctx_l3_contexts", template := .identifiable, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_context_canonical_and_model_bridge",
      usedSeqIds := ["native_canonical_sampling"],
      tags := ["canonical", "l3-context", "sequence-rollout"] },
    { id := "native_ctxCanonical_adaptive_noise",
      leanDeclName := "OpenTheory.Generative.adaptive_noise_canonical",
      contextId := "ctx_l3_contexts", template := .identifiable, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_context_canonical_and_model_bridge",
      usedSeqIds := ["native_canonical_population", "native_canonical_task"],
      tags := ["canonical", "l3-context", "adaptive-protocol"] },
    { id := "native_ctxCanonical_paired",
      leanDeclName := "OpenTheory.Generative.pairedContext_canonical",
      contextId := "ctx_l3_contexts", template := .identifiable, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_context_canonical_and_model_bridge",
      usedSeqIds := ["native_canonical_population", "native_canonical_task", "native_canonical_sampling"],
      tags := ["canonical", "l3-context", "paired"] },
    { id := "native_ctxCanonical_scale",
      leanDeclName := "OpenTheory.Generative.scaleContext_canonical",
      contextId := "ctx_l3_contexts", template := .identifiable, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_context_canonical_and_model_bridge",
      usedSeqIds := ["native_canonical_population", "native_canonical_task", "native_canonical_sampling"],
      tags := ["canonical", "l3-context", "scaling-family"] },
    { id := "native_modelBridge_grammar_quantized",
      leanDeclName := "OpenTheory.Generative.grammar_mlp_numParams_eq_quantizedMLP",
      contextId := "ctx_l3_contexts", template := .identifiable, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_context_canonical_and_model_bridge",
      tags := ["model-bridge", "grammar", "quantized-mlp"] },
    { id := "native_modelBridge_exact_grammar_torch",
      leanDeclName := "OpenTheory.Generative.exactReluMLP_eq_grammar_and_torch_mlp",
      contextId := "ctx_l3_contexts", template := .identifiable, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_context_canonical_and_model_bridge",
      tags := ["model-bridge", "exact-mlp", "grammar", "torch"] },
    { id := "native_modelBridge_twoLayerNet_torch",
      leanDeclName := "OpenTheory.Generative.twoLayerNet_eq_torch_legacyForward",
      contextId := "ctx_l3_contexts", template := .identifiable, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_context_canonical_and_model_bridge",
      tags := ["model-bridge", "two-layer-net", "torch"] },

    -- =========================================================================
    -- Systematic Quantitative Bridge Lattice Propagation Rules
    -- =========================================================================
    { id := "native_bridgeProp_wb_conj",
      leanDeclName := "OpenTheory.Bridge.Generative.BridgePropagation.bridge_whitebox_conjunction",
      contextId := "ctx_setting_bridge_near", template := .bridgeTestable, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Bridge.Generative.BridgePropagation.witness_bridgeProp_computable_whitebox",
      tags := ["bridge", "propagation", "white-box"] },
    { id := "native_bridgeProp_wb_costVector",
      leanDeclName := "OpenTheory.Bridge.Generative.BridgePropagation.bridge_whitebox_nat_costVector_budget",
      contextId := "ctx_setting_bridge_near", template := .bridgeTestable, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Bridge.Generative.BridgePropagation.witness_bridgeProp_computable_whitebox",
      tags := ["bridge", "propagation", "white-box", "cost"] },
    { id := "native_bridgeProp_wb_twoLayerNet",
      leanDeclName := "OpenTheory.Bridge.Generative.BridgePropagation.bridge_whitebox_rat_twoLayerNet_hyperparams",
      contextId := "ctx_setting_bridge_near", template := .bridgeTestable, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Bridge.Generative.BridgePropagation.witness_bridgeProp_computable_whitebox",
      tags := ["bridge", "propagation", "white-box", "mlp"] },
    { id := "native_bridgeProp_wb_trajectoryBall",
      leanDeclName := "OpenTheory.Bridge.Generative.BridgePropagation.bridge_whitebox_rat_trajectoryBall",
      contextId := "ctx_setting_bridge_near", template := .bridgeTestable, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Bridge.Generative.BridgePropagation.witness_bridgeProp_computable_whitebox",
      tags := ["bridge", "propagation", "white-box", "trajectory-ball"] },
    { id := "native_bridgeProp_wb_precond",
      leanDeclName := "OpenTheory.Bridge.Generative.BridgePropagation.bridge_whitebox_rat_preconditioned_curvature",
      contextId := "ctx_setting_bridge_near", template := .bridgeTestable, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Bridge.Generative.BridgePropagation.witness_bridgeProp_computable_whitebox",
      tags := ["bridge", "propagation", "white-box", "preconditioned"] },
    { id := "native_bridgeProp_wb_finiteClass",
      leanDeclName := "OpenTheory.Bridge.Generative.BridgePropagation.bridge_whitebox_finite_class_card",
      contextId := "ctx_setting_bridge_near", template := .bridgeTestable, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Bridge.Generative.BridgePropagation.witness_bridgeProp_computable_whitebox",
      tags := ["bridge", "propagation", "white-box", "finite-class"] },
    { id := "native_bridgeProp_bb_superset",
      leanDeclName := "OpenTheory.Bridge.Generative.BridgePropagation.bridge_testable_superset_inherit",
      contextId := "ctx_setting_bridge_near", template := .bridgeTestable, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Bridge.Generative.BridgePropagation.witness_bridgeProp_shift_invariance",
      tags := ["bridge", "propagation", "black-box", "superset"] },
    { id := "native_bridgeProp_bb_shiftInvariance",
      leanDeclName := "OpenTheory.Bridge.Generative.BridgePropagation.bridge_testable_group_shift_invariance",
      contextId := "ctx_setting_bridge_near", template := .bridgeTestable, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Bridge.Generative.BridgePropagation.witness_bridgeProp_shift_invariance",
      tags := ["bridge", "propagation", "black-box", "shift-invariance", "cnn"] },
    { id := "native_bridgeProp_wb_bb_coupled",
      leanDeclName := "OpenTheory.Bridge.Generative.BridgePropagation.bridge_whitebox_plus_blackbox_coupled",
      contextId := "ctx_setting_bridge_near", template := .bridgeNearTransfer, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Bridge.Generative.BridgePropagation.witness_bridgeProp_wb_bb_coupled",
      tags := ["bridge", "propagation", "coupled", "white-box-black-box"] },
    { id := "native_bridgeProp_untest_iid_subfamily",
      leanDeclName := "OpenTheory.Bridge.Generative.BridgePropagation.bridge_untestable_iid_subfamily",
      contextId := "ctx_setting_bridge_near", template := .bridgeUntestable, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeSettingWitness",
      tags := ["bridge", "propagation", "untestable", "iid"] },
    { id := "native_bridgeProp_untest_ae_noninv",
      leanDeclName := "OpenTheory.Bridge.Generative.BridgePropagation.bridge_untestable_ae_noninvariant_property",
      contextId := "ctx_setting_bridge_near", template := .bridgeUntestable, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Bridge.Generative.BridgePropagation.witness_bridgeProp_ae_noninvariant",
      tags := ["bridge", "propagation", "untestable", "ae-noninvariant"] },
    { id := "native_bridgeProp_untest_fixedDesign",
      leanDeclName := "OpenTheory.Bridge.Generative.BridgePropagation.bridge_untestable_fixed_design_outside_support",
      contextId := "ctx_setting_bridge_near", template := .bridgeUntestable, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Bridge.Generative.BridgePropagation.witness_bridgeProp_fixedDesign_offSupport",
      tags := ["bridge", "propagation", "untestable", "fixed-design"] },

    -- =========================================================================
    -- Core Nonlinear MLP & Dynamics Master Certificate
    -- =========================================================================
    { id := "native_master_core_nonlinear_mlp_dynamics",
      leanDeclName := "OpenTheory.Specs.Generative.PredictiveTheoryMaster.core_nonlinear_mlp_and_dynamics_theorem",
      contextId := "ctx_training_dynamics", template := .riskUpper, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_mlp_batch_risk_and_ridge",
      usedSeqIds := [
        "native_mlpContractive_ridge_gap", "native_mlpLocalSharpness_adaptive_drop",
        "native_trajGen_contractive_tail", "native_precond_signGD_beats_sgd",
        "native_precond_pl_geometric", "native_multiStepSpec_kernel_growth_mse",
        "native_kernelRidge_fixed_design_mse", "native_ctxCanonical_genMeas",
        "native_modelBridge_twoLayerNet_torch"
      ],
      tags := ["master", "mlp", "preconditioned", "spectral-bias", "kernel-ridge", "cnn", "canonical"] },

    -- =========================================================================
    -- Remaining Non-SLT Core Theorem Modules (100% Zero-Blind-Spot Closure)
    -- =========================================================================
    { id := "native_bridgeDemo_chain_erm_near",
      leanDeclName := "OpenTheory.Bridge.Chain.erm_risk_le_of_near",
      contextId := "ctx_setting_bridge_near", template := .bridgeNearTransfer, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeBridgeNearWitness",
      tags := ["bridge", "demo", "erm", "near-transfer"] },
    { id := "native_bridgeDemo_chain_full",
      leanDeclName := "OpenTheory.Bridge.Chain.chain",
      contextId := "ctx_setting_bridge_near", template := .bridgeNearTransfer, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeBridgeNearWitness",
      usedSeqIds := ["native_bridgeDemo_chain_erm_near"],
      tags := ["bridge", "demo", "chain", "end-to-end"] },
    { id := "native_bridgeDemo_modAdd_chain",
      leanDeclName := "OpenTheory.Bridge.Demo.modularAddition_chain",
      contextId := "ctx_setting_bridge_near", template := .bridgeNearTransfer, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.ModArithMaster.task1_and_task2_nonvacuous_p67_witness",
      usedSeqIds := ["native_bridgeDemo_chain_full"],
      tags := ["bridge", "demo", "modular-addition"] },
    { id := "native_bridgeDemo_sparseParity_chain",
      leanDeclName := "OpenTheory.Bridge.Demo.sparseParity_chain",
      contextId := "ctx_setting_bridge_near", template := .bridgeNearTransfer, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeFullPredictiveDLWitness",
      usedSeqIds := ["native_bridgeDemo_chain_full"],
      tags := ["bridge", "demo", "sparse-parity"] },
    { id := "native_bridgeDemo_realWorld_heldout",
      leanDeclName := "OpenTheory.Bridge.Demo.heldout_clopperPearson",
      contextId := "ctx_setting_iid", template := .genGap, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeSettingWitness",
      tags := ["bridge", "demo", "heldout", "clopper-pearson"] },
    { id := "native_bridgeDemo_thresholds_locate",
      leanDeclName := "OpenTheory.Bridge.Demo.locate_thresholds",
      contextId := "ctx_setting_bridge_near", template := .bridgeTestable, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeBridgeNearWitness",
      tags := ["bridge", "demo", "thresholds", "adaptive"] },
    { id := "native_bounds_forward_lipschitz",
      leanDeclName := "OpenTheory.forward_lipschitz",
      contextId := "ctx_training_dynamics", template := .approxError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_mlp_contractive_and_sharpness",
      tags := ["mlp", "lipschitz", "bounds"] },
    { id := "native_occamBinomial_bound",
      leanDeclName := "OpenTheory.BinomialTail.occam_binomial",
      contextId := "ctx_setting_iid", template := .genGap, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeSettingWitness",
      tags := ["occam", "binomial", "generalization"] },
    { id := "native_pacBayesCodes_kl_prodDist",
      leanDeclName := "OpenTheory.PACBayes.kl_prodDist",
      contextId := "ctx_setting_iid", template := .genGap, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeSettingWitness",
      tags := ["pac-bayes", "kl", "codes"] },
    { id := "native_popBounds_risk_envelope",
      leanDeclName := "OpenTheory.Population.risk_le_envelope",
      contextId := "ctx_training_dynamics", template := .riskUpper, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_trajectory_generalization_and_covering",
      tags := ["population", "risk", "envelope"] },
    { id := "native_statBridge_excessRisk",
      leanDeclName := "OpenTheory.Population.supervised_excessRisk_le",
      contextId := "ctx_setting_iid", template := .riskUpper, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_trajectory_generalization_and_covering",
      tags := ["statistical-bridge", "excess-risk"] },
    { id := "native_repAlign_feature_distance",
      leanDeclName := "OpenTheory.alignment_feature_distance",
      contextId := "ctx_training_dynamics", template := .approxError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_multistep_spectral_bias",
      tags := ["representation", "alignment", "projector"] },
    { id := "native_repFeatures_forward_readout",
      leanDeclName := "OpenTheory.forward_eq_readout",
      contextId := "ctx_training_dynamics", template := .approxError, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.CoreDLWitnesses.witness_mlp_contractive_and_sharpness",
      tags := ["representation", "features", "readout"] },
    { id := "native_instModAdd_groupLaw",
      leanDeclName := "OpenTheory.Assumptions.Instances.ModularAddition.target_groupLaw",
      contextId := "ctx_relabelled_modadd", template := .identifiable, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Generative.ModArithWitnesses.witness_relabelModAdd_p17",
      tags := ["instance", "modular-addition", "group-law"] },
    { id := "native_instParity_junta",
      leanDeclName := "OpenTheory.Assumptions.Instances.Parity.target_junta",
      contextId := "ctx_feature_learning", template := .identifiable, tier := "tier2-substantive",
      nonVacuousDecl := some "OpenTheory.Specs.Generative.nativeSparseParityWitness",
      tags := ["instance", "parity", "junta"] } ]

/-! ## Composable Native Setting Lemmas & Mathlib Information-Theory Adapters -/

/-- Setting-level objective implication: `0-1` loss on `s` implies `[0, 1]`-bounded loss on `s`. -/
theorem zeroOne_bounded01_of_setting {X Y Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] [DecidableEq Y] {n : ℕ} (s : Setting X Y Y Θ U n)
    (hloss : Objective.ZeroOne s.loss) :
    Objective.Bounded01 s.loss :=
  Objective.ZeroOne.bounded01 hloss

/-- Setting-level objective implication: `[0, 1]`-bounded loss on `s` implies nonnegative loss on `s`. -/
theorem bounded01_nonneg_of_setting {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] {n : ℕ} (s : Setting X Y O Θ U n)
    (hloss : Objective.Bounded01 s.loss) :
    Objective.Nonneg s.loss :=
  Objective.Bounded01.nonneg hloss

/-- Setting-level architecture implication: finite model class on `s` implies countable class on `s`. -/
theorem finiteClass_countableClass_of_setting {X Y O Θ U : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace U] {n : ℕ} (s : Setting X Y O Θ U n)
    (hfin : Architecture.FiniteClass s.model) :
    Architecture.CountableClass s.model :=
  Architecture.FiniteClass.countableClass hfin

/-- Setting-level population implication: uniform population on finite nonempty `X` is a probability measure. -/
theorem uniform_probability_of_setting {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] [Fintype X] [Nonempty X] [MeasurableSingletonClass X] {n : ℕ}
    (s : Setting X Y O Θ U n) (hP : Population.Uniform s.population) :
    Population.Probability s.population :=
  Population.Uniform.probability hP

/-- Setting-level task implication: deterministic task on `s` is a Markov kernel. -/
theorem deterministic_markov_of_setting {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] {n : ℕ} (s : Setting X Y O Θ U n) {f : X → Y}
    (hf : Task.Deterministic s.task f) :
    IsMarkovKernel s.task :=
  Task.Deterministic.isMarkovKernel hf

/-- Well-posed setting projection: `WellPosedSetting s` supplies `Population.Probability s.population`. -/
theorem wellPosed_probPop_of_setting {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] [MeasurableSpace Θ] {n : ℕ} (s : Setting X Y O Θ U n)
    (hwp : WellPosedSetting s) :
    Population.Probability s.population :=
  hwp.prob_population

/-- Well-posed setting projection: `WellPosedSetting s` supplies `IsMarkovKernel s.task`. -/
theorem wellPosed_markovTask_of_setting {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] [MeasurableSpace Θ] {n : ℕ} (s : Setting X Y O Θ U n)
    (hwp : WellPosedSetting s) :
    IsMarkovKernel s.task :=
  hwp.markov_task

/-- Well-posed setting projection: `WellPosedSetting s` supplies `IsProbabilityMeasure s.law`. -/
theorem wellPosed_probLaw_of_setting {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] [MeasurableSpace Θ] {n : ℕ} (s : Setting X Y O Θ U n)
    (hwp : WellPosedSetting s) :
    IsProbabilityMeasure s.law :=
  Regions.isProbabilityMeasure_law s hwp.prob_population hwp.markov_task

/-- Well-posed setting projection: `WellPosedSetting s` supplies `IsProbabilityMeasure s.sampling`. -/
theorem wellPosed_probSampling_of_setting {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] [MeasurableSpace Θ] {n : ℕ} (s : Setting X Y O Θ U n)
    (hwp : WellPosedSetting s) :
    IsProbabilityMeasure s.sampling :=
  hwp.prob_sampling

/-- IID sampling under a probability data law `s.law` produces a probability dataset law `s.sampling`. -/
theorem setting_iid_probSampling_of_law {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] {n : ℕ} (s : Setting X Y O Θ U n)
    [IsProbabilityMeasure s.law] (hS : Sampling.IID s.law s.sampling) :
    IsProbabilityMeasure s.sampling := by
  rw [hS]
  unfold StatLean.StatisticalLearning.sampleLaw
  infer_instance

/-- Composed native objective implication: `0-1` loss on a setting is nonnegative
(composing `Objective.ZeroOne.bounded01` and `Objective.Bounded01.nonneg`). -/
theorem zeroOne_nonneg_of_setting {X Y Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] [DecidableEq Y] {n : ℕ} (s : Setting X Y Y Θ U n)
    (hloss : Objective.ZeroOne s.loss) :
    Objective.Nonneg s.loss :=
  Objective.Bounded01.nonneg (Objective.ZeroOne.bounded01 hloss)

/-- Composed native law-probability implication: a uniform population on a nonempty finite space
with a deterministic task gives a probability measure on examples (`IsProbabilityMeasure s.law`),
exposing the exact typeclass guards `[Fintype X] [Nonempty X] [MeasurableSingletonClass X]`. -/
theorem deterministic_uniform_law_prob {X Y O Θ U : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    [Fintype X] [Nonempty X] [MeasurableSingletonClass X] {n : ℕ}
    (s : Setting X Y O Θ U n) {f : X → Y}
    (hP : Population.Uniform s.population) (hf : Task.Deterministic s.task f) :
    IsProbabilityMeasure s.law :=
  Regions.isProbabilityMeasure_law s hP.probability hf.isMarkovKernel

/-- Composed finite-class uniform deviation under `0-1` loss (chaining `Objective.ZeroOne.bounded01`
into `Regions.uniformDeviation_le`). -/
theorem uniformDeviation_of_zeroOne_finite {X Y Θ U : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [DecidableEq Y] {n : ℕ}
    (s : Setting X Y Y Θ U n) [IsProbabilityMeasure s.law]
    (hS : Sampling.IID s.law s.sampling) (hloss : Objective.ZeroOne s.loss)
    (hfin : Architecture.FiniteClass s.model) (hmeas : ∀ θ, Measurable (s.pointLoss θ))
    (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    s.sampling {d | ∃ θ, ε < |s.empRisk d θ - s.risk θ|} ≤
      ENNReal.ofReal (2 * Nat.card Θ * Real.exp (-2 * n * ε ^ 2)) :=
  Regions.uniformDeviation_le s hS (Objective.ZeroOne.bounded01 hloss) hfin hmeas hn hε

/-- Composed Occam binomial bound on a finite architecture (chaining
`Architecture.FiniteClass.countableClass` into `Regions.occam_binomial`). -/
theorem occam_binomial_of_finite {X Y Θ U : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [DecidableEq Y] {n : ℕ}
    (s : Setting X Y Y Θ U n) [IsProbabilityMeasure s.law]
    (hS : Sampling.IID s.law s.sampling) (hloss : Objective.ZeroOne s.loss)
    (hfin : Architecture.FiniteClass s.model) (hmeas : ∀ θ, Measurable (s.pointLoss θ))
    {w : Θ → ℝ≥0∞} (hw : ∑' θ, w θ ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    s.sampling (BinomialTail.occamEvent s.pointLoss s.law w n δ) ≤ ENNReal.ofReal δ :=
  Regions.occam_binomial s hS hloss hfin.countableClass hmeas hw hδ

/-- **Data processing inequality for KL divergence on `Assumptions.Setting` populations**:
any measurable feature map `g : X → O` cannot increase `InformationTheory.klDiv` between
finite population laws. Directly reuses Mathlib `InformationTheory.klDiv_map_le`. -/
theorem setting_klDiv_map_le {X Y O Θ U : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace O] [MeasurableSpace U] {n : ℕ}
    (s₁ s₂ : Setting X Y O Θ U n)
    [IsFiniteMeasure s₁.population] [IsFiniteMeasure s₂.population]
    {g : X → O} (hg : Measurable g) :
    InformationTheory.klDiv (s₁.population.map g) (s₂.population.map g) ≤
      InformationTheory.klDiv s₁.population s₂.population :=
  InformationTheory.klDiv_map_le s₁.population s₂.population hg

/-- **Markov-kernel data processing inequality for KL divergence on `Assumptions.Setting`**:
applying a shared Markov task kernel `κ` cannot increase `InformationTheory.klDiv` between
finite population laws. Directly reuses Mathlib `InformationTheory.klDiv_comp_right_le`. -/
theorem setting_klDiv_comp_right_le {X Y O Θ U : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] {n : ℕ}
    (s₁ s₂ : Setting X Y O Θ U n)
    [IsFiniteMeasure s₁.population] [IsFiniteMeasure s₂.population]
    (κ : Kernel X Y) [IsMarkovKernel κ] :
    InformationTheory.klDiv (κ ∘ₘ s₁.population) (κ ∘ₘ s₂.population) ≤
      InformationTheory.klDiv s₁.population s₂.population :=
  InformationTheory.klDiv_comp_right_le s₁.population s₂.population κ

/-- **Radon-Nikodym + singular-part representation of total variation on `Assumptions.Setting`**:
directly reuses Mathlib `MeasureTheory.tvDist_eq_integral_abs_rnDeriv_add_singularPart`. -/
theorem setting_tvDist_eq_rnDeriv {X Y O Θ U : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] {n : ℕ}
    (s₁ s₂ : Setting X Y O Θ U n)
    [IsFiniteMeasure s₁.population] [IsFiniteMeasure s₂.population] :
    MeasureTheory.tvDist s₁.population s₂.population =
      (∫ x, |1 - (s₁.population.rnDeriv s₂.population x).toReal| ∂s₂.population) +
        (s₁.population.singularPart s₂.population).real Set.univ :=
  MeasureTheory.tvDist_eq_integral_abs_rnDeriv_add_singularPart

/-! ## Structural, Probabilistic, Stability & Order Implication Rules -/

/-- Every Lipschitz map between pseudo-metric spaces is continuous. -/
theorem lipschitz_implies_continuous {α β : Type*} [PseudoEMetricSpace α] [PseudoEMetricSpace β]
    {K : NNReal} {f : α → β} (hf : LipschitzWith K f) :
    Continuous f :=
  hf.continuous

/-- Every continuous map between Borel measurable spaces is measurable. -/
theorem continuous_implies_measurable {α β : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β]
    {f : α → β} (hf : Continuous f) :
    Measurable f :=
  hf.measurable

/-- Every measurable function is a.e. measurable with respect to any measure `μ`. -/
theorem measurable_implies_aemeasurable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} {μ : Measure α} (hf : Measurable f) :
    AEMeasurable f μ :=
  hf.aemeasurable

/-- Every integrable real-valued function is a.e. strongly measurable. -/
theorem integrable_implies_aestronglyMeasurable {α : Type*} [MeasurableSpace α]
    {f : α → ℝ} {μ : Measure α} (hf : Integrable f μ) :
    AEStronglyMeasurable f μ :=
  hf.aestronglyMeasurable

/-- Every probability measure is a finite measure. -/
theorem probMeasure_implies_finiteMeasure {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (hμ : IsProbabilityMeasure μ) :
    IsFiniteMeasure μ := by
  have : IsProbabilityMeasure μ := hμ
  infer_instance

/-- Setting-level finite population measure from `Population.Probability`. -/
theorem setting_probPop_implies_finitePop {X Y O Θ U : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace U] {n : ℕ} (s : Setting X Y O Θ U n)
    (hP : Population.Probability s.population) :
    IsFiniteMeasure s.population := by
  have : IsProbabilityMeasure s.population := hP
  infer_instance

/-- Setting-level finite sampling measure from `IsProbabilityMeasure s.sampling`. -/
theorem setting_probSampling_implies_finiteSampling {X Y O Θ U : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace U] {n : ℕ} (s : Setting X Y O Θ U n)
    (hS : IsProbabilityMeasure s.sampling) :
    IsFiniteMeasure s.sampling := by
  have : IsProbabilityMeasure s.sampling := hS
  infer_instance

/-- Monotonicity of `UniformLossStable` in the stability parameter `β`. -/
theorem uniformLossStable_mono {Z Θ : Type*} {n : ℕ}
    {A : (Fin n → Z) → Θ} {loss : Θ → Z → ℝ} {β₁ β₂ : ℝ}
    (hβ : β₁ ≤ β₂)
    (hStab : OpenTheory.Generative.CoupledStabilityAndRobustness.UniformLossStable A loss β₁) :
    OpenTheory.Generative.CoupledStabilityAndRobustness.UniformLossStable A loss β₂ :=
  fun D i z' z => (hStab D i z' z).trans hβ

/-- Monotonicity of `Bridge.LocalToGlobal` in the stability constant `c`. -/
theorem localToGlobal_mono {X Y Ω : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Ω] {P : Measure X} {Q : Measure Ω} {check : (X → Y) → Ω → Prop}
    {T : Set (X → Y)} {c₁ c₂ : ℝ≥0∞} (hc : c₁ ≤ c₂)
    (hL : OpenTheory.Bridge.LocalToGlobal P Q check T c₁) :
    OpenTheory.Bridge.LocalToGlobal P Q check T c₂ :=
  fun f => (hL f).trans (mul_le_mul_of_nonneg_right hc zero_le)

/-- Monotonicity of `Assumptions.Task.Junta` under enlargement of the active coordinate set. -/
theorem junta_mono_of_subset {ι α β : Type*} {S T : Finset ι} {f : (ι → α) → β}
    (hST : S ⊆ T) (hJ : OpenTheory.Assumptions.Task.Junta S f) :
    OpenTheory.Assumptions.Task.Junta T f :=
  fun x y hxy => hJ x y (fun i hi => hxy i (hST hi))

/-- Any nonnegative finite weight function summing to `1` forms a `PACBayes.IsDist`. -/
theorem pacBayes_isDist_of_nonneg_sum_one {Θ : Type*} [Fintype Θ] {π : Θ → ℝ}
    (hnn : ∀ θ, 0 ≤ π θ) (hsum : ∑ θ, π θ = 1) :
    OpenTheory.PACBayes.IsDist π :=
  ⟨hnn, hsum⟩

/-- Every prime modulus satisfies `2 ≤ p`. -/
theorem prime_implies_ge2 {p : ℕ} (hp : Nat.Prime p) : 2 ≤ p :=
  hp.two_le

/-- Modulus threshold monotonicity `17 ≤ p → 5 ≤ p`. -/
theorem ge17_implies_ge5 {p : ℕ} (hp : 17 ≤ p) : 5 ≤ p :=
  le_trans (by decide : 5 ≤ 17) hp

/-- Modulus threshold monotonicity `5 ≤ p → 2 ≤ p`. -/
theorem ge5_implies_ge2 {p : ℕ} (hp : 5 ≤ p) : 2 ≤ p :=
  le_trans (by decide : 2 ≤ 5) hp

/-- Modulus threshold monotonicity `2 ≤ p → 1 ≤ p`. -/
theorem ge2_implies_ge1 {p : ℕ} (hp : 2 ≤ p) : 1 ≤ p :=
  le_trans (by decide : 1 ≤ 2) hp

/-- Sample-size positivity from `1 ≤ n`. -/
theorem ge1_implies_pos {n : ℕ} (hn : 1 ≤ n) : 0 < n :=
  lt_of_lt_of_le (by decide : 0 < 1) hn

/-- Nonnegativity of positive real tolerances `0 < ε → 0 ≤ ε`. -/
theorem pos_real_implies_nonneg {ε : ℝ} (hε : 0 < ε) : 0 ≤ ε :=
  le_of_lt hε

/-- Task-2 modulus threshold monotonicity `17 ≤ p → 5 ≤ p`. -/
theorem folded_ge17_implies_ge5 {p : ℕ} (hp : 17 ≤ p) : 5 ≤ p :=
  le_trans (by decide : 5 ≤ 17) hp

/-- Task-2 modulus threshold monotonicity `5 ≤ p → 2 ≤ p`. -/
theorem folded_ge5_implies_ge2 {p : ℕ} (hp : 5 ≤ p) : 2 ≤ p :=
  le_trans (by decide : 2 ≤ 5) hp

/-! ## Concrete Native Witness Objects & Non-Vacuity Theorems -/

/-- Concrete well-posed IID setting on `Bool` with uniform population, deterministic constant task,
identity model on `Unit` parameters, Dirac optimizer, and `0-1` loss. -/
noncomputable def nativeIIDSetting : Setting Bool Bool Bool Unit Unit 1 where
  population := ProbabilityTheory.uniformOn (Set.univ : Set Bool)
  task := Kernel.deterministic (fun _ : Bool => true) measurable_const
  sampling := StatLean.StatisticalLearning.sampleLaw
    (dataLaw (ProbabilityTheory.uniformOn (Set.univ : Set Bool))
      (Kernel.deterministic (fun _ : Bool => true) measurable_const)) 1
  model := fun _ x => x
  algorithm := {
    init := Measure.dirac ()
    step := fun _ _ _ => Measure.dirac ()
    params := fun _ => ()
  }
  loss := fun o y => if o = y then 0 else 1

theorem nativeIIDSetting_uniform : Population.Uniform nativeIIDSetting.population :=
  rfl

theorem nativeIIDSetting_deterministic :
    Task.Deterministic nativeIIDSetting.task (fun _ : Bool => true) := by
  intro x
  exact Kernel.deterministic_apply measurable_const x

theorem nativeIIDSetting_iid :
    Sampling.IID nativeIIDSetting.law nativeIIDSetting.sampling :=
  rfl

theorem nativeIIDSetting_zeroOne : Objective.ZeroOne nativeIIDSetting.loss :=
  rfl

theorem nativeIIDSetting_finiteClass : Architecture.FiniteClass nativeIIDSetting.model :=
  inferInstanceAs (Finite Unit)

theorem nativeIIDSetting_wellPosed : WellPosedSetting nativeIIDSetting := by
  have hPop : IsProbabilityMeasure nativeIIDSetting.population :=
    nativeIIDSetting_uniform.probability
  have hTask : IsMarkovKernel nativeIIDSetting.task :=
    nativeIIDSetting_deterministic.isMarkovKernel
  have hLaw : IsProbabilityMeasure nativeIIDSetting.law :=
    Regions.isProbabilityMeasure_law nativeIIDSetting hPop hTask
  have hSamp : IsProbabilityMeasure nativeIIDSetting.sampling := by
    rw [nativeIIDSetting_iid]
    unfold StatLean.StatisticalLearning.sampleLaw
    infer_instance
  refine ⟨hPop, hTask, hSamp, inferInstanceAs (IsProbabilityMeasure (Measure.dirac ())),
    ?_, ?_, measurable_const, ⟨()⟩, ?_⟩
  · intro _
    exact measurable_const
  · intro _ _ _
    exact inferInstanceAs (IsProbabilityMeasure (Measure.dirac ()))
  · exact measurable_of_countable _

/-- Non-vacuity witness for the well-posed six-axis setting context (`ctx_setting_wellposed`). -/
theorem nativeWellPosedWitness :
    ∃ s : Setting Bool Bool Bool Unit Unit 1,
      WellPosedSetting s ∧ Population.Uniform s.population ∧
      Task.Deterministic s.task (fun _ => true) ∧ IsProbabilityMeasure s.law := by
  have hWP : WellPosedSetting nativeIIDSetting := nativeIIDSetting_wellPosed
  have hUnif : Population.Uniform nativeIIDSetting.population := nativeIIDSetting_uniform
  have hDet : Task.Deterministic nativeIIDSetting.task (fun _ => true) :=
    nativeIIDSetting_deterministic
  have hLaw : IsProbabilityMeasure nativeIIDSetting.law :=
    deterministic_uniform_law_prob nativeIIDSetting hUnif hDet
  exact ⟨nativeIIDSetting, hWP, hUnif, hDet, hLaw⟩

/-- Non-vacuity witness for the IID statistical learning context (`ctx_setting_iid`):
jointly witnesses `WellPosedSetting`, `Sampling.IID`, `Objective.ZeroOne`, `Objective.Bounded01`,
and `Architecture.FiniteClass` with `IsProbabilityMeasure s.law`. -/
theorem nativeSettingWitness :
    ∃ s : Setting Bool Bool Bool Unit Unit 1,
      WellPosedSetting s ∧ Sampling.IID s.law s.sampling ∧
      Objective.ZeroOne s.loss ∧ Objective.Bounded01 s.loss ∧
      Architecture.FiniteClass s.model := by
  have hWP : WellPosedSetting nativeIIDSetting := nativeIIDSetting_wellPosed
  have hIID : Sampling.IID nativeIIDSetting.law nativeIIDSetting.sampling := nativeIIDSetting_iid
  have hZO : Objective.ZeroOne nativeIIDSetting.loss := nativeIIDSetting_zeroOne
  have hB01 : Objective.Bounded01 nativeIIDSetting.loss := Objective.ZeroOne.bounded01 hZO
  have hFin : Architecture.FiniteClass nativeIIDSetting.model := nativeIIDSetting_finiteClass
  exact ⟨nativeIIDSetting, hWP, hIID, hZO, hB01, hFin⟩

/-- Non-vacuity witness for the Bridge neighborhood-transfer context (`ctx_setting_bridge_near`),
exhibiting a setting in `Near 0 {id} ∩ RiskRegular 1 () ∩ RetaskBound {id} () 0` outside `TaskIn {id}`. -/
theorem nativeBridgeNearWitness :
    ∃ s : Setting Bool Bool Bool Unit Unit 0,
      s ∈ (Near 0 {id} ∩ Bridge.RiskRegular 1 () ∩ Bridge.RetaskBound {id} () 0 :
        Region Bool Bool Bool Unit Unit 0) ∧
      s ∉ (TaskIn {id} : Region Bool Bool Bool Unit Unit 0) := by
  have hNear := Bridge.exampleSetting_near
  have hReg := Bridge.exampleSetting_regular
  have hRetask := Bridge.exampleSetting_retaskBound
  have hNotExact := Bridge.exampleSetting_not_taskIn
  refine ⟨Bridge.exampleSetting, ⟨⟨hNear, hReg⟩, hRetask⟩, hNotExact⟩

/-- Non-vacuity witness for the training-dynamics context (`ctx_training_dynamics`):
exhibits a concrete `Sample 1 1`, constant `TwoLayerNet 1 1` trajectory `DescentPath`,
and `MuPScaling.standard`. -/
theorem nativeTrainingDynamicsWitness :
    ∃ (sample : Sample 1 1) (path : ℝ → TwoLayerNet 1 1),
      Nonempty (DescentPath sample path) ∧ Nonempty (MuPScaling 1 1) := by
  let act : ActivationFunction := {
    σ := fun x => x
    differentiable := differentiable_id
    lipschitz := ⟨1, fun x y => by simp⟩
  }
  let net : TwoLayerNet 1 1 := { W₁ := 0, W₂ := 0, act := act }
  let sample : Sample 1 1 := {
    X := fun _ _ => 0
    Y := fun _ => 0
    n_pos := Nat.zero_lt_one
    input_bound := fun _ => by simp
    label_bound := fun _ => by simp
  }
  let path : ℝ → TwoLayerNet 1 1 := fun _ => net
  let dp : DescentPath sample path := {
    derivL := fun _ => 0
    hasDeriv := fun t => hasDerivAt_const t (EmpiricalRisk sample net)
    descends := fun _ => le_rfl
  }
  let sc : MuPScaling 1 1 := MuPScaling.standard (by norm_num) (by norm_num)
  exact ⟨sample, path, ⟨dp⟩, ⟨sc⟩⟩

/-- Non-vacuity witness for the singular learning theory context (`ctx_singular_slt`):
exhibits a concrete `1 × 1` target matrix and positive threshold `s2 > 0` satisfying the rank
and dimension preconditions of `Plateau.gd_plateau_end_to_end`. -/
theorem nativeSingularSLTWitness :
    ∃ (W₀ : Matrix (Fin 1) (Fin 1) ℝ) (s2 : ℝ),
      0 < s2 ∧ (1 : ℕ) ≤ 1 ∧
      ∀ i, (OpenTheory.RankTruncation.gramL_isSymmetric
        (Matrix.toEuclideanLin W₀)).eigenvalues
        finrank_euclideanSpace_fin i ∉ Set.Ici s2 →
        (OpenTheory.RankTruncation.gramL_isSymmetric
          (Matrix.toEuclideanLin W₀)).eigenvalues
          finrank_euclideanSpace_fin i = 0 := by
  let W₀ : Matrix (Fin 1) (Fin 1) ℝ := 0
  have hzero : Matrix.toEuclideanLin W₀ = 0 := by
    simp [W₀]
  have hgram : OpenTheory.RankTruncation.gramL (Matrix.toEuclideanLin W₀) = 0 := by
    rw [hzero]
    ext v i
    simp [OpenTheory.RankTruncation.gramL]
  refine ⟨W₀, 1, zero_lt_one, le_rfl, ?_⟩
  intro i _
  have hspec := (OpenTheory.RankTruncation.gramL_isSymmetric
    (Matrix.toEuclideanLin W₀)).apply_eigenvectorBasis
    finrank_euclideanSpace_fin i
  have hzeroApp : (OpenTheory.RankTruncation.gramL (Matrix.toEuclideanLin W₀))
      ((OpenTheory.RankTruncation.gramL_isSymmetric
        (Matrix.toEuclideanLin W₀)).eigenvectorBasis
        finrank_euclideanSpace_fin i) = 0 :=
    congrFun (congrArg DFunLike.coe hgram) _
  rw [hzeroApp, RCLike.ofReal_real_eq_id, id_eq] at hspec
  have hne : (OpenTheory.RankTruncation.gramL_isSymmetric
    (Matrix.toEuclideanLin W₀)).eigenvectorBasis
    finrank_euclideanSpace_fin i ≠ 0 :=
    ((OpenTheory.RankTruncation.gramL_isSymmetric
      (Matrix.toEuclideanLin W₀)).eigenvectorBasis
      finrank_euclideanSpace_fin).orthonormal.ne_zero i
  exact (smul_eq_zero.mp hspec.symm).resolve_right hne

/-- Non-vacuity witness for the information-theoretic context (`ctx_info_theory`):
exhibits finite probability measures on `Bool` with vanishing `klDiv` and `tvDist`. -/
theorem nativeInfoTheoryWitness :
    ∃ (μ ν : Measure Bool),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      InformationTheory.klDiv μ ν = 0 ∧ MeasureTheory.tvDist μ ν = 0 := by
  let μ : Measure Bool := Measure.dirac true
  have hProb : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.dirac true))
  have hKL : InformationTheory.klDiv μ μ = 0 := InformationTheory.klDiv_self μ
  have hTV : MeasureTheory.tvDist μ μ = 0 := MeasureTheory.tvDist_self μ
  exact ⟨μ, μ, hProb, hProb, hKL, hTV⟩

/-- Non-vacuity witness for the Milestone 3 relabelled modular addition context
(`ctx_relabelled_modadd`): exhibits distinct permutations `π₁ ≠ π₂` on `ZMod 3` inducing the
exact same relabelled addition target alongside the Orbit-Stabilizer cardinality `|H_3| = 3`. -/
theorem nativeRelabelledModAddWitness :
    ∃ (π₁ π₂ : Equiv.Perm (ZMod 3)),
      π₁ ≠ π₂ ∧
      OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget (p := 3) π₁ =
        OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget (p := 3) π₂ ∧
      Nat.card (OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass 3) = 3 := by
  have hNonIdent :=
    OpenTheory.Assumptions.Instances.RelabelledModularAddition.not_identifiable_perm (p := 3) (by decide)
  obtain ⟨π₁, π₂, hne, heq⟩ := hNonIdent
  have hCard :
      Nat.card (OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass 3) = 3 := by
    rw [OpenTheory.Assumptions.Instances.RelabelledModularAddition.card_hypothesisClass (p := 3)]
    decide
  exact ⟨π₁, π₂, hne, heq.1, hCard⟩

/-- Non-vacuity witness for the L3 contexts & TorchLean optimizer context (`ctx_l3_contexts`):
exhibits a concrete `WellPosedSetting` with uniform population, deterministic task, and guarded
without-replacement sampling (`1 ≤ 1 ≤ Fintype.card Bool`). -/
theorem nativeL3ContextsWitness :
    OpenTheory.Generative.NativeRegionWitnessed
      ({s : Setting Bool Bool Bool Bool Bool 1 |
        Population.Uniform s.population ∧
        Task.Deterministic s.task id ∧
        (∃ hfk : IsFiniteKernel s.task,
          @Sampling.WithoutReplacement Bool Bool _ _ 1 _ s.task hfk s.sampling) ∧
        1 ≤ 1} : Region Bool Bool Bool Bool Bool 1) :=
  OpenTheory.Generative.witness_withoutReplacement_uniform_deterministic (n := 1) le_rfl (by decide)

/-- Non-vacuity witness for the Milestone 3 Task 2 compositional modular arithmetic context
(`ctx_folded_modadd`) and unified Task 1 / Task 2 predictive certificates on prime pair
`(p = 17, q = 3)`: jointly instantiates `WellPosedSetting (foldedModAddSetting 17 3 1 1 1)`,
`Task1PredictiveCert`, `Task2PredictiveCert`, and a probability contamination measure `Q`. -/
theorem nativeFoldedModAddWitness :
    ∃ (arch : OpenTheory.Specs.Generative.ModArithMaster.TractableArch)
      (Q : Measure ((ZMod 17 × ZMod 17) × ZMod 3)),
      WellPosedSetting
        (OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAddSetting 17 3 1 1 1) ∧
      OpenTheory.Specs.Generative.ModArithMaster.Task1PredictiveCert
        arch 17 (1 : Equiv.Perm (ZMod 17)) (1 / 10) (1 / 4) (1 / 2) (1 / 4) (1 / 2) (1 / 200) ∧
      OpenTheory.Specs.Generative.ModArithMaster.Task2PredictiveCert
        arch 17 3 (1 : Equiv.Perm (ZMod 17)) (1 : Equiv.Perm (ZMod 3))
        (1 / 10) (1 / 4) (1 / 2) (1 / 4) (1 / 2) (1 / 200) ∧
      MeasureTheory.IsProbabilityMeasure Q := by
  obtain ⟨Q, _, _, _, _, _, _, hwp, _, hcont, _, _⟩ :=
    OpenTheory.Generative.ModArithWitnesses.witness_foldedModAdd_17_3
  have hjoint := OpenTheory.Specs.Generative.ModArithMaster.task1_and_task2_nonvacuous_witness
  have hqProb : MeasureTheory.IsProbabilityMeasure Q := hcont.prob_noise
  have hcert := hjoint.2 .quadMLP
  exact ⟨.quadMLP, Q, hwp, hcert.1, hcert.2, hqProb⟩

/-- Closed existential non-vacuity witness for Rung 2A (`SparseParityFeatureLearning`) at
`d = 32, k = 3, n = 6000` over `ZMod 2`. -/
theorem nativeSparseParityWitness :
    ∃ (s : Fin 3 ↪ Fin 32),
      ((99 / 100 : ℝ) ≤
        (StatLean.StatisticalLearning.sampleLaw
          (OpenTheory.Generative.SparseParityFeatureLearning.unifCube 32) 6000).real
          {samples |
            (∀ j : Fin 32,
              j ∈ OpenTheory.Generative.SparseParityFeatureLearning.staircaseSupport s ↔
                OpenTheory.Generative.SparseParityFeatureLearning.learnedWeightsAfter
                  (OpenTheory.Generative.SparseParityFeatureLearning.labelSamples
                    (OpenTheory.Generative.SparseParityFeatureLearning.staircaseTarget s (fun _ => 1))
                    samples) (1 / 3) 3 j = Real.pi / 2) ∧
            (OpenTheory.Generative.SparseParityFeatureLearning.popMSE
              (fun x => (OpenTheory.Generative.SparseParityFeatureLearning.trainedStaircaseNet 3
                (OpenTheory.Generative.SparseParityFeatureLearning.labelSamples
                  (OpenTheory.Generative.SparseParityFeatureLearning.staircaseTarget s (fun _ => 1))
                  samples) (1 / 3)).forward
                  (OpenTheory.Generative.SparseParityFeatureLearning.embedBool x))
              (OpenTheory.Generative.SparseParityFeatureLearning.staircaseTarget s (fun _ => 1)) ≤
                (1 / 10 : ℝ)) ∧
            (OpenTheory.Generative.SparseParityFeatureLearning.popZeroOneRisk
              (fun x => (OpenTheory.Generative.SparseParityFeatureLearning.trainedStaircaseNet 3
                (OpenTheory.Generative.SparseParityFeatureLearning.labelSamples
                  (OpenTheory.Generative.SparseParityFeatureLearning.staircaseTarget s (fun _ => 1))
                  samples) (1 / 3)).forward
                  (OpenTheory.Generative.SparseParityFeatureLearning.embedBool x))
              (OpenTheory.Generative.SparseParityFeatureLearning.staircaseTarget s (fun _ => 1)) = 0)}) ∧
      ((2 : ℝ) ≤ OpenTheory.Generative.SparseParityFeatureLearning.popMSE
        (fun _ : Fin 32 → ZMod 2 => (0 : ℝ))
        (OpenTheory.Generative.SparseParityFeatureLearning.staircaseTarget s (fun _ => 1))) := by
  let s : Fin 3 ↪ Fin 32 := Fin.castLEEmb (by decide : 3 ≤ 32)
  have hunit : ∀ t : Fin 49,
      OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect
        (fun _ : Fin 32 → ZMod 2 => ((0 : ℝ)) ^ 2) ≤ 1 := by
    intro _
    simp [OpenTheory.Generative.SparseParityFeatureLearning.cubeExpect]
  have hw :=
    OpenTheory.Generative.SparseParityFeatureLearning.witness_d32_k3_feature_learning_vs_lazy_separation
      s 0 (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) hunit
  refine ⟨s, hw.1, ?_⟩
  simpa using hw.2.1

/-- Closed existential non-vacuity witness for Rung 2B (`ContinuousFeatureLearning`) on `ℝ^8`. -/
theorem nativeContinuousFLWitness :
    ∃ (wStar : Fin 8 → ℝ),
      OpenTheory.Generative.ContinuousFeatureLearning.vecNormSq wStar = 1 ∧
      StatLean.StatisticalLearning.sampleLaw
        OpenTheory.Generative.ContinuousFeatureLearning.witnessDataLaw8 3200
        {S | ¬ ((1 - (1 / 10 : ℝ)) ≤
            OpenTheory.Generative.ContinuousFeatureLearning.cosSim
              ((OpenTheory.Generative.ContinuousFeatureLearning.afterBatchFirstLayerStep
                (OpenTheory.Generative.ContinuousFeatureLearning.blindZeroInitNet 8 16
                  OpenTheory.Generative.ContinuousFeatureLearning.arctanActivation
                  (fun _ => (1 : ℝ) / 16)) S
                (OpenTheory.FeatureStep.featureLearningRate 16)).W₁ 0) wStar ∧
            OpenTheory.Generative.ContinuousFeatureLearning.vecNormSq (fun j =>
              OpenTheory.Generative.ContinuousFeatureLearning.normalizeVec
                ((OpenTheory.Generative.ContinuousFeatureLearning.afterBatchFirstLayerStep
                  (OpenTheory.Generative.ContinuousFeatureLearning.blindZeroInitNet 8 16
                    OpenTheory.Generative.ContinuousFeatureLearning.arctanActivation
                    (fun _ => (1 : ℝ) / 16)) S
                  (OpenTheory.FeatureStep.featureLearningRate 16)).W₁ 0) j - wStar j) ≤
              2 * (1 / 10 : ℝ))} ≤ ENNReal.ofReal (1 / 10) ∧
      OpenTheory.FeatureLearningAdvantage.ridgeExpectedMSE 1 1 1 (1 / 2) <
        OpenTheory.FeatureLearningAdvantage.ridgeExpectedMSE (1 / 16) 1 1 (1 / 2) := by
  have hw := OpenTheory.Generative.ContinuousFeatureLearning.continuous_r8_feature_learning_witness
  refine ⟨OpenTheory.Generative.ContinuousFeatureLearning.stdBasisVec 0, ?_, hw.1, hw.2.2.1⟩
  simp [OpenTheory.Generative.ContinuousFeatureLearning.vecNormSq,
    OpenTheory.Generative.ContinuousFeatureLearning.stdBasisVec]

/-- Closed existential non-vacuity witness for Rung 4B (`MeasureStabilityTransfer`) on continuous
`ℝ` (`Unif[0, 1]` → `Unif[1/10, 11/10]`, zero `[Fintype]`), certifying both TV and Wasserstein-1
trained-learner transfer. -/
theorem nativeMeasureStabilityWitness :
    ∃ (ρ ρ' : Measure ℝ),
      IsProbabilityMeasure ρ ∧ IsProbabilityMeasure ρ' ∧
      OpenTheory.Probability.tvDist ρ ρ' ≤ ENNReal.ofReal (1 / 10) ∧
      OpenTheory.Probability.wasserstein1 ρ ρ' ≤ ENNReal.ofReal (1 / 10) ∧
      |∫ S, (StatLean.StatisticalLearning.risk ρ
            (OpenTheory.Generative.MeasureStabilityTransfer.clampedSqLossOn (id : ℝ → ℝ))
            (OpenTheory.Generative.MeasureStabilityTransfer.ridgeMeanLearnerOn (id : ℝ → ℝ) (n := 20) 2 S) -
          StatLean.StatisticalLearning.empRisk
            (OpenTheory.Generative.MeasureStabilityTransfer.clampedSqLossOn (id : ℝ → ℝ)) S
            (OpenTheory.Generative.MeasureStabilityTransfer.ridgeMeanLearnerOn (id : ℝ → ℝ) (n := 20) 2 S))
          ∂(StatLean.StatisticalLearning.sampleLaw ρ 20)| ≤ (1 / 11 : ℝ) ∧
      |∫ S', StatLean.StatisticalLearning.risk ρ'
            (OpenTheory.Generative.MeasureStabilityTransfer.clampedSqLossOn (id : ℝ → ℝ))
            (OpenTheory.Generative.MeasureStabilityTransfer.ridgeMeanLearnerOn (id : ℝ → ℝ) (n := 20) 2 S')
          ∂(StatLean.StatisticalLearning.sampleLaw ρ' 20) -
        ∫ S, StatLean.StatisticalLearning.risk ρ
            (OpenTheory.Generative.MeasureStabilityTransfer.clampedSqLossOn (id : ℝ → ℝ))
            (OpenTheory.Generative.MeasureStabilityTransfer.ridgeMeanLearnerOn (id : ℝ → ℝ) (n := 20) 2 S)
          ∂(StatLean.StatisticalLearning.sampleLaw ρ 20)| ≤ (31 / 110 : ℝ) := by
  have hw := OpenTheory.Generative.MeasureStabilityTransfer.continuous_real_stability_and_transfer_witness
  exact ⟨OpenTheory.Generative.MeasureStabilityTransfer.unifInterval 0,
    OpenTheory.Generative.MeasureStabilityTransfer.unifInterval (1 / 10),
    OpenTheory.Generative.MeasureStabilityTransfer.isProbabilityMeasure_unifInterval 0,
    OpenTheory.Generative.MeasureStabilityTransfer.isProbabilityMeasure_unifInterval (1 / 10),
    OpenTheory.Generative.MeasureStabilityTransfer.tvDist_unifInterval_shift_le (by norm_num),
    OpenTheory.Generative.MeasureStabilityTransfer.wasserstein1_unifInterval_shift_le (1 / 10) (by norm_num),
    hw.1, hw.2.1⟩

/-- Closed existential non-vacuity witness for Rung 4B continuous-space Pure-DP Markov kernels on `ℝ`. -/
theorem nativeMeasurePureDPWitness :
    ∃ (ρ : Measure ℝ) (K : Kernel (Fin 10 → ℝ) ℝ),
      IsProbabilityMeasure ρ ∧ IsMarkovKernel K ∧
      OpenTheory.Generative.MeasureStabilityTransfer.PureDPKernel K (1 / 2) ∧
      OpenTheory.Probability.tvDist ρ ρ = 0 ∧
      |∫ S, (∫ θ, (StatLean.StatisticalLearning.risk ρ
              (OpenTheory.Generative.MeasureStabilityTransfer.clampedSqLossOn (id : ℝ → ℝ)) θ -
            StatLean.StatisticalLearning.empRisk
              (OpenTheory.Generative.MeasureStabilityTransfer.clampedSqLossOn (id : ℝ → ℝ)) S θ)
            ∂(K S))
          ∂(StatLean.StatisticalLearning.sampleLaw ρ 10)| ≤
        Real.exp (1 / 2) - 1 := by
  refine ⟨OpenTheory.Generative.MeasureStabilityTransfer.unifInterval 0,
    OpenTheory.Generative.MeasureStabilityTransfer.continuousMixtureDPKernel 10,
    OpenTheory.Generative.MeasureStabilityTransfer.isProbabilityMeasure_unifInterval 0,
    OpenTheory.Generative.MeasureStabilityTransfer.isMarkovKernel_continuousMixtureDPKernel 10,
    OpenTheory.Generative.MeasureStabilityTransfer.continuousMixtureDPKernel_pureDP 10,
    OpenTheory.Probability.tvDist_self _,
    OpenTheory.Generative.MeasureStabilityTransfer.continuous_real_pureDP_witness⟩

/-- Closed existential non-vacuity witness for Rung 4A Telgarsky ReLU depth separation (`D = 6`, width `10`). -/
theorem nativeTelgarskyWitness :
    ∃ (net : OpenTheory.Generative.DepthSeparationAndHierarchy.ShallowReLUNet 10),
      OpenTheory.Grammar.Arch.numParams
        (OpenTheory.Generative.DepthSeparationAndHierarchy.sawtoothABI 6) = 70 ∧
      (1 / 4 : ℝ) ≤
        OpenTheory.Generative.DepthSeparationAndHierarchy.dyadicMisclassRate 6 net.eval ∧
      (1 / 8 : ℝ) ≤ ∫ x in Set.Icc (0 : ℝ) 1,
        |net.eval x - OpenTheory.Generative.DepthSeparationAndHierarchy.sawtooth 6 x| := by
  let net : OpenTheory.Generative.DepthSeparationAndHierarchy.ShallowReLUNet 10 :=
    ⟨0, fun _ => 0, fun _ => 0, fun _ => 0⟩
  have hw := OpenTheory.Generative.DepthSeparationAndHierarchy.witness_telgarsky_depth6_width10 net
  exact ⟨net, hw.1, hw.2.2.2.2.1, hw.2.2.2.2.2⟩

/-- Closed existential non-vacuity witness for Rung 4A nonlinear hierarchical tree composition &
bottom-up Hoeffding layerwise GD recovery (`D = 3`, `N = 8`, `n = 152`). -/
theorem nativeHierTreeWitness :
    ∃ (spec : OpenTheory.Generative.DepthSeparationAndHierarchy.HierTreeSpec 3),
      spec.paramCount = 8 ∧
      Fintype.card (OpenTheory.Generative.DepthSeparationAndHierarchy.HBool 3) = 256 ∧
      (1 : ℝ) ≤ OpenTheory.Generative.DepthSeparationAndHierarchy.hypercubeMean (fun x =>
        ((0 : ℝ) - spec.eval (OpenTheory.Generative.DepthSeparationAndHierarchy.embedBool x)) ^ 2) := by
  have hh := OpenTheory.Generative.DepthSeparationAndHierarchy.witness_hierTree_depth3_dim8_separation
    (OpenTheory.Generative.DepthSeparationAndHierarchy.linearModel_isDegreeLtFullPoly
      (D := 3) (by decide) 0 (fun _ => 0)) 0 (fun _ => 0)
  refine ⟨OpenTheory.Generative.DepthSeparationAndHierarchy.witnessTree3, hh.1, hh.2.1, ?_⟩
  simpa using hh.2.2.2.2.1

/-- Closed existential non-vacuity witness for Rung 3A variable-length sequence architecture separation
(constant-width 2-layer causal softmax Induction Head at `K = 8, M = 8`, 1202 params). -/
theorem nativeSequenceArchWitness :
    ∃ (attn : OpenTheory.Generative.SequenceArchSeparation.TwoLayerCausalAttention 8 (2 * 8 + 4) 3 (8 + 1)),
      (OpenTheory.Generative.SequenceArchSeparation.twoLayerAttnCost attn).params = (1202 : ℝ≥0∞) ∧
      (∀ p : OpenTheory.Generative.SequenceArchSeparation.AssociativeRecallPrompt 8 8,
        OpenTheory.Generative.SequenceArchSeparation.argmaxToken
          (OpenTheory.Generative.SequenceArchSeparation.attnLogits attn
            (OpenTheory.Generative.SequenceArchSeparation.arPromptSeq p.toUniqueQuery)) =
          OpenTheory.Generative.SequenceArchSeparation.arTarget p.toUniqueQuery) := by
  have he_gt : (2.7 : ℝ) < Real.exp 1 := by
    have h := Real.exp_one_gt_d9
    linarith
  have hlog64 : Real.log (8 * ((8 : ℕ) : ℝ)) ≤ 5 := by
    have hpow : (8 * ((8 : ℕ) : ℝ)) < Real.exp 5 := by
      have h5 : (2.7 : ℝ) ^ 5 < (Real.exp 1) ^ 5 := by gcongr
      rw [← Real.exp_nat_mul] at h5
      norm_num at h5 ⊢
      linarith
    exact le_of_lt ((Real.log_lt_iff_lt_exp (by norm_num)).mpr hpow)
  have hΔ_half : (1 / 2 : ℝ) ≤ 1 - 2 * ((2 * (8 : ℕ) : ℝ) * Real.exp (-5)) :=
    OpenTheory.Generative.SequenceArchSeparation.inductionHead_margin_ge_half (M := 8) (by omega) hlog64
  have hΔ_pos : 0 < 1 - 2 * ((2 * (8 : ℕ) : ℝ) * Real.exp (-5)) :=
    lt_of_lt_of_le (by norm_num) hΔ_half
  have hlog16 : Real.log (2 * ((8 : ℕ) : ℝ)) < 3 := by
    have hpow : (2 * ((8 : ℕ) : ℝ)) < Real.exp 3 := by
      have h3 : (2.7 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := by gcongr
      rw [← Real.exp_nat_mul] at h3
      norm_num at h3 ⊢
      linarith
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hpow
  have hβ₂_gt :
      Real.log (2 * ((8 : ℕ) : ℝ)) / (1 - 2 * ((2 * (8 : ℕ) : ℝ) * Real.exp (-5))) < (6 : ℝ) := by
    have hlog16_nn : 0 ≤ Real.log (2 * ((8 : ℕ) : ℝ)) := Real.log_nonneg (by norm_num)
    have hle : Real.log (2 * ((8 : ℕ) : ℝ)) /
        (1 - 2 * ((2 * (8 : ℕ) : ℝ) * Real.exp (-5))) ≤ Real.log (2 * ((8 : ℕ) : ℝ)) / (1 / 2) :=
      div_le_div_of_nonneg_left hlog16_nn (by norm_num) hΔ_half
    have hdiv : Real.log (2 * ((8 : ℕ) : ℝ)) / (1 / 2) = 2 * Real.log (2 * ((8 : ℕ) : ℝ)) := by ring
    exact lt_of_le_of_lt hle (by rw [hdiv]; linarith)
  refine ⟨OpenTheory.Generative.SequenceArchSeparation.inductionHeadAttn 8 5 6, ?_, ?_⟩
  · have hc := OpenTheory.Generative.SequenceArchSeparation.inductionHeadAttn_params_independent_of_M 8 5 6
    simpa using hc
  · intro p
    exact (OpenTheory.Generative.SequenceArchSeparation.inductionHead_zero_classification_error
      (K := 8) (M := 8) (by omega) 5 6 (by norm_num) hΔ_pos hβ₂_gt p.toUniqueQuery).2

/-- Closed existential non-vacuity witness for Rung 3B (`ICLLinearAttentionGD`) on `d = 4, N = 16`,
certifying zero-init MSE `= 4`, Bayes-optimal `W*` MSE `= 20/21`, 6-step GD Frobenius distance
`≤ 1/100`, and 6-step GD MSE `< 1`. -/
theorem nativeICLLinearAttnWitness :
    ∃ (W : Matrix (Fin 4) (Fin 4) ℝ),
      OpenTheory.Generative.ICLLinearAttentionGD.iclPopMSE
        (OpenTheory.Generative.ICLLinearAttentionGD.gaussHermite6ICLMeasure 4 16 (by omega) (by omega))
        W = 20 / 21 ∧
      OpenTheory.Generative.ICLLinearAttentionGD.iclPopMSE
        (OpenTheory.Generative.ICLLinearAttentionGD.gaussHermite6ICLMeasure 4 16 (by omega) (by omega))
        0 = 4 ∧
      OpenTheory.Generative.ICLLinearAttentionGD.frobNormSq
        (OpenTheory.Generative.ICLLinearAttentionGD.witnessRegime4x16.popGDTraj (1 / 4) 6 - W) ≤
        1 / 100 ∧
      OpenTheory.Generative.ICLLinearAttentionGD.iclPopMSE
        (OpenTheory.Generative.ICLLinearAttentionGD.gaussHermite6ICLMeasure 4 16 (by omega) (by omega))
        (OpenTheory.Generative.ICLLinearAttentionGD.witnessRegime4x16.popGDTraj (1 / 4) 6) < 1 := by
  have hw := OpenTheory.Generative.ICLLinearAttentionGD.icl_concrete_witness_d4_N16
  let Wstar : Matrix (Fin 4) (Fin 4) ℝ :=
    OpenTheory.Generative.ICLLinearAttentionGD.witnessRegime4x16.WStar
  have hzero := hw.2.1
  have hopt := hw.2.2.1
  have hfrob := hw.2.2.2.1
  have hmse := hw.2.2.2.2.2
  exact ⟨Wstar, hopt, hzero, hfrob, hmse⟩

/-- Closed existential non-vacuity witness for Rung 5A (`EmpiricalBridgeCert` mod-17 coupled
localization + ridge stability certificate). -/
theorem nativeEmpiricalBridgeMod17Witness :
    ∃ (s : Setting (ZMod 17 × ZMod 17) (ZMod 17) (ZMod 17 → ℝ)
        OpenTheory.Bridge.Generative.EmpiricalBridgeCert.RidgeBall17 Unit 10000),
      s = OpenTheory.Bridge.Generative.EmpiricalBridgeCert.perturbedModAdd17Setting 1
            (OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget 1) ∧
      ((StatLean.StatisticalLearning.sampleLaw
          (ProbabilityTheory.uniformOn (Set.univ : Set (ZMod 17 × ZMod 17 × ZMod 17)))
          400000000000).prod s.sampling)
          {p | OpenTheory.Bridge.Accepts
              OpenTheory.Bridge.Generative.GroupLawTester.relabelGroupCheck
              (OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget 1) 0 p.1 ∧
            (8008 / 10000 : ℝ) < s.risk
              (OpenTheory.Bridge.Generative.EmpiricalBridgeCert.ridgeLearner17 1 p.2)} ≤
        ENNReal.ofReal (1 / 10) ∧
      ((8008 / 10000 : ℝ) < (16 / 17 : ℝ)) := by
  have hw := OpenTheory.Bridge.Generative.EmpiricalBridgeCert.perturbedModAdd17_end_to_end_cert
    1 (OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget 1)
  exact ⟨OpenTheory.Bridge.Generative.EmpiricalBridgeCert.perturbedModAdd17Setting 1
      (OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget 1),
    rfl, hw.1, hw.2.1⟩

/-- Closed existential non-vacuity witness for Rung 5A (`EmpiricalBridgeCert` coupled held-out +
two-sample IPM certificate). -/
theorem nativeEmpiricalBridgeDigitsWitness :
    ∃ (P Q : Measure (Bool × Bool)) (tests : Finset ((Bool × Bool) → ℝ)),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ tests.card ≤ 10 ∧
      (((StatLean.StatisticalLearning.sampleLaw P 397).prod
          (OpenTheory.Bridge.Sampling.twoSampleLaw P Q 397))
        {p | StatLean.StatisticalLearning.empRisk
              (fun (_ : Unit) (z : Bool × Bool) => if z.1 = z.2 then (0 : ℝ) else 1) p.1 () ≤
                (16 / 397 : ℝ) ∧
          OpenTheory.Bridge.Sampling.Accepts tests (ENNReal.ofReal (1 / 20)) p.2 ∧
          (1553 / 5000 : ℝ) < StatLean.StatisticalLearning.risk Q
            (fun (_ : Unit) (z : Bool × Bool) => if z.1 = z.2 then (0 : ℝ) else 1) ()} ≤
        ENNReal.ofReal (1 / 10)) ∧
      ((1553 / 5000 : ℝ) < (9 / 10 : ℝ)) := by
  let P : Measure (Bool × Bool) := ProbabilityTheory.uniformOn (Set.univ : Set (Bool × Bool))
  have hP : IsProbabilityMeasure P :=
    Population.Uniform.probability (rfl : Population.Uniform P)
  let loss : Unit → (Bool × Bool) → ℝ := fun _ z => if z.1 = z.2 then 0 else 1
  let tests : Finset ((Bool × Bool) → ℝ) := {loss ()}
  have hw := OpenTheory.Bridge.Generative.EmpiricalBridgeCert.digits8x8_bridge_cert_nonvacuous
    P P tests (by simp [tests])
    (fun t ht => by
      simp only [tests, Finset.mem_singleton] at ht
      subst ht
      exact measurable_of_countable _)
    (fun t ht z => by
      simp only [tests, Finset.mem_singleton] at ht
      subst ht
      by_cases h : z.1 = z.2 <;> simp [loss, h])
    loss (θ₀ := ()) (by simp [tests])
    (fun z => by by_cases h : z.1 = z.2 <;> simp [loss, h])
  exact ⟨P, P, tests, hP, hP, by simp [tests], hw.1, hw.2.1⟩

/-- Closed existential joint non-vacuity witness for the Unified Multi-Rung Predictive Master
Theorem (`Specs.Generative.PredictiveTheoryMaster`), instantiating all 5 rungs simultaneously
with `WellPosedSetting` at `(p = 67, q = 3)`. -/
theorem nativeFullPredictiveDLWitness :
    ∃ (arch : OpenTheory.Specs.Generative.ModArithMaster.TractableArch),
      WellPosedSetting
        (OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAddSetting 67 3 1 1 3500) ∧
      OpenTheory.Specs.Generative.PredictiveTheoryMaster.FullPredictiveDLWitness ∧
      OpenTheory.Specs.Generative.PredictiveTheoryMaster.FullPredictiveDLCert 67 3
        (1 : Equiv.Perm (ZMod 67)) (1 : Equiv.Perm (ZMod 3))
        (1 / 10) (1 / 4) (1 / 2) (1 / 4) (1 / 2) (1 / 600) ∧
      OpenTheory.Specs.Generative.ModArithMaster.Task1PredictiveCert
        arch 67 (1 : Equiv.Perm (ZMod 67))
        (1 / 10) (1 / 4) (1 / 2) (1 / 4) (1 / 2) (1 / 600) ∧
      OpenTheory.Specs.Generative.ModArithMaster.Task2PredictiveCert
        arch 67 3 (1 : Equiv.Perm (ZMod 67)) (1 : Equiv.Perm (ZMod 3))
        (1 / 10) (1 / 4) (1 / 2) (1 / 4) (1 / 2) (1 / 600) := by
  have hw := OpenTheory.Specs.Generative.PredictiveTheoryMaster.full_predictive_dl_nonvacuous_witness
  exact ⟨.quadMLP, hw.rung1_p67_wellposed, hw, hw.rung1_to_5_cert,
    hw.rung1_to_5_cert.rung1.task1_all_archs .quadMLP,
    hw.rung1_to_5_cert.rung1.task2_all_archs .quadMLP⟩

end OpenTheory.Specs.Generative

