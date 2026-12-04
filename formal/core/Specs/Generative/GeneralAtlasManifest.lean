import Foundations.Generative.AtlasMeta

/-! # Layer-1 General DL/SLT Theory & General Bridge Manifest (`Specs/Generative/GeneralAtlasManifest.lean`)

Thin, computable, zero-`MetaM`, `Init`-only pure-Lean `AtlasModuleManifest` allowing the
task-agnostic Layer-2 Generative Atlas Engine (`tools/generative/Engine/Discover.lean`) to
discover, contextualize, frontier-map, bracket, and kernel-certify all Layer-1 general deep
learning, singular learning theory, minimality countermodel, and general Bridge modules (PR 5)
with **ZERO** task hardcoding in `tools/generative/`.

Every Lean declaration string in this manifest is an untrusted discovery hint that
`Engine/KernelCert.lean` independently audits via `env.addDeclCore` + Tarjan SCC axiom audit.
-/

namespace OpenTheory.Specs.Generative.GeneralAtlasManifest

open OpenTheory.Generative

def atlasManifest : AtlasModuleManifest where
  manifestId := "core-general-dl-theory-and-bridge"
  scope := .coreGeneral
  coveredModules :=
    [ "Theory.Generative.FiniteWithoutReplacement",
      "Theory.Generative.EmpiricalRidgeAndSpectralGD",
      "Theory.Generative.CoupledStabilityAndRobustness",
      "Theory.Generative.ExpandedAssumptionsTheory",
      "Theory.Generative.ExpandedWitnesses",
      "Theory.Generative.SparseParityFeatureLearning",
      "Theory.Generative.ContinuousFeatureLearning",
      "Theory.Generative.MeasureStabilityTransfer",
      "Theory.Generative.SequenceArchSeparation",
      "Theory.Generative.ICLLinearAttentionGD",
      "Theory.Generative.DepthSeparationAndHierarchy",
      "Theory.Generative.GenerativeModelingTheory",
      "Theory.Generative.CoreDLWitnesses",
      "Theory.Generative.MinimalityCountermodels",
      "Bridge.Generative.TrainedTransferBridge",
      "Bridge.Generative.EmpiricalBridgeCert",
      "Bridge.Generative.BridgePropagation",
      "Bridge.Generative.Registry",
      "Specs.Generative.PredictiveTheoryMaster",
      "Specs.Generative.GeneralAtlasManifest" ]
  contexts :=
    [ { id := "ctx_training_dynamics"
        parentIds := ["ctx_metric"]
        activeStructs :=
          [ "NormedAddCommGroup[E]", "NormedSpace[ℝ, E]",
            "TwoLayerNet[d, m]", "MuPScaling[d, m]", "DescentPath[sample, path]" ]
        intrinsicCarriers :=
          [ "OpenTheory.TwoLayerNet", "OpenTheory.MuPScaling", "OpenTheory.DescentPath",
            "OpenTheory.FeatureStep.", "OpenTheory.DeepResidualScaling.", "OpenTheory.Attention",
            "OpenTheory.TransformerGeneralization.", "OpenTheory.ConvolutionalGeneralization.",
            "OpenTheory.TrainedRidge.", "OpenTheory.RidgeRisk.", "OpenTheory.KernelRidge.",
            "OpenTheory.MLP", "OpenTheory.PreconditionedDescent.", "OpenTheory.MultiStepSpectralBias.",
            "OpenTheory.TangentStep.", "OpenTheory.JointPLConvergence.", "OpenTheory.SpectralBias." ]
        scope := .coreGeneral
        description := "Normed training-dynamics context for muP scaling, gradient flow, feature learning, residual scaling, and neural optimization" },
      { id := "ctx_singular_slt"
        parentIds := ["ctx_borel_prob"]
        activeStructs :=
          [ "EuclideanSpace[ℝ, Fin n]", "TopologicalSpace[M]", "IsManifold[M]",
            "AnalyticOnNhd[ℝ, K, U]", "MeasureTheory.stdGaussian" ]
        intrinsicCarriers :=
          [ "OpenTheory.Singular.", "OpenTheory.Plateau.", "OpenTheory.RankTruncation.",
            "OpenTheory.Riccati.", "OpenTheory.BalancedFlow." ]
        scope := .coreGeneral
        description := "Real-analytic singular learning theory context for Hironaka RLCT existence and GD plateau end-to-end risk" },
      { id := "ctx_info_theory"
        parentIds := ["ctx_prob"]
        activeStructs :=
          [ "MeasurableSpace[X]", "MeasurableSpace[Y]", "IsFiniteMeasure[μ]", "IsFiniteMeasure[ν]",
            "InformationTheory.klDiv", "MeasureTheory.tvDist",
            "OpenTheory.Probability.tvDist", "OpenTheory.Probability.wasserstein1" ]
        intrinsicCarriers :=
          [ "InformationTheory.klDiv", "MeasureTheory.tvDist", "OpenTheory.Probability." ]
        scope := .coreGeneral
        description := "Information-theoretic divergence context reusing Mathlib klDiv, tvDist, Pinsker, Le Cam, and Wasserstein" },
      { id := "ctx_l3_contexts"
        parentIds := ["ctx_setting_wellposed"]
        activeStructs :=
          [ "WellPosedSetting[s]", "GuardedWithoutReplacement", "GuardedContaminated",
            "CoupledContext", "StreamContext", "MultiDistContext", "SaddleContext", "PairedContext",
            "Models.Grammar.Arch", "TorchLean.Optim" ]
        intrinsicCarriers :=
          [ "OpenTheory.Grammar.", "OpenTheory.Generative.Guarded",
            "OpenTheory.Generative.CoupledContext", "OpenTheory.Generative.StreamContext",
            "OpenTheory.Generative.SaddleContext", "OpenTheory.Generative.PairedContext",
            "OpenTheory.Generative.Optimizers", "OpenTheory.Exact.", "OpenTheory.QuantizedMLP." ]
        scope := .coreGeneral
        description := "Additive L3 context families, canonical disintegration, Models.Grammar architectures, and TorchLean optimizer adapters" },
      { id := "ctx_coupled_stability_robustness"
        parentIds := ["ctx_training_dynamics", "ctx_setting_bridge_near"]
        activeStructs :=
          [ "CoupledContext", "UniformLossStable", "PureDP", "EvalMixin" ]
        intrinsicCarriers :=
          [ "UniformLossStable", "PureDP", "MeasureStabilityTransfer", "EmpiricalRidge" ]
        scope := .coreGeneral
        description := "Finite-sample and general-measurable algorithmic stability, differential privacy, empirical ridge GD, coupled TV/Wasserstein transfer, and softmax calibration" },
      { id := "ctx_expanded_assumptions"
        parentIds := ["ctx_l3_contexts"]
        activeStructs :=
          [ "AddCommGroup[G]", "Fintype[G]", "AdvOnlineContext", "BlockSubsampledLaw",
            "ScaleContext", "AdaptContext", "GuardedSymmetricLabelNoise" ]
        intrinsicCarriers :=
          [ "AdvOnlineContext", "BlockSubsampledLaw", "ScaleContext", "AdaptContext",
            "GuardedSymmetricLabelNoise" ]
        scope := .coreGeneral
        description := "Expanded assumption families: finite abelian groups, adversarial online Halving/shattering, block-mixing non-IID, scaling laws, and domain adaptation" },
      { id := "ctx_feature_learning"
        parentIds := ["ctx_training_dynamics", "ctx_setting_iid"]
        activeStructs :=
          [ "TwoLayerNet", "HasDerivAt", "FeatureLearning" ]
        intrinsicCarriers :=
          [ "FeatureLearning", "FeatureLearningAdvantage", "Assumptions.Instances.Parity" ]
        scope := .coreGeneral
        description := "End-to-end unknown-feature discovery and lazy/NTK/CSQ separation across discrete sparse staircase parity and continuous muP feature learning" },
      { id := "ctx_generative_dro"
        parentIds := ["ctx_info_theory", "ctx_expanded_assumptions"]
        activeStructs :=
          [ "GenLatentContext", "GenMeasContext", "GenMetricContext", "GenDiffContext",
            "MultiDistContext", "InformationTheory.klDiv", "OpenTheory.Probability.wasserstein1" ]
        intrinsicCarriers :=
          [ "GenLatentContext", "GenMeasContext", "GenMetricContext", "GenDiffContext",
            "MultiDistContext", "GenerativeModelingTheory" ]
        scope := .coreGeneral
        description := "Generative modeling (ELBO, KL DPI, Wasserstein decoder, reverse-chain diffusion) and multi-distribution Group-DRO" },
      { id := "ctx_depth_hierarchy"
        parentIds := ["ctx_training_dynamics", "ctx_l3_contexts"]
        activeStructs :=
          [ "Models.Grammar.Arch", "IsPiecewiseAffine", "CostVector", "DeepResidualScaling.ResidualBranch" ]
        intrinsicCarriers :=
          [ "DepthSeparation", "HierTreeSpec", "ShallowReLUNet", "DeepReLUNet1D" ]
        scope := .coreGeneral
        description := "Exponential ReLU depth separation (Telgarsky sawtooth) and nonlinear hierarchical compositional function classes" },
      { id := "ctx_sequence_icl"
        parentIds := ["ctx_training_dynamics", "ctx_expanded_assumptions"]
        activeStructs :=
          [ "SeqContext", "ICLContext", "ScaleContext", "UniformLossStable" ]
        intrinsicCarriers :=
          [ "SeqContext", "ICLContext", "SequenceArchSeparation", "ICLLinearAttentionGD" ]
        scope := .coreGeneral
        description := "Variable-length sequence architecture separation (2-layer causal Attention vs SSM) and emergent in-context linear-attention GD dynamics" } ]
  witnesses :=
    [ -- CoreDLWitnesses (nonlinear MLP, preconditioned descent, spectral bias, kernel ridge, CNN, SLT)
      { witnessDecl := "OpenTheory.Generative.CoreDLWitnesses.witness_mlp_contractive_and_sharpness"
        contextId := "ctx_training_dynamics"
        targetDecls :=
          [ "OpenTheory.MLPContractive.contractive_norm_le",
            "OpenTheory.MLPLocalSharpness.mlp_safe_step_objective_descent",
            "OpenTheory.MLPLocalSharpness.mlp_adaptive_step_optimal_drop" ]
        notes := "Concrete TwoLayerNet contractive and local-sharpness safe-step witness" },
      { witnessDecl := "OpenTheory.Generative.CoreDLWitnesses.witness_mlp_batch_risk_and_ridge"
        contextId := "ctx_training_dynamics"
        targetDecls :=
          [ "OpenTheory.MLPContractive.contractive_batch_trained_ridge_gap",
            "OpenTheory.MLPBatchRisk.batch_trained_expected_mse" ]
        notes := "Concrete nonlinear 2-layer MLP batch risk and ridge gap witness" },
      { witnessDecl := "OpenTheory.Generative.CoreDLWitnesses.witness_trajectory_generalization_and_covering"
        contextId := "ctx_training_dynamics"
        targetDecls :=
          [ "OpenTheory.TrajectoryGeneralization.contractive_trajectory_generalization_tail",
            "OpenTheory.Covering.uniform_deviation_tail" ]
        notes := "Concrete trajectory generalization and covering-number uniform deviation witness" },
      { witnessDecl := "OpenTheory.Generative.CoreDLWitnesses.witness_tangent_step_and_pl"
        contextId := "ctx_training_dynamics"
        targetDecls :=
          [ "OpenTheory.TangentStep.ntk_tangent_gap",
            "OpenTheory.TangentStep.mup_tangent_gap" ]
        notes := "Concrete NTK/muP tangent step and joint PL convergence witness" },
      { witnessDecl := "OpenTheory.Generative.CoreDLWitnesses.witness_preconditioned_descent_anisotropic"
        contextId := "ctx_training_dynamics"
        targetDecls :=
          [ "OpenTheory.PreconditionedDescent.anisotropic_sharpness_descent",
            "OpenTheory.PreconditionedDescent.signGD_strictly_beats_scalar_sgd",
            "OpenTheory.PreconditionedDescent.preconditioned_pl_geometric_convergence" ]
        notes := "Concrete 2D anisotropic curvature witness (S = (1, 100), g = (1, 1))" },
      { witnessDecl := "OpenTheory.Generative.CoreDLWitnesses.witness_multistep_spectral_bias"
        contextId := "ctx_training_dynamics"
        targetDecls :=
          [ "OpenTheory.MultiStepSpectralBias.spectral_bias_alignment_cont_ge",
            "OpenTheory.MultiStepSpectralBias.multistep_kernel_growth_improves_ridge_mse" ]
        notes := "Concrete multi-step spectral bias alignment witness" },
      { witnessDecl := "OpenTheory.Generative.CoreDLWitnesses.witness_kernel_ridge_and_prediction_gap"
        contextId := "ctx_training_dynamics"
        targetDecls :=
          [ "OpenTheory.KernelRidge.fixed_design_kernel_mse" ]
        notes := "Concrete fixed-design kernel ridge MSE and prediction-gap witness" },
      { witnessDecl := "OpenTheory.Generative.CoreDLWitnesses.witness_resnet_contraction_and_attention_risk"
        contextId := "ctx_training_dynamics"
        targetDecls :=
          [ "OpenTheory.ConvolutionalGeneralization.cnn_vs_mlp_sample_complexity_ratio" ]
        notes := "Concrete ResNet contraction, CNN locality, and attention risk witness" },
      { witnessDecl := "OpenTheory.Generative.CoreDLWitnesses.witness_context_canonical_and_model_bridge"
        contextId := "ctx_l3_contexts"
        targetDecls :=
          [ "OpenTheory.Assumptions.Canonical.population_canonical",
            "OpenTheory.Generative.seqRollout_canonical",
            "OpenTheory.Generative.exactReluMLP_eq_grammar_and_torch_mlp",
            "OpenTheory.Generative.twoLayerNet_eq_torch_legacyForward" ]
        notes := "Concrete L3 canonical disintegration and Grammar/Torch/TwoLayerNet bridge witness" },
      { witnessDecl := "OpenTheory.Generative.CoreDLWitnesses.witness_opNorm_subGaussian"
        contextId := "ctx_training_dynamics"
        targetDecls :=
          [ "OpenTheory.subGaussianOpTail_mono" ]
        notes := "Concrete sub-Gaussian operator-norm tail monotonicity witness" },
      { witnessDecl := "OpenTheory.Generative.CoreDLWitnesses.witness_singular_analytic_rlct"
        contextId := "ctx_singular_slt"
        targetDecls :=
          [ "OpenTheory.Singular.exists_isRLCT" ]
        notes := "Exact real-analytic quadratic SLT witness K(x) = (x 0)^2 with compactly supported hat prior on EuclideanSpace ℝ (Fin 1)" },
      { witnessDecl := "OpenTheory.Generative.CoreDLWitnesses.witness_singular_analytic_rlct_applies"
        contextId := "ctx_singular_slt"
        targetDecls :=
          [ "OpenTheory.Singular.exists_isRLCT" ]
        notes := "Direct kernel application of OpenTheory.Singular.exists_isRLCT to witness_singular_analytic_rlct" },
      -- ExpandedWitnesses (matrix factorization, Bool stability, softmax calibration, PureDP, finite abelian groups)
      { witnessDecl := "OpenTheory.Generative.ExpandedWitnesses.witness_coupled_matrix_factor_balance_and_convergence"
        contextId := "ctx_coupled_stability_robustness"
        targetDecls :=
          [ "OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.matrixFactor_balance_conserved",
            "OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.coupled_matrix_factor_balance_and_convergence" ]
        notes := "Rank-1 orthonormal SVD logistic ODE flow + discrete balanced GD witness" },
      { witnessDecl := "OpenTheory.Generative.ExpandedWitnesses.witness_uniformStability_and_near_transfer_bool"
        contextId := "ctx_coupled_stability_robustness"
        targetDecls :=
          [ "OpenTheory.Generative.CoupledStabilityAndRobustness.uniformStability_expected_genGap_le",
            "OpenTheory.Generative.CoupledStabilityAndRobustness.trained_learner_stability_near_transfer",
            "OpenTheory.Generative.CoupledStabilityAndRobustness.ridge_trained_learner_n_independent_near_transfer" ]
        notes := "Concrete Bool n=2 empirical ridge stability and n-independent NearTransfer witness" },
      { witnessDecl := "OpenTheory.Generative.ExpandedWitnesses.witness_softmaxCE_calibration_bool"
        contextId := "ctx_coupled_stability_robustness"
        targetDecls :=
          [ "OpenTheory.Generative.CoupledStabilityAndRobustness.zeroOne_le_softmaxCE_div_log2",
            "OpenTheory.Generative.CoupledStabilityAndRobustness.popZeroOneRisk_le_popSoftmaxCE_div_log2_fintype" ]
        notes := "Concrete Bool softmax cross-entropy to 0-1 calibration and ZMod 2 tightness witness" },
      { witnessDecl := "OpenTheory.Generative.ExpandedWitnesses.witness_pureDP_generalization_and_transfer"
        contextId := "ctx_coupled_stability_robustness"
        targetDecls :=
          [ "OpenTheory.Generative.CoupledStabilityAndRobustness.pureDP_expected_genGap_le",
            "OpenTheory.Generative.CoupledStabilityAndRobustness.pureDP_expected_genGap_le_linear",
            "OpenTheory.Generative.CoupledStabilityAndRobustness.pureDP_trained_learner_near_transfer" ]
        notes := "Non-constant (1/2)-DP randomized response mechanism on Fin 2 → Bool" },
      { witnessDecl := "OpenTheory.Generative.ExpandedWitnesses.witness_abelian_xorHypercube_d3"
        contextId := "ctx_expanded_assumptions"
        targetDecls :=
          [ "OpenTheory.Generative.ExpandedAssumptionsTheory.xorHypercube_aut_card_ge_factorial",
            "OpenTheory.Generative.ExpandedAssumptionsTheory.group_withoutReplacement_pac_bound" ]
        notes := "General finite abelian group witness G = (Fin 3 → ZMod 2) (Boolean XOR hypercube)" },
      { witnessDecl := "OpenTheory.Generative.ExpandedWitnesses.witness_abelian_prodZMod_3_5"
        contextId := "ctx_expanded_assumptions"
        targetDecls :=
          [ "OpenTheory.Generative.ExpandedAssumptionsTheory.card_prodZMod_hypothesisClass_mul_le",
            "OpenTheory.Generative.ExpandedAssumptionsTheory.group_withoutReplacement_pac_bound" ]
        notes := "General product abelian group witness G = ZMod 3 × ZMod 5" },
      -- Rung 2–5 feature learning, sequence/ICL, depth/hierarchy, continuous stability, generative/DRO, Bridge witnesses
      { witnessDecl := "OpenTheory.Generative.SparseParityFeatureLearning.witness_d32_k3_feature_learning_vs_lazy_separation"
        contextId := "ctx_feature_learning"
        targetDecls :=
          [ "OpenTheory.Generative.SparseParityFeatureLearning.staircase_sample_complexity_generalization",
            "OpenTheory.Generative.SparseParityFeatureLearning.fixed_feature_staircase_worstCase_mse_lower_bound",
            "OpenTheory.Generative.SparseParityFeatureLearning.csq_query_complexity_lower_bound" ]
        notes := "Concrete d = 32, k = 3 sparse staircase parity S-blind GD vs lazy/CSQ separation witness" },
      { witnessDecl := "OpenTheory.Generative.ContinuousFeatureLearning.continuous_r8_feature_learning_witness"
        contextId := "ctx_feature_learning"
        targetDecls :=
          [ "OpenTheory.Generative.ContinuousFeatureLearning.mup_one_step_continuous_alignment_prob",
            "OpenTheory.Generative.ContinuousFeatureLearning.fixed_rank_subspace_worst_case_lower_bound" ]
        notes := "Concrete Unif([-sqrt 3, sqrt 3]^8) continuous muP vs lazy NTK/fixed-rank witness" },
      { witnessDecl := "OpenTheory.Generative.MeasureStabilityTransfer.continuous_real_stability_and_transfer_witness"
        contextId := "ctx_coupled_stability_robustness"
        targetDecls :=
          [ "OpenTheory.Generative.MeasureStabilityTransfer.uniformStability_expected_genGap_le_general",
            "OpenTheory.Generative.MeasureStabilityTransfer.ridge_trained_learner_wasserstein1_n_independent_transfer" ]
        notes := "Zero-[Fintype] continuous ℝ stability, TV, and n-independent Wasserstein-1 transfer witness" },
      { witnessDecl := "OpenTheory.Generative.MeasureStabilityTransfer.continuous_real_pureDP_witness"
        contextId := "ctx_coupled_stability_robustness"
        targetDecls :=
          [ "OpenTheory.Generative.MeasureStabilityTransfer.pureDPKernel_trained_learner_near_transfer_general" ]
        notes := "Continuous-space ℝ Markov-kernel (1/2)-PureDP generalization witness" },
      { witnessDecl := "OpenTheory.Generative.SequenceArchSeparation.associative_recall_concrete_witness_8_8"
        contextId := "ctx_sequence_icl"
        targetDecls :=
          [ "OpenTheory.Generative.SequenceArchSeparation.inductionHead_zero_classification_error",
            "OpenTheory.Generative.SequenceArchSeparation.finiteState_ssm_card_lower_bound",
            "OpenTheory.Generative.SequenceArchSeparation.linearReadout_ssm_exact_dim_lower_bound" ]
        notes := "Concrete K = 8, M = 8 2-layer causal Attention vs fixed-state SSM separation witness" },
      { witnessDecl := "OpenTheory.Generative.ICLLinearAttentionGD.icl_concrete_witness_d4_N16"
        contextId := "ctx_sequence_icl"
        targetDecls :=
          [ "OpenTheory.Generative.ICLLinearAttentionGD.popGDTraj_convergence",
            "OpenTheory.Generative.ICLLinearAttentionGD.icl_emergent_scaling_law",
            "OpenTheory.Generative.ICLLinearAttentionGD.iclPopMSE_gaussian_kurtosis_minimizer" ]
        notes := "Concrete d = 4, N = 16 Gauss-Hermite (κ₄ = 3) linear-attention ICL GD witness" },
      { witnessDecl := "OpenTheory.Generative.DepthSeparationAndHierarchy.witness_telgarsky_depth6_width10"
        contextId := "ctx_depth_hierarchy"
        targetDecls :=
          [ "OpenTheory.Generative.DepthSeparationAndHierarchy.sawtoothArch_zero_error_and_cost",
            "OpenTheory.Generative.DepthSeparationAndHierarchy.telgarsky_exponential_depth_separation_shallow" ]
        notes := "Concrete D = 6 vs width-10 shallow ReLU Telgarsky sawtooth separation witness" },
      { witnessDecl := "OpenTheory.Generative.DepthSeparationAndHierarchy.witness_hierTree_depth3_dim8_separation"
        contextId := "ctx_depth_hierarchy"
        targetDecls :=
          [ "OpenTheory.Generative.DepthSeparationAndHierarchy.hierTree_compositional_upper_bound",
            "OpenTheory.Generative.DepthSeparationAndHierarchy.hierTree_low_degree_orthogonality_and_mse" ]
        notes := "Concrete D = 3, N = 8 nonlinear hierarchical tree vs degree-<8 separation witness" },
      { witnessDecl := "OpenTheory.Generative.GenerativeModelingTheory.witness_genLatent_elbo_pinsker_zmod2"
        contextId := "ctx_generative_dro"
        targetDecls :=
          [ "OpenTheory.Generative.GenerativeModelingTheory.elbo_exact_decomposition",
            "OpenTheory.Generative.GenerativeModelingTheory.genLatent_tv_and_expectation_bound" ]
        notes := "Concrete ZMod 2 latent-variable ELBO decomposition and Pinsker TV witness" },
      { witnessDecl := "OpenTheory.Generative.GenerativeModelingTheory.witness_multiDist_groupDRO_pac_fin2"
        contextId := "ctx_generative_dro"
        targetDecls :=
          [ "OpenTheory.Generative.GenerativeModelingTheory.multiDist_worstGroup_pac_bound",
            "OpenTheory.Generative.GenerativeModelingTheory.multiDist_erm_vs_dro_factorK_separation" ]
        notes := "Concrete K = 2 multi-distribution Group-DRO PAC and factor-K separation witness" },
      { witnessDecl := "OpenTheory.Bridge.Generative.TrainedTransferBridge.witness_bridge_trained_near_region"
        contextId := "ctx_setting_bridge_near"
        targetDecls :=
          [ "OpenTheory.Bridge.Generative.TrainedTransferBridge.bridge_trained_learner_near_region_transfer" ]
        notes := "Concrete ZMod 5 × ZMod 5 → ZMod 5 IID Setting in Near (1/4) T \\ TaskIn T with (1/4)-stable ridge learner" },
      { witnessDecl := "OpenTheory.Bridge.Generative.EmpiricalBridgeCert.digits8x8_bridge_cert_nonvacuous"
        contextId := "ctx_setting_bridge_near"
        targetDecls :=
          [ "OpenTheory.Bridge.Generative.EmpiricalBridgeCert.empirical_bridge_end_to_end_guarantee",
            "OpenTheory.Bridge.Generative.EmpiricalBridgeCert.ridge_vs_naive_tv_strict_separation" ]
        notes := "Concrete real-data digits-8x8 (train = 1400, heldout = 397) coupled Clopper-Pearson + IPM certificate" },
      { witnessDecl := "OpenTheory.Bridge.Generative.BridgePropagation.witness_bridgeProp_computable_whitebox"
        contextId := "ctx_setting_bridge_near"
        targetDecls :=
          [ "OpenTheory.Bridge.Generative.BridgePropagation.bridge_whitebox_nat_costVector_budget",
            "OpenTheory.Bridge.Generative.BridgePropagation.bridge_whitebox_rat_twoLayerNet_hyperparams",
            "OpenTheory.Bridge.Generative.BridgePropagation.bridge_whitebox_rat_trajectoryBall",
            "OpenTheory.Bridge.Generative.BridgePropagation.bridge_whitebox_rat_preconditioned_curvature",
            "OpenTheory.Bridge.Generative.BridgePropagation.bridge_whitebox_finite_class_card" ]
        notes := "Domain-matched computable white-box Bridge propagation witness" },
      { witnessDecl := "OpenTheory.Bridge.Generative.BridgePropagation.witness_bridgeProp_extended_whitebox"
        contextId := "ctx_setting_bridge_near"
        targetDecls :=
          [ "OpenTheory.Bridge.Generative.BridgePropagation.bridge_whitebox_nat_arith_decidable",
            "OpenTheory.Bridge.Generative.BridgePropagation.bridge_whitebox_finiteState_ar" ]
        notes := "Domain-matched extended computable Nat-arith and finite-state AR white-box witness" },
      { witnessDecl := "OpenTheory.Bridge.Generative.BridgePropagation.witness_bridgeProp_shift_invariance"
        contextId := "ctx_setting_bridge_near"
        targetDecls :=
          [ "OpenTheory.Bridge.Generative.BridgePropagation.bridge_testable_group_shift_invariance" ]
        notes := "Domain-matched group shift-invariance black-box query testability witness" },
      { witnessDecl := "OpenTheory.Bridge.Generative.BridgePropagation.witness_bridgeProp_wb_bb_coupled"
        contextId := "ctx_setting_bridge_near"
        targetDecls :=
          [ "OpenTheory.Bridge.Generative.BridgePropagation.bridge_whitebox_plus_blackbox_coupled" ]
        notes := "Domain-matched coupled white-box + black-box product-space union witness" },
      { witnessDecl := "OpenTheory.Specs.Generative.PredictiveTheoryMaster.full_predictive_dl_nonvacuous_witness"
        contextId := "ctx_feature_learning"
        targetDecls :=
          [ "OpenTheory.Specs.Generative.PredictiveTheoryMaster.full_predictive_dl_theorem" ]
        notes := "Joint multi-rung concrete non-vacuity witness across Rungs 2–5 and real digits-8x8" } ]
  countermodels :=
    [ -- 6 CoreDLWitnesses drop-one countermodels
      { id := "nseq_disproved_precond_pl_drop_pl"
        counterDecl := "OpenTheory.Generative.CoreDLWitnesses.disproved_preconditioned_pl_drop_pl"
        contextId := "ctx_training_dynamics"
        targetSequentDecl := "OpenTheory.PreconditionedDescent.preconditioned_pl_geometric_convergence"
        droppedPremiseIdx := some 5
        droppedPremiseHead := "hPL"
        witnessSummary := "Dropping preconditioned PL stalls optimal diagonal preconditioned descent at a flat non-minimum stationary point" },
      { id := "nseq_disproved_descent_drop_safe_step"
        counterDecl := "OpenTheory.Generative.CoreDLWitnesses.disproved_descent_drop_safe_step"
        contextId := "ctx_training_dynamics"
        targetSequentDecl := "OpenTheory.MLPLocalSharpness.mlp_safe_step_objective_descent"
        droppedPremiseHead := "2 /"
        witnessSummary := "Dropping eta <= 2 / S_safe on unitMLP1 drives batchRegularizedObjective from 1/2 to 5/2 on step 1" },
      { id := "nseq_disproved_mlpContractive_drop_rate"
        counterDecl := "OpenTheory.Generative.CoreDLWitnesses.disproved_mlpContractive_drop_rate_lt_one"
        contextId := "ctx_training_dynamics"
        targetSequentDecl := "OpenTheory.MLPContractive.contractive_norm_le"
        droppedPremiseHead := "nonlinearRate"
        witnessSummary := "Dropping nonlinearRate < 1 (eta = 1, lam = 1/2) breaks the horizon-free contractive envelope" },
      { id := "nseq_disproved_covering_drop_bounded01"
        counterDecl := "OpenTheory.Generative.CoreDLWitnesses.disproved_covering_drop_bounded01"
        contextId := "ctx_training_dynamics"
        targetSequentDecl := "OpenTheory.Covering.uniform_deviation_tail"
        droppedPremiseHead := "Set.Icc"
        witnessSummary := "Dropping [0, 1] loss boundedness breaks the Hoeffding covering uniform-deviation tail" },
      { id := "nseq_disproved_cnn_drop_locality"
        counterDecl := "OpenTheory.Generative.CoreDLWitnesses.disproved_cnn_separation_drop_locality"
        contextId := "ctx_training_dynamics"
        targetSequentDecl := "OpenTheory.ConvolutionalGeneralization.cnn_vs_mlp_sample_complexity_ratio"
        droppedPremiseIdx := some 2
        droppedPremiseHead := "hkd"
        witnessSummary := "Dropping convolutional kernel locality k < d collapses archComplexity ratio to 1" },
      -- 32 MinimalityCountermodels drop-one countermodels
      { id := "nseq_disproved_bayesRisk_drop_zeroOne"
        counterDecl := "OpenTheory.Generative.MinimalityCountermodels.cm_bayesRisk_drop_zeroOne"
        contextId := "ctx_setting_iid"
        targetSequentDecl := "OpenTheory.Assumptions.Setting.bayesRisk_le_zero"
        droppedPremiseHead := "ZeroOne"
        witnessSummary := "Dropping Objective.ZeroOne (constant-1 loss) makes bayesRisk strictly positive" },
      { id := "nseq_disproved_ennRisk_drop_nonneg"
        counterDecl := "OpenTheory.Generative.MinimalityCountermodels.cm_ennRisk_drop_nonneg"
        contextId := "ctx_setting_iid"
        targetSequentDecl := "OpenTheory.Generative.ennRisk_eq_ofReal_risk"
        droppedPremiseHead := "0 ≤"
        witnessSummary := "Dropping nonnegativity of loss makes ennRisk disagree with ENNReal.ofReal risk" },
      { id := "nseq_disproved_guarded_contaminated_prob_drop_guard"
        counterDecl := "OpenTheory.Generative.MinimalityCountermodels.cm_guarded_contaminated_prob_drop_guard"
        contextId := "ctx_l3_contexts"
        targetSequentDecl := "OpenTheory.Generative.GuardedContaminated.isProbabilityMeasure"
        droppedPremiseHead := "GuardedContaminated"
        witnessSummary := "Dropping ε ≤ 1 guard in GuardedContaminated breaks IsProbabilityMeasure" },
      { id := "nseq_disproved_cnn_sample_ratio_drop_c_pos"
        counterDecl := "OpenTheory.Generative.MinimalityCountermodels.cm_cnn_sample_ratio_drop_c_pos"
        contextId := "ctx_training_dynamics"
        targetSequentDecl := "OpenTheory.ConvolutionalGeneralization.cnn_vs_mlp_sample_complexity_ratio"
        droppedPremiseIdx := some 0
        droppedPremiseHead := "hc"
        witnessSummary := "Dropping 0 < c (c = 0) collapses archComplexity to 0 and breaks the sample-complexity ratio" },
      { id := "nseq_disproved_cnn_sample_ratio_drop_C_axis_gt_one"
        counterDecl := "OpenTheory.Generative.MinimalityCountermodels.cm_cnn_sample_ratio_drop_C_axis_gt_one"
        contextId := "ctx_training_dynamics"
        targetSequentDecl := "OpenTheory.ConvolutionalGeneralization.cnn_vs_mlp_sample_complexity_ratio"
        droppedPremiseIdx := some 3
        droppedPremiseHead := "hC"
        witnessSummary := "Dropping 1 < C_axis (C_axis = 1) makes log C_axis = 0 and collapses the sample-complexity ratio" },
      { id := "nseq_disproved_pinsker_drop_prob_left"
        counterDecl := "OpenTheory.Generative.MinimalityCountermodels.cm_pinsker_drop_prob_left"
        contextId := "ctx_info_theory"
        targetSequentDecl := "OpenTheory.Probability.pinsker_ineq"
        droppedPremiseIdx := some 0
        droppedPremiseHead := "IsProbabilityMeasure(v0:Measure)"
        witnessSummary := "Dropping IsProbabilityMeasure on left measure breaks Pinsker's inequality" },
      { id := "nseq_disproved_pinsker_drop_prob_right"
        counterDecl := "OpenTheory.Generative.MinimalityCountermodels.cm_pinsker_drop_prob_right"
        contextId := "ctx_info_theory"
        targetSequentDecl := "OpenTheory.Probability.pinsker_ineq"
        droppedPremiseIdx := some 1
        droppedPremiseHead := "IsProbabilityMeasure(v1:Measure)"
        witnessSummary := "Dropping IsProbabilityMeasure on right measure breaks Pinsker's inequality" },
      { id := "nseq_disproved_law_prob_drop_pop_prob"
        counterDecl := "OpenTheory.Generative.MinimalityCountermodels.cm_law_prob_drop_pop_prob"
        contextId := "ctx_setting_wellposed"
        targetSequentDecl := "OpenTheory.Regions.isProbabilityMeasure_law"
        droppedPremiseHead := "Population.Probability"
        witnessSummary := "Dropping Population.Probability (zero population) collapses dataLaw to zero measure" },
      { id := "nseq_disproved_law_prob_drop_markov"
        counterDecl := "OpenTheory.Generative.MinimalityCountermodels.cm_law_prob_drop_markov"
        contextId := "ctx_setting_wellposed"
        targetSequentDecl := "OpenTheory.Regions.isProbabilityMeasure_law"
        droppedPremiseHead := "IsMarkovKernel"
        witnessSummary := "Dropping IsMarkovKernel (zero kernel) collapses dataLaw to zero measure" },
      { id := "nseq_disproved_identifiable_law_drop_n_pos"
        counterDecl := "OpenTheory.Generative.MinimalityCountermodels.cm_identifiable_law_drop_n_pos"
        contextId := "ctx_setting_iid"
        targetSequentDecl := "OpenTheory.Regions.identifiable_law"
        droppedPremiseIdx := some 0
        droppedPremiseHead := "hn"
        witnessSummary := "Dropping 0 < n (n = 0 empty sample) collapses IID sampling laws of distinct data laws to dirac Fin.elim0" },
      { id := "nseq_disproved_identifiable_population_drop_n_pos"
        counterDecl := "OpenTheory.Generative.MinimalityCountermodels.cm_identifiable_population_drop_n_pos"
        contextId := "ctx_setting_iid"
        targetSequentDecl := "OpenTheory.Regions.identifiable_population"
        droppedPremiseIdx := some 0
        droppedPremiseHead := "hn"
        witnessSummary := "Dropping 0 < n (n = 0 empty sample) collapses IID sampling laws of distinct populations" },
      { id := "nseq_disproved_identifiable_task_uniform_drop_n_pos"
        counterDecl := "OpenTheory.Generative.MinimalityCountermodels.cm_identifiable_task_uniform_drop_n_pos"
        contextId := "ctx_setting_iid"
        targetSequentDecl := "OpenTheory.Regions.identifiable_task_of_uniform"
        droppedPremiseIdx := some 1
        droppedPremiseHead := "hn"
        witnessSummary := "Dropping 0 < n (n = 0 empty sample) makes distinct tasks on uniform Bool population indistinguishable" },
      { id := "nseq_disproved_statBridge_excessRisk_drop_dev"
        counterDecl := "OpenTheory.Generative.MinimalityCountermodels.cm_statBridge_excessRisk_drop_dev"
        contextId := "ctx_setting_iid"
        targetSequentDecl := "OpenTheory.Population.supervised_excessRisk_le"
        droppedPremiseIdx := some 1
        droppedPremiseHead := "hdev"
        witnessSummary := "Dropping uniform deviation bound breaks ERM excess-risk bound 2 * ε" },
      { id := "nseq_disproved_statBridge_excessRisk_drop_erm"
        counterDecl := "OpenTheory.Generative.MinimalityCountermodels.cm_statBridge_excessRisk_drop_erm"
        contextId := "ctx_setting_iid"
        targetSequentDecl := "OpenTheory.Population.supervised_excessRisk_le"
        droppedPremiseIdx := some 0
        droppedPremiseHead := "hopt"
        witnessSummary := "Dropping approximate ERM optimality breaks excess-risk bound 2 * ε" },
      { id := "nseq_disproved_zeroOne_bounded01_drop_zeroOne"
        counterDecl := "OpenTheory.Generative.MinimalityCountermodels.cm_zeroOne_bounded01_drop_zeroOne"
        contextId := "ctx_setting_iid"
        targetSequentDecl := "OpenTheory.Assumptions.Objective.ZeroOne.bounded01"
        droppedPremiseHead := "ZeroOne"
        witnessSummary := "Dropping Objective.ZeroOne (constant-2 loss) refutes Objective.Bounded01" },
      { id := "nseq_disproved_bounded01_nonneg_drop_bounded01"
        counterDecl := "OpenTheory.Generative.MinimalityCountermodels.cm_bounded01_nonneg_drop_bounded01"
        contextId := "ctx_setting_iid"
        targetSequentDecl := "OpenTheory.Assumptions.Objective.Bounded01.nonneg"
        droppedPremiseHead := "Bounded01"
        witnessSummary := "Dropping Objective.Bounded01 (constant -1 loss) refutes Objective.Nonneg" },
      { id := "nseq_disproved_softmaxCE_margin_drop_lt_log2"
        counterDecl := "OpenTheory.Generative.MinimalityCountermodels.cm_softmaxCE_margin_drop_lt_log2"
        contextId := "ctx_coupled_stability_robustness"
        targetSequentDecl := "OpenTheory.Generative.CoupledStabilityAndRobustness.softmaxCE_controls_zeroOne_margin"
        droppedPremiseHead := "softmaxCELoss"
        witnessSummary := "Dropping softmaxCELoss < log 2 (tied logits [0, 0] giving CE = log 2) breaks strict argmax margin" },
      { id := "nseq_disproved_adamW_eq_adam_drop_wd_zero"
        counterDecl := "OpenTheory.Generative.MinimalityCountermodels.cm_adamW_eq_adam_drop_wd_zero"
        contextId := "ctx_l3_contexts"
        targetSequentDecl := "OpenTheory.Generative.adamWAlgorithm_zero_wd_eq_adam_params"
        droppedPremiseHead := "weightDecay = 0"
        witnessSummary := "Dropping weightDecay = 0 (weightDecay = 1) separates AdamW decoupled decay from Adam" },
      { id := "nseq_disproved_grammar_mlp_posHom_drop_bias_zero"
        counterDecl := "OpenTheory.Generative.MinimalityCountermodels.cm_grammar_mlp_posHom_drop_bias_zero"
        contextId := "ctx_l3_contexts"
        targetSequentDecl := "OpenTheory.Grammar.Properties.mlp_isPositivelyHomogeneous"
        droppedPremiseIdx := some 0
        droppedPremiseHead := "v_Tensor_1 = 0"
        witnessSummary := "Dropping first-layer zero-bias b₁ = 0 breaks positive homogeneity of Grammar MLP" },
      { id := "nseq_disproved_grammar_mlp_posHom_drop_bias2"
        counterDecl := "OpenTheory.Generative.MinimalityCountermodels.cm_grammar_mlp_posHom_drop_bias2"
        contextId := "ctx_l3_contexts"
        targetSequentDecl := "OpenTheory.Grammar.Properties.mlp_isPositivelyHomogeneous"
        droppedPremiseIdx := some 1
        droppedPremiseHead := "v_Tensor_3 = 0"
        witnessSummary := "Dropping second-layer zero-bias b₂ = 0 breaks positive homogeneity of Grammar MLP" },
      { id := "nseq_disproved_mvPolynomial_parity_drop_deg_lt"
        counterDecl := "OpenTheory.Generative.MinimalityCountermodels.cm_mvPolynomial_parity_drop_deg_lt"
        contextId := "ctx_feature_learning"
        targetSequentDecl := "OpenTheory.Generative.SparseParityFeatureLearning.mvPolynomial_lt_parity_mse_lower_bound"
        droppedPremiseHead := "totalDegree"
        witnessSummary := "Dropping totalDegree < k allows degree-k monomial to match k-parity with 0 MSE" },
      { id := "nseq_disproved_degree_kernel_parity_drop_deg_lt"
        counterDecl := "OpenTheory.Generative.MinimalityCountermodels.cm_degree_kernel_parity_drop_deg_lt"
        contextId := "ctx_feature_learning"
        targetSequentDecl := "OpenTheory.Generative.SparseParityFeatureLearning.degree_lt_kernel_parity_mse_lower_bound"
        droppedPremiseHead := "totalDegree"
        witnessSummary := "Dropping totalDegree < k allows degree-k polynomial kernel predictor to achieve 0 MSE on k-parity" },
      { id := "nseq_disproved_twoLayerAttn_causal_drop_lt"
        counterDecl := "OpenTheory.Generative.MinimalityCountermodels.cm_twoLayerAttn_causal_drop_lt"
        contextId := "ctx_sequence_icl"
        targetSequentDecl := "OpenTheory.Generative.SequenceArchSeparation.twoLayerAttn_strictly_causal"
        droppedPremiseHead := "<"
        witnessSummary := "Dropping strict causal prefix condition allows future token edits to alter outputs" },
      { id := "nseq_disproved_iclPopMSE_gaussian_drop_kurtosis"
        counterDecl := "OpenTheory.Generative.MinimalityCountermodels.cm_iclPopMSE_gaussian_drop_kurtosis"
        contextId := "ctx_sequence_icl"
        targetSequentDecl := "OpenTheory.Generative.ICLLinearAttentionGD.iclPopMSE_gaussian_kurtosis_minimizer"
        droppedPremiseHead := "κ₄ = 3"
        witnessSummary := "Dropping Gaussian kurtosis κ₄ = 3 (Rademacher κ₄ = 1) shifts the optimal linear-attention scale" },
      { id := "nseq_disproved_multiDist_erm_vs_dro_drop_ge2"
        counterDecl := "OpenTheory.Generative.MinimalityCountermodels.cm_multiDist_erm_vs_dro_drop_ge2"
        contextId := "ctx_generative_dro"
        targetSequentDecl := "OpenTheory.Generative.GenerativeModelingTheory.multiDist_erm_vs_dro_factorK_separation"
        droppedPremiseHead := "2 ≤"
        witnessSummary := "Dropping 2 ≤ K (K = 1 single group) makes worst-group risk equal uniform-average ERM risk" },
      { id := "nseq_disproved_localSharpness_descent_drop_quad"
        counterDecl := "OpenTheory.Generative.MinimalityCountermodels.cm_localSharpness_descent_drop_quad"
        contextId := "ctx_training_dynamics"
        targetSequentDecl := "OpenTheory.LocalSharpnessDescent.local_sharpness_descent"
        droppedPremiseIdx := some 0
        droppedPremiseHead := "hquad"
        witnessSummary := "Dropping local quadratic smoothness bound breaks local-sharpness descent guarantee" },
      { id := "nseq_disproved_precond_anisotropic_drop_quad"
        counterDecl := "OpenTheory.Generative.MinimalityCountermodels.cm_precond_anisotropic_drop_quad"
        contextId := "ctx_training_dynamics"
        targetSequentDecl := "OpenTheory.PreconditionedDescent.anisotropic_sharpness_descent"
        droppedPremiseHead := "preconditionedStep"
        witnessSummary := "Dropping anisotropic quadratic upper bound breaks preconditioned step descent" },
      { id := "nseq_disproved_precond_signGD_beats_sgd_drop_ratio"
        counterDecl := "OpenTheory.Generative.MinimalityCountermodels.cm_precond_signGD_beats_sgd_drop_ratio"
        contextId := "ctx_training_dynamics"
        targetSequentDecl := "OpenTheory.PreconditionedDescent.signGD_strictly_beats_scalar_sgd"
        droppedPremiseHead := "l1Norm"
        witnessSummary := "Dropping l1/l2 gradient anisotropy ratio allows scalar SGD to match or beat SignGD" },
      { id := "nseq_disproved_opNorm_subGaussian_mono_drop_nonneg"
        counterDecl := "OpenTheory.Generative.MinimalityCountermodels.cm_opNorm_subGaussian_mono_drop_nonneg"
        contextId := "ctx_training_dynamics"
        targetSequentDecl := "OpenTheory.subGaussianOpTail_mono"
        droppedPremiseIdx := some 0
        droppedPremiseHead := "0 ≤"
        witnessSummary := "Dropping nonnegativity of sub-Gaussian radius breaks monotonicity of subGaussianOpTail" },
      { id := "nseq_disproved_opNorm_subGaussian_mono_drop_le"
        counterDecl := "OpenTheory.Generative.MinimalityCountermodels.cm_opNorm_subGaussian_mono_drop_le"
        contextId := "ctx_training_dynamics"
        targetSequentDecl := "OpenTheory.subGaussianOpTail_mono"
        droppedPremiseIdx := some 1
        droppedPremiseHead := "LE.le(v0:Real,v1:Real)"
        witnessSummary := "Dropping radius ordering reverses the sub-Gaussian operator-norm tail bound" },
      -- 5 BridgePropagation drop-one countermodels
      { id := "nseq_disproved_bridgeProp_wb_costVector_drop_chk"
        counterDecl := "OpenTheory.Bridge.Generative.BridgePropagation.cm_bridgeProp_wb_costVector_drop_chk"
        contextId := "ctx_setting_bridge_near"
        targetSequentDecl := "OpenTheory.Bridge.Generative.BridgePropagation.bridge_whitebox_nat_costVector_budget"
        droppedPremiseHead := "checkNatCostBudget"
        witnessSummary := "Dropping checkNatCostBudget = true (params = 1 > 0) refutes CostVector budget satisfaction" },
      { id := "nseq_disproved_bridgeProp_wb_trajectoryBall_drop_chk"
        counterDecl := "OpenTheory.Bridge.Generative.BridgePropagation.cm_bridgeProp_wb_trajectoryBall_drop_chk"
        contextId := "ctx_setting_bridge_near"
        targetSequentDecl := "OpenTheory.Bridge.Generative.BridgePropagation.bridge_whitebox_rat_trajectoryBall"
        droppedPremiseHead := "checkRatTrajectoryBall"
        witnessSummary := "Dropping checkRatTrajectoryBall = true refutes trajectory-ball containment" },
      { id := "nseq_disproved_bridgeProp_wb_precond_drop_chk"
        counterDecl := "OpenTheory.Bridge.Generative.BridgePropagation.cm_bridgeProp_wb_precond_drop_chk"
        contextId := "ctx_setting_bridge_near"
        targetSequentDecl := "OpenTheory.Bridge.Generative.BridgePropagation.bridge_whitebox_rat_preconditioned_curvature"
        droppedPremiseHead := "checkRatAnisotropicCurvature"
        witnessSummary := "Dropping checkRatAnisotropicCurvature = true refutes anisotropic sharpness positivity" },
      { id := "nseq_disproved_bridgeProp_wb_finiteClass_drop_chk"
        counterDecl := "OpenTheory.Bridge.Generative.BridgePropagation.cm_bridgeProp_wb_finiteClass_drop_chk"
        contextId := "ctx_setting_bridge_near"
        targetSequentDecl := "OpenTheory.Bridge.Generative.BridgePropagation.bridge_whitebox_finite_class_card"
        droppedPremiseHead := "Fintype.card"
        witnessSummary := "Dropping Nat.decLe cardinality check refutes Fintype.card Θ ≤ K" },
      { id := "nseq_disproved_bridge_bounded01_finite_wb_drop_chk"
        counterDecl := "OpenTheory.Bridge.Generative.BridgePropagation.cm_bridge_bounded01_finite_whitebox_drop_chk"
        contextId := "ctx_setting_bridge_near"
        targetSequentDecl := "OpenTheory.Bridge.Generative.bridge_bounded01_finite_whitebox_checkable"
        droppedPremiseIdx := some 0
        droppedPremiseHead := "Decidable.decide"
        witnessSummary := "Dropping finite decidable [0, 1] check refutes Objective.Bounded01" } ]
  openFrontiers :=
    [ { id := "open_r2_unrestricted_sgd_pure_sparse_parity"
        propDecl := "OpenTheory.Generative.SparseParityFeatureLearning.OpenFrontier_UnrestrictedRandomInitSGD_PureSparseParity"
        contextId := "ctx_feature_learning"
        claimTemplate := "sample_complexity"
        description := "Unrestricted random-init multi-step SGD sample complexity on pure leap-k sparse parity without staircase support" },
      { id := "open_r2_continuous_multiindex_joint_sgd"
        propDecl := "OpenTheory.Specs.Generative.PredictiveTheoryMaster.OpenFrontier_ContinuousMultiIndex_JointMultiStepSGD"
        contextId := "ctx_feature_learning"
        claimTemplate := "sample_complexity"
        description := "Unrestricted joint multi-step SGD (simultaneous W1, W2 updates) on r-dimensional continuous multi-index targets on isotropic ℝ^d" },
      { id := "open_r4_wasserstein1_stability_minimax_lower"
        propDecl := "OpenTheory.Specs.Generative.PredictiveTheoryMaster.OpenFrontier_Wasserstein1_StabilityTransfer_MinimaxLower"
        contextId := "ctx_coupled_stability_robustness"
        claimTemplate := "transfer"
        description := "Matching minimax lower bound for n-independent Wasserstein-1 trained-learner stability transfer on general measurable metric spaces" },
      { id := "open_core_noncontractive_deep_mlp_random_design"
        propDecl := "OpenTheory.Specs.Generative.PredictiveTheoryMaster.OpenFrontier_NonContractive_DeepMLP_RandomDesign_Generalization"
        contextId := "ctx_training_dynamics"
        claimTemplate := "gen_gap"
        description := "Non-contractive L-layer random-design MLP generalization beyond the contractive trajectory envelope" } ]
  bridgeCerts :=
    [ { entryId := "wb-softmax-ce-calibration"
        bridgeModule := "Bridge.Generative.TrainedTransferBridge"
        axis := "objective"
        targetPrimitives := ["softmax-ce-calibration", "eval-mixin"]
        accessModel := .whiteBox
        status := .whiteBoxCheckable
        distanceMetric := "softmaxCE / log 2"
        localToGlobalConst := some "1 / log 2 (tight on ZMod 2)"
        leanDecls :=
          [ "OpenTheory.Bridge.Generative.TrainedTransferBridge.bridge_softmaxCE_margin_whitebox_cert",
            "OpenTheory.Bridge.Generative.TrainedTransferBridge.bridge_softmaxCE_to_zeroOne_calibration_transfer" ]
        notes := "White-box pointwise margin certificate (softmaxCE < log 2 -> 0-1 loss = 0) and exact 1 / log 2 surrogate calibration" },
      { entryId := "wb-propagation-mlp-dynamics-cost"
        bridgeModule := "Bridge.Generative.BridgePropagation"
        axis := "architecture"
        targetPrimitives := ["two-layer-mlp", "contractive-step", "trajectory-ball", "preconditioned-curvature", "cost-vector", "finite-class"]
        accessModel := .whiteBox
        status := .whiteBoxCheckable
        distanceMetric := "exact-whitebox"
        localToGlobalConst := some "0"
        leanDecls :=
          [ "OpenTheory.Bridge.Generative.BridgePropagation.bridge_whitebox_conjunction",
            "OpenTheory.Bridge.Generative.BridgePropagation.bridge_whitebox_weaken",
            "OpenTheory.Bridge.Generative.BridgePropagation.bridge_whitebox_nat_costVector_budget",
            "OpenTheory.Bridge.Generative.BridgePropagation.bridge_whitebox_costVector_add",
            "OpenTheory.Bridge.Generative.BridgePropagation.bridge_whitebox_rat_twoLayerNet_hyperparams",
            "OpenTheory.Bridge.Generative.BridgePropagation.bridge_whitebox_rat_trajectoryBall",
            "OpenTheory.Bridge.Generative.BridgePropagation.bridge_whitebox_rat_preconditioned_curvature",
            "OpenTheory.Bridge.Generative.BridgePropagation.bridge_whitebox_finite_class_card" ]
        notes := "White-box decidable lattice propagation for TwoLayerNet hyperparameters, contractive rates, trajectory balls, anisotropic curvature, CostVector budgets, and finite hypothesis classes" },
      { entryId := "bridge-propagation-shift-invariance"
        bridgeModule := "Bridge.Generative.BridgePropagation"
        axis := "task"
        targetPrimitives := ["group-shift-invariance", "cnn-equivariance", "superset-inheritance"]
        accessModel := .queries
        status := .blackBoxTestable
        distanceMetric := "taskDist"
        localToGlobalConst := some "1"
        leanDecls :=
          [ "OpenTheory.Bridge.Generative.BridgePropagation.bridge_testable_superset_inherit",
            "OpenTheory.Bridge.Generative.BridgePropagation.bridge_testable_group_shift_invariance" ]
        notes := "Black-box superset inheritance and group/CNN shift-invariance query testability with LocalToGlobal constant 1 and Hoeffding tail exp(-2 m t^2)" },
      { entryId := "bridge-propagation-untestable-limits"
        bridgeModule := "Bridge.Generative.BridgePropagation"
        axis := "sampling"
        targetPrimitives := ["iid", "ae-noninvariant", "fixed-design"]
        againstPrimitives := ["mixture-of-iid"]
        accessModel := .samples
        status := .provablyUntestable
        distanceMetric := "TV / sampleLaw"
        leanDecls :=
          [ "OpenTheory.Bridge.Generative.BridgePropagation.bridge_untestable_iid_subfamily",
            "OpenTheory.Bridge.Generative.BridgePropagation.bridge_untestable_ae_noninvariant_property",
            "OpenTheory.Bridge.Generative.BridgePropagation.bridge_untestable_fixed_design_outside_support" ]
        notes := "Downward lattice propagation of sample-access untestability across IID subfamilies, P-a.e.-non-invariant target predicates, and fixed-design off-support extrapolation" },
      { entryId := "bridge-empirical-cert-tightness"
        bridgeModule := "Bridge.Generative.EmpiricalBridgeCert"
        axis := "sampling"
        targetPrimitives := ["empirical-bridge-cert", "digits-8x8-bridge"]
        againstPrimitives := ["naive-dataset-tv", "mixture-of-iid"]
        accessModel := .queries
        status := .blackBoxTestable
        distanceMetric := "taskDist / IPM / McDiarmid"
        localToGlobalConst := some "n-independent (B + C / wd) vs O(n) naive dataset-TV"
        leanDecls :=
          [ "OpenTheory.Bridge.Generative.EmpiricalBridgeCert.ridge_vs_naive_tv_strict_separation",
            "OpenTheory.Bridge.Generative.EmpiricalBridgeCert.empirical_bridge_end_to_end_guarantee",
            "OpenTheory.Bridge.Generative.EmpiricalBridgeCert.digits8x8_bridge_cert_nonvacuous" ]
        notes := "Coupled product-space empirical bridge certificates (including real digits-8x8) with finite-space McDiarmid concentration and strict separation from naive dataset-TV" } ]
  bridgeRules :=
    [ -- Computable white-box lattice propagation rules (7)
      { ruleId := "rule_wb_nat_costVector_budget"
        leanDecl := "OpenTheory.Bridge.Generative.BridgePropagation.bridge_whitebox_nat_costVector_budget"
        accessModel := .whiteBox
        bridgeStatus := .whiteBoxCheckable
        distanceMetric := "exact-whitebox"
        sampleQueryComplexity := "O(1) Nat comparison (0 samples)"
        regionAlignment := "exact"
        requiredHeadSubstrs := ["CostVector", "NatCostBudget"]
        contextIds := ["ctx_setting_bridge_near", "ctx_l3_contexts", "ctx_depth_hierarchy", "ctx_sequence_icl"] },
      { ruleId := "rule_wb_nat_arith_decidable"
        leanDecl := "OpenTheory.Bridge.Generative.BridgePropagation.bridge_whitebox_nat_arith_decidable"
        accessModel := .whiteBox
        bridgeStatus := .whiteBoxCheckable
        distanceMetric := "exact-whitebox"
        sampleQueryComplexity := "O(1) computable Nat arithmetic (0 samples)"
        regionAlignment := "exact"
        requiredHeadSubstrs := ["Nat.Prime", "NeZero"]
        contextIds := ["ctx_setting_bridge_near", "ctx_l3_contexts"] },
      { ruleId := "rule_wb_rat_twoLayerNet_hyperparams"
        leanDecl := "OpenTheory.Bridge.Generative.BridgePropagation.bridge_whitebox_rat_twoLayerNet_hyperparams"
        accessModel := .whiteBox
        bridgeStatus := .whiteBoxCheckable
        distanceMetric := "exact-whitebox"
        sampleQueryComplexity := "O(m) Rat arithmetic check (0 samples)"
        regionAlignment := "exact"
        requiredHeadSubstrs := ["TwoLayerNet", "nonlinearRate"]
        contextIds := ["ctx_training_dynamics", "ctx_setting_bridge_near"] },
      { ruleId := "rule_wb_rat_trajectoryBall"
        leanDecl := "OpenTheory.Bridge.Generative.BridgePropagation.bridge_whitebox_rat_trajectoryBall"
        accessModel := .whiteBox
        bridgeStatus := .whiteBoxCheckable
        distanceMetric := "exact-whitebox"
        sampleQueryComplexity := "O(d) Rat norm check (0 samples)"
        regionAlignment := "exact"
        requiredHeadSubstrs := ["trajectoryBall"]
        contextIds := ["ctx_training_dynamics", "ctx_setting_bridge_near"] },
      { ruleId := "rule_wb_rat_preconditioned_curvature"
        leanDecl := "OpenTheory.Bridge.Generative.BridgePropagation.bridge_whitebox_rat_preconditioned_curvature"
        accessModel := .whiteBox
        bridgeStatus := .whiteBoxCheckable
        distanceMetric := "exact-whitebox"
        sampleQueryComplexity := "O(d) Rat curvature check (0 samples)"
        regionAlignment := "exact"
        requiredHeadSubstrs := ["PreconditionedDescent", "anisotropic"]
        contextIds := ["ctx_training_dynamics", "ctx_setting_bridge_near"] },
      { ruleId := "rule_wb_finite_class_card"
        leanDecl := "OpenTheory.Bridge.Generative.BridgePropagation.bridge_whitebox_finite_class_card"
        accessModel := .whiteBox
        bridgeStatus := .whiteBoxCheckable
        distanceMetric := "exact-whitebox"
        sampleQueryComplexity := "O(1) Nat.decLe check (0 samples)"
        regionAlignment := "exact"
        requiredHeadSubstrs := ["FiniteClass", "Fintype.card"]
        contextIds := ["ctx_setting_iid", "ctx_setting_bridge_near"] },
      { ruleId := "rule_wb_finiteState_ar"
        leanDecl := "OpenTheory.Bridge.Generative.BridgePropagation.bridge_whitebox_finiteState_ar"
        accessModel := .whiteBox
        bridgeStatus := .whiteBoxCheckable
        distanceMetric := "exact-whitebox"
        sampleQueryComplexity := "Finite-state exhaustive check (0 samples)"
        regionAlignment := "exact"
        requiredHeadSubstrs := ["CausalRecurrentModel", "AssociativeRecallPrompt"]
        contextIds := ["ctx_sequence_icl", "ctx_setting_bridge_near"] },
      -- Black-box query testability propagation rules (2)
      { ruleId := "rule_bb_superset_inherit"
        leanDecl := "OpenTheory.Bridge.Generative.BridgePropagation.bridge_testable_superset_inherit"
        accessModel := .queries
        bridgeStatus := .blackBoxTestable
        distanceMetric := "taskDist"
        sampleQueryComplexity := "Inherited query complexity O(log(1/δ)/ε²)"
        regionAlignment := "exact"
        requiredHeadSubstrs := ["LocalToGlobal", "Near"]
        contextIds := ["ctx_setting_bridge_near"] },
      { ruleId := "rule_bb_group_shift_invariance"
        leanDecl := "OpenTheory.Bridge.Generative.BridgePropagation.bridge_testable_group_shift_invariance"
        accessModel := .queries
        bridgeStatus := .blackBoxTestable
        distanceMetric := "taskDist"
        sampleQueryComplexity := "O(log(1/δ) / t²) queries (LocalToGlobal constant 1)"
        regionAlignment := "exact"
        requiredHeadSubstrs := ["SMulInvariantMeasure", "convForward"]
        contextIds := ["ctx_training_dynamics", "ctx_setting_bridge_near"] },
      -- Provable sample/query untestability propagation rules (18)
      { ruleId := "rule_unt_iid_subfamily"
        leanDecl := "OpenTheory.Bridge.Generative.BridgePropagation.bridge_untestable_iid_subfamily"
        accessModel := .samples
        bridgeStatus := .provablyUntestable
        distanceMetric := "TV / sampleLaw"
        sampleQueryComplexity := "Impossible from any single finite dataset of size n"
        regionAlignment := "exact"
        requiredHeadSubstrs := ["Sampling.IID", "MixtureOfIID"]
        contextIds := ["ctx_setting_iid", "ctx_setting_bridge_near"] },
      { ruleId := "rule_unt_ae_noninvariant"
        leanDecl := "OpenTheory.Bridge.Generative.BridgePropagation.bridge_untestable_ae_noninvariant_property"
        accessModel := .samples
        bridgeStatus := .provablyUntestable
        distanceMetric := "TV / sampleLaw"
        sampleQueryComplexity := "Impossible from any finite IID sample on atomless population"
        regionAlignment := "exact"
        requiredHeadSubstrs := ["Continuous", "LipschitzWith"]
        contextIds := ["ctx_setting_bridge_near", "ctx_setting_wellposed"] },
      { ruleId := "rule_unt_fixed_design_off_support"
        leanDecl := "OpenTheory.Bridge.Generative.BridgePropagation.bridge_untestable_fixed_design_outside_support"
        accessModel := .samples
        bridgeStatus := .provablyUntestable
        distanceMetric := "exact-law-equality"
        sampleQueryComplexity := "Impossible from fixed-design observations"
        regionAlignment := "exact"
        requiredHeadSubstrs := ["Sampling.labelled"]
        contextIds := ["ctx_setting_bridge_near", "ctx_training_dynamics"] },
      { ruleId := "rule_unt_contaminated_vs_mixture"
        leanDecl := "OpenTheory.Bridge.Generative.BridgePropagation.bridge_untestable_contaminated_vs_mixture"
        accessModel := .samples
        bridgeStatus := .provablyUntestable
        distanceMetric := "TV / sampleLaw"
        sampleQueryComplexity := "Impossible from single finite dataset"
        regionAlignment := "exact"
        requiredHeadSubstrs := ["GuardedContaminated"]
        contextIds := ["ctx_l3_contexts", "ctx_setting_bridge_near"] },
      { ruleId := "rule_unt_blockSubsampled_vs_mixture"
        leanDecl := "OpenTheory.Bridge.Generative.BridgePropagation.bridge_untestable_blockSubsampled_vs_mixture"
        accessModel := .samples
        bridgeStatus := .provablyUntestable
        distanceMetric := "TV / sampleLaw"
        sampleQueryComplexity := "Impossible from single finite dataset"
        regionAlignment := "exact"
        requiredHeadSubstrs := ["BlockSubsampledLaw"]
        contextIds := ["ctx_expanded_assumptions", "ctx_setting_bridge_near"] },
      { ruleId := "rule_unt_wor_det_vs_mixture"
        leanDecl := "OpenTheory.Bridge.Generative.BridgePropagation.bridge_untestable_wor_det_vs_mixture"
        accessModel := .samples
        bridgeStatus := .provablyUntestable
        distanceMetric := "TV / sampleLaw"
        sampleQueryComplexity := "Impossible from single finite dataset"
        regionAlignment := "exact"
        requiredHeadSubstrs := ["WithoutReplacement"]
        contextIds := ["ctx_l3_contexts", "ctx_setting_bridge_near"] },
      { ruleId := "rule_unt_klDiv_finite_or_bounded"
        leanDecl := "OpenTheory.Bridge.Generative.BridgePropagation.bridge_untestable_klDiv_finite_or_bounded"
        accessModel := .samples
        bridgeStatus := .provablyUntestable
        distanceMetric := "klDiv"
        sampleQueryComplexity := "Impossible from finite two-sample draws"
        regionAlignment := "exact"
        requiredHeadSubstrs := ["klDiv"]
        contextIds := ["ctx_info_theory", "ctx_generative_dro"] },
      { ruleId := "rule_unt_wasserstein1_finite"
        leanDecl := "OpenTheory.Bridge.Generative.BridgePropagation.bridge_untestable_wasserstein1_finite"
        accessModel := .samples
        bridgeStatus := .provablyUntestable
        distanceMetric := "wasserstein1"
        sampleQueryComplexity := "Impossible from finite two-sample draws on unbounded ℝ"
        regionAlignment := "exact"
        requiredHeadSubstrs := ["wasserstein1"]
        contextIds := ["ctx_info_theory", "ctx_coupled_stability_robustness", "ctx_generative_dro"] },
      { ruleId := "rule_unt_integrable_unbounded"
        leanDecl := "OpenTheory.Bridge.Generative.BridgePropagation.bridge_untestable_integrable_unbounded"
        accessModel := .samples
        bridgeStatus := .provablyUntestable
        distanceMetric := "sampleLaw"
        sampleQueryComplexity := "Impossible from finite samples on unbounded ℝ"
        regionAlignment := "exact"
        requiredHeadSubstrs := ["Integrable"]
        contextIds := ["ctx_coupled_stability_robustness", "ctx_training_dynamics"] },
      { ruleId := "rule_unt_ridgeRisk_labelNoise"
        leanDecl := "OpenTheory.Bridge.Generative.BridgePropagation.bridge_untestable_ridgeRisk_labelNoise"
        accessModel := .samples
        bridgeStatus := .provablyUntestable
        distanceMetric := "sampleLaw"
        sampleQueryComplexity := "Impossible from finite samples (heavy-tail perturbation)"
        regionAlignment := "exact"
        requiredHeadSubstrs := ["LabelNoise"]
        contextIds := ["ctx_training_dynamics", "ctx_feature_learning"] },
      { ruleId := "rule_unt_isotropic_moment"
        leanDecl := "OpenTheory.Bridge.Generative.BridgePropagation.bridge_untestable_isotropic_moment"
        accessModel := .samples
        bridgeStatus := .provablyUntestable
        distanceMetric := "sampleLaw"
        sampleQueryComplexity := "Impossible from finite samples (rare heavy-tail spike)"
        regionAlignment := "exact"
        requiredHeadSubstrs := ["IsIsotropicPop"]
        contextIds := ["ctx_feature_learning", "ctx_sequence_icl"] },
      { ruleId := "rule_unt_boundedSet_support"
        leanDecl := "OpenTheory.Bridge.Generative.BridgePropagation.bridge_untestable_boundedSet_support"
        accessModel := .samples
        bridgeStatus := .provablyUntestable
        distanceMetric := "sampleLaw"
        sampleQueryComplexity := "Impossible from finite samples (rare off-ball mass)"
        regionAlignment := "exact"
        requiredHeadSubstrs := ["BoundedSet"]
        contextIds := ["ctx_training_dynamics"] },
      { ruleId := "rule_unt_pureDPKernel_point_perturbation"
        leanDecl := "OpenTheory.Bridge.Generative.BridgePropagation.bridge_untestable_pureDPKernel_point_perturbation"
        accessModel := .samples
        bridgeStatus := .provablyUntestable
        distanceMetric := "TV / a.e."
        sampleQueryComplexity := "Impossible from continuous-domain black-box sampling"
        regionAlignment := "exact"
        requiredHeadSubstrs := ["PureDPKernel"]
        contextIds := ["ctx_coupled_stability_robustness"] },
      { ruleId := "rule_unt_lipschitz_ae_noninvariant"
        leanDecl := "OpenTheory.Bridge.Generative.BridgePropagation.bridge_untestable_lipschitz_ae_noninvariant"
        accessModel := .samples
        bridgeStatus := .provablyUntestable
        distanceMetric := "TV / a.e."
        sampleQueryComplexity := "Impossible from finite IID samples under Lebesgue measure"
        regionAlignment := "exact"
        requiredHeadSubstrs := ["LipschitzWith"]
        contextIds := ["ctx_setting_bridge_near"] },
      { ruleId := "rule_unt_query_atTop_prefix"
        leanDecl := "OpenTheory.Bridge.Generative.BridgePropagation.bridge_untestable_query_atTop_prefix"
        accessModel := .queries
        bridgeStatus := .provablyUntestable
        distanceMetric := "exact-prefix"
        sampleQueryComplexity := "Impossible from any finite prefix of queries"
        regionAlignment := "exact"
        requiredHeadSubstrs := ["Tendsto", "atTop"]
        contextIds := ["ctx_expanded_assumptions", "ctx_sequence_icl"] },
      { ruleId := "rule_unt_query_all_nat_traj"
        leanDecl := "OpenTheory.Bridge.Generative.BridgePropagation.bridge_untestable_query_all_nat_traj"
        accessModel := .queries
        bridgeStatus := .provablyUntestable
        distanceMetric := "exact-prefix"
        sampleQueryComplexity := "Impossible from any finite horizon of trajectory queries"
        regionAlignment := "exact"
        requiredHeadSubstrs := ["DescentPath", "Trajectory"]
        contextIds := ["ctx_training_dynamics"] },
      { ruleId := "rule_unt_query_breakpoints_cont"
        leanDecl := "OpenTheory.Bridge.Generative.BridgePropagation.bridge_untestable_query_breakpoints_cont"
        accessModel := .queries
        bridgeStatus := .provablyUntestable
        distanceMetric := "point-eval"
        sampleQueryComplexity := "Impossible from finitely many point queries on [0, 1]"
        regionAlignment := "exact"
        requiredHeadSubstrs := ["IsPiecewiseAffine", "sawtooth"]
        contextIds := ["ctx_depth_hierarchy"] },
      { ruleId := "rule_unt_query_analytic_and_ode"
        leanDecl := "OpenTheory.Bridge.Generative.BridgePropagation.bridge_untestable_query_analytic_and_ode"
        accessModel := .queries
        bridgeStatus := .provablyUntestable
        distanceMetric := "point-eval"
        sampleQueryComplexity := "Impossible from finitely many point evaluations"
        regionAlignment := "exact"
        requiredHeadSubstrs := ["AnalyticOnNhd", "HasDerivAt"]
        contextIds := ["ctx_singular_slt", "ctx_training_dynamics"] } ]
  bridgeTransfers :=
    [ { transferId := "transfer-trained-stability-near"
        bridgeModule := "Bridge.Generative.TrainedTransferBridge"
        axis := "algorithm"
        scope := .trainedStability
        distanceMetric := "TV"
        degradationRate := "(B + n * β) * ε (tightens naive B * (n + 1) * ε via optimal maximal coupling)"
        residualAssumptions :=
          [ "Finite example space Z (or finite X, Y for Near ε T region form)",
            "Sampling.IID on coupled product probability space",
            "Loss bounded in [0, B]",
            "β-uniform loss stability (β ≥ 0)" ]
        leanDecls :=
          [ "OpenTheory.Bridge.Generative.TrainedTransferBridge.bridge_trained_learner_stability_near_transfer",
            "OpenTheory.Bridge.Generative.TrainedTransferBridge.bridge_trained_learner_near_region_transfer" ]
        targetSettingClass := "Uniformly loss-stable IID trained learners on finite spaces" },
      { transferId := "transfer-ridge-n-independent"
        bridgeModule := "Bridge.Generative.TrainedTransferBridge"
        axis := "algorithm"
        scope := .trainedStability
        distanceMetric := "TV"
        degradationRate := "(B + C / wd) * ε (n-independent; empirical ridge C = L_w * (2 * R * M_err))"
        residualAssumptions :=
          [ "Finite X, Y, J and n ≥ 1",
            "Bounded features ‖Φ(x)‖² ≤ R_sq and targets ‖enc y‖² ≤ B_y²",
            "Positive weight decay wd > 0",
            "Sampling.IID on coupled probability space" ]
        leanDecls :=
          [ "OpenTheory.Bridge.Generative.TrainedTransferBridge.bridge_ridge_trained_learner_n_independent_transfer",
            "OpenTheory.Bridge.Generative.TrainedTransferBridge.bridge_empRidge_sqLoss_n_independent_transfer" ]
        targetSettingClass := "Finite-feature empirical ridge minimizers with positive weight decay" },
      { transferId := "transfer-trained-taskDist-kl"
        bridgeModule := "Bridge.Generative.TrainedTransferBridge"
        axis := "task"
        scope := .trainedStability
        distanceMetric := "taskDist / KL (Pinsker)"
        degradationRate := "(B + n * β) * ε (taskDist) or (B + n * β) * sqrt(klDiv / 2) (KL Pinsker)"
        residualAssumptions :=
          [ "Finite X, Y with probability population P (for taskDist) or finite Z with klDiv ρ ρ' ≠ ⊤ (for KL)",
            "Deterministic tasks f, g (for taskDist form)",
            "Loss bounded in [0, B] and β-uniformly loss-stable trained learner" ]
        leanDecls :=
          [ "OpenTheory.Bridge.Generative.TrainedTransferBridge.bridge_trained_learner_taskDist_transfer",
            "OpenTheory.Bridge.Generative.TrainedTransferBridge.bridge_trained_learner_kl_transfer" ]
        targetSettingClass := "Trained uniformly stable learners under taskDist or KL neighborhood shift" },
      { transferId := "transfer-pureDP-trained"
        bridgeModule := "Bridge.Generative.TrainedTransferBridge"
        axis := "algorithm"
        scope := .trainedStability
        distanceMetric := "TV"
        degradationRate := "(B + n * (B * (exp ε_dp - 1))) * ε"
        residualAssumptions :=
          [ "Finite example space Z and finite parameter space Θ",
            "ε_dp-PureDP randomized learner (ε_dp ≥ 0) returning probability measures",
            "Loss bounded in [0, B]",
            "Sampling.IID on coupled probability space" ]
        leanDecls :=
          [ "OpenTheory.Bridge.Generative.TrainedTransferBridge.bridge_pureDP_trained_learner_transfer" ]
        targetSettingClass := "Pure differentially private randomized learners" },
      { transferId := "transfer-softmaxCE-zeroOne-calibration"
        bridgeModule := "Bridge.Generative.TrainedTransferBridge"
        axis := "objective"
        scope := .fixedParam
        distanceMetric := "softmaxCE / log 2"
        degradationRate := "popZeroOneRisk ≤ popSoftmaxCERisk / log 2 (exact tightness on ZMod 2)"
        residualAssumptions :=
          [ "Finite input space X and finite label space Y",
            "Finite measure P on X × Y",
            "Strict-argmax 0-1 evaluation metric paired with softmax cross-entropy training loss" ]
        leanDecls :=
          [ "OpenTheory.Bridge.Generative.TrainedTransferBridge.bridge_softmaxCE_to_zeroOne_calibration_transfer" ]
        targetSettingClass := "Finite-space multiclass softmax cross-entropy surrogate calibration" },
      { transferId := "transfer-whitebox-plus-blackbox-coupled"
        bridgeModule := "Bridge.Generative.BridgePropagation"
        axis := "sampling"
        scope := .trainedStability
        distanceMetric := "product-measure"
        degradationRate := "δ_loc + δ_train (white-box deterministic checks add 0 statistical failure probability)"
        residualAssumptions :=
          [ "White-box property WB certified deterministically (b = true → WB)",
            "Independent localization and training spaces μ_loc × μ_train" ]
        leanDecls :=
          [ "OpenTheory.Bridge.Generative.BridgePropagation.bridge_whitebox_plus_blackbox_coupled" ]
        targetSettingClass := "Coupled white-box check + black-box localization + training guarantee" },
      { transferId := "transfer-empirical-bridge-mcdiarmid"
        bridgeModule := "Bridge.Generative.EmpiricalBridgeCert"
        axis := "algorithm"
        scope := .trainedStability
        distanceMetric := "taskDist / McDiarmid"
        degradationRate := "b + (B + C / wd) * ε_hat + η with failure ≤ exp(-2 m_loc t^2) + exp(-2 n wd^2 η^2 / C^2)"
        residualAssumptions :=
          [ "IID query and training access (ResidualAssumptions)",
            "Label fidelity A4 and zero held-out leakage A2",
            "Ridge stability β = C / (n * wd) on finite example space" ]
        leanDecls :=
          [ "OpenTheory.Bridge.Generative.EmpiricalBridgeCert.empirical_bridge_end_to_end_guarantee",
            "OpenTheory.Bridge.Generative.EmpiricalBridgeCert.ridge_vs_naive_tv_strict_separation",
            "OpenTheory.Bridge.Generative.EmpiricalBridgeCert.digits8x8_bridge_cert_nonvacuous" ]
        targetSettingClass := "Coupled product-space empirical bridge certificates (including real digits-8x8)" } ]
  sharpBrackets :=
    [ { id := "bracket_lr_spectral_gd_stability"
        contextId := "ctx_coupled_stability_robustness"
        anchorDecl := "OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.lr_phase_diagram"
        regionLabel := "Population SpectralProjGram(Φ, P, α) with wd ≥ 0 and μ = α + wd > 0"
        observableHead := "OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.lr_phase_diagram"
        sealedRate := some "Exact 0-gap boundary eta_crit = 2 / (alpha + wd) on population SpectralProjGram"
        upperDecls :=
          [ "OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.spectral_gd_converges_of_lr_stable" ]
        lowerDecls :=
          [ "OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.spectral_gd_diverges_of_lr_unstable" ]
        upperRate := "Geometric convergence |e(t)| = |1 - η μ|^t |e(0)| → 0 for 0 < η < 2 / μ"
        lowerRate := "Critical period-2 oscillation at η = 2 / μ and exponential divergence → +∞ for η > 2 / μ"
        gapNote := "Exact 0-gap learning-rate stability phase boundary sealed at η_crit = 2 / (α + wd)" },
      { id := "bracket_wd_goldilocks_window"
        contextId := "ctx_coupled_stability_robustness"
        anchorDecl := "OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.wd_three_regime_phase_diagram"
        regionLabel := "Population SpectralProjGram(Φ, P, α) across 3 weight-decay regimes"
        observableHead := "OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.wd_three_regime_phase_diagram"
        sealedRate := some "Exact 3-regime signal-margin window on SpectralProjGram: wd = 0 persistence vs 0 < wd < alpha vs wd → ∞ collapse"
        upperDecls :=
          [ "OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.spectral_gd_nullspace_decays_of_wd_pos",
            "OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.wd_three_regime_phase_diagram" ]
        lowerDecls :=
          [ "OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.wd_signal_margin_collapses_of_large_wd" ]
        upperRate := "Null-space exponential decay (1 - η wd)^t → 0 and signal scale α / (α + wd) > 1/2 for 0 < wd < α"
        lowerRate := "Signal collapse α / (α + wd) < τ → 0 as wd → ∞"
        gapNote := "Exact 3-regime weight-decay signal-margin window sealed on population SpectralProjGram" },
      { id := "bracket_online_adversarial_halving_vs_shattering"
        contextId := "ctx_expanded_assumptions"
        anchorDecl := "OpenTheory.Generative.ExpandedAssumptionsTheory.halving_mistake_bound"
        regionLabel := "Realizable adversarial online learning over finite concept class H"
        observableHead := "OpenTheory.Generative.ExpandedAssumptionsTheory.onlineMistakeCount"
        sealedRate := none
        upperDecls :=
          [ "OpenTheory.Generative.ExpandedAssumptionsTheory.halving_mistake_bound" ]
        lowerDecls :=
          [ "OpenTheory.Generative.ExpandedAssumptionsTheory.adversarial_online_mistake_lower_bound",
            "OpenTheory.Generative.ExpandedAssumptionsTheory.adversarial_online_minimaxRegret_ge" ]
        upperRate := "M ≤ Nat.log 2 |H| via causal Majority/Halving learner"
        lowerRate := "M ≥ d for any shattered set of size d (minimaxRegret ≥ d)"
        gapNote := "General Halving upper bound vs shattering lower bound; exact Littlestone-dimension sealing is class-dependent" },
      { id := "bracket_trained_learner_near_transfer_base"
        contextId := "ctx_coupled_stability_robustness"
        anchorDecl := "OpenTheory.Generative.CoupledStabilityAndRobustness.trained_learner_stability_near_transfer"
        regionLabel := "UniformLossStable trained learners on finite spaces under TV shift ε"
        observableHead := "OpenTheory.Generative.CoupledStabilityAndRobustness.UniformLossStable"
        sealedRate := none
        upperDecls :=
          [ "OpenTheory.Generative.CoupledStabilityAndRobustness.trained_learner_stability_near_transfer" ]
        lowerDecls := []
        upperRate := "|E_{S'}[risk_{ρ'}(A S')] - E_S[risk_ρ(A S)]| ≤ (B + n * β) * ε"
        lowerRate := "none formalized yet"
        gapNote := "Honest upper-only base bracket on UniformLossStable; strengthens downward to n-independent ridge when β ≤ C / (n * wd)" },
      { id := "bracket_trained_learner_near_transfer_stability"
        contextId := "ctx_coupled_stability_robustness"
        anchorDecl := "OpenTheory.Generative.CoupledStabilityAndRobustness.ridge_trained_learner_n_independent_near_transfer"
        regionLabel := "Weight-decayed empirical ridge stability β ≤ C / (n * wd) under TV shift ε"
        observableHead := "OpenTheory.Generative.CoupledStabilityAndRobustness.UniformLossStable"
        sealedRate := none
        upperDecls :=
          [ "OpenTheory.Generative.CoupledStabilityAndRobustness.ridge_trained_learner_n_independent_near_transfer",
            "OpenTheory.Generative.CoupledStabilityAndRobustness.trained_learner_stability_near_transfer" ]
        lowerDecls := []
        upperRate := "(B + C / wd) * ε (completely independent of sample size n)"
        lowerRate := "none formalized yet"
        gapNote := "Honest upper-only bracket; n-independent stability ceiling beats naive B * (n + 1) * ε" },
      { id := "bracket_rung2_sparse_parity_feature_vs_lazy"
        contextId := "ctx_feature_learning"
        anchorDecl := "OpenTheory.Generative.SparseParityFeatureLearning.staircase_sample_complexity_generalization"
        regionLabel := "Rung 2A: S-blind sparse staircase parity on {±1}^d (k = 3..d)"
        observableHead := "OpenTheory.Generative.SparseParityFeatureLearning.popMSE"
        sealedRate := some "Exponential separation: poly(k, log d) S-blind feature-learning GD vs Omega(C(d, k)) lazy/fixed-feature/CSQ lower bounds"
        upperDecls :=
          [ "OpenTheory.Generative.SparseParityFeatureLearning.staircase_sample_complexity_generalization",
            "OpenTheory.Generative.SparseParityFeatureLearning.staircase_end_to_end_feature_learning_tail" ]
        lowerDecls :=
          [ "OpenTheory.Generative.SparseParityFeatureLearning.fixed_feature_staircase_worstCase_mse_lower_bound",
            "OpenTheory.Generative.SparseParityFeatureLearning.additive_model_staircase_mse_lower_bound",
            "OpenTheory.Generative.SparseParityFeatureLearning.csq_query_complexity_lower_bound" ]
        upperRate := "poly(k, log d) samples for S-blind 1-step GD support discovery + readout"
        lowerRate := "Omega(C(d, k)) features/queries for additive, fixed-feature, low-degree, and CSQ methods"
        gapNote := "Exponential feature-learning vs lazy/NTK/CSQ separation sealed on leap-1 staircase parity (witnessed at d=32, k=3)"
        openFrontierIds := ["open_r2_unrestricted_sgd_pure_sparse_parity"] },
      { id := "bracket_open_r2_unrestricted_sgd_pure_sparse_parity"
        contextId := "ctx_feature_learning"
        anchorDecl := "OpenTheory.Generative.SparseParityFeatureLearning.OpenFrontier_UnrestrictedRandomInitSGD_PureSparseParity"
        regionLabel := "Open Frontier: Unrestricted random-init SGD on pure leap-k sparse parity"
        observableHead := "OpenTheory.Generative.SparseParityFeatureLearning.OpenFrontier_UnrestrictedRandomInitSGD_PureSparseParity"
        sealedRate := none
        upperDecls := []
        lowerDecls := []
        gapNote := "Open conjecture tracked as formally typed Prop (zero sorry)"
        openFrontierIds := ["open_r2_unrestricted_sgd_pure_sparse_parity"] },
      { id := "bracket_rung2_continuous_mup_vs_ntk"
        contextId := "ctx_feature_learning"
        anchorDecl := "OpenTheory.Generative.ContinuousFeatureLearning.mup_one_step_continuous_alignment_prob"
        regionLabel := "Rung 2B: Continuous ℝ^d w*-blind muP feature learning vs lazy NTK / fixed-rank subspace"
        observableHead := "OpenTheory.Generative.ContinuousFeatureLearning.mup_one_step_continuous_alignment_prob"
        sealedRate := some "O(d / (n * eps)) continuous w*-blind muP alignment & O(1) preactivation shift vs O(1/sqrt(m)) -> 0 NTK drift & Omega(1 - r/d) fixed-rank lower bound"
        upperDecls :=
          [ "OpenTheory.Generative.ContinuousFeatureLearning.mup_one_step_continuous_alignment_prob",
            "OpenTheory.Generative.ContinuousFeatureLearning.two_stage_learned_feature_trained_ridge_tail",
            "OpenTheory.Generative.ContinuousFeatureLearning.continuous_r8_feature_learning_witness" ]
        lowerDecls :=
          [ "OpenTheory.Generative.ContinuousFeatureLearning.batch_ntk_preactivation_step_le",
            "OpenTheory.Generative.ContinuousFeatureLearning.linear_predictor_fails_quadratic_single_index",
            "OpenTheory.Generative.ContinuousFeatureLearning.fixed_rank_subspace_worst_case_lower_bound" ]
        upperRate := "O(d / (n * ε)) alignment + O(1) muP preactivation shift + TrainedRidge generalization"
        lowerRate := "O(1/sqrt(m)) → 0 NTK preactivation drift and Ω(1 - r/d) worst-case fixed-rank subspace MSE"
        gapNote := "Continuous ℝ^d muP vs lazy NTK / fixed-rank separation sealed and witnessed on Unif([-sqrt(3), sqrt(3)]^8)"
        openFrontierIds := ["open_r2_continuous_multiindex_joint_sgd"] },
      { id := "bracket_rung3_attention_vs_ssm_recall"
        contextId := "ctx_sequence_icl"
        anchorDecl := "OpenTheory.Generative.SequenceArchSeparation.inductionHead_zero_classification_error"
        regionLabel := "Rung 3A: Variable-length Associative Recall (2-layer causal softmax Attention vs fixed-state SSM)"
        observableHead := "OpenTheory.Generative.SequenceArchSeparation.inductionHeadAttn"
        sealedRate := some "Unbounded separation as M -> infty: O(K^2) attention params independent of M (exact 0 error) vs K^M <= |S| & M*(K-1) <= d_s SSM memory/dimension lower bounds"
        upperDecls :=
          [ "OpenTheory.Generative.SequenceArchSeparation.inductionHeadAttn_params_independent_of_M",
            "OpenTheory.Generative.SequenceArchSeparation.inductionHead_retrieval_error_bound",
            "OpenTheory.Generative.SequenceArchSeparation.inductionHead_zero_classification_error",
            "OpenTheory.Generative.SequenceArchSeparation.indexedRecallScaleContext_classRisk_tendsto_zero" ]
        lowerDecls :=
          [ "OpenTheory.Generative.SequenceArchSeparation.finiteState_ssm_card_lower_bound",
            "OpenTheory.Generative.SequenceArchSeparation.linearReadout_ssm_argmax_dim_lower_bound",
            "OpenTheory.Generative.SequenceArchSeparation.linearReadout_ssm_exact_dim_lower_bound",
            "OpenTheory.Generative.SequenceArchSeparation.attentionVsSSM_separation_fixed_alphabet",
            "OpenTheory.Generative.SequenceArchSeparation.attentionVsSSM_separation_growing_alphabet" ]
        upperRate := "O(K^2) params independent of M, error ≤ (2*M)*exp(-β₂*Δ), exact 0 classification error"
        lowerRate := "K^M ≤ |S| (Ω(M log K) bits), M ≤ d_s (argmax), M*(K - 1) ≤ d_s (exact indicator logits)"
        gapNote := "Unbounded Attention-vs-SSM associative recall memory-capacity separation sealed and witnessed at K=8, M=8" },
      { id := "bracket_rung3_icl_linear_attention_gd_scaling"
        contextId := "ctx_sequence_icl"
        anchorDecl := "OpenTheory.Generative.ICLLinearAttentionGD.icl_emergent_scaling_law"
        regionLabel := "Rung 3B: Zero-init GD training 1-layer Linear Self-Attention on In-Context Linear Regression"
        observableHead := "OpenTheory.Generative.ICLLinearAttentionGD.iclPopMSE"
        sealedRate := some "Exact Bayes-optimal ICL MSE d*(d + kappa_4 - 2 + sigma^2)/(N + d + kappa_4 - 2 + sigma^2) = Theta(d^2 / N), achieved by zero-init GD"
        upperDecls :=
          [ "OpenTheory.Generative.ICLLinearAttentionGD.popGDTraj_convergence",
            "OpenTheory.Generative.ICLLinearAttentionGD.icl_emergent_scaling_law",
            "OpenTheory.Generative.ICLLinearAttentionGD.finiteMetaTask_empiricalGD_excess_risk_bound",
            "OpenTheory.Generative.ICLLinearAttentionGD.icl_concrete_witness_d4_N16" ]
        lowerDecls :=
          [ "OpenTheory.Generative.ICLLinearAttentionGD.iclPopMSE_completion_and_unique_minimizer",
            "OpenTheory.Generative.ICLLinearAttentionGD.iclPopMSE_gaussian_kurtosis_minimizer" ]
        upperRate := "Zero-init GD converges geometrically to exact Bayes-optimal O(d^2 / N) scaling + O(1/(λ B)) finite-B excess risk"
        lowerRate := "Exact global lower bound d*(d + κ₄ - 2 + σ²)/(N + d + κ₄ - 2 + σ²) via completion of squares"
        gapNote := "Exact Bayes-optimal ICL linear-attention scaling law sealed from both sides and witnessed at d=4, N=16" },
      { id := "bracket_rung4_telgarsky_depth_separation"
        contextId := "ctx_depth_hierarchy"
        anchorDecl := "OpenTheory.Generative.DepthSeparationAndHierarchy.sawtoothArch_zero_error_and_cost"
        regionLabel := "Rung 4A: Telgarsky O(D) vs Ω(2^D) ReLU depth separation via Models.Grammar.Arch"
        observableHead := "OpenTheory.Generative.DepthSeparationAndHierarchy.sawtooth"
        sealedRate := some "Exponential depth separation: O(D) params (10 with weight-sharing) zero L_1 error vs >= 1/4 misclass & >= 1/8 L_1 error for shallow ReLU"
        upperDecls :=
          [ "OpenTheory.Generative.DepthSeparationAndHierarchy.sawtoothArch_zero_error_and_cost",
            "OpenTheory.Generative.DepthSeparationAndHierarchy.sawtoothSharedArch_eval_exact" ]
        lowerDecls :=
          [ "OpenTheory.Generative.DepthSeparationAndHierarchy.telgarsky_exponential_depth_separation_shallow",
            "OpenTheory.Generative.DepthSeparationAndHierarchy.telgarsky_grammar_mlp_lower_bound",
            "OpenTheory.Generative.DepthSeparationAndHierarchy.telgarsky_exponential_depth_separation_deep" ]
        upperRate := "O(D) params (10 shared) achieve exact 0 error on 2^D-oscillation sawtooth"
        lowerRate := "≥ 1/4 discrete misclassification and ≥ 1/8 continuous L₁ error whenever (m + 1)^(L + 1) < 2^(D - 1)"
        gapNote := "Telgarsky exponential ReLU depth separation sealed and witnessed at D=6" },
      { id := "bracket_rung4_hierarchical_composition_vs_flat"
        contextId := "ctx_depth_hierarchy"
        anchorDecl := "OpenTheory.Generative.DepthSeparationAndHierarchy.hierTree_compositional_upper_bound"
        regionLabel := "Rung 4A: Nonlinear hierarchical binary-tree composition vs flat/low-degree learners"
        observableHead := "OpenTheory.Generative.DepthSeparationAndHierarchy.HierTreeSpec"
        sealedRate := some "Doubly-exponential parameter separation (2^D vs 2^(2^D)), MSE >= 1 for all degree-<2^D models vs O(D * 2^D * log(2^D/delta)) layerwise GD"
        upperDecls :=
          [ "OpenTheory.Generative.DepthSeparationAndHierarchy.hierTree_compositional_upper_bound",
            "OpenTheory.Generative.DepthSeparationAndHierarchy.compositional_error_propagation_deepResidual",
            "OpenTheory.Generative.DepthSeparationAndHierarchy.hierTree_multiscale_gd_poly_sample_complexity",
            "OpenTheory.Generative.DepthSeparationAndHierarchy.hierTree_scalar_staircase_layerwise_gd_recovery" ]
        lowerDecls :=
          [ "OpenTheory.Generative.DepthSeparationAndHierarchy.hierTree_low_degree_orthogonality_and_mse",
            "OpenTheory.Generative.DepthSeparationAndHierarchy.hierTree_linear_mse_ge_one",
            "OpenTheory.Generative.DepthSeparationAndHierarchy.hierTree_vs_flatLookup_doubly_exponential" ]
        upperRate := "2^D compositional params and O(D * 2^D * log(2^D / δ)) bottom-up Hoeffding layerwise GD samples"
        lowerRate := "MSE ≥ 1 for every degree-< 2^D predictor and 2^(2^D) flat lookup table parameters"
        gapNote := "Doubly-exponential compositional vs flat/low-degree separation sealed and witnessed at D=3, N=8" },
      { id := "bracket_rung4_general_measurable_transfer"
        contextId := "ctx_coupled_stability_robustness"
        anchorDecl := "OpenTheory.Generative.MeasureStabilityTransfer.ridge_trained_learner_wasserstein1_n_independent_transfer"
        regionLabel := "Rung 4B: Zero-[Fintype] general measurable-space stability, PureDP, TV, and Wasserstein-1 transfer"
        observableHead := "OpenTheory.Generative.MeasureStabilityTransfer.ridge_trained_learner_wasserstein1_n_independent_transfer"
        sealedRate := none
        upperDecls :=
          [ "OpenTheory.Generative.MeasureStabilityTransfer.uniformStability_expected_genGap_le_general",
            "OpenTheory.Generative.MeasureStabilityTransfer.ridge_trained_learner_n_independent_near_transfer_general",
            "OpenTheory.Generative.MeasureStabilityTransfer.ridge_trained_learner_wasserstein1_n_independent_transfer",
            "OpenTheory.Generative.MeasureStabilityTransfer.continuous_real_stability_and_transfer_witness" ]
        lowerDecls := []
        upperRate := "Zero-[Fintype] |E[risk - empRisk]| ≤ β and n-independent (L + C / wd) * W₁(ρ, ρ') transfer"
        lowerRate := "Matching minimax Wasserstein-1 transfer lower bound remains open"
        gapNote := "General measurable-space upper bounds certified and witnessed on ℝ; minimax W₁ lower bound tracked as open frontier"
        openFrontierIds := ["open_r4_wasserstein1_stability_minimax_lower"] },
      { id := "bracket_rung5_group_dro_vs_erm"
        contextId := "ctx_generative_dro"
        anchorDecl := "OpenTheory.Generative.GenerativeModelingTheory.multiDist_worstGroup_pac_bound"
        regionLabel := "Rung 5B: Multi-distribution Group-DRO vs average-risk ERM across K groups"
        observableHead := "OpenTheory.Generative.GenerativeModelingTheory.worstGroupRisk"
        sealedRate := some "Exact factor-K worst-vs-average ratio (avg <= worst <= K * avg, attained sharply for all K >= 2) + O(sqrt(log(|G||H|/delta)/n)) Group-DRO PAC"
        upperDecls :=
          [ "OpenTheory.Generative.GenerativeModelingTheory.multiDist_worstGroup_pac_bound",
            "OpenTheory.Generative.GenerativeModelingTheory.multiDist_worstGroup_le_card_mul_avg" ]
        lowerDecls :=
          [ "OpenTheory.Generative.GenerativeModelingTheory.multiDist_erm_vs_dro_factorK_separation" ]
        upperRate := "worstGroupRisk ≤ K * avgRisk and O(sqrt(log(|G||H|/δ)/n)) worst-group PAC"
        lowerRate := "Sharp factor-K separation attained for every K ≥ 2"
        gapNote := "Sharp factor-K Group-DRO duality, separation, and finite-sample worst-group PAC sealed" },
      { id := "bracket_rung5_generative_elbo_diffusion"
        contextId := "ctx_generative_dro"
        anchorDecl := "OpenTheory.Generative.GenerativeModelingTheory.genDiff_scoreError_tv_and_expectation_bound"
        regionLabel := "Rung 5B: Generative Modeling ELBO / KL-DPI / W_1 Pushforward / Reverse-Chain Diffusion"
        observableHead := "OpenTheory.Generative.GenerativeModelingTheory.reverseChain_tvDist_le_sqrt_sum"
        sealedRate := none
        upperDecls :=
          [ "OpenTheory.Generative.GenerativeModelingTheory.elbo_exact_decomposition",
            "OpenTheory.Generative.GenerativeModelingTheory.genLatent_tv_and_expectation_bound",
            "OpenTheory.Generative.GenerativeModelingTheory.wasserstein1_decoder_error_and_prior_shift",
            "OpenTheory.Generative.GenerativeModelingTheory.genDiff_scoreError_tv_and_expectation_bound" ]
        lowerDecls := []
        upperRate := "Exact ELBO decomposition, W₁ ≤ L * W₁(p_z, q_z) + δ, reverse-chain TV ≤ sqrt((ε_prior + ∑ ε_t)/2)"
        lowerRate := "none formalized yet"
        gapNote := "Exact ELBO, W₁ pushforward/decoder, and T-step reverse-chain diffusion TV/expectation upper bounds certified" },
      { id := "bracket_rung5_empirical_bridge_ridge_vs_naive_tv"
        contextId := "ctx_setting_bridge_near"
        anchorDecl := "OpenTheory.Bridge.Generative.EmpiricalBridgeCert.empirical_bridge_end_to_end_guarantee"
        regionLabel := "Rung 5A: Coupled Product-Space Empirical Bridge Ridge Stability vs Naive Dataset-TV Separation"
        observableHead := "OpenTheory.Bridge.Generative.EmpiricalBridgeCert.empirical_bridge_end_to_end_guarantee"
        sealedRate := some "O(1) n-independent stability ceiling b + (B + C/wd)*eps + eta vs Omega(n * B * eps) naive dataset-TV blowup (ratio -> +infty)"
        upperDecls :=
          [ "OpenTheory.Bridge.Generative.EmpiricalBridgeCert.empirical_bridge_end_to_end_guarantee",
            "OpenTheory.Bridge.Generative.EmpiricalBridgeCert.digits8x8_bridge_cert_nonvacuous" ]
        lowerDecls :=
          [ "OpenTheory.Bridge.Generative.EmpiricalBridgeCert.ridge_vs_naive_tv_strict_separation",
            "OpenTheory.Bridge.Generative.EmpiricalBridgeCert.ridge_vs_naive_tv_ratio_tendsto_atTop" ]
        upperRate := "Coupled localization + ridge McDiarmid yields n-independent non-vacuous ceiling (digits-8x8: 31.06% < 90%)"
        lowerRate := "Naive dataset-TV bound b + B*(n+1)*ε diverges linearly (ratio → +∞ as n → atTop)"
        gapNote := "Strict non-vacuity separation between n-independent stability transfer and naive dataset-TV sealed and empirically verified" },
      { id := "bracket_core_nonlinear_mlp_contractive_trajectory"
        contextId := "ctx_training_dynamics"
        anchorDecl := "OpenTheory.MLPContractive.contractive_batch_trained_ridge_gap"
        regionLabel := "Core Nonlinear 2-Layer MLP Contractive Trajectory, Local Sharpness & Generalization Tower"
        observableHead := "OpenTheory.MLPContractive.uniformBatchGap"
        sealedRate := none
        upperDecls :=
          [ "OpenTheory.MLPContractive.contractive_batch_trained_ridge_gap",
            "OpenTheory.MLPContractive.contractive_batch_expected_mse",
            "OpenTheory.MLPLocalSharpness.mlp_adaptive_step_optimal_drop",
            "OpenTheory.TrajectoryGeneralization.contractive_trajectory_generalization_tail",
            "OpenTheory.MLPBatchRisk.batch_trained_expected_mse" ]
        lowerDecls := []
        upperRate := "Horizon-free contractive trajectory envelope, adaptive sharpness descent, and covering generalization tail"
        lowerRate := "Non-contractive deep random-design generalization remains open"
        gapNote := "Upper bounds certified with concrete nonlinear MLP witnesses; drop-rate & drop-safe-step countermodels on false_floor"
        openFrontierIds := ["open_core_noncontractive_deep_mlp_random_design"] },
      { id := "bracket_core_preconditioned_signgd_vs_sgd"
        contextId := "ctx_training_dynamics"
        anchorDecl := "OpenTheory.PreconditionedDescent.signGD_strictly_beats_scalar_sgd"
        regionLabel := "Anisotropic Curvature Preconditioned Descent & SignGD vs Scalar SGD"
        observableHead := "OpenTheory.PreconditionedDescent.signGD_strictly_beats_scalar_sgd"
        sealedRate := none
        upperDecls :=
          [ "OpenTheory.PreconditionedDescent.anisotropic_sharpness_descent",
            "OpenTheory.PreconditionedDescent.signGD_strictly_beats_scalar_sgd",
            "OpenTheory.PreconditionedDescent.preconditioned_pl_geometric_convergence" ]
        lowerDecls := []
        upperRate := "Diagonal preconditioning achieves ∑ g_i² / (2 S_i), SignGD achieves ‖g‖₁² / (2 ‖S‖₁), PL gives (1 - μ_P)^T"
        lowerRate := "Oracle minimax lower bound over all first-order methods remains open"
        gapNote := "Upper bounds certified with concrete 2D anisotropic witness and drop-PL / drop-ratio countermodels" },
      { id := "bracket_core_cnn_vs_mlp_locality_separation"
        contextId := "ctx_training_dynamics"
        anchorDecl := "OpenTheory.ConvolutionalGeneralization.cnn_vs_mlp_sample_complexity_ratio"
        regionLabel := "Convolutional Weight Sharing & Receptive-Field Locality vs Dense MLP Covering Separation"
        observableHead := "OpenTheory.ConvolutionalGeneralization.archComplexity"
        sealedRate := none
        upperDecls :=
          [ "OpenTheory.ConvolutionalGeneralization.cnn_vs_mlp_sample_complexity_ratio",
            "OpenTheory.ConvolutionalGeneralization.cnn_covering_strictly_smaller_than_mlp",
            "OpenTheory.ConvolutionalGeneralization.conv_uniform_deviation_tail",
            "OpenTheory.ConvolutionalGeneralization.convForward_shift_invariant" ]
        lowerDecls := []
        upperRate := "Exact (k / d)-factor covering and log-covering sample-complexity upper-bound ratio"
        lowerRate := "Minimax sample-complexity lower bound across shift-invariant tasks remains open"
        gapNote := "Upper-bound covering separation certified with drop-locality / drop-c-pos / drop-C_axis countermodels" },
      { id := "bracket_core_kernel_ridge_vs_spectral_bias"
        contextId := "ctx_training_dynamics"
        anchorDecl := "OpenTheory.MultiStepSpectralBias.multistep_kernel_growth_improves_ridge_mse"
        regionLabel := "Kernel Ridge / NTK Tangent Regime vs Multi-Step muP Spectral Bias Feature Learning"
        observableHead := "OpenTheory.MultiStepSpectralBias.multistep_kernel_growth_improves_ridge_mse"
        sealedRate := none
        upperDecls :=
          [ "OpenTheory.KernelRidge.fixed_design_kernel_mse",
            "OpenTheory.TangentStep.ntk_tangent_gap",
            "OpenTheory.TangentStep.mup_tangent_gap",
            "OpenTheory.MultiStepSpectralBias.spectral_bias_alignment_cont_ge",
            "OpenTheory.MultiStepSpectralBias.multistep_kernel_growth_improves_ridge_mse" ]
        lowerDecls := []
        upperRate := "NTK/muP tangent bounds + fixed-design kernel ridge MSE + multi-step exponential alignment ≥ 1 - (B₀/S₀) e^{-2 gap t}"
        lowerRate := "Matching fixed-design minimax lower bound remains open"
        gapNote := "Upper bounds certified with concrete witness and drop-spectral-gap countermodel" },
      { id := "bracket_core_l3_canonical_and_model_bridges"
        contextId := "ctx_l3_contexts"
        anchorDecl := "OpenTheory.Generative.seqRollout_canonical"
        regionLabel := "L3 Sibling Context Canonical Representation & Grammar/Torch/TwoLayerNet Model Bridges"
        observableHead := "OpenTheory.Generative.seqRollout_canonical"
        sealedRate := none
        upperDecls :=
          [ "OpenTheory.Assumptions.Canonical.population_canonical",
            "OpenTheory.Assumptions.Canonical.sampling_canonical",
            "OpenTheory.Generative.genMeas_canonical",
            "OpenTheory.Generative.multiDist_canonical",
            "OpenTheory.Generative.seqRollout_canonical",
            "OpenTheory.Generative.adaptive_noise_canonical",
            "OpenTheory.Generative.exactReluMLP_eq_grammar_and_torch_mlp",
            "OpenTheory.Generative.twoLayerNet_eq_torch_legacyForward" ]
        lowerDecls := []
        upperRate := "100% standard-Borel canonical disintegration across L3 sibling contexts + exact model bridges"
        lowerRate := "Structural representation completeness theorems"
        gapNote := "Complete canonical representation and unified model bridges certified" },
      { id := "bracket_singular_rlct_plateau"
        contextId := "ctx_singular_slt"
        anchorDecl := "OpenTheory.Singular.exists_isRLCT"
        regionLabel := "Real-analytic singular learning theory (Hironaka RLCT) & noisy low-rank GD plateau"
        observableHead := "OpenTheory.Singular.exists_isRLCT"
        sealedRate := none
        upperDecls :=
          [ "OpenTheory.Singular.exists_isRLCT",
            "OpenTheory.Plateau.gd_plateau_end_to_end",
            "OpenTheory.Plateau.stopping_rule_end_to_end" ]
        lowerDecls := []
        upperRate := "Rational RLCT λ > 0 (witnessed on K(x) = (x 0)^2); GD plateau asymptotic risk r(M+N-r) < 2 λ_Bayes"
        lowerRate := "Minimax singular lower bound remains open"
        gapNote := "Watanabe-Hironaka RLCT rationality and GD plateau recovery certified with exact real-analytic witness" } ]
  recipes :=
    [ { id := "recipe_empRidge_stability_maximal_coupling"
        contextId := "ctx_coupled_stability_robustness"
        compositionAxis := "stability-transfer"
        combinatorExpr := "empRidge_uniform_replaceOne_stability ∘ exists_optimal_maximal_coupling"
        combinators := ["stability", "maximal_coupling", "bridge_transfer"]
        inputAtoms :=
          [ "OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.empRidge_uniform_replaceOne_stability",
            "OpenTheory.Generative.CoupledStabilityAndRobustness.exists_optimal_maximal_coupling" ]
        composedOutput := "n-independent empirical ridge trained-learner NearTransfer"
        preservedProperty := "|E_{S'}[risk_{ρ'}(W*_{S'})] - E_S[risk_ρ(W*_S)]| ≤ (B + C / wd) * ε (n cancels identically)"
        leanDecls :=
          [ "OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.empRidge_uniform_replaceOne_stability",
            "OpenTheory.Generative.CoupledStabilityAndRobustness.ridge_trained_learner_n_independent_near_transfer",
            "OpenTheory.Bridge.Generative.TrainedTransferBridge.bridge_ridge_trained_learner_n_independent_transfer",
            "OpenTheory.Bridge.Generative.TrainedTransferBridge.bridge_empRidge_sqLoss_n_independent_transfer" ]
        notes := "Composes O(1/(n*wd)) replace-one ridge stability with optimal maximal coupling to eliminate the O(n) dataset-TV blowup" },
      { id := "recipe_coupled_empirical_bridge_mcdiarmid_ipm"
        contextId := "ctx_setting_bridge_near"
        compositionAxis := "empirical-bridge"
        combinatorExpr := "Bridge.locate × McDiarmid_concentration + ClopperPearson × twoSample_IPM"
        combinators := ["prod_coupling", "mcdiarmid", "ipm_transfer"]
        inputAtoms :=
          [ "OpenTheory.Bridge.Generative.EmpiricalBridgeCert.empirical_bridge_coupled_union_bound",
            "OpenTheory.Bridge.Generative.EmpiricalBridgeCert.EmpiricalDatasetLocalizationCert" ]
        composedOutput := "Joint high-probability coupled empirical bridge guarantee on μ_loc × μ_train"
        preservedProperty := "End-to-end realized risk ceiling with explicit residual untestability boundary"
        leanDecls :=
          [ "OpenTheory.Bridge.Generative.EmpiricalBridgeCert.empirical_bridge_end_to_end_guarantee",
            "OpenTheory.Bridge.Generative.EmpiricalBridgeCert.ridge_vs_naive_tv_strict_separation",
            "OpenTheory.Bridge.Generative.EmpiricalBridgeCert.digits8x8_bridge_cert_nonvacuous" ]
        notes := "Unifies localization testing, ridge McDiarmid concentration, and real-data held-out binomial + IPM transfer on one coupled product space" },
      { id := "recipe_telgarsky_deep_relu_composition"
        contextId := "ctx_depth_hierarchy"
        compositionAxis := "depth-composition"
        combinatorExpr := "Arch.seq^D (tentLayer)"
        combinators := ["seq", "weight_sharing"]
        inputAtoms :=
          [ "OpenTheory.Generative.DepthSeparationAndHierarchy.sawtoothArch_zero_error_and_cost",
            "OpenTheory.Generative.DepthSeparationAndHierarchy.sawtoothSharedArch_eval_exact" ]
        composedOutput := "Depth-D O(D)-parameter ReLU network matching 2^D-oscillation sawtooth exactly"
        preservedProperty := "Zero L₁ error with exponential parameter separation over depth-2 / shallow ReLU networks"
        leanDecls :=
          [ "OpenTheory.Generative.DepthSeparationAndHierarchy.sawtoothArch_zero_error_and_cost",
            "OpenTheory.Generative.DepthSeparationAndHierarchy.sawtoothSharedArch_eval_exact",
            "OpenTheory.Generative.DepthSeparationAndHierarchy.telgarsky_grammar_mlp_lower_bound" ]
        notes := "Iterated sequential composition of tent ReLU blocks doubles linear pieces per layer via Models.Grammar.Arch" },
      { id := "recipe_hierarchical_tree_layerwise_gd"
        contextId := "ctx_depth_hierarchy"
        compositionAxis := "hierarchical-learning"
        combinatorExpr := "HierTreeSpec bottom-up Hoeffding layerwise GD + DeepResidualScaling"
        combinators := ["tree_comp", "layerwise_gd", "residual_error_prop"]
        inputAtoms :=
          [ "OpenTheory.Generative.DepthSeparationAndHierarchy.HierTreeSpec",
            "OpenTheory.Generative.DepthSeparationAndHierarchy.hierTree_compositional_upper_bound" ]
        composedOutput := "Polynomial-sample bottom-up recovery of depth-D hierarchical parity/sign trees"
        preservedProperty := "O(D * 2^D * log(2^D / δ)) samples vs MSE ≥ 1 barrier for all degree-< 2^D models"
        leanDecls :=
          [ "OpenTheory.Generative.DepthSeparationAndHierarchy.hierTree_compositional_upper_bound",
            "OpenTheory.Generative.DepthSeparationAndHierarchy.compositional_error_propagation_deepResidual",
            "OpenTheory.Generative.DepthSeparationAndHierarchy.hierTree_multiscale_gd_poly_sample_complexity",
            "OpenTheory.Generative.DepthSeparationAndHierarchy.hierTree_low_degree_orthogonality_and_mse" ]
        notes := "Composes node-level staircase recovery up a binary tree while controlling error propagation through DeepResidualScaling" },
      { id := "recipe_two_layer_induction_head_composition"
        contextId := "ctx_sequence_icl"
        compositionAxis := "sequence-attention"
        combinatorExpr := "Layer1(parabolic_shift_attn) ∘ Layer2(query_key_match_attn)"
        combinators := ["seq", "causal_softmax_attn"]
        inputAtoms :=
          [ "OpenTheory.Generative.SequenceArchSeparation.TwoLayerCausalAttention",
            "OpenTheory.Generative.SequenceArchSeparation.inductionHeadAttn" ]
        composedOutput := "Constant-width O(K^2)-parameter Induction Head solving arbitrary-length Associative Recall"
        preservedProperty := "Zero classification error independent of M vs Ω(M) SSM state/dimension lower bounds"
        leanDecls :=
          [ "OpenTheory.Generative.SequenceArchSeparation.inductionHeadAttn_params_independent_of_M",
            "OpenTheory.Generative.SequenceArchSeparation.inductionHead_zero_classification_error",
            "OpenTheory.Generative.SequenceArchSeparation.attentionVsSSM_separation_fixed_alphabet" ]
        notes := "Two-layer causal softmax attention composes previous-token shift with associative key matching" },
      { id := "recipe_reverse_diffusion_and_group_dro"
        contextId := "ctx_generative_dro"
        compositionAxis := "generative-and-dro"
        combinatorExpr := "T-step KL chain rule + Pinsker + W₁ pushforward + Group-DRO mixture minimax"
        combinators := ["markov_chain", "pinsker", "dro_duality"]
        inputAtoms :=
          [ "OpenTheory.Generative.GenerativeModelingTheory.elbo_exact_decomposition",
            "OpenTheory.Generative.GenerativeModelingTheory.reverseChain_tvDist_le_sqrt_sum" ]
        composedOutput := "End-to-end generative sampling TV/W₁ error control and worst-group DRO PAC guarantee"
        preservedProperty := "Telescoping score-error TV bound sqrt((ε_prior + ∑ ε_t)/2) and sharp factor-K DRO separation"
        leanDecls :=
          [ "OpenTheory.Generative.GenerativeModelingTheory.elbo_exact_decomposition",
            "OpenTheory.Generative.GenerativeModelingTheory.wasserstein1_decoder_error_and_prior_shift",
            "OpenTheory.Generative.GenerativeModelingTheory.genDiff_scoreError_tv_and_expectation_bound",
            "OpenTheory.Generative.GenerativeModelingTheory.multiDist_worstGroup_pac_bound" ]
        notes := "Composes Markov-kernel KL data processing, Wasserstein decoder stability, and finite-sample worst-group DRO concentration" } ]

end OpenTheory.Specs.Generative.GeneralAtlasManifest
