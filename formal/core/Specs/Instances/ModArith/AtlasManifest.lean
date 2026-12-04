import Foundations.Generative.AtlasMeta

/-! # Layer-3 Pluggable Task Instance Manifest: Modular Addition (`Specs/Instances/ModArith/AtlasManifest.lean`)

Thin, computable, zero-`MetaM`, pure-Lean `AtlasModuleManifest` allowing the task-agnostic Layer-2
Generative Atlas Engine (`tools/generative/Engine/Discover.lean`) to discover, contextualize,
frontier-map, bracket, and kernel-certify the entire Modular Addition (Task 1 & Task 2) instance
with **ZERO** ModArith references in `tools/generative/`.

Every Lean declaration string in this manifest is an untrusted discovery hint that `Engine/KernelCert.lean`
independently audits via `env.addDeclCore` + Tarjan SCC axiom audit.
-/

namespace OpenTheory.Specs.Instances.ModArith

open OpenTheory.Generative

def atlasManifest : AtlasModuleManifest where
  manifestId := "instance-modarith"
  scope := .taskInstance "modarith"
  coveredModules := ["Assumptions.Instances.RelabelledModularAddition", "Assumptions.Instances.FoldedModularAddition", "Theory.Instances.ModArith.RelabelledModAdd", "Theory.Instances.ModArith.RelabelledModAddSampling", "Theory.Instances.ModArith.RelabelledModAddNeural", "Theory.Instances.ModArith.ModArithArchitectures", "Theory.Instances.ModArith.ModArithSOTAArchs", "Theory.Instances.ModArith.FoldedModAdd", "Theory.Instances.ModArith.Task2TightAndNoise", "Theory.Instances.ModArith.ModArithDynamics", "Theory.Instances.ModArith.ModArithPredictiveDynamics", "Theory.Instances.ModArith.ModArithWitnesses", "Theory.Instances.ModArith.ModArithRobustness", "Theory.Instances.ModArith.ModArithExpandedAssumptions", "Theory.Instances.ModArith.ModArithExpandedWitnesses", "Theory.Instances.ModArith.ModArithMinimalityCountermodels", "Bridge.Instances.ModArith.GroupLawTester", "Bridge.Instances.ModArith.FoldedModTester", "Bridge.Instances.ModArith.ModArithTransferAndEmpirical", "Bridge.Instances.ModArith.Registry", "Specs.Instances.ModArith.ModArithMaster", "Specs.Instances.ModArith.ModArithExpandedMaster", "Specs.Instances.ModArith.AtlasManifest"]
  contexts :=
    [
      { id := "ctx_relabelled_modadd"
        parentIds := ["ctx_setting_wellposed"]
        activeStructs :=
          [ "Equiv.Perm[ZMod p]", "NeZero p", "Fact (Nat.Prime p)",
            "Population.Uniform[ZMod p × ZMod p]", "Objective.ZeroOne",
            "Sampling.WithoutReplacement", "Sampling.IID",
            "GuardedContaminated", "GuardedSelectionBiased",
            "OneHotMLP", "QuadMLP", "DeepReLUMLP",
            "OneLayerAttention", "DepthLTransformer", "SelectiveSSM", "LTISSM" ]
        intrinsicCarriers :=
          [ "OpenTheory.Assumptions.Instances.RelabelledModularAddition.relabelTarget",
            "OpenTheory.Generative.RelabelledModAddNeural.OneHotMLP",
            "OpenTheory.Generative.ModArithArchitectures.QuadMLP" ]
        scope := .taskInstance "modarith"
        description := "Layer-3 Task 1 instance: relabelled modular addition (Orbit-Stabilizer, 4 guarded samplings, sharp Theta(p log p) brackets, 6 neural architectures, all-4-optimizer gauge equivariance, Fourier vs NTK, GroupLawTester)" },
      { id := "ctx_folded_modadd"
        parentIds := ["ctx_relabelled_modadd"]
        activeStructs :=
          [ "Equiv.Perm[ZMod p]", "Equiv.Perm[ZMod q]", "NeZero p", "NeZero q",
            "Nat.Prime[p]", "Nat.Prime[q]", "LT[q < p]",
            "Models.Grammar.Arch.seq", "FoldedOneHotMLP", "FoldedModTester" ]
        intrinsicCarriers :=
          [ "OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd",
            "OpenTheory.Assumptions.Instances.FoldedModularAddition.relabelFoldedTarget",
            "OpenTheory.Generative.ModArithDynamics.FoldedOneHotMLP" ]
        scope := .taskInstance "modarith"
        description := "Layer-3 Task 2 compositional instance: folded modular addition ((a + b) mod p) mod q for primes q < p (order-2 carry-seam stabilizer collapse, 2-stage composition, sharp Theta(q/p^2) contamination & Omega((p^2/q) log(p/q)) lower bounds, FoldedModTester)" },
      { id := "ctx_sota_architectures"
        parentIds := ["ctx_folded_modadd"]
        activeStructs :=
          [ "SOTAArch", "CostVector", "SoftmaxTransformer", "GLUNet", "SwiGLUNet",
            "SparseMoE", "IsValidTopKRouter", "ScaledResNet", "CircularConvNet", "CayleyGNN" ]
        intrinsicCarriers :=
          [ "OpenTheory.Generative.ModArithSOTAArchs.SoftmaxTransformer",
            "OpenTheory.Generative.ModArithSOTAArchs.SparseMoE",
            "OpenTheory.Generative.ModArithSOTAArchs.CircularConvNet",
            "OpenTheory.Generative.ModArithSOTAArchs.CayleyGNN" ]
        scope := .taskInstance "modarith"
        description := "Layer-3 12-architecture SOTA expressivity, active-FLOP hierarchy, RoPE softmax attention, GLU/SwiGLU, top-1 SparseMoE, 1/L-ScaledResNet, CircularConvNet DFT diagonalization, and CayleyGNN" }
    ]
  witnesses :=
    [
      { witnessDecl := "OpenTheory.Specs.Generative.ModArithMaster.task1_and_task2_nonvacuous_p67_witness"
        contextId := "ctx_folded_modadd"
        targetDecls :=
          [ "OpenTheory.Specs.Generative.ModArithMaster.task1_predictive_theorem",
            "OpenTheory.Specs.Generative.ModArithMaster.task2_predictive_theorem",
            "OpenTheory.Specs.Generative.ModArithMaster.rung1_discrete_group_theorem" ]
        notes := "Concrete prime pair (p = 67, q = 3) verifying Task 1 + Task 2 + sub-table WoR non-vacuity" },
      { witnessDecl := "OpenTheory.Specs.Generative.ModArithExpandedMaster.expanded_predictive_p17_q3_witness"
        contextId := "ctx_sota_architectures"
        targetDecls :=
          [ "OpenTheory.Specs.Generative.ModArithExpandedMaster.expanded_modArith_predictive_theorem" ]
        notes := "Concrete prime pair (p = 17, q = 3) for expanded 12-architecture ModArith master certificate" },
      { witnessDecl := "OpenTheory.Specs.Generative.ModArithExpandedMaster.expanded_predictive_p293_q2_contamination_separation_witness"
        contextId := "ctx_folded_modadd"
        targetDecls :=
          [ "OpenTheory.Generative.Task2TightAndNoise.folded_contaminated_separation_vs_task1" ]
        notes := "Concrete prime pair (p = 293, q = 2) witnessing strict 144*q < p Huber contamination separation" },
      { witnessDecl := "OpenTheory.Instances.ModArith.ExpandedWitnesses.witness_sota_twelve_arch_comparison"
        contextId := "ctx_sota_architectures"
        targetDecls :=
          [ "OpenTheory.Specs.Generative.ModArithExpandedMaster.sota_twelve_arch_predictive_theorem" ]
        notes := "Premise-matched witness across all 12 SOTA ModArith architecture families" },
      { witnessDecl := "OpenTheory.Generative.ModArithWitnesses.witness_relabelModAdd_p17"
        contextId := "ctx_relabelled_modadd"
        targetDecls :=
          [ "OpenTheory.Generative.RelabelledModAdd.relabel_recovery_lower_bound_missing_symbol",
            "OpenTheory.Generative.RelabelledModAddSampling.iid_recovery_lower_bound_missing_symbol" ]
        notes := "Concrete p = 17 witness certifying 1 <= (17/24) log 16 lower-bound threshold" }
    ]
  countermodels :=
    [
      { id := "nseq_disproved_relabel_blr_fails_drop_ge2"
        counterDecl := "OpenTheory.Bridge.Instances.ModArith.TransferAndEmpirical.cm_relabel_blr_fails_drop_ge2"
        contextId := "ctx_relabelled_modadd"
        targetSequentDecl := "OpenTheory.Bridge.Generative.GroupLawTester.blr_linearityCheck_fails_under_relabel"
        droppedPremiseHead := "2 ≤ p"
        witnessSummary := "Dropping 2 ≤ p (p = 1, |ZMod 1| = 1) makes every function additive, refuting BLR failure on ZMod 1" },
      { id := "nseq_disproved_folded_groupLaw_rejects_drop_q_lt_p"
        counterDecl := "OpenTheory.Bridge.Instances.ModArith.TransferAndEmpirical.cm_folded_groupLawTester_rejects_drop_q_lt_p"
        contextId := "ctx_folded_modadd"
        targetSequentDecl := "OpenTheory.Bridge.Generative.FoldedModTester.groupLawTester_rejects_foldedModAdd"
        droppedPremiseHead := "q < p"
        witnessSummary := "Dropping q < p (p = q = 2) makes foldMod 2 2 identity, so group-law tester accepts with rejection probability 0" },
      { id := "nseq_disproved_task1_drop_contamination_small"
        counterDecl := "OpenTheory.Generative.ModArithWitnesses.countermodel_task1_drop_contamination_small"
        contextId := "ctx_relabelled_modadd"
        targetSequentDecl := "OpenTheory.Generative.RelabelledModAddSampling.contaminated_minEmpErr_recovery_bound"
        droppedPremiseHead := "36"
        witnessSummary := "Dropping small-contamination guard (p=7, ε=6/7) makes distinct Task-1 targets have tvDist=0 (error ≥ 1/2 at all n)" },
      { id := "nseq_disproved_relabel_not_identifiable_perm_drop_ge3"
        counterDecl := "OpenTheory.Instances.ModArith.MinimalityCountermodels.cm_relabel_not_identifiable_perm_drop_ge3"
        contextId := "ctx_relabelled_modadd"
        targetSequentDecl := "OpenTheory.Assumptions.Instances.RelabelledModularAddition.not_identifiable_perm"
        droppedPremiseHead := "3 ≤ p"
        witnessSummary := "Dropping 3 ≤ p (p = 2, |Aut(ZMod 2)| = 1) makes the permutation π uniquely identifiable from relabelTarget" },
      { id := "nseq_disproved_task2_drop_q_lt_p"
        counterDecl := "OpenTheory.Generative.ModArithWitnesses.countermodel_task2_drop_q_lt_p"
        contextId := "ctx_folded_modadd"
        targetSequentDecl := "OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd_not_left_cancel"
        droppedPremiseHead := "q < p"
        witnessSummary := "Dropping q < p (primes p=3, q=5) makes foldMod 3 5 injective and refutes foldedModAdd_not_left_cancel" },
      { id := "nseq_disproved_task2_drop_coprime"
        counterDecl := "OpenTheory.Generative.ModArithWitnesses.countermodel_task2_drop_coprime"
        contextId := "ctx_folded_modadd"
        targetSequentDecl := "OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd_not_isAddHom"
        droppedPremiseHead := "Nat.Prime"
        witnessSummary := "Dropping coprimality / ¬(q ∣ p) (p=6, q=3 with 3 < 6) makes foldedModAdd 6 3 an AddHom and destroys aperiodicity" },
      { id := "nseq_disproved_drop_task2_contamination_lt_4q"
        counterDecl := "OpenTheory.Instances.ModArith.ExpandedWitnesses.countermodel_drop_task2_contamination_lt_4q_div_psq"
        contextId := "ctx_folded_modadd"
        targetSequentDecl := "OpenTheory.Generative.Task2TightAndNoise.folded_contaminated_expected_risk_upper_q_div_psq"
        droppedPremiseHead := "6 *"
        witnessSummary := "Dropping ε ≤ q / (6 p²) (p=293, q=2, ε=8/293² < 1/(36*293)) breaks Task 2 (tvDist = 0, E_S[risk] ≥ 2/293²) while Task 1 still recovers" },
      { id := "nseq_disproved_folded_not_isAddHom_drop_q_lt_p"
        counterDecl := "OpenTheory.Instances.ModArith.MinimalityCountermodels.cm_folded_not_isAddHom_drop_q_lt_p"
        contextId := "ctx_folded_modadd"
        targetSequentDecl := "OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedModAdd_not_isAddHom"
        droppedPremiseHead := "q < p"
        witnessSummary := "Dropping q < p (p=q=2, both prime) makes foldedModAdd 2 2 an additive homomorphism" },
      { id := "nseq_disproved_folded_aperiodic_drop_not_dvd"
        counterDecl := "OpenTheory.Instances.ModArith.MinimalityCountermodels.cm_folded_aperiodic_drop_not_dvd"
        contextId := "ctx_folded_modadd"
        targetSequentDecl := "OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod_aperiodic"
        droppedPremiseHead := "∣"
        witnessSummary := "Dropping ¬(q ∣ p) (p = 6, q = 3) gives nonzero period d = 3 ≠ 0 for foldMod 6 3" },
      { id := "nseq_disproved_task1_drop_withoutReplacement_le_card"
        counterDecl := "OpenTheory.Generative.ModArithWitnesses.countermodel_task1_drop_withoutReplacement_le_card"
        contextId := "ctx_relabelled_modadd"
        targetSequentDecl := "OpenTheory.Generative.GuardedWithoutReplacement.isProbabilityMeasure"
        droppedPremiseHead := "GuardedWithoutReplacement"
        witnessSummary := "Dropping n ≤ Fintype.card X (X=Bool, n=3 > 2) collapses raw Sampling.WithoutReplacement to zero measure" },
      { id := "nseq_disproved_circularConv_relabel_drop_ge4"
        counterDecl := "OpenTheory.Instances.ModArith.MinimalityCountermodels.cm_circularConv_relabel_drop_ge4"
        contextId := "ctx_sota_architectures"
        targetSequentDecl := "OpenTheory.Generative.ModArithSOTAArchs.circularConvNet_cannot_solve_arbitrary_relabel"
        droppedPremiseHead := "4 ≤ p"
        witnessSummary := "Dropping 4 ≤ p (p = 2, all permutations affine) allows CircularConvNet to solve every relabelling on ZMod 2" },
      { id := "nseq_disproved_drop_lr_stability_bound"
        counterDecl := "OpenTheory.Instances.ModArith.ExpandedWitnesses.countermodel_drop_lr_stability_bound"
        contextId := "ctx_relabelled_modadd"
        targetSequentDecl := "OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.spectral_gd_converges_of_lr_stable"
        droppedPremiseIdx := some 5
        droppedPremiseHead := "2 / (r + r_1)"
        witnessSummary := "Dropping η < 2 / (α + wd) (p=5, α=1, wd=1, η=3/2) forces exponential divergence |e(t)| → +∞, refuting spectral_gd_converges_of_lr_stable" },
      { id := "nseq_disproved_drop_weight_decay_positive"
        counterDecl := "OpenTheory.Instances.ModArith.ExpandedWitnesses.countermodel_drop_weight_decay_positive"
        contextId := "ctx_relabelled_modadd"
        targetSequentDecl := "OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.spectral_gd_nullspace_decays_of_wd_pos"
        droppedPremiseIdx := some 3
        droppedPremiseHead := "hwd"
        witnessSummary := "Dropping 0 < wd (wd=0, p=5) permanently freezes null-space coordinate at 1 ≠ 0 under GD & Adam, refuting spectral_gd_nullspace_decays_of_wd_pos" },
      { id := "nseq_disproved_drop_certified_robust_radius"
        counterDecl := "OpenTheory.Instances.ModArith.ExpandedWitnesses.countermodel_drop_certified_robust_radius"
        contextId := "ctx_relabelled_modadd"
        targetSequentDecl := "OpenTheory.Instances.ModArith.Robustness.fourier_circuit_certified_robust_radius_task1"
        droppedPremiseHead := "l2NormVec"
        witnessSummary := "Dropping r ≤ r_cert (p=5, q=2, r=√2) admits constructive ℓ_2 = √2 adversarial attack forcing 100% misclassification on Task 1 & 2" },
      { id := "nseq_disproved_drop_supercritical_scaling"
        counterDecl := "OpenTheory.Instances.ModArith.ExpandedWitnesses.countermodel_drop_supercritical_scaling"
        contextId := "ctx_relabelled_modadd"
        targetSequentDecl := "OpenTheory.Instances.ModArith.ExpandedAssumptions.task1_scaling_law_supercritical_tendsto_zero"
        droppedPremiseHead := "Filter.Eventually"
        witnessSummary := "Dropping supercritical n / (p log p) scaling (n_sub(p) = 1) forces Task-1 minimax error ≥ 1/4 eventually, refuting Tendsto → 0" },
      { id := "nseq_disproved_drop_pretrained_backbone_task2"
        counterDecl := "OpenTheory.Instances.ModArith.ExpandedWitnesses.countermodel_drop_pretrained_backbone_task2"
        contextId := "ctx_folded_modadd"
        targetSequentDecl := "OpenTheory.Instances.ModArith.ExpandedAssumptions.transfer_beats_scratch_sample_separation"
        droppedPremiseIdx := some 11
        droppedPremiseHead := "herm_mem"
        witnessSummary := "Dropping the gauge-fixed pretrained Task-1 backbone supplying exact π_in (p=97, q=2, n=12) forces every from-scratch Task-2 learner to suffer minimax error ≥ 1/4 > 1/10" }
    ]
  openFrontiers :=
    [
      { id := "of_task1_deep_nonlinear_adamw_grokking"
        propDecl := "OpenTheory.Specs.Generative.ModArithMaster.OpenFrontier_Task1_DeepNonlinearAdamWGrokking"
        contextId := "ctx_relabelled_modadd"
        claimTemplate := "opt_error"
        description := "End-to-end joint multi-layer smooth SiLU MLP AdamW grokking on Task 1" },
      { id := "of_task2_deep_nonlinear_compositional_grokking"
        propDecl := "OpenTheory.Specs.Generative.ModArithMaster.OpenFrontier_Task2_DeepNonlinearCompositionalGrokking"
        contextId := "ctx_folded_modadd"
        claimTemplate := "opt_error"
        description := "End-to-end joint multi-layer smooth SiLU MLP AdamW compositional grokking on Task 2" },
      { id := "of_task1_sharp_const_groupLaw_localToGlobal"
        propDecl := "OpenTheory.Specs.Generative.ModArithMaster.OpenFrontier_Task1_SharpConstGroupLawLocalToGlobal"
        contextId := "ctx_relabelled_modadd"
        claimTemplate := "bridge_blackbox"
        description := "Dimension-independent O(1) LocalToGlobal stability constant for full pi-invariant GroupLawTester" },
      { id := "of_softmax_transformer_joint_attention_gd"
        propDecl := "OpenTheory.Specs.Generative.ModArithExpandedMaster.OpenFrontier_SoftmaxTransformer_JointAttentionGD"
        contextId := "ctx_sota_architectures"
        claimTemplate := "opt_error"
        description := "Joint all-parameter GD convergence of SoftmaxTransformer with RoPE on Task 1" },
      { id := "of_task2_tight_wor_exact_recovery_upper"
        propDecl := "OpenTheory.Specs.Generative.ModArithExpandedMaster.OpenFrontier_Task2_TightWorExactRecoveryUpper"
        contextId := "ctx_folded_modadd"
        claimTemplate := "sample_complexity"
        description := "Tight O((p^2 / q) log(p / delta)) exact-recovery WoR upper bound closing Task 2 bracket" }
    ]
  bridgeCerts :=
    [
      { entryId := "bridge-relabel-group-law"
        bridgeModule := "Bridge.Instances.ModArith.GroupLawTester"
        axis := "task"
        targetPrimitives := ["relabel-group-law"]
        accessModel := .queries
        status := .blackBoxTestable
        distanceMetric := "taskDist"
        localToGlobalConst := some "p ^ 3"
        leanDecls :=
          [ "OpenTheory.Bridge.Generative.GroupLawTester.relabelGroupCheck_localToGlobal_prime",
            "OpenTheory.Bridge.Generative.GroupLawTester.locate_relabelGroup_prime",
            "OpenTheory.Bridge.Generative.GroupLawTester.locate_relabelGroup_near_prime",
            "OpenTheory.Bridge.Generative.GroupLawTester.groupLawTester_relabel_invariant_summary" ]
        notes := "pi-invariant abelian group-law tester (commutativity, associativity, left cancellation) for Task 1" },
      { entryId := "bridge-relabel-comm-sharp"
        bridgeModule := "Bridge.Instances.ModArith.GroupLawTester"
        axis := "task"
        targetPrimitives := ["commutative"]
        accessModel := .queries
        status := .blackBoxTestable
        distanceMetric := "taskDist"
        localToGlobalConst := some "1/2 (O(1), independent of p)"
        leanDecls :=
          [ "OpenTheory.Bridge.Generative.GroupLawTester.commCheck_localToGlobal_half",
            "OpenTheory.Bridge.Generative.GroupLawTester.commCheck_localToGlobal_const",
            "OpenTheory.Bridge.Generative.GroupLawTester.locate_comm_sharp",
            "OpenTheory.Bridge.Generative.GroupLawTester.locate_comm_sharp_query_complexity" ]
        notes := "Dimension-free O(1/eps^2 log(1/delta)) 2-query local commutativity tester with sharp constant 1/2" },
      { entryId := "bridge-folded-mod-tester"
        bridgeModule := "Bridge.Instances.ModArith.FoldedModTester"
        axis := "task"
        targetPrimitives := ["folded-mod-add"]
        againstPrimitives := ["relabel-group-law"]
        accessModel := .queries
        status := .blackBoxTestable
        distanceMetric := "taskDist"
        localToGlobalConst := some "p ^ 3 (full-table verifier)"
        leanDecls :=
          [ "OpenTheory.Bridge.Generative.FoldedModTester.groupLawTester_rejects_foldedModAdd",
            "OpenTheory.Bridge.Generative.FoldedModTester.foldedStructuralCheck_relabel_invariant",
            "OpenTheory.Bridge.Generative.FoldedModTester.foldedModTester_localToGlobal",
            "OpenTheory.Bridge.Generative.FoldedModTester.locate_foldedMod_prime",
            "OpenTheory.Bridge.Generative.FoldedModTester.locate_foldedMod_near_prime" ]
        notes := "Full-table (pi_in, pi_out)-invariant structural verifier for Task 2 folded modular addition" },
      { entryId := "bridge-folded-comm-sharp"
        bridgeModule := "Bridge.Instances.ModArith.FoldedModTester"
        axis := "task"
        targetPrimitives := ["commutative"]
        accessModel := .queries
        status := .blackBoxTestable
        distanceMetric := "taskDist"
        localToGlobalConst := some "1/2 (O(1), independent of p, q)"
        leanDecls :=
          [ "OpenTheory.Bridge.Generative.FoldedModTester.foldedCommCheck_relabel_invariant",
            "OpenTheory.Bridge.Generative.FoldedModTester.foldedCommCheck_localToGlobal_half",
            "OpenTheory.Bridge.Generative.FoldedModTester.locate_foldedMod_comm" ]
        notes := "Genuine 2-query (pi_in, pi_out)-invariant local commutativity tester with constant 1/2" },
      { entryId := "wb-folded-composed-arch"
        bridgeModule := "Bridge.Instances.ModArith.FoldedModTester"
        axis := "architecture"
        targetPrimitives := ["depth-le", "width-le", "num-params-le", "sgd-step", "bounded-01"]
        accessModel := .whiteBox
        status := .whiteBoxCheckable
        distanceMetric := "exact"
        leanDecls :=
          [ "OpenTheory.Bridge.Generative.FoldedModTester.foldedMod_composed_arch_whitebox_checkable" ]
        notes := "Exact white-box checkability for sequentially composed Grammar.Arch budgets and Task-2 loss" },
      { entryId := "bridge-limit-folded-mixture"
        bridgeModule := "Bridge.Instances.ModArith.FoldedModTester"
        axis := "sampling"
        targetPrimitives := ["iid", "folded-mod-add"]
        againstPrimitives := ["mixture-of-iid"]
        accessModel := .samples
        status := .provablyUntestable
        distanceMetric := "TV"
        leanDecls :=
          [ "OpenTheory.Bridge.Generative.FoldedModTester.foldedMod_iid_vs_mixture_untestable",
            "OpenTheory.Bridge.Generative.FoldedModTester.foldedMod_whitebox_and_untestable_boundaries" ]
        notes := "Sample-access no-go on foldedModAddSetting: IID cannot be separated from MixtureOfIID" },
      { entryId := "wb-adversarial-robustness-task1"
        bridgeModule := "Bridge.Instances.ModArith.ModArithTransferAndEmpirical"
        axis := "architecture"
        targetPrimitives := ["relabel-group-law", "adversarial-robustness"]
        accessModel := .whiteBox
        status := .whiteBoxCheckable
        distanceMetric := "l2 / linf perturbation"
        localToGlobalConst := some "l2 bracket [1 / (50 * sqrt p), sqrt 2]; linf bracket [1 / (50 * p), 1]"
        leanDecls :=
          [ "OpenTheory.Bridge.Instances.ModArith.TransferAndEmpirical.bridge_adversarial_robustness_cert_task1" ]
        notes := "White-box certified l2 and linf robustness bracket for Task 1 Fourier QuadMLP" },
      { entryId := "wb-adversarial-robustness-task2"
        bridgeModule := "Bridge.Instances.ModArith.ModArithTransferAndEmpirical"
        axis := "architecture"
        targetPrimitives := ["folded-mod-add", "adversarial-robustness"]
        accessModel := .whiteBox
        status := .whiteBoxCheckable
        distanceMetric := "l2 / linf perturbation"
        localToGlobalConst := some "l2 bracket [1 / (50 * (p/q + 1) * sqrt p), sqrt 2]"
        leanDecls :=
          [ "OpenTheory.Bridge.Instances.ModArith.TransferAndEmpirical.bridge_adversarial_robustness_cert_task2" ]
        notes := "White-box certified l2 and linf robustness bracket for Task 2 composed foldModHead ∘ fourierQuadMLP" },
      { entryId := "bridge-perturbed-mod17-empirical-cert"
        bridgeModule := "Bridge.Instances.ModArith.ModArithTransferAndEmpirical"
        axis := "sampling"
        targetPrimitives := ["perturbed-mod-add-17", "relabel-group-law"]
        againstPrimitives := ["naive-dataset-tv"]
        accessModel := .queries
        status := .blackBoxTestable
        distanceMetric := "taskDist / McDiarmid"
        localToGlobalConst := some "n-independent coupled transfer (p = 17, eps <= 1/100)"
        leanDecls :=
          [ "OpenTheory.Bridge.Instances.ModArith.TransferAndEmpirical.perturbedModAdd17_end_to_end_cert",
            "OpenTheory.Bridge.Instances.ModArith.TransferAndEmpirical.perturbedModAdd17_comm_sharp_end_to_end_cert" ]
        notes := "Concrete coupled product-space empirical Bridge certificate on perturbed ZMod 17 addition" }
    ]
  bridgeTransfers :=
    [
      { transferId := "transfer-relabel-group-near"
        bridgeModule := "Bridge.Instances.ModArith.GroupLawTester"
        axis := "task"
        scope := .fixedParam
        distanceMetric := "taskDist"
        degradationRate := "B * eps (eps = p^3 * (tau + t))"
        residualAssumptions := ["Fixed parameter theta", "Loss in [0, B]", "Uniform ZMod p x ZMod p", "Finite eps"]
        leanDecls := ["OpenTheory.Bridge.Generative.GroupLawTester.relabelGroup_near_risk_transfer"] },
      { transferId := "transfer-folded-mod-near"
        bridgeModule := "Bridge.Instances.ModArith.FoldedModTester"
        axis := "task"
        scope := .fixedParam
        distanceMetric := "taskDist"
        degradationRate := "B * eps"
        residualAssumptions := ["Fixed parameter theta", "Loss in [0, B]", "Primes q < p", "Finite eps"]
        leanDecls :=
          [ "OpenTheory.Bridge.Generative.FoldedModTester.foldedMod_near_risk_transfer",
            "OpenTheory.Bridge.Generative.FoldedModTester.foldedMod_risk_le_of_near" ] },
      { transferId := "transfer-fourier-ridge-n-independent"
        bridgeModule := "Bridge.Instances.ModArith.ModArithTransferAndEmpirical"
        axis := "algorithm"
        scope := .trainedStability
        distanceMetric := "TV"
        degradationRate := "n-independent O(p^2 / wd^2) * eps (Task 1 & Task 2)"
        residualAssumptions := ["Weight decay wd > 0", "Fixed Fourier features (||Phi||^2 = p)", "One-hot labels"]
        leanDecls :=
          [ "OpenTheory.Bridge.Instances.ModArith.TransferAndEmpirical.bridge_fourier_ridge_n_independent_transfer_task1",
            "OpenTheory.Bridge.Instances.ModArith.TransferAndEmpirical.bridge_fourier_ridge_n_independent_transfer_task2" ] }
    ]
  sharpBrackets :=
    [
      { id := "bracket_relabelled_modadd_exact_recovery"
        contextId := "ctx_relabelled_modadd"
        anchorDecl := "OpenTheory.Generative.RelabelledModAdd.distance_stratified_recovery_bound"
        regionLabel := "Task 1: RelabelledModularAddition (WithoutReplacement, Uniform)"
        observableHead := "OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass"
        sealedRate := some "Theta(p log p)"
        upperDecls := ["OpenTheory.Generative.RelabelledModAdd.distance_stratified_recovery_bound", "OpenTheory.Generative.RelabelledModAdd.erm_exact_recovery_bound", "OpenTheory.Generative.RelabelledModAddSampling.iid_distance_stratified_recovery_bound"]
        lowerDecls := ["OpenTheory.Generative.RelabelledModAdd.relabel_recovery_lower_bound_missing_symbol", "OpenTheory.Generative.RelabelledModAddSampling.withoutReplacement_minimax_risk_lower_bound"]
        upperRate := "O(p log(p / delta)) (n >= 8 p log(4p / delta))"
        lowerRate := "Omega(p log p) (n <= (p / 24) log(p - 1); minimax 0-1 risk >= (p - 4) / (2 p^2))"
        gapNote := "Sharp Theta(p log p) WithoutReplacement sample-complexity & minimax bracket sealed; naive union bound proved vacuous at n = p^2" },
      { id := "bracket_relabelled_modadd_exact_recovery_p17"
        contextId := "ctx_relabelled_modadd"
        anchorDecl := "OpenTheory.Generative.RelabelledModAdd.distance_stratified_recovery_bound"
        regionLabel := "Task 1: RelabelledModularAddition (WithoutReplacement, Uniform, p >= 17)"
        observableHead := "OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass"
        sealedRate := some "Theta(p log p)"
        upperDecls := ["OpenTheory.Generative.RelabelledModAdd.distance_stratified_recovery_bound", "OpenTheory.Generative.RelabelledModAdd.erm_exact_recovery_bound"]
        lowerDecls := ["OpenTheory.Generative.RelabelledModAdd.relabel_recovery_lower_bound_missing_symbol", "OpenTheory.Generative.RelabelledModAddSampling.withoutReplacement_minimax_risk_lower_bound"]
        upperRate := "O(p log(p / delta)) (inherited downward from general p >= 2 WithoutReplacement class)"
        lowerRate := "Omega(p log p) (direct lower bound at p >= 17: n <= (p / 24) log(p - 1))"
        gapNote := "Asymptotic p >= 17 Task-1 WithoutReplacement class inheriting upper bounds downward and providing direct minimax lower bounds" },
      { id := "bracket_task1_iid_exact_recovery_base"
        contextId := "ctx_relabelled_modadd"
        anchorDecl := "OpenTheory.Generative.RelabelledModAddSampling.iid_distance_stratified_recovery_bound"
        regionLabel := "Task 1: RelabelledModularAddition (IID uniform sampling, p >= 2)"
        observableHead := "OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass"
        sealedRate := some "Theta(p log p)"
        upperDecls := ["OpenTheory.Generative.RelabelledModAddSampling.iid_distance_stratified_recovery_bound"]
        lowerDecls := ["OpenTheory.Generative.RelabelledModAddSampling.iid_recovery_lower_bound_missing_symbol", "OpenTheory.Generative.RelabelledModAddSampling.iid_minimax_risk_lower_bound", "OpenTheory.Generative.RelabelledModAdd.relabel_recovery_lower_bound_missing_symbol", "OpenTheory.Generative.RelabelledModAddSampling.withoutReplacement_minimax_risk_lower_bound"]
        upperRate := "O(p log(p / delta)) (n >= 8 p log(4p / delta))"
        lowerRate := "Omega(p log p) (inherited upward from p >= 17 IID class)"
        gapNote := "Task-1 IID class sealing Theta(p log p) with direct upper bound and upward-inherited minimax lower bound" },
      { id := "bracket_task1_iid_exact_recovery"
        contextId := "ctx_relabelled_modadd"
        anchorDecl := "OpenTheory.Generative.RelabelledModAddSampling.iid_distance_stratified_recovery_bound"
        regionLabel := "Task 1: RelabelledModularAddition (IID uniform sampling, p >= 17)"
        observableHead := "OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass"
        sealedRate := some "Theta(p log p)"
        upperDecls := ["OpenTheory.Generative.RelabelledModAddSampling.iid_distance_stratified_recovery_bound"]
        lowerDecls := ["OpenTheory.Generative.RelabelledModAddSampling.iid_recovery_lower_bound_missing_symbol", "OpenTheory.Generative.RelabelledModAddSampling.iid_minimax_risk_lower_bound"]
        upperRate := "O(p log(p / delta)) (n >= 8 p log(4p / delta))"
        lowerRate := "Omega(p log p) (n <= (p / 12) log(p - 1); minimax 0-1 risk >= (p - 4) / (2 p^2))"
        gapNote := "Sharp Theta(p log p) IID sample-complexity bracket sealed; WithoutReplacement strictly dominates IID on survival probability" },
      { id := "bracket_task1_contaminated_breakdown"
        contextId := "ctx_relabelled_modadd"
        anchorDecl := "OpenTheory.Generative.RelabelledModAddSampling.contaminated_minEmpErr_recovery_bound"
        regionLabel := "Task 1: RelabelledModularAddition (GuardedContaminated Huber noise)"
        observableHead := "OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass"
        sealedRate := some "Theta(1 / p) breakdown threshold"
        upperDecls := ["OpenTheory.Generative.RelabelledModAddSampling.contaminated_minEmpErr_recovery_bound"]
        lowerDecls := ["OpenTheory.Generative.RelabelledModAddSampling.contaminated_breakdown_leCam_lower_bound"]
        upperRate := "Exact recovery for eps <= 1 / (36 p) at n >= 48 p log(6p / delta)"
        lowerRate := "Information-theoretic breakdown at eps >= 6 / p (tvDist = 0, minimax error >= 1/2 for all n)"
        gapNote := "Sharp Theta(1 / p) Huber contamination breakdown threshold sealed up to multiplicative constant" },
      { id := "bracket_task1_selection_biased_recovery"
        contextId := "ctx_relabelled_modadd"
        anchorDecl := "OpenTheory.Generative.RelabelledModAddSampling.selectionBiased_recovery_bound"
        regionLabel := "Task 1: RelabelledModularAddition (GuardedSelectionBiased)"
        observableHead := "OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass"
        sealedRate := some "Theta((p / c) log p) with c = 0 blind-spot impossibility"
        upperDecls := ["OpenTheory.Generative.RelabelledModAddSampling.selectionBiased_recovery_bound"]
        lowerDecls := ["OpenTheory.Generative.RelabelledModAddSampling.selectionBiased_blindSpot_lower_bound"]
        upperRate := "O((p / c) log(p / delta)) under positive normalized coverage c > 0"
        lowerRate := "Impossible at c = 0 (touchSet blind spot forces tvDist = 0 and minimax error >= 1/2)"
        gapNote := "Selection-biased recovery vs blind-spot breakdown sealed across coverage floor c" },
      { id := "bracket_task1_arch_width_capacity"
        contextId := "ctx_relabelled_modadd"
        anchorDecl := "OpenTheory.Generative.ModArithArchitectures.quadMLP_exact_relabelTarget"
        regionLabel := "Task 1: Neural Architecture Width / State-Dim Capacity (QuadMLP, Transformer, SSM)"
        observableHead := "OpenTheory.Generative.ModArithArchitectures.quadLogits"
        sealedRate := some "Theta(p) hidden width / model dim / SSM state dim"
        upperDecls := ["OpenTheory.Generative.ModArithArchitectures.quadMLP_exact_relabelTarget", "OpenTheory.Generative.ModArithArchitectures.transformer_exact_relabelTarget", "OpenTheory.Generative.ModArithArchitectures.selectiveSSM_exact_relabelTarget"]
        lowerDecls := ["OpenTheory.Generative.ModArithArchitectures.linear_readout_width_lower_bound_oneHot", "OpenTheory.Generative.ModArithArchitectures.arch_family_lower_bounds_summary"]
        upperRate := "Exact zero-error Fourier representations at width/dim 2p..4p across all 6 architectures"
        lowerRate := "Universal p-rank lower bound: m >= p (MLP), d >= p & H*d_v >= p (Transformer), d_s >= p (SSM)"
        gapNote := "Sharp Theta(p) architectural capacity bracket sealed across MLPs, Transformers, and SSMs" },
      { id := "bracket_task1_balanced_saddle_escape_delay"
        contextId := "ctx_relabelled_modadd"
        anchorDecl := "OpenTheory.Generative.ModArithDynamics.nonUniform_internal_fourier_rep_emergence_task1"
        regionLabel := "Task 1: Balanced 2-Layer Factorized Fourier-Mode Amplitude GD (Non-Uniform Init)"
        observableHead := "OpenTheory.Generative.ModArithDynamics.fourierFeatureMap"
        sealedRate := some "Theta(log(1 / a_0) / eta)"
        upperDecls := ["OpenTheory.Generative.ModArithDynamics.nonUniform_internal_fourier_rep_emergence_task1"]
        lowerDecls := ["OpenTheory.Generative.EmpiricalRidgeAndSpectralGD.balanced_twoLayer_escape_and_convergence_time"]
        upperRate := "Balanced 2-layer factorized Fourier-mode amplitude GD from strictly non-uniform init (cosSim(0) < 1 -> cosSim(T) >= 1 - eps)"
        lowerRate := "Plateau lower bound: modes stay below 1/2 for all t < log(sqrt(1/2)/a_hi) / eta"
        gapNote := "Exact Theta(log(1/a_0)/eta) saddle-escape plateau & non-uniform Fourier emergence bracket sealed on the factorized 2-layer slice" },
      { id := "bracket_task2_wor_exact_recovery_base"
        contextId := "ctx_folded_modadd"
        anchorDecl := "OpenTheory.Generative.FoldedModAdd.folded_withoutReplacement_pac_bound"
        regionLabel := "Task 2: FoldedModularAddition (WithoutReplacement, primes q < p)"
        observableHead := "OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass"
        sealedRate := none
        upperDecls := ["OpenTheory.Generative.FoldedModAdd.folded_withoutReplacement_pac_bound"]
        lowerDecls := ["OpenTheory.Generative.FoldedModAdd.folded_withoutReplacement_recovery_lower_bound", "OpenTheory.Generative.FoldedModAdd.folded_withoutReplacement_minimax_risk_lower_bound", "OpenTheory.Generative.Task2TightAndNoise.folded_wor_twoPoint_sharp_swap0q_lower_bound"]
        upperRate := "Fixed-eps PAC: O((1/eps)(p log p + q log q)) (non-vacuous for n <= p^2 via folded_withoutReplacement_pac_bound)"
        lowerRate := "Tightened Omega(p^2 / q) WoR minimax lower bound + Omega(p log p) missing-symbol floor"
        gapNote := "Open gap between fixed-eps PAC / naive global-Delta exact recovery and tightened Omega(p^2 / q) WoR exact-recovery lower bound" },
      { id := "bracket_task2_wor_exact_recovery"
        contextId := "ctx_folded_modadd"
        anchorDecl := "OpenTheory.Generative.FoldedModAdd.folded_withoutReplacement_pac_bound"
        regionLabel := "Task 2: FoldedModularAddition (WithoutReplacement, primes q < p, p >= 17)"
        observableHead := "OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedHypothesisClass"
        sealedRate := none
        upperDecls := ["OpenTheory.Generative.FoldedModAdd.folded_withoutReplacement_pac_bound"]
        lowerDecls := ["OpenTheory.Generative.FoldedModAdd.folded_withoutReplacement_recovery_lower_bound", "OpenTheory.Generative.FoldedModAdd.folded_withoutReplacement_minimax_risk_lower_bound", "OpenTheory.Generative.Task2TightAndNoise.folded_wor_twoPoint_sharp_swap0q_lower_bound"]
        upperRate := "Fixed-eps PAC O((1/eps)(p log p + q log q)) (inherited downward)"
        lowerRate := "Tightened Omega(p^2 / q) WoR exact-recovery minimax lower bound + Omega(p log p) floor"
        gapNote := "Open gap between fixed-eps PAC and tightened Omega(p^2 / q) WoR lower bound; matching O((p^2/q) log(p/(q*delta))) upper bound tracked in OpenFrontier_Task2_TightWorExactRecoveryUpper" },
      { id := "bracket_task2_iid_exact_recovery_base"
        contextId := "ctx_folded_modadd"
        anchorDecl := "OpenTheory.Generative.Task2TightAndNoise.folded_iid_twoPoint_sharp_swap0q_lower_bound"
        regionLabel := "Task 2: FoldedModularAddition Exact Recovery (IID uniform sampling, primes q < p, 5 <= p)"
        observableHead := "OpenTheory.Generative.Task2TightAndNoise.folded_iid_twoPoint_sharp_swap0q_lower_bound"
        sealedRate := none
        upperDecls := []
        lowerDecls := ["OpenTheory.Generative.Task2TightAndNoise.folded_iid_twoPoint_sharp_swap0q_lower_bound", "OpenTheory.Generative.Task2TightAndNoise.folded_iid_multiSwap_minimax_log_lower_bound", "OpenTheory.Generative.Task2TightAndNoise.task2_strictly_harder_than_task1_exact_recovery"]
        upperRate := "none (distance-stratified IID exact-recovery upper bound remains open; proved-unwitnessed naive global-Delta bound excluded; fixed-eps PAC is tracked separately in bracket_task2_iid_pac)"
        lowerRate := "Tightened Omega((p^2 / q) log(p / q)) IID hypercube minimax lower bound & Omega(p^2 / q) two-point lower bound"
        gapNote := "Honest lower-only exact-recovery bracket: proved-unwitnessed naive union bound excluded; matching distance-stratified upper bound remains open" },
      { id := "bracket_task2_iid_exact_recovery"
        contextId := "ctx_folded_modadd"
        anchorDecl := "OpenTheory.Generative.FoldedModAdd.folded_iid_recovery_lower_bound"
        regionLabel := "Task 2: FoldedModularAddition Exact Recovery (IID uniform sampling, primes q < p, p >= 17)"
        observableHead := "OpenTheory.Generative.Task2TightAndNoise.folded_iid_twoPoint_sharp_swap0q_lower_bound"
        sealedRate := none
        upperDecls := []
        lowerDecls := ["OpenTheory.Generative.FoldedModAdd.folded_iid_recovery_lower_bound", "OpenTheory.Generative.FoldedModAdd.folded_iid_minimax_risk_lower_bound", "OpenTheory.Generative.Task2TightAndNoise.folded_iid_twoPoint_sharp_swap0q_lower_bound", "OpenTheory.Generative.Task2TightAndNoise.folded_iid_multiSwap_minimax_log_lower_bound", "OpenTheory.Generative.Task2TightAndNoise.task2_strictly_harder_than_task1_exact_recovery"]
        upperRate := "none (distance-stratified IID exact-recovery upper bound remains open; proved-unwitnessed naive global-Delta bound excluded; fixed-eps PAC is tracked separately in bracket_task2_iid_pac)"
        lowerRate := "Tightened Omega((p^2 / q) log(p / q)) IID hypercube minimax lower bound & Omega(p^2 / q) two-point lower bound + Omega(p log p) floor"
        gapNote := "Honest lower-only exact-recovery bracket on p >= 17: proved-unwitnessed naive union bound excluded; matching distance-stratified upper bound remains open" },
      { id := "bracket_task2_iid_pac"
        contextId := "ctx_folded_modadd"
        anchorDecl := "OpenTheory.Generative.FoldedModAdd.folded_iid_uniform_bound"
        regionLabel := "Task 2: FoldedModularAddition Fixed-Epsilon PAC (IID uniform sampling, primes q < p)"
        observableHead := "OpenTheory.Generative.FoldedModAdd.folded_iid_uniform_bound"
        sealedRate := none
        upperDecls := ["OpenTheory.Generative.FoldedModAdd.folded_iid_uniform_bound"]
        lowerDecls := ["OpenTheory.Generative.FoldedModAdd.folded_iid_minimax_risk_lower_bound", "OpenTheory.Generative.Task2TightAndNoise.folded_iid_twoPoint_sharp_swap0q_lower_bound"]
        upperRate := "Fixed-eps IID PAC: O((1/eps)(p log p + q log q)) via folded_iid_uniform_bound (witnessed & non-vacuous)"
        lowerRate := "Minimax expected 0-1 risk >= q / (2 p^2) at n <= p^2 / (8 q) & Omega(p log p) missing-symbol floor"
        gapNote := "Fixed-eps PAC upper bound separated cleanly from exact-recovery lower bounds in bracket_task2_iid_exact_recovery" },
      { id := "bracket_task2_contaminated_breakdown"
        contextId := "ctx_folded_modadd"
        anchorDecl := "OpenTheory.Generative.Task2TightAndNoise.folded_contaminated_expected_risk_upper_q_div_psq"
        regionLabel := "Task 2: FoldedModularAddition (GuardedContaminated Huber noise, primes q < p, 5 <= p, exact E_S[risk] = q/p^2 observable)"
        observableHead := "OpenTheory.Generative.Task2TightAndNoise.folded_contaminated_sharp_theta_q_div_psq_bracket"
        sealedRate := some "Theta(q / p^2) exact same-observable expected 0-1 risk Huber breakdown (c_1 = 1/6 vs c_2 = 4, ratio 24 independent of p, q)"
        upperDecls := ["OpenTheory.Generative.Task2TightAndNoise.folded_contaminated_expected_risk_upper_q_div_psq"]
        lowerDecls := ["OpenTheory.Generative.Task2TightAndNoise.folded_contaminated_sharp_breakdown_leCam_lower_bound"]
        upperRate := "Exact expected 0-1 risk E_S[foldedDisagreeFrac(erm(S), f*)] < q / p^2 (both Bochner and Lebesgue integrals) for all eps <= (1/6) * (q / p^2) via folded_contaminated_expected_risk_upper_q_div_psq"
        lowerRate := "Sharp Le Cam breakdown at eps >= 4 * (q / p^2) (tvDist = 0, exact same observable E_S[foldedDisagreeFrac(A(S), f*)] >= q / p^2 for EVERY estimator A via folded_contaminated_sharp_breakdown_leCam_lower_bound)"
        gapNote := "Sharp Theta(q / p^2) Huber breakdown sealed on the EXACT SAME expected 0-1 risk observable (< q/p^2 vs >= q/p^2, constant ratio 24 independent of p, q); caveat: exact-recovery h = f* (zero disagreement) still has an O(q) factor gap between Delta = 1/p^2 and 4q/p^2" },
      { id := "bracket_task2_order2_stabilizer"
        contextId := "ctx_folded_modadd"
        anchorDecl := "OpenTheory.Assumptions.Instances.FoldedModularAddition.card_foldedTargetStabilizer_prime"
        regionLabel := "Task 2: Carry-Seam Order-2 Stabilizer Collapse & Exact Orbit Size (5 <= p)"
        observableHead := "OpenTheory.Assumptions.Instances.FoldedModularAddition.foldedTargetStabilizer"
        sealedRate := some "Exact |Stab| = 2 < p - 1, |H_{p,q}| = (p! * q!) / 2"
        upperDecls := ["OpenTheory.Assumptions.Instances.FoldedModularAddition.card_foldedTargetStabilizer_prime", "OpenTheory.Assumptions.Instances.FoldedModularAddition.card_foldedHypothesisClass_prime"]
        lowerDecls := ["OpenTheory.Assumptions.Instances.FoldedModularAddition.card_foldedTargetStabilizer_lt_relabelTargetStabilizer"]
        upperRate := "Exact stabilizer cardinality = 2 (identity + seam reflection) & orbit size (p! q!)/2"
        lowerRate := "Strict collapse 2 < p - 1 vs Task 1 multiplicative stabilizer for all primes p >= 5"
        gapNote := "Exact carry-seam symmetry collapse & hypothesis-class cardinality sealed" },
      { id := "bracket_task2_modularity_params"
        contextId := "ctx_folded_modadd"
        anchorDecl := "OpenTheory.Generative.ModArithArchitectures.quadMLP_foldMod_exact"
        regionLabel := "Task 2: 2-Stage Modularity vs Flat Lookup Parameter & NTK Complexity"
        observableHead := "OpenTheory.Generative.CostVector.params"
        sealedRate := some "Exact factor-p parameter savings (p*q vs p^2*q); additive/NTK fails with MSE >= (p-1)/(2p)"
        upperDecls := ["OpenTheory.Generative.ModArithArchitectures.quadMLP_foldMod_exact", "OpenTheory.Generative.ModArithArchitectures.deepReLUMLP_foldMod_grammar_exact", "OpenTheory.Generative.ModArithArchitectures.compositional_vs_flat_param_bound"]
        lowerDecls := ["OpenTheory.Generative.ModArithDynamics.ntk_additive_cannot_fit_foldedModAdd", "OpenTheory.Generative.ModArithArchitectures.linear_readout_width_lower_bound_oneHot"]
        upperRate := "p*q head params (exact p-sparse foldModMatrix) composing cleanly with all 6 Stage-1 architectures"
        lowerRate := "Stage-1 rank >= p lower bound & NTK/additive MSE >= (p-1)/(2p) impossibility"
        gapNote := "2-stage compositional modularity advantage over flat p^2*q lookup & additive NTK sealed" },
      { id := "bracket_sota_12arch_param_flops"
        contextId := "ctx_sota_architectures"
        anchorDecl := "OpenTheory.Generative.ModArithSOTAArchs.sota_twelve_arch_comparison"
        regionLabel := "12-Family SOTA Architecture Parameter & Active-FLOP Hierarchy (Task 1 & Task 2, Upper-Bound Constructions)"
        observableHead := "OpenTheory.Generative.ModArithSOTAArchs.sota_twelve_arch_comparison"
        sealedRate := none
        upperDecls := ["OpenTheory.Generative.ModArithSOTAArchs.sota_twelve_arch_comparison", "OpenTheory.Generative.ModArithSOTAArchs.sota_twelve_arch_flops_and_moe_crossover"]
        lowerDecls := []
        upperRate := "Permutation-agnostic relabelled Task 1 params (p >= 16/17): GLUNet (6p^2) < SelectiveSSM (6p^2+2p) < QuadMLP = CayleyGNN (12p^2) < SwiGLUNet (12p^2+1) < LTISSM (13p^2+4p) < ScaledResNet[L=1] (28p^2) < OneLayerAttn (28p^2+4p) < SoftmaxTransformer (32p^2+p+1) < SparseMoE (2p^3+p^2); known-group (pi = 1 ONLY) CircularConvNet: p params, p^2 FLOPs (impossible on arbitrary relabelled pi by circularConvNet_cannot_solve_arbitrary_relabel); active FLOPs: CircularConvNet [pi=1] (p^2) < SparseMoE (2p^2+p) < GLUNet (4p(p+1)) < QuadMLP (8p(p+1))"
        lowerRate := "none matched in parameter/FLOP count (separate width/rank lower bound m >= p is tracked in bracket_task1_arch_width_capacity)"
        gapNote := "Honest upper-only comparative parameter & active-FLOP ordering across all 12 SOTA architectures (matching parameter/FLOP lower bounds remain open; width/rank lower bound m >= p is NOT matched against O(p^2)/O(p^3) parameter counts)" },
      { id := "bracket_asymptotic_task1_scaling_phase_transition"
        contextId := "ctx_relabelled_modadd"
        anchorDecl := "OpenTheory.Instances.ModArith.ExpandedAssumptions.task1_scaling_law_supercritical_tendsto_zero"
        regionLabel := "Asymptotic Task 1 Scaling-Law Phase Transition (ScaleContext, Filter.Tendsto)"
        observableHead := "OpenTheory.Instances.ModArith.ExpandedAssumptions.task1ScaleContext"
        sealedRate := some "Theta(p log p) asymptotic Filter.Tendsto phase transition"
        upperDecls := ["OpenTheory.Instances.ModArith.ExpandedAssumptions.task1_scaling_law_supercritical_tendsto_zero"]
        lowerDecls := ["OpenTheory.Instances.ModArith.ExpandedAssumptions.task1_scaling_law_subcritical_lower_bound"]
        upperRate := "Supercritical 8 p log(4 p^2) <= n_sup(p) <= p^2: Filter.Tendsto minimax error -> 0 as p -> atTop"
        lowerRate := "Subcritical n_sub(p) <= (p / 24) log(p - 1): minimax error stays >= 1/4 for all primes p >= 17"
        gapNote := "Sharp Theta(p log p) asymptotic scaling-law phase transition sealed on the non-contradictory joint (n_sup, n_sub) ScaleContext region via Mathlib Filter.Tendsto" },
      { id := "bracket_online_adversarial_mistake_task1"
        contextId := "ctx_relabelled_modadd"
        anchorDecl := "OpenTheory.Instances.ModArith.ExpandedAssumptions.task1_online_adversarial_mistake_bound"
        regionLabel := "Online Adversarial Realizable Mistake Complexity on Task 1 (AdvOnlineContext)"
        observableHead := "OpenTheory.Instances.ModArith.ExpandedAssumptions.task1_online_adversarial_mistake_bound"
        sealedRate := none
        upperDecls := ["OpenTheory.Instances.ModArith.ExpandedAssumptions.task1_online_adversarial_mistake_bound"]
        lowerDecls := ["OpenTheory.Instances.ModArith.ExpandedAssumptions.task1_advOnline_minimaxRegret_ge"]
        upperRate := "O(p log p) mistakes: <= p * (log2 p + 1) via realizable Halving algorithm"
        lowerRate := "Omega(p) minimax adversarial mistakes: >= p - 3 via explicit shattered tree"
        gapNote := "Honest O(log p) gap between Halving upper bound p * (log2 p + 1) and shattered-tree minimax lower bound p - 3" },
      { id := "bracket_adversarial_robustness_radius"
        contextId := "ctx_relabelled_modadd"
        anchorDecl := "OpenTheory.Instances.ModArith.Robustness.fourier_circuit_robustness_bracket_task1"
        regionLabel := "Certified l_2 Adversarial Robustness Radius on Fourier Circuits (Task 1 & Task 2)"
        observableHead := "OpenTheory.Instances.ModArith.Robustness.fourier_circuit_robustness_bracket_task1"
        sealedRate := none
        upperDecls := ["OpenTheory.Instances.ModArith.Robustness.fourier_circuit_robustness_bracket_task1", "OpenTheory.Instances.ModArith.Robustness.fourier_circuit_robustness_bracket_task2"]
        lowerDecls := ["OpenTheory.Instances.ModArith.Robustness.fourier_circuit_certified_robust_radius_task1"]
        upperRate := "Adversarial flip attack succeeds at l_2 perturbation norm sqrt(2)"
        lowerRate := "Certified l_2 robustness lower bound r_cert = 1 / (50 * sqrt(p)) (Task 1) and 1 / (50 * (p/q + 1) * sqrt(p)) (Task 2)"
        gapNote := "Honest [1/(50*sqrt(p)), sqrt(2)] certified adversarial robustness bracket; closing the O(sqrt(p)) factor gap remains open" },
      { id := "bracket_transfer_vs_scratch_task2"
        contextId := "ctx_folded_modadd"
        anchorDecl := "OpenTheory.Instances.ModArith.ExpandedAssumptions.transfer_adaptContext_zero_risk"
        regionLabel := "Task 1 -> Task 2 AdaptContext Transfer (Gauge-Fixed Stage-1 pi_in) vs From-Scratch Sample Complexity"
        observableHead := "OpenTheory.Instances.ModArith.ExpandedAssumptions.transfer_beats_scratch_sample_separation"
        sealedRate := none
        upperDecls := ["OpenTheory.Instances.ModArith.ExpandedAssumptions.transfer_adaptContext_zero_risk", "OpenTheory.Instances.ModArith.ExpandedAssumptions.transfer_beats_scratch_sample_separation"]
        lowerDecls := ["OpenTheory.Instances.ModArith.ExpandedAssumptions.transfer_beats_scratch_unbounded_ratio", "OpenTheory.Generative.Task2TightAndNoise.folded_iid_twoPoint_sharp_swap0q_lower_bound"]
        upperRate := "Pretrained gauge-fixed Stage-1 Task-1 backbone supplying exact pi_in via AdaptContext achieves exact zero Task-2 risk in O(q^2 log(q / delta)) samples (independent of p!)"
        lowerRate := "From-scratch Task-2 learning requires Omega(p^2 / q) samples (unbounded transfer advantage ratio -> infty as p / q^3 -> infty)"
        gapNote := "Proved unbounded p / q^3 transfer-over-scratch separation under the explicit gauge-fixed Stage-1 pi_in precondition (Task-1 I/O equivalence alone identifies pi_in only up to (ZMod p)^x of order p-1); tightening transfer head sample complexity from O(q^2 log q) to O(q log q) remains open" }
    ]
  recipes :=
    [
      { id := "recipe_folded_quadMLP_foldMod_comp"
        contextId := "ctx_folded_modadd"
        compositionAxis := "architecture"
        combinatorExpr := ""
        combinators := ["seq", "comp"]
        inputAtoms := []
        composedOutput := "2-Stage Composed QuadMLP for Task 2 ((a+b) mod p) mod q: Exact margin-p Task-2 logits ∧ exact p-sparsity ∧ factor-p parameter savings (p*q vs p^2*q)"
        preservedProperty := "Exact margin-p Task-2 logits ∧ exact p-sparsity ∧ factor-p parameter savings (p*q vs p^2*q)"
        leanDecls := ["OpenTheory.Generative.ModArithArchitectures.quadMLP_exact_relabelTarget", "OpenTheory.Generative.ModArithArchitectures.foldModMatrix_nnz", "OpenTheory.Generative.ModArithArchitectures.compose_exact_logits_with_foldMod", "OpenTheory.Generative.ModArithArchitectures.quadMLP_foldMod_exact", "OpenTheory.Generative.ModArithArchitectures.compositional_vs_flat_param_bound"]
        notes := "" },
      { id := "recipe_folded_deepReLUMLP_grammar_seq"
        contextId := "ctx_folded_modadd"
        compositionAxis := "architecture"
        combinatorExpr := ""
        combinators := ["seq"]
        inputAtoms := []
        composedOutput := "2-Stage Grammar-Composed DeepReLUMLP (deepReluMlpFoldArch): Exact Task-2 logits ∧ Continuous ∧ IsPiecewiseAffine ∧ WhiteBoxCheckable(Arch.seq)"
        preservedProperty := "Exact Task-2 logits ∧ Continuous ∧ IsPiecewiseAffine ∧ WhiteBoxCheckable(Arch.seq)"
        leanDecls := ["OpenTheory.Generative.ModArithArchitectures.deepReLUMLP_exact_relabelTarget", "OpenTheory.Generative.ModArithArchitectures.deepReLUMLP_piecewiseAffine_and_continuous", "OpenTheory.Generative.ModArithArchitectures.deepReLUMLP_foldMod_grammar_exact", "OpenTheory.Bridge.Generative.FoldedModTester.foldedMod_composed_arch_whitebox_checkable"]
        notes := "" },
      { id := "recipe_folded_transformer_foldMod_comp"
        contextId := "ctx_folded_modadd"
        compositionAxis := "architecture"
        combinatorExpr := ""
        combinators := ["seq", "par"]
        inputAtoms := []
        composedOutput := "2-Stage Composed Attention / Depth-L Residual Transformer for Task 2: Exact margin-p Task-2 logits across OneLayerAttention & DepthLTransformer"
        preservedProperty := "Exact margin-p Task-2 logits across OneLayerAttention & DepthLTransformer"
        leanDecls := ["OpenTheory.Generative.ModArithArchitectures.transformer_exact_relabelTarget", "OpenTheory.Generative.ModArithArchitectures.oneLayerAttn_foldMod_exact", "OpenTheory.Generative.ModArithArchitectures.depthLTransformer_foldMod_exact"]
        notes := "" },
      { id := "recipe_folded_ssm_scan_foldMod_comp"
        contextId := "ctx_folded_modadd"
        compositionAxis := "architecture"
        combinatorExpr := ""
        combinators := ["seq", "scan"]
        inputAtoms := []
        composedOutput := "2-Stage Composed SelectiveSSM / LTISSM for Task 2: Exact margin-p Task-2 logits via SO(2) recurrent scan + foldModMatrix head"
        preservedProperty := "Exact margin-p Task-2 logits via SO(2) recurrent scan + foldModMatrix head"
        leanDecls := ["OpenTheory.Generative.ModArithArchitectures.selectiveSSM_exact_relabelTarget", "OpenTheory.Generative.ModArithArchitectures.selectiveSSM_foldMod_exact", "OpenTheory.Generative.ModArithArchitectures.ltiSSM_foldMod_exact"]
        notes := "" },
      { id := "recipe_folded_twoStage_rep_emergence"
        contextId := "ctx_folded_modadd"
        compositionAxis := "dynamics-composition"
        combinatorExpr := ""
        combinators := ["seq", "comp"]
        inputAtoms := []
        composedOutput := "Decoupled 2-Stage Oracle-Supervised Representation Emergence on Task 2: Stage-1 cosSim(0) < 1 -> cosSim(T) >= 1 - eps ∧ Stage-2 |M_t - foldModMatrix| <= eps ∧ post-hoc zero 0-1 Task-2 error"
        preservedProperty := "Stage-1 cosSim(0) < 1 -> cosSim(T) >= 1 - eps ∧ Stage-2 |M_t - foldModMatrix| <= eps ∧ post-hoc zero 0-1 Task-2 error"
        leanDecls := ["OpenTheory.Generative.ModArithDynamics.nonUniform_internal_fourier_rep_emergence_task1", "OpenTheory.Generative.ModArithDynamics.internal_twoStage_folded_rep_emergence_task2", "OpenTheory.Specs.Generative.ModArithMaster.task2_predictive_theorem"]
        notes := "" },
      { id := "recipe_sota_softmaxTransformer_rope_ffn"
        contextId := "ctx_sota_architectures"
        compositionAxis := "architecture"
        combinatorExpr := ""
        combinators := ["seq", "par"]
        inputAtoms := []
        composedOutput := "Finite-Temperature RoPE SoftmaxTransformer (Task 1 & Task 2): Orthogonal relative-position RoPE ∧ exact probability softmax weights ∧ exact Task 1 & Task 2 margin-p logits ∧ frozen-backbone readout GD"
        preservedProperty := "Orthogonal relative-position RoPE ∧ exact probability softmax weights ∧ exact Task 1 & Task 2 margin-p logits ∧ frozen-backbone readout GD"
        leanDecls := ["OpenTheory.Generative.ModArithSOTAArchs.ropeRotate2D_orthogonal_and_relative", "OpenTheory.Generative.ModArithSOTAArchs.softmaxAttn_weights_prob", "OpenTheory.Generative.ModArithSOTAArchs.softmaxTransformer_exact_task1", "OpenTheory.Generative.ModArithSOTAArchs.softmaxTransformer_exact_task2", "OpenTheory.Generative.ModArithSOTAArchs.softmaxTransformer_gd_convergence_task2"]
        notes := "" },
      { id := "recipe_sota_glu_swiglu_gating"
        contextId := "ctx_sota_architectures"
        compositionAxis := "architecture"
        combinatorExpr := ""
        combinators := ["par", "seq"]
        inputAtoms := []
        composedOutput := "Multiplicative Gated MLP (GLUNet & Smooth SwiGLUNet): Exact half-width 2p vs 4p QuadMLP advantage ∧ smooth SiLU exact argmax recovery on Task 1 & Task 2"
        preservedProperty := "Exact half-width 2p vs 4p QuadMLP advantage ∧ smooth SiLU exact argmax recovery on Task 1 & Task 2"
        leanDecls := ["OpenTheory.Generative.ModArithSOTAArchs.gluNet_half_width_of_quadMLP", "OpenTheory.Generative.ModArithSOTAArchs.gluNet_exact_task2", "OpenTheory.Generative.ModArithSOTAArchs.swiGLUNet_exact_argmax_task1", "OpenTheory.Generative.ModArithSOTAArchs.swiGLUNet_exact_argmax_task2"]
        notes := "" },
      { id := "recipe_sota_sparseMoE_top1_routing"
        contextId := "ctx_sota_architectures"
        compositionAxis := "architecture"
        combinatorExpr := ""
        combinators := ["par", "reparam"]
        inputAtoms := []
        composedOutput := "Top-1 Routed Sparse Mixture-of-Experts (SparseMoE): Live routerW-driven gauge-equivariant top-1 routing ∧ >4x dense-expert active-FLOP savings (2p^2+p vs 8p(p+1)) at 2p^3+p^2 total params ∧ exact Task 1 & Task 2 recovery"
        preservedProperty := "Live routerW-driven gauge-equivariant top-1 routing ∧ >4x dense-expert active-FLOP savings (2p^2+p vs 8p(p+1)) at 2p^3+p^2 total params ∧ exact Task 1 & Task 2 recovery"
        leanDecls := ["OpenTheory.Generative.ModArithSOTAArchs.tokenRoutedMoE_valid_top1", "OpenTheory.Generative.ModArithSOTAArchs.tokenRoutedMoE_router_strict_max", "OpenTheory.Generative.ModArithSOTAArchs.sparseMoE_router_gauge_equivariant", "OpenTheory.Generative.ModArithSOTAArchs.sparseMoE_active_flops_strictly_less_than_dense", "OpenTheory.Generative.ModArithSOTAArchs.sparseMoE_exact_task2"]
        notes := "" },
      { id := "recipe_sota_scaledResNet_depth_comp"
        contextId := "ctx_sota_architectures"
        compositionAxis := "architecture"
        combinatorExpr := ""
        combinators := ["seq", "par"]
        inputAtoms := []
        composedOutput := "Genuine Sequential Depth-L (1/L)-Scaled ResNet (ScaledResNet): Discrete Gronwall (1+K/L)^L <= exp(K) depth-independent Lipschitz/norm stability ∧ all L sequential layers strictly active ∧ two-register Fourier witness (d=4p, m_blk=2p) ∧ frozen-feature multi-branch readout GD"
        preservedProperty := "Discrete Gronwall (1+K/L)^L <= exp(K) depth-independent Lipschitz/norm stability ∧ all L sequential layers strictly active ∧ two-register Fourier witness (d=4p, m_blk=2p) ∧ frozen-feature multi-branch readout GD"
        leanDecls := ["OpenTheory.Generative.ModArithSOTAArchs.scaledResNet_all_layers_active", "OpenTheory.Generative.ModArithSOTAArchs.scaledResNet_depth_independent_lipschitz", "OpenTheory.Generative.ModArithSOTAArchs.scaledResNet_all_layers_simultaneous_gd_convergence"]
        notes := "" },
      { id := "recipe_sota_circularConv_dft_comp"
        contextId := "ctx_sota_architectures"
        compositionAxis := "architecture"
        combinatorExpr := ""
        combinators := ["seq", "reparam"]
        inputAtoms := []
        composedOutput := "Shift-Equivariant 1D Circular Convolution Network (CircularConvNet — Known-Group pi = 1 ONLY): Exact DFT diagonalization ∧ shift equivariance ∧ 12*p parameter separation (p params, p^2 direct-conv FLOPs) on canonical pi = 1 ONLY ∧ provable impossibility on arbitrary unknown relabellings pi (p >= 4)"
        preservedProperty := "Exact DFT diagonalization ∧ shift equivariance ∧ 12*p parameter separation (p params, p^2 direct-conv FLOPs) on canonical pi = 1 ONLY ∧ provable impossibility on arbitrary unknown relabellings pi (p >= 4)"
        leanDecls := ["OpenTheory.Generative.ModArithSOTAArchs.circularConv_fourier_diagonalization", "OpenTheory.Generative.ModArithSOTAArchs.circularConvNet_shift_equivariant", "OpenTheory.Generative.ModArithSOTAArchs.circularConvNet_param_separation_vs_dense_mlp", "OpenTheory.Generative.ModArithSOTAArchs.circularConvNet_cannot_solve_arbitrary_relabel", "OpenTheory.Generative.ModArithSOTAArchs.circularConvNet_gd_convergence_task2"]
        notes := "" },
      { id := "recipe_sota_cayleyGNN_msg_passing"
        contextId := "ctx_sota_architectures"
        compositionAxis := "architecture"
        combinatorExpr := ""
        combinators := ["par", "seq"]
        inputAtoms := []
        composedOutput := "Permutation-Symmetric Cayley Graph Neural Network (CayleyGNN): Exact (a, b) <-> (b, a) permutation symmetry ∧ internal Fourier representation ∧ 12*p^2 exact Task 1 & Task 2 logits"
        preservedProperty := "Exact (a, b) <-> (b, a) permutation symmetry ∧ internal Fourier representation ∧ 12*p^2 exact Task 1 & Task 2 logits"
        leanDecls := ["OpenTheory.Generative.ModArithSOTAArchs.cayleyGNN_permutation_symmetric", "OpenTheory.Generative.ModArithSOTAArchs.cayleyGNN_internal_fourier_rep", "OpenTheory.Generative.ModArithSOTAArchs.cayleyGNN_exact_task1", "OpenTheory.Generative.ModArithSOTAArchs.cayleyGNN_exact_task2"]
        notes := "" },
      { id := "recipe_adaptContext_task1_to_task2_transfer"
        contextId := "ctx_folded_modadd"
        compositionAxis := "transfer-composition"
        combinatorExpr := ""
        combinators := ["seq", "reparam"]
        inputAtoms := []
        composedOutput := "Pretrained Task-1 Backbone Transfer to Task 2 (Gauge-Fixed Stage-1 pi_in Precondition): Exact zero Task-2 risk in O(q^2 log(q/delta)) samples (under gauge-fixed Stage-1 pi_in) vs Omega(p^2/q) from-scratch lower bound"
        preservedProperty := "Exact zero Task-2 risk in O(q^2 log(q/delta)) samples (under gauge-fixed Stage-1 pi_in) vs Omega(p^2/q) from-scratch lower bound"
        leanDecls := ["OpenTheory.Instances.ModArith.ExpandedAssumptions.transfer_adaptContext_zero_risk", "OpenTheory.Instances.ModArith.ExpandedAssumptions.transfer_beats_scratch_sample_separation", "OpenTheory.Instances.ModArith.ExpandedAssumptions.transfer_beats_scratch_task2", "OpenTheory.Instances.ModArith.ExpandedAssumptions.transfer_beats_scratch_unbounded_ratio"]
        notes := "" }
    ]

end OpenTheory.Specs.Instances.ModArith
