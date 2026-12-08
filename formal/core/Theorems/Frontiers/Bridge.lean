import Problems.Taxonomy
import Problems.Dominance
import Problems.BridgeContract
-- Family 9: Systematic Quantitative Bridge
import Theorems.Bridge.Basic
import Theorems.Bridge.WhiteBox
import Theorems.Bridge.Tester
import Theorems.Bridge.Sampling
import Theorems.Bridge.Transfer
import Theorems.Bridge.Impossibility
import Theorems.Bridge.EndToEndChain
import Theorems.Bridge.AdaptiveThresholds
import Theorems.Bridge.TrainedTransfer
import Theorems.Bridge.EmpiricalCert
import Theorems.Bridge.Propagation
import Theorems.Bridge.Testers.Invariance
import Theorems.Bridge.Testers.Lipschitz
import Theorems.Bridge.Testers.Instances
-- Instance Bridges
import Theorems.Instances.SparseParity.Bridge
import Theorems.Instances.ModArith.Bridge.ModularAddition
import Theorems.Instances.ModArith.Bridge.GroupLaw
import Theorems.Instances.ModArith.Bridge.GroupLawTester
import Theorems.Instances.ModArith.Bridge.FoldedModTester
import Theorems.Instances.ModArith.Bridge.TransferAndEmpirical

/-! # Curated Systematic Quantitative Bridge Frontier & Dominance DAG (Family 9)

Layer 5 (`Theorems.Frontiers.Bridge`) aggregates the Pareto-maximal `Problems.TheoremFamily`
records, Bridge contract inhabitants (`WhiteBoxCert`, `LocalToGlobalCert`, `BlackBoxTesterCert`,
`NearTransferContract`, `CoupledEmpiricalBridgeContract`, `UntestableCert`), and kernel-checked
dominance DAG across Family 9 (`Theorems.Bridge.*`) and both Instance Bridges
(`Theorems.Instances.ModArith.Bridge.*`, `Theorems.Instances.SparseParity.Bridge`).

Includes:
* **Section 1 — White-Box Grammar & Computable Propagation Frontier**;
* **Section 2 — Local-to-Global & Black-Box Property Testing Frontier**;
* **Section 3 — Fixed-Parameter, Two-Sample IPM, Trained-Learner & Coupled Empirical Bridge Frontier**;
* **Section 4 — Provably Untestable / Impossibility Boundaries Across All Access Models**;
* **Section 5 — Instance Bridge Frontiers (`ModArith` & `SparseParity`)**;
* **Section 6 — Cross-Module Bridge Dominance DAG** (including the new 2-step transitive edge
  `generalChain_dominates_sparseParity_singletonAdaptive` connecting general `Bridge.EndToEndChain`
  to `Instances.SparseParity.Bridge`'s singleton-grid adaptive chain).
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open OpenTheory.Problems
open scoped ENNReal NNReal

namespace OpenTheory.Theorems.Frontiers.Bridge

/-! ## Section 1 — White-Box Grammar & Computable Propagation Frontier -/

section WhiteBox

/-- Pareto-maximal white-box `TheoremFamily`s: architecture depth/width, loss atoms, deterministic
optimizers, computable cost budgets, and rational anisotropic curvature. -/
abbrev pareto_archDepthLE := @Theorems.Bridge.WhiteBox.archDepthLE_theoremFamily

abbrev pareto_archDepthWidth := @Theorems.Bridge.WhiteBox.archDepthWidth_theoremFamily

abbrev pareto_lossAtomNonnegNeverBot :=
  @Theorems.Bridge.WhiteBox.lossAtomNonneg_neverBot_theoremFamily

abbrev pareto_optimizerDeterministic :=
  @Theorems.Bridge.WhiteBox.optimizerDeterministic_theoremFamily

abbrev pareto_natCostBudget := @Theorems.Bridge.Propagation.natCostBudget_theoremFamily

abbrev pareto_ratAnisotropicCurvature :=
  @Theorems.Bridge.Propagation.ratAnisotropicCurvature_theoremFamily

/-- Canonical `Problems.WhiteBoxCert` catalog across architecture, loss, optimizer, and rational
trajectory checks. -/
abbrev cert_wb_depthWidthParams := @Theorems.Bridge.WhiteBox.depthWidthParamsCert

abbrev cert_wb_lossAtomFiniteNonnegConvex :=
  @Theorems.Bridge.WhiteBox.lossAtomFiniteNonnegConvexCert

abbrev cert_wb_objectiveExprRegularized :=
  @Theorems.Bridge.WhiteBox.objectiveExprRegularizedCert

abbrev cert_wb_optimizerAdamWStyle := @Theorems.Bridge.WhiteBox.optimizerAdamWStyleCert

abbrev cert_wb_ratMLPContractive := @Theorems.Bridge.Propagation.ratMLPContractiveWhiteBoxCert

abbrev cert_wb_ratTrajectoryBall := @Theorems.Bridge.Propagation.ratTrajectoryBallWhiteBoxCert

abbrev cert_wb_ratAnisotropicCurvature :=
  @Theorems.Bridge.Propagation.ratAnisotropicCurvatureWhiteBoxCert

abbrev cert_wb_finiteStateAR := @Theorems.Bridge.Propagation.finiteStateARWhiteBoxCert

/-- Re-exported white-box dominance edges. -/
abbrev dom_lossAtomNonnegNeverBot_bounded01 :=
  @Theorems.Bridge.WhiteBox.lossAtomNonneg_neverBot_dominates_bounded01

abbrev dom_archDepthLE_depthWidth :=
  @Theorems.Bridge.WhiteBox.archDepthLE_dominates_depthWidth_depth

abbrev dom_natCostBudget_le := @Theorems.Bridge.Propagation.natCostBudget_dominates_of_le

abbrev dom_ratAnisotropicCurvature_positiveOnly :=
  @Theorems.Bridge.Propagation.ratAnisotropicCurvature_dominates_positiveOnly

end WhiteBox

/-! ## Section 2 — Local-to-Global & Black-Box Property Testing Frontier -/

section Testers

/-- Pareto-maximal black-box tester `TheoremFamily`s: general `locateNear`, BLR linearity,
junta, Lipschitz, and superset local-to-global inheritance. -/
abbrev pareto_locateNear := @Theorems.Bridge.locateNear_theoremFamily

abbrev pareto_linearityLocate := @Theorems.Bridge.Testers.linearityLocate_theoremFamily

abbrev pareto_juntaLocate := @Theorems.Bridge.Testers.juntaLocate_theoremFamily

abbrev pareto_lipschitzLocate := @Theorems.Bridge.Testers.lipschitzLocate_theoremFamily

abbrev pareto_supersetLocalToGlobal :=
  @Theorems.Bridge.Propagation.supersetLocalToGlobal_theoremFamily

/-- Canonical `Problems.LocalToGlobalCert` & `Problems.BlackBoxTesterCert` inhabitants. -/
abbrev cert_ltg_linearity := @Theorems.Bridge.Testers.linearityLocalToGlobalCert

abbrev cert_ltg_junta := @Theorems.Bridge.Testers.juntaLocalToGlobalCert

abbrev cert_ltg_invariance := @Theorems.Bridge.Testers.Invariance.invarianceLocalToGlobalCert

abbrev cert_ltg_lipschitz := @Theorems.Bridge.Testers.Lipschitz.lipschitzLocalToGlobalCert

abbrev cert_tester_zmodAdditivity := @Theorems.Bridge.Testers.zmodAdditivityTesterCert

abbrev cert_tester_symmetry := @Theorems.Bridge.Testers.symmetryTesterCert

abbrev cert_tester_twoSampleIPM := @Theorems.Bridge.Sampling.twoSampleTesterCert

abbrev cert_tester_adaptiveGrid := @Theorems.Bridge.AdaptiveThresholds.adaptiveGridTesterCert

/-- Re-exported tester dominance edges. -/
abbrev dom_juntaLocate_juntaCardLocate :=
  @Theorems.Bridge.Testers.juntaLocate_dominates_juntaCardLocate

abbrev dom_localToGlobal_subset := @Theorems.Bridge.Propagation.localToGlobal_dominates_of_subset

end Testers

/-! ## Section 3 — Transfer, Trained-Learner & Coupled Empirical Bridge Frontier -/

section TransferAndEmpirical

/-- Pareto-maximal transfer & empirical bridge `TheoremFamily`s: noisy `kernelTaskDist` transfer,
two-sample IPM transfer, fixed-threshold & adaptive ERM chains, general measurable trained
stability / pure-DP / `n`-independent ridge / surrogate-calibration transfers, Clopper–Pearson
held-out certificates, and coupled empirical end-to-end bridges. -/
abbrev pareto_noisyTransfer := @Theorems.Bridge.noisyTransfer_theoremFamily

abbrev pareto_twoSampleRiskTransfer := @Theorems.Bridge.Sampling.twoSampleRiskTransfer_theoremFamily

abbrev pareto_ermChain := @Theorems.Bridge.EndToEndChain.chain_theoremFamily

abbrev pareto_ermChainAdaptive := @Theorems.Bridge.AdaptiveThresholds.chainAdaptive_theoremFamily

abbrev pareto_trainedStabilityNearTask :=
  @Theorems.Bridge.TrainedTransfer.trainedStabilityNearTaskFamily

abbrev pareto_ridgeNIndependentTransfer :=
  @Theorems.Bridge.TrainedTransfer.ridgeNIndependentTransferFamily

abbrev pareto_trainedPureDPNearTask :=
  @Theorems.Bridge.TrainedTransfer.trainedPureDPNearTaskFamily

abbrev pareto_surrogateCalibrationNearTask :=
  @Theorems.Bridge.TrainedTransfer.surrogateCalibrationNearTaskFamily

abbrev pareto_heldoutClopperPearson :=
  @Theorems.Bridge.EmpiricalCert.heldoutClopperPearsonFamily

abbrev pareto_empiricalBridgeEndToEnd :=
  @Theorems.Bridge.EmpiricalCert.empiricalBridgeEndToEndFamily

abbrev pareto_coupledHeldoutIPM := @Theorems.Bridge.EmpiricalCert.coupledHeldoutIPMFamily

/-- Canonical `Problems.NearTransferContract` & `Problems.CoupledEmpiricalBridgeContract`
inhabitants across all transfer channels. -/
abbrev cert_transfer_noisyFixedParam := @Theorems.Bridge.noisyFixedParamTransferContract

abbrev cert_transfer_datasetEvent := @Theorems.Bridge.datasetEventTransferContract

abbrev cert_transfer_trainedStability :=
  @Theorems.Bridge.TrainedTransfer.trainedStabilityNearTaskContract

abbrev cert_transfer_trainedRidgeNIndep :=
  @Theorems.Bridge.TrainedTransfer.trainedRidgeNIndependentContract

abbrev cert_transfer_trainedPureDP :=
  @Theorems.Bridge.TrainedTransfer.trainedPureDPNearTaskContract

abbrev cert_transfer_surrogateCalibration :=
  @Theorems.Bridge.TrainedTransfer.surrogateCalibrationNearTaskContract

abbrev cert_coupled_ermChain := @Theorems.Bridge.EndToEndChain.ermChainCoupledContract

abbrev cert_coupled_adaptiveChain :=
  @Theorems.Bridge.AdaptiveThresholds.adaptiveChainCoupledContract

abbrev cert_coupled_empiricalBridge :=
  @Theorems.Bridge.EmpiricalCert.empiricalBridgeCoupledContract

abbrev cert_coupled_heldoutIPM := @Theorems.Bridge.EmpiricalCert.heldoutIPMCoupledContract

abbrev cert_coupled_whiteBoxPlusBlackBox :=
  @Theorems.Bridge.Propagation.whiteBoxPlusBlackBox_coupledContract

/-- Re-exported cross-module transfer & empirical bridge dominance edges. -/
abbrev dom_noisyTransfer_detProbTransfer :=
  @Theorems.Bridge.noisyTransfer_dominates_detProbTransfer

abbrev dom_fixedThreshold_singletonAdaptive :=
  @Theorems.Bridge.AdaptiveThresholds.fixedThreshold_dominates_singletonAdaptive

abbrev dom_generalMeasurable_trainedStability_fintype :=
  @Theorems.Bridge.TrainedTransfer.generalMeasurable_trainedStability_dominates_fintype

abbrev dom_noisyTrainedStability_detTrainedStability :=
  @Theorems.Bridge.TrainedTransfer.noisyTrainedStability_dominates_detTrainedStability

abbrev dom_ridgeNIndependent_naiveLinear :=
  @Theorems.Bridge.TrainedTransfer.ridge_n_independent_transfer_dominates_naive_linear

abbrev dom_generalMeasurable_pureDPTransfer_fintype :=
  @Theorems.Bridge.TrainedTransfer.generalMeasurable_pureDPTransfer_dominates_fintype

abbrev dom_heldoutClopperPearson_fixedThreshold :=
  @Theorems.Bridge.EmpiricalCert.heldoutClopperPearson_dominates_fixedThreshold

abbrev dom_empiricalBridgeEndToEnd_naiveTV :=
  @Theorems.Bridge.EmpiricalCert.empiricalBridgeEndToEnd_dominates_naiveTV

end TransferAndEmpirical

/-! ## Section 4 — Provably Untestable / Impossibility Boundaries -/

section Untestability

/-- Pareto-maximal untestability `TheoremFamily`s: mixture-of-IID no-go, two-sample KL / `W₁`
untestability, adaptive-at-top untestability (dominating queries, samples, and fixed-design),
and non-IID mixture untestability (contaminated, block-independent, WoR). -/
abbrev pareto_mixtureOfIIDNoGo := @Theorems.Bridge.Impossibility.mixtureOfIID_nogo_theoremFamily

abbrev pareto_klDivUntestableTwoSamples :=
  @Theorems.Bridge.Propagation.klDivUntestable_twoSamples_theoremFamily

abbrev pareto_wasserstein1UntestableTwoSamples :=
  @Theorems.Bridge.Propagation.wasserstein1Untestable_twoSamples_theoremFamily

abbrev pareto_adaptiveAtTopUntestable :=
  @Theorems.Bridge.Propagation.adaptiveAtTopUntestable_theoremFamily

abbrev pareto_contaminatedMixtureUntestable :=
  @Theorems.Bridge.Propagation.contaminatedMixtureUntestable_theoremFamily

abbrev pareto_blockIndependentMixtureUntestable :=
  @Theorems.Bridge.Propagation.blockIndependentMixtureUntestable_theoremFamily

abbrev pareto_worDetMixtureUntestable :=
  @Theorems.Bridge.Propagation.worDetMixtureUntestable_theoremFamily

/-- Canonical `Problems.UntestableCert` inhabitants spanning `.twoSamples`, `.samples`,
`.fixedDesign`, `.queries`, and `.adaptive`. -/
abbrev cert_untest_klDiv := @Theorems.Bridge.Propagation.klDivFinite_untestableCert_twoSamples

abbrev cert_untest_wasserstein1 :=
  @Theorems.Bridge.Propagation.wasserstein1Finite_untestableCert_twoSamples

abbrev cert_untest_aeNonInvariant :=
  @Theorems.Bridge.Propagation.aeNonInvariant_untestableCert_twoSamples

abbrev cert_untest_pureDPKernel :=
  @Theorems.Bridge.Propagation.pureDPKernel_untestableCert_samples

abbrev cert_untest_fixedDesignOffSupport :=
  @Theorems.Bridge.Propagation.fixedDesignOffSupport_untestableCert

abbrev cert_untest_queryAnalytic :=
  @Theorems.Bridge.Propagation.queryAnalytic_untestableCert_queries

abbrev cert_untest_adaptiveAtTop :=
  @Theorems.Bridge.Propagation.adaptiveAtTop_untestableCert_adaptive

/-- Re-exported untestability dominance edges across the `AccessModel` hierarchy. -/
abbrev dom_mixtureOfIID_nogo_subset :=
  @Theorems.Bridge.Impossibility.mixtureOfIID_nogo_dominates_of_subset

abbrev dom_klDivUntestable_twoSamples_samples :=
  @Theorems.Bridge.Propagation.klDivUntestable_twoSamples_dominates_samples

abbrev dom_wasserstein1Untestable_twoSamples_samples :=
  @Theorems.Bridge.Propagation.wasserstein1Untestable_twoSamples_dominates_samples

abbrev dom_adaptiveAtTopUntestable_queries :=
  @Theorems.Bridge.Propagation.adaptiveAtTopUntestable_dominates_queries

abbrev dom_adaptiveAtTopUntestable_samples :=
  @Theorems.Bridge.Propagation.adaptiveAtTopUntestable_dominates_samples

abbrev dom_adaptiveAtTopUntestable_fixedDesign :=
  @Theorems.Bridge.Propagation.adaptiveAtTopUntestable_dominates_fixedDesign

end Untestability

/-! ## Section 5 — Instance Bridge Frontiers (`ModArith` & `SparseParity`) & Transitive DAG -/

section InstanceBridges

/-- Pareto-maximal (`ModArith.Bridge`): exact 3-test group-law chain, `π`-invariant group-law
& folded-mod testers, white-box folded ratio, Fourier ridge `n`-independent transfer, and
perturbed `p = 17` empirical coupled end-to-end certificates. -/
abbrev pareto_modArith_locateGroupLaw :=
  @Theorems.Instances.ModArith.Bridge.GroupLaw.locate_groupLaw_theoremFamily

abbrev pareto_modArith_groupLawChainExactFull :=
  @Theorems.Instances.ModArith.Bridge.GroupLaw.modularAddition_chain_exact_full_theoremFamily

abbrev pareto_modArith_relabelGroupLocate :=
  @Theorems.Instances.ModArith.Bridge.GroupLawTester.relabelGroupLocate_theoremFamily

abbrev pareto_modArith_commCheckHalf :=
  @Theorems.Instances.ModArith.Bridge.GroupLawTester.commCheck_half_theoremFamily

abbrev pareto_modArith_foldedModLocate :=
  @Theorems.Instances.ModArith.Bridge.FoldedModTester.foldedModLocate_theoremFamily

abbrev pareto_modArith_foldedCommHalf :=
  @Theorems.Instances.ModArith.Bridge.FoldedModTester.foldedComm_half_theoremFamily

abbrev pareto_modArith_whiteBoxFoldedRatio :=
  @Theorems.Instances.ModArith.Bridge.TransferAndEmpirical.whiteBoxFoldedRatioFamily

abbrev pareto_modArith_fourierRidgeTask1Transfer :=
  @Theorems.Instances.ModArith.Bridge.TransferAndEmpirical.fourierRidgeTask1TransferFamily

abbrev pareto_modArith_fourierRidgeTask2Transfer :=
  @Theorems.Instances.ModArith.Bridge.TransferAndEmpirical.fourierRidgeTask2TransferFamily

abbrev pareto_modArith_perturbedModAdd17GroupLaw :=
  @Theorems.Instances.ModArith.Bridge.TransferAndEmpirical.perturbedModAdd17GroupLawFamily

abbrev pareto_modArith_perturbedModAdd17CommSharp :=
  @Theorems.Instances.ModArith.Bridge.TransferAndEmpirical.perturbedModAdd17CommSharpFamily

/-- Pareto-maximal (`SparseParity.Bridge`): fixed-threshold & adaptive BLR sparse-parity chains. -/
abbrev pareto_sparseParity_chain :=
  @Theorems.Instances.SparseParity.Bridge.sparseParity_chain_theoremFamily

abbrev pareto_sparseParity_chainAdaptive :=
  @Theorems.Instances.SparseParity.Bridge.sparseParity_chain_adaptive_theoremFamily

/-- Re-exported cross-module & strict Instance Bridge dominance edges. -/
abbrev dom_locateGroupLaw_strict_conditioned :=
  @Theorems.Instances.ModArith.Bridge.GroupLaw.locate_groupLaw_strictlyDominates_conditioned

abbrev dom_groupLawChainExactFull_exact :=
  @Theorems.Instances.ModArith.Bridge.GroupLaw.groupLaw_chain_exact_full_dominates_exact

abbrev dom_groupLawChainExactFull_additiveThreeTest :=
  @Theorems.Instances.ModArith.Bridge.GroupLaw.groupLaw_chain_exact_full_dominates_additive_threeTest

abbrev dom_commCheckHalf_const :=
  @Theorems.Instances.ModArith.Bridge.GroupLawTester.commCheck_half_dominates_const

abbrev dom_foldedCommHalf_const :=
  @Theorems.Instances.ModArith.Bridge.FoldedModTester.foldedComm_half_dominates_const

abbrev dom_fourierRidgeTask1_naiveLinear :=
  @Theorems.Instances.ModArith.Bridge.TransferAndEmpirical.fourierRidgeTask1_dominates_naiveLinear

abbrev dom_fourierRidgeTask2_naiveLinear :=
  @Theorems.Instances.ModArith.Bridge.TransferAndEmpirical.fourierRidgeTask2_dominates_naiveLinear

abbrev dom_perturbedModAdd17GroupLaw_naiveTV :=
  @Theorems.Instances.ModArith.Bridge.TransferAndEmpirical.perturbedModAdd17GroupLaw_dominates_naiveTV

abbrev dom_perturbedModAdd17CommSharp_naiveTV :=
  @Theorems.Instances.ModArith.Bridge.TransferAndEmpirical.perturbedModAdd17CommSharp_dominates_naiveTV

abbrev dom_whiteBoxFoldedRatio_quarter :=
  @Theorems.Instances.ModArith.Bridge.TransferAndEmpirical.whiteBoxFoldedRatio_dominates_quarter

abbrev dom_generalChain_sparseParityChain :=
  @Theorems.Instances.SparseParity.Bridge.generalChain_dominates_sparseParityChain

abbrev dom_generalAdaptiveChain_sparseParityAdaptive :=
  @Theorems.Instances.SparseParity.Bridge.generalAdaptiveChain_dominates_sparseParityAdaptive

abbrev dom_sparseParity_fixedThreshold_singletonAdaptive :=
  @Theorems.Instances.SparseParity.Bridge.sparseParity_fixedThreshold_dominates_singletonAdaptive

/-- **New Kernel-Checked Transitive Cross-Module Dominance (`Bridge → SparseParity.Bridge`):**
the general fixed-threshold `Bridge.EndToEndChain.chain_theoremFamily` instantiated at BLR
linearity formally dominates the singleton-grid adaptive sparse-parity chain (2-step transitive
closure across `generalChain_dominates_sparseParityChain` and
`sparseParity_fixedThreshold_dominates_singletonAdaptive`). -/
theorem generalChain_dominates_sparseParity_singletonAdaptive
    {d n : ℕ} {U : Type*} [MeasurableSpace U]
    (erm : (Fin n → (Fin d → ZMod 2) × ZMod 2) → (Fin d → ZMod 2))
    (hn : 1 ≤ n) (τ₀ t δ : ℝ) (hτ₀ : 0 ≤ τ₀) (ht : 0 ≤ t)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (m : ℕ) :
    Dominates
      (Theorems.Bridge.EndToEndChain.chain_theoremFamily (U := U)
        (Theorems.Instances.SparseParity.Bridge.blrQueryLaw d)
        Theorems.Bridge.linearityCheck
        {g : (Fin d → ZMod 2) → ZMod 2 | OpenTheory.Assumptions.World.Task.IsAddHom g}
        (Set.toFinite _) 1 ⊤ ENNReal.one_ne_top erm hn τ₀ t δ hτ₀ ht le_top hδ hδ1 m).toClaimSpec
      (Theorems.Instances.SparseParity.Bridge.sparseParity_chain_adaptive_theoremFamily
        (U := U) erm hn (fun _ : Fin 1 => τ₀) (fun _ => hτ₀) t δ ht hδ hδ1 m).toClaimSpec :=
  (Theorems.Instances.SparseParity.Bridge.generalChain_dominates_sparseParityChain
    (U := U) erm hn τ₀ t δ hτ₀ ht hδ hδ1 m).trans
    (Theorems.Instances.SparseParity.Bridge.sparseParity_fixedThreshold_dominates_singletonAdaptive
      (U := U) erm hn τ₀ t δ hτ₀ ht hδ hδ1 m)

end InstanceBridges

end OpenTheory.Theorems.Frontiers.Bridge
