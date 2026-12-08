import Problems.Taxonomy
import Problems.Dominance
-- Family 1: Identifiability
import Theorems.Identifiability.Core
-- Family 2: Approximation
import Theorems.Approximation.Expressivity
import Theorems.Approximation.DepthSeparation
import Theorems.Approximation.LinearReadoutRank
import Theorems.Approximation.SequenceArchSeparation
-- Family 3: Landscape
import Theorems.Landscape.AnalyticRLCT
import Theorems.Landscape.NormalCrossing
import Theorems.Landscape.MLPBatchBounds
-- Family 4: Optimization
import Theorems.Optimization.BalancedFlow
import Theorems.Optimization.PlateauFlow
import Theorems.Optimization.PlateauEstimator
import Theorems.Optimization.BalancedPlateau
import Theorems.Optimization.StoppingRule
import Theorems.Optimization.InContextRetrieval
import Theorems.Optimization.ICLLinearAttentionGD
import Theorems.Optimization.JointPLConvergence
import Theorems.Optimization.LocalSharpnessDescent
import Theorems.Optimization.MLPBatchTrajectory
import Theorems.Optimization.MLPContractive
import Theorems.Optimization.MLPLocalSharpness
import Theorems.Optimization.PreconditionedDescent
import Theorems.Optimization.SpectralGDAndEmpiricalRidge
import Theorems.Optimization.TangentStep
-- Family 5: Representation
import Theorems.Representation.AttentionAblation
import Theorems.Representation.FeatureLearningAdvantage
import Theorems.Representation.FeatureStep
import Theorems.Representation.MultiStepSpectralBias
import Theorems.Representation.ContinuousFeatureLearning
-- Family 6: Generalization
import Theorems.Generalization.Complexity
import Theorems.Generalization.Statistics
import Theorems.Generalization.Universality
import Theorems.Generalization.Covering
import Theorems.Generalization.PACBayes
import Theorems.Generalization.WithoutReplacement
import Theorems.Generalization.SurrogateCalibration
import Theorems.Generalization.StabilityTransfer
import Theorems.Generalization.ExpandedAssumptions
import Theorems.Generalization.GenerativeModeling
import Theorems.Generalization.SymmetricLabelNoise
import Theorems.Generalization.RidgeRisk
import Theorems.Generalization.KernelRidge
import Theorems.Generalization.PredictionGap
import Theorems.Generalization.MLPFixedDesign
import Theorems.Generalization.MLPRisk
import Theorems.Generalization.MLPBatchRisk
import Theorems.Generalization.TrainedRidge
import Theorems.Generalization.TrajectoryGeneralization
import Theorems.Generalization.ConvolutionalGeneralization
import Theorems.Generalization.TransformerGeneralization
import Theorems.Generalization.TruncationRank
import Theorems.Generalization.TruncationRisk
import Theorems.Generalization.PlateauEndToEnd
import Theorems.Generalization.ScaleInvariantPrior
-- Family 7: Robustness
import Theorems.Robustness.AttentionLogitStability
import Theorems.Robustness.MLPLipschitz
import Theorems.Robustness.DeepResidualScaling
-- Family 8: Limits
import Theorems.Limits.Minimax
import Theorems.Limits.SymmetricLabelNoise
import Theorems.Limits.CSQAndFixedFeature
-- Instances (non-Bridge)
import Theorems.Instances.SparseParity.FeatureLearning
import Theorems.Instances.ModArith.RelabelledModAdd
import Theorems.Instances.ModArith.RelabelledModAddSampling
import Theorems.Instances.ModArith.RelabelledModAddNeural
import Theorems.Instances.ModArith.FoldedModAdd
import Theorems.Instances.ModArith.Task2TightAndNoise
import Theorems.Instances.ModArith.Architectures
import Theorems.Instances.ModArith.SOTAArchs
import Theorems.Instances.ModArith.Dynamics
import Theorems.Instances.ModArith.PredictiveDynamics
import Theorems.Instances.ModArith.Robustness
import Theorems.Instances.ModArith.ExpandedAssumptions
import Theorems.Instances.ModArith.Master
import Theorems.Instances.ModArith.ExpandedMaster

/-! # Curated Pareto Frontier Catalog & Cross-Module Dominance DAG (Families 1–8 & Instances)

Layer 5 (`Theorems.Frontiers.Core`) aggregates the Pareto-maximal `Problems.TheoremFamily`
catalog and kernel-checked `Problems.Dominates` / `StrictlyDominates` / `DominatesVia` /
`DomEquiv` DAG across Problem Families 1–8 (`Identifiability`, `Approximation`, `Landscape`,
`Optimization`, `Representation`, `Generalization`, `Robustness`, `Limits`) and the two
research instance labs (`Instances.ModArith`, `Instances.SparseParity`).

In addition to re-exporting all cross-module dominance edges proved across Wave 3B, this module
proves **14 new kernel-checked cross-family / transitive-closure dominance edges**:
1. `identifiable_law_dominates_population` (Family 1: data-law identifiability ⪰ population);
2. `identifiable_law_dominates_task_fullSupport` (Family 1: data-law ⪰ full-support finite task);
3. `identifiable_law_dominates_task_uniform` (Family 1: 2-step chain data-law ⪰ uniform task);
4. `telgarskyReLUArch_dominates_grammarMlp` (Family 2: arbitrary ReLU `Arch` ⪰ grammar 2-layer MLP);
5. `hierTreeLowDegree_dominates_linear` (Family 2: low-degree `< 2^D` barrier ⪰ linear barrier);
6. `linearReadoutFinrank_dominates_oneHot` (Family 2: general `finrank` ⪰ scaled one-hot);
7. `linearReadoutFinrank_dominates_zeroSqLoss` (Family 2: general `finrank` ⪰ zero squared one-hot);
8. `betaMixing_dominates_mDependent` (Family 6: `β`-mixing ⪰ `m`-dependent);
9. `betaMixing_dominates_iid` (Family 6: `β`-mixing ⪰ IID finite class);
10. `withoutReplacementHypergeom_dominates_guarded` (Family 6: exact hypergeometric ⪰ guarded exp);
11. `catoniGrid_dominates_catoniPacBayesFinite` (Family 6: measurable Catoni grid ⪰ finite Catoni);
12. `catoniGrid_dominates_occamCatoniFinite` (Family 6: measurable Catoni grid ⪰ finite Occam);
13. `depthScaledResidual_dominates_archIterateResidual` (Family 7: depth-scaled ⪰ iterated residual);
14. `foldedWoRSingleSurvival_dominates_expRate`, `selectiveSSMParamBudget_dominates_oneLayerAttn`,
    and `gluNetSotaParamBudget_dominates_softmaxTransformer` (ModArith transitive chains).
-/

noncomputable section

open MeasureTheory ProbabilityTheory TorchLean
open OpenTheory.Objects.Setup
open OpenTheory.Objects.Architecture
open OpenTheory.Problems
open scoped ENNReal NNReal BigOperators

namespace OpenTheory.Theorems.Frontiers.Core

/-! ## Family 1 — Identifiability (`Theorems.Identifiability`) -/

section Identifiability

/-- Pareto-maximal: IID data (`n > 0`) identify the one-example data law `dataLaw`. -/
abbrev pareto_identifiable_law := @Theorems.Identifiability.identifiable_law_family

/-- Pareto-maximal (full-support finite inputs): IID data identify `s.world.task` everywhere. -/
abbrev pareto_identifiable_task_fullSupport :=
  @Theorems.Identifiability.identifiable_task_fullSupport_family

/-- Re-exported dominance: full-support finite task identifiability dominates uniform task. -/
abbrev dom_identifiable_task_fullSupport_uniform :=
  @Theorems.Identifiability.identifiable_task_fullSupport_dominates_uniform

/-- **New Kernel-Checked Dominance (`Identifiability`):** IID data-law identifiability dominates
input-population identifiability on the exact same `iidProbMarkovRegion` via `Measure.fst_compProd`. -/
theorem identifiable_law_dominates_population
    {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    {n : ℕ} (hn : 0 < n) :
    Dominates
      (Theorems.Identifiability.identifiable_law_family X Y O Θ U hn).toClaimSpec
      (Theorems.Identifiability.identifiable_population_family X Y O Θ U hn).toClaimSpec := by
  refine ⟨Set.Subset.rfl, fun s hs hlaw s' hs' heq => ?_⟩
  have hdata : OpenTheory.Objects.Derived.dataLaw s = OpenTheory.Objects.Derived.dataLaw s' :=
    hlaw s' hs' heq
  have : IsProbabilityMeasure s.world.population := hs.2.1
  have : IsProbabilityMeasure s'.world.population := hs'.2.1
  have : IsMarkovKernel s.world.task := hs.2.2
  have : IsMarkovKernel s'.world.task := hs'.2.2
  have h1 : (OpenTheory.Objects.Derived.dataLaw s).fst = s.world.population :=
    Measure.fst_compProd s.world.population s.world.task
  have h2 : (OpenTheory.Objects.Derived.dataLaw s').fst = s'.world.population :=
    Measure.fst_compProd s'.world.population s'.world.task
  dsimp only
  rw [← h1, ← h2, hdata]

/-- **New Kernel-Checked Dominance (`Identifiability`):** IID data-law identifiability dominates
full-support finite-input task identifiability (`iidFullSupportMarkovRegion ⊆ iidProbMarkovRegion`). -/
theorem identifiable_law_dominates_task_fullSupport
    {X Y O Θ U : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSpace U] {n : ℕ} (hn : 0 < n) :
    Dominates
      (Theorems.Identifiability.identifiable_law_family X Y O Θ U hn).toClaimSpec
      (Theorems.Identifiability.identifiable_task_fullSupport_family X Y O Θ U hn).toClaimSpec := by
  refine ⟨Theorems.Identifiability.iidFullSupportMarkovRegion_subset_iidProbMarkovRegion,
    fun s hs hlaw s' hs' heq => ?_⟩
  have hs_prob := Theorems.Identifiability.iidFullSupportMarkovRegion_subset_iidProbMarkovRegion hs
  have hs'_prob := Theorems.Identifiability.iidFullSupportMarkovRegion_subset_iidProbMarkovRegion hs'
  have hdata : OpenTheory.Objects.Derived.dataLaw s = OpenTheory.Objects.Derived.dataLaw s' :=
    hlaw s' hs'_prob heq
  have : IsProbabilityMeasure s.world.population := hs_prob.2.1
  have : IsProbabilityMeasure s'.world.population := hs'_prob.2.1
  have : IsMarkovKernel s.world.task := hs_prob.2.2
  have : IsMarkovKernel s'.world.task := hs'_prob.2.2
  have hpop : s.world.population = s'.world.population := by
    have h1 : (OpenTheory.Objects.Derived.dataLaw s).fst = s.world.population :=
      Measure.fst_compProd s.world.population s.world.task
    have h2 : (OpenTheory.Objects.Derived.dataLaw s').fst = s'.world.population :=
      Measure.fst_compProd s'.world.population s'.world.task
    rw [← h1, ← h2, hdata]
  simp only [OpenTheory.Objects.Derived.dataLaw, OpenTheory.Objects.World.dataLaw] at hdata
  rw [← hpop] at hdata
  have hae := Kernel.ae_eq_of_compProd_eq hdata
  rw [Filter.EventuallyEq, ae_iff_of_countable] at hae
  dsimp only
  ext1 x
  exact hae x (hs.2.2.1 x)

/-- **New Kernel-Checked Transitive Dominance (`Identifiability`):** IID data-law identifiability
dominates uniform finite-input task identifiability (2-step transitive closure). -/
theorem identifiable_law_dominates_task_uniform
    {X Y O Θ U : Type*} [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSpace U] {n : ℕ} (hn : 0 < n) :
    Dominates
      (Theorems.Identifiability.identifiable_law_family X Y O Θ U hn).toClaimSpec
      (Theorems.Identifiability.identifiable_task_uniform_family X Y O Θ U hn).toClaimSpec :=
  (identifiable_law_dominates_task_fullSupport hn).trans
    (Theorems.Identifiability.identifiable_task_fullSupport_dominates_uniform hn)

end Identifiability

/-! ## Family 2 — Approximation (`Theorems.Approximation`) -/

section Approximation

/-- Pareto-maximal: biasless zero-input obstruction (`Expressivity`). -/
abbrev pareto_biaslessZeroInputObstruction :=
  @Theorems.Approximation.biaslessZeroInputObstructionFamily

/-- Pareto-maximal: continuous multi-index subspace transfer (`Expressivity`). -/
abbrev pareto_multiIndexTransfer := @Theorems.Approximation.multiIndexTransferFamily

/-- Pareto-maximal: Telgarsky exponential depth separation for arbitrary ReLU `Arch`. -/
abbrev pareto_telgarskyReLUArchSeparation :=
  @Theorems.Approximation.telgarskyReLUArchSeparationFamily

/-- Pareto-maximal: hierarchical tree low-degree `< 2^D` polynomial barrier (`MSE ≥ 1`). -/
abbrev pareto_hierTreeLowDegreeBarrier :=
  @Theorems.Approximation.hierTreeLowDegreeBarrierFamily

/-- Pareto-maximal: general `finrank` linear-readout rank lower bound (`LinearReadoutRank`). -/
abbrev pareto_linearReadoutFinrank := @Theorems.Approximation.linearReadoutFinrankFamily

/-- Pareto-maximal: centered linear-readout rank lower bound `|Y| - 1 ≤ m`. -/
abbrev pareto_linearReadoutCentered := @Theorems.Approximation.linearReadoutCenteredFamily

/-- Pareto-maximal: unique-query two-layer causal induction-head exactness. -/
abbrev pareto_inductionHeadUniqueQuery :=
  @Theorems.Approximation.SequenceArchSeparation.inductionHeadUniqueQuery_theoremFamily

/-- Pareto-maximal: fixed-alphabet attention vs SSM separation. -/
abbrev pareto_fixedAlphabetAttentionVsSSM :=
  @Theorems.Approximation.SequenceArchSeparation.fixedAlphabetSeparation_theoremFamily

/-- Pareto-maximal: finite-state & linear-readout SSM lower bounds. -/
abbrev pareto_finiteStateSSMLower :=
  @Theorems.Approximation.SequenceArchSeparation.finiteStateSSMLower_theoremFamily

abbrev pareto_linearSSMArgmaxLower :=
  @Theorems.Approximation.SequenceArchSeparation.linearSSMArgmaxLower_theoremFamily

/-- Re-exported dominance edges in Family 2. -/
abbrev dom_multiIndexTransfer_coordinateLift :=
  @Theorems.Approximation.multiIndexTransfer_dominates_coordinateLift

abbrev dom_inductionHeadUniqueQuery_strict_distinctKey :=
  @Theorems.Approximation.SequenceArchSeparation.inductionHeadUniqueQuery_strictlyDominates_distinctKey

/-- Cross-module upward-lift dominance: general `LinearReadoutRank` dominates `ModArith.Architectures`. -/
abbrev dom_linearReadoutGeneral_modArith :=
  @Theorems.Instances.ModArith.Architectures.linearReadoutGeneral_dominates_modArith

/-- **New Kernel-Checked Transitive Dominance (`Approximation`):** arbitrary ReLU `Arch`
Telgarsky exponential depth separation dominates the canonical 2-layer grammar MLP separation. -/
theorem telgarskyReLUArch_dominates_grammarMlp
    {Θ U T D_data : Type*} [Zero T]
    [MeasurableSpace (Tensor ℝ [1])] [MeasurableSpace U] [MeasurableSpace D_data]
    {D m : ℕ} (hD : 2 ≤ D) (hm : 1 ≤ m) (hbudget : (2 * m) ^ 1 ≤ 2 ^ (D - 2)) :
    Dominates
      (Theorems.Approximation.telgarskyReLUArchSeparationFamily
        (Θ := Θ) (U := U) (T := T) (D_data := D_data) hD hm (L := 1) hbudget).toClaimSpec
      (Theorems.Approximation.telgarskyGrammarMlpSeparationFamily hD hm hbudget).toClaimSpec :=
  (Theorems.Approximation.telgarskyReLUArch_dominates_deepMlp hD hm [m]
    (fun _ hh => by simp only [List.mem_singleton] at hh; exact le_of_eq hh) hbudget).trans
    (Theorems.Approximation.telgarskyDeepMlp_dominates_grammarMlp hD hm hbudget)

/-- **New Kernel-Checked Transitive Dominance (`Approximation`):** hierarchical-tree degree `< 2^D`
polynomial barrier dominates affine/linear models (2-step transitive closure through additive). -/
theorem hierTreeLowDegree_dominates_linear
    {Θ U T D_data : Type*} [Zero T]
    [MeasurableSpace (Theorems.Approximation.HBool D)] [MeasurableSpace U] [MeasurableSpace D_data]
    (hD : 1 ≤ D) (spec : Theorems.Approximation.HierTreeSpec D) (hs : spec.IsSignTree) :
    Dominates
      (Theorems.Approximation.hierTreeLowDegreeBarrierFamily
        (Θ := Θ) (U := U) (T := T) (D_data := D_data) spec hs).toClaimSpec
      (Theorems.Approximation.hierTreeLinearBarrierFamily hD spec hs).toClaimSpec :=
  (Theorems.Approximation.hierTreeLowDegree_dominates_additive hD spec hs).trans
    (Theorems.Approximation.hierTreeAdditive_dominates_linear hD spec hs)

/-- **New Kernel-Checked Transitive Dominance (`Approximation`):** general `finrank` linear-readout
rank bound dominates scaled one-hot realizability (`β = 0`). -/
theorem linearReadoutFinrank_dominates_oneHot
    {X Y Θ U T D : Type*} [Zero T] [Fintype Y] [DecidableEq Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]
    (m : ℕ) (target : X → Y) (hsurj : Function.Surjective target) (α : ℝ) (hα : α ≠ 0) :
    Dominates
      (Theorems.Approximation.linearReadoutFinrankFamily
        (X := X) (Y := Y) (Θ := Θ) (U := U) (T := T) (D := D) m
        (fun x c => if c = target x then α else 0)).toClaimSpec
      (Theorems.Approximation.linearReadoutOneHotFamily
        (X := X) (Y := Y) (Θ := Θ) (U := U) (T := T) (D := D) m target hsurj α hα).toClaimSpec :=
  (Theorems.Approximation.linearReadoutFinrank_dominates_constantOffTarget
    m target hsurj α 0 hα (by simpa using hα)).trans
    (Theorems.Approximation.linearReadoutConstantOffTarget_dominates_oneHot
      m target hsurj α hα)

/-- **New Kernel-Checked Transitive Dominance (`Approximation`):** general `finrank` linear-readout
rank bound dominates zero squared one-hot loss (3-step transitive closure). -/
theorem linearReadoutFinrank_dominates_zeroSqLoss
    {X Y Θ U T D : Type*} [Zero T] [Fintype Y] [DecidableEq Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]
    (m : ℕ) (target : X → Y) (hsurj : Function.Surjective target) :
    Dominates
      (Theorems.Approximation.linearReadoutFinrankFamily
        (X := X) (Y := Y) (Θ := Θ) (U := U) (T := T) (D := D) m
        (fun x c => if c = target x then (1 : ℝ) else 0)).toClaimSpec
      (Theorems.Approximation.linearReadoutZeroSqLossFamily
        (X := X) (Y := Y) (Θ := Θ) (U := U) (T := T) (D := D) m target hsurj).toClaimSpec :=
  (linearReadoutFinrank_dominates_oneHot m target hsurj 1 one_ne_zero).trans
    (Theorems.Approximation.linearReadoutOneHot_dominates_zeroSqLoss m target hsurj)

end Approximation

/-! ## Family 3 — Landscape (`Theorems.Landscape`) -/

section Landscape

/-- Pareto-maximal: Watanabe's global analytic RLCT existence & rationality via Hironaka resolution. -/
abbrev pareto_analyticRLCT := @Theorems.Landscape.AnalyticRLCT.analyticRLCT_theoremFamily

/-- Pareto-maximal (incomparable with `AnalyticRLCT`): exact normal-crossing RLCT & free energy. -/
abbrev pareto_normalCrossingRLCT :=
  @Theorems.Landscape.NormalCrossing.normalCrossingRLCT_theoremFamily

abbrev pareto_normalCrossingFreeEnergy :=
  @Theorems.Landscape.NormalCrossing.normalCrossingFreeEnergy_theoremFamily

/-- Pareto-maximal: smooth two-layer MLP batch linearization & Jacobian-drift bounds. -/
abbrev pareto_mlpBatchLandscapeBounds :=
  @Theorems.Landscape.MLPBatchBounds.batchLandscapeBoundsFamily

/-- Re-exported strict dominance: general normal-crossing RLCT strictly dominates the toy model. -/
abbrev dom_normalCrossingRLCT_strict_toyModel :=
  @Theorems.Landscape.NormalCrossing.normalCrossingRLCT_strictlyDominates_toyModel

end Landscape

/-! ## Family 4 — Optimization (`Theorems.Optimization`) -/

section Optimization

/-- Pareto-maximal (Singular gradient flow): balanced generic plateau & operational stopping rule. -/
abbrev pareto_balancedFlowConservation :=
  @Theorems.Optimization.BalancedFlow.balancedFlowConservation_theoremFamily

abbrev pareto_balancedDiagPlateau :=
  @Theorems.Optimization.BalancedPlateau.balancedDiagPlateau_theoremFamily

abbrev pareto_balancedPlateauEstimator :=
  @Theorems.Optimization.BalancedPlateau.balancedPlateauEstimator_theoremFamily

abbrev pareto_stoppingRule :=
  @Theorems.Optimization.StoppingRule.stoppingRule_theoremFamily

/-- Pareto-maximal (Nonlinear MLP & Adaptive / Preconditioned / Joint-PL Optimization). -/
abbrev pareto_mlpGlobalPLConvergence :=
  @Theorems.Optimization.JointPLConvergence.mlpGlobalPLConvergenceFamily

abbrev pareto_jointTwoLayerPL :=
  @Theorems.Optimization.JointPLConvergence.jointTwoLayerPLFamily

abbrev pareto_spectralAmplificationPL :=
  @Theorems.Optimization.JointPLConvergence.spectralAmplificationPLAccelerationFamily

abbrev pareto_localSharpnessDescent :=
  @Theorems.Optimization.LocalSharpnessDescent.localSharpnessDescentFamily

abbrev pareto_mlpSafeStepCoercive :=
  @Theorems.Optimization.MLPLocalSharpness.mlpSafeStepCoerciveFamily

abbrev pareto_mlpAdaptiveMinGrad :=
  @Theorems.Optimization.MLPLocalSharpness.mlpAdaptiveMinGradFamily

abbrev pareto_optimalDiagonalDescent :=
  @Theorems.Optimization.PreconditionedDescent.optimalDiagonalDescentFamily

abbrev pareto_preconditionedPLGeometric :=
  @Theorems.Optimization.PreconditionedDescent.preconditionedPLGeometricFamily

abbrev pareto_signGDOptimalDrop :=
  @Theorems.Optimization.PreconditionedDescent.signGDOptimalDropFamily

abbrev pareto_batchTrainedRidgeGap :=
  @Theorems.Optimization.MLPBatchTrajectory.batchTrainedRidgeGapFamily

abbrev pareto_contractiveBatchMSE :=
  @Theorems.Optimization.MLPContractive.contractiveBatchMSEFamily

abbrev pareto_abcTangentGap := @Theorems.Optimization.abcTangentGapFamily

/-- Pareto-maximal (Spectral GD, AdamW, Phase Diagrams, Coupled Matrix Factorization, ICL). -/
abbrev pareto_lrPhaseDiagram :=
  @Theorems.Optimization.SpectralGDAndEmpiricalRidge.lr_phaseDiagram_theoremFamily

abbrev pareto_wdThreeRegime :=
  @Theorems.Optimization.SpectralGDAndEmpiricalRidge.wd_threeRegime_theoremFamily

abbrev pareto_adamWSpuriousDecay :=
  @Theorems.Optimization.SpectralGDAndEmpiricalRidge.adamW_spuriousDecay_theoremFamily

abbrev pareto_coupledMatrixFactorDiscrete :=
  @Theorems.Optimization.SpectralGDAndEmpiricalRidge.coupledMatrixFactor_discreteConvergence_theoremFamily

abbrev pareto_empRidgePopRiskDecomp :=
  @Theorems.Optimization.SpectralGDAndEmpiricalRidge.empRidge_popRisk_decomposition_theoremFamily

abbrev pareto_iclPopMSEMinimizer :=
  @Theorems.Optimization.ICLLinearAttentionGD.iclPopMSEMinimizer_theoremFamily

abbrev pareto_iclGeneralMeasurableExcessRisk :=
  @Theorems.Optimization.ICLLinearAttentionGD.iclGeneralMeasurableExcessRisk_theoremFamily

abbrev pareto_iclPopGDConvergence :=
  @Theorems.Optimization.ICLLinearAttentionGD.iclPopGDConvergence_theoremFamily

abbrev pareto_iclRetrievalDecay :=
  @Theorems.Optimization.InContextRetrieval.iclRetrievalDecay_theoremFamily

abbrev pareto_scoreMarginStep :=
  @Theorems.Optimization.InContextRetrieval.scoreMarginStep_theoremFamily

/-- Re-exported cross-module & strict dominance edges in Family 4. -/
abbrev dom_balancedPlateau_strict_plateauFlow :=
  @Theorems.Optimization.BalancedPlateau.balancedPlateau_strictlyDominates_plateauFlow

abbrev dom_balancedPlateau_strict_plateauEstimator :=
  @Theorems.Optimization.BalancedPlateau.balancedPlateau_strictlyDominates_plateauEstimator

abbrev dom_optimalDiagonalDescent_via_adaptiveStepOptimal :=
  @Theorems.Optimization.PreconditionedDescent.optimalDiagonalDescent_dominatesVia_adaptiveStepOptimal

abbrev dom_preconditionedPL_via_scalarPL :=
  @Theorems.Optimization.PreconditionedDescent.preconditionedPL_dominatesVia_scalarPL

abbrev dom_coupledMatrixFactor_via_twoLayerFactor :=
  @Theorems.Optimization.SpectralGDAndEmpiricalRidge.coupledMatrixFactor_dominatesVia_twoLayerFactor

abbrev dom_lrPhaseDiagram_lrStable :=
  @Theorems.Optimization.SpectralGDAndEmpiricalRidge.lr_phaseDiagram_dominates_lr_stable

abbrev dom_wdThreeRegime_nullspaceDecay :=
  @Theorems.Optimization.SpectralGDAndEmpiricalRidge.wd_threeRegime_dominates_wd_nullspace_decay

abbrev dom_mlpGlobalPL_residualDecay :=
  @Theorems.Optimization.JointPLConvergence.mlpGlobalPLConvergence_dominates_residualDecay

abbrev dom_jointTwoLayerPL_singleLayerPL :=
  @Theorems.Optimization.JointPLConvergence.jointTwoLayerPL_dominates_singleLayerPL

abbrev dom_iclPopMSE_strict_gaussianKurtosis :=
  @Theorems.Optimization.ICLLinearAttentionGD.iclPopMSE_strictlyDominates_gaussianKurtosis

abbrev dom_iclGeneralMeasurable_strict_fintype :=
  @Theorems.Optimization.ICLLinearAttentionGD.iclGeneralMeasurable_strictlyDominates_fintype_real

abbrev dom_scoreMarginStep_bilinearQueryStep :=
  @Theorems.Optimization.InContextRetrieval.scoreMarginStep_dominates_bilinearQueryStep

abbrev dom_abcTangentGap_ntk := @Theorems.Optimization.abcTangentGap_dominates_ntk

abbrev dom_abcTangentGap_mupAbsorbed := @Theorems.Optimization.abcTangentGap_dominates_mupAbsorbed

end Optimization

/-! ## Family 5 — Representation (`Theorems.Representation`) -/

section Representation

/-- Pareto-maximal: continuous feature learning, μP alignment, quadratic link, rank-1 plateau. -/
abbrev pareto_continuousMuPAlignment :=
  @Theorems.Representation.ContinuousFeatureLearning.continuousMuPAlignment_theoremFamily

abbrev pareto_continuousQuadraticLinkMSE :=
  @Theorems.Representation.ContinuousFeatureLearning.continuousQuadraticLinkMSE_theoremFamily

abbrev pareto_twoStageLearnedRidge :=
  @Theorems.Representation.ContinuousFeatureLearning.twoStageLearnedRidge_theoremFamily

abbrev pareto_fixedRankSubspaceLower :=
  @Theorems.Representation.ContinuousFeatureLearning.fixedRankSubspaceLower_theoremFamily

abbrev pareto_rankOnePlateauRisk :=
  @Theorems.Representation.ContinuousFeatureLearning.rankOnePlateauRisk_theoremFamily

/-- Pareto-maximal: `abc` feature-step scaling, feature-learning advantage, multi-step spectral bias,
and attention circuit ablation. -/
abbrev pareto_abcPreactivationStep := @Theorems.Representation.abcPreactivationStepFamily

abbrev pareto_mupFeatureMovementLower :=
  @Theorems.Representation.mupAbsorbedFeatureMovementLowerFamily

abbrev pareto_ridgeWeightedSNRImprovement :=
  @Theorems.Representation.FeatureLearningAdvantage.ridgeWeightedSNRImprovementFamily

abbrev pareto_alignmentAdvantage :=
  @Theorems.Representation.FeatureLearningAdvantage.alignmentAdvantageFamily

abbrev pareto_spectralBiasAlignmentCont :=
  @Theorems.Representation.MultiStepSpectralBias.spectralBiasAlignmentContFamily

abbrev pareto_multistepWeightedSNRAdvantage :=
  @Theorems.Representation.MultiStepSpectralBias.multistepWeightedSNRAdvantageFamily

abbrev pareto_subsetAblation :=
  @Theorems.Representation.AttentionAblation.subsetAblation_theoremFamily

abbrev pareto_archCutAblationRisk :=
  @Theorems.Representation.AttentionAblation.archCutAblationRisk_theoremFamily

/-- Re-exported dominance edges in Family 5. -/
abbrev dom_continuousQuadraticLinkMSE_strict_linear :=
  @Theorems.Representation.ContinuousFeatureLearning.continuousQuadraticLinkMSE_strictlyDominates_linear

abbrev dom_continuousMuPAlignment_unitLr :=
  @Theorems.Representation.ContinuousFeatureLearning.continuousMuPAlignment_dominates_unitLr

abbrev dom_twoStageLearnedRidge_fixedComparator :=
  @Theorems.Representation.ContinuousFeatureLearning.twoStageLearnedRidge_dominates_fixedComparator

abbrev dom_subsetAblation_singleHeadAblation :=
  @Theorems.Representation.AttentionAblation.subsetAblation_dominates_singleHeadAblation

abbrev dom_ridgeWeightedSNR_kernelGrowth :=
  @Theorems.Representation.FeatureLearningAdvantage.ridgeWeightedSNR_dominates_kernelGrowth

abbrev dom_multistepWeightedSNR_signalDominant :=
  @Theorems.Representation.MultiStepSpectralBias.multistepWeightedSNR_dominates_signalDominant

abbrev dom_abcPreactivation_ntk := @Theorems.Representation.abcPreactivation_dominates_ntk

abbrev dom_abcPreactivation_mupAbsorbed :=
  @Theorems.Representation.abcPreactivation_dominates_mupAbsorbed

end Representation

/-! ## Family 6 — Generalization (`Theorems.Generalization`) -/

section Generalization

/-- Pareto-maximal: Rademacher, Dudley, Covering, PAC-Bayes Catoni grid, Occam, Universality. -/
abbrev pareto_rademacherUniformDeviation :=
  @Theorems.Generalization.Complexity.rademacherUniformDeviationFamily

abbrev pareto_dudleyUniformDeviation :=
  @Theorems.Generalization.Complexity.dudleyUniformDeviationFamily

abbrev pareto_approxERMExcessRisk :=
  @Theorems.Generalization.Complexity.approxERMExcessRiskFamily

abbrev pareto_coveringUniformDeviation :=
  @Theorems.Generalization.Covering.coveringUniformDeviationFamily

abbrev pareto_catoniGrid := @Theorems.Generalization.PACBayes.catoniGridFamily

abbrev pareto_occamBinomial := @Theorems.Generalization.Statistics.occamBinomialFamily

abbrev pareto_heldoutErrorsExact := @Theorems.Generalization.Universality.heldoutErrorsExactFamily

/-- Pareto-maximal: non-IID (`β`-mixing, without-replacement), stability, DP, TV/W₁, calibration,
generative modeling, symmetric label noise. -/
abbrev pareto_betaMixingSetup :=
  @Theorems.Generalization.ExpandedAssumptions.betaMixingSetupFamily

abbrev pareto_halvingAdvOnlineRegret :=
  @Theorems.Generalization.ExpandedAssumptions.halvingAdvOnlineRegretFamily

abbrev pareto_withoutReplacementHypergeom :=
  @Theorems.Generalization.WithoutReplacement.withoutReplacementHypergeomFamily

abbrev pareto_coupledStabilityGen :=
  @Theorems.Generalization.StabilityTransfer.coupledStabilityGenFamily

abbrev pareto_pureDPGen := @Theorems.Generalization.StabilityTransfer.pureDPGenFamily

abbrev pareto_tvTransfer := @Theorems.Generalization.StabilityTransfer.tvTransferFamily

abbrev pareto_softmaxSurrogateCalibration :=
  @Theorems.Generalization.SurrogateCalibration.softmaxSurrogateCalibrationFamily

abbrev pareto_genSetupPinsker :=
  @Theorems.Generalization.GenerativeModeling.genSetupPinskerFamily

abbrev pareto_groupDROPAC := @Theorems.Generalization.GenerativeModeling.groupDROPACFamily

abbrev pareto_symLabelNoiseERM :=
  @Theorems.Generalization.SymmetricLabelNoise.symLabelNoise_erm_pac_family

/-- Pareto-maximal: Ridge, Kernel Ridge, Trained Ridge, MLP, CNN, Transformer, Singular Learning. -/
abbrev pareto_fixedDesignRidgeMSE := @Theorems.Generalization.RidgeRisk.fixedDesignMSEFamily

abbrev pareto_fixedDesignKernelMSE :=
  @Theorems.Generalization.KernelRidge.fixedDesignKernelMSEFamily

abbrev pareto_expectedMSENearRidge :=
  @Theorems.Generalization.PredictionGap.expectedMSENearRidgeFamily

abbrev pareto_singleInputMLPRisk := @Theorems.Generalization.MLPRisk.singleInputMLPRiskFamily

abbrev pareto_batchTrainedExpectedMSE :=
  @Theorems.Generalization.MLPBatchRisk.batchTrainedExpectedMSEFamily

abbrev pareto_trainedRidgeUniformExcess :=
  @Theorems.Generalization.TrainedRidge.trainedRidgeUniformExcessFamily

abbrev pareto_trajectoryUniformDeviation :=
  @Theorems.Generalization.TrajectoryGeneralization.trajectoryUniformDeviationFamily

abbrev pareto_convUniformDeviation :=
  @Theorems.Generalization.ConvolutionalGeneralization.convUniformDeviationFamily

abbrev pareto_cnnVsMlpPairedSeparation :=
  @Theorems.Generalization.ConvolutionalGeneralization.cnnVsMlpPairedSeparationFamily

abbrev pareto_transformerUniformDeviation :=
  @Theorems.Generalization.TransformerGeneralization.transformerUniformDeviation_theoremFamily

abbrev pareto_iclEndToEndRisk :=
  @Theorems.Generalization.TransformerGeneralization.iclEndToEndRisk_theoremFamily

abbrev pareto_safetyInterventionTradeoff :=
  @Theorems.Generalization.TransformerGeneralization.safetyInterventionTradeoff_theoremFamily

abbrev pareto_orthogonalCircuitAblation :=
  @Theorems.Generalization.TransformerGeneralization.orthogonalCircuitAblation_theoremFamily

abbrev pareto_truncationRisk :=
  @Theorems.Generalization.TruncationRisk.truncationRisk_theoremFamily

abbrev pareto_balancedPlateauEndToEnd :=
  @Theorems.Generalization.PlateauEndToEnd.balancedPlateauEndToEnd_theoremFamily

abbrev pareto_stoppingRuleEndToEnd :=
  @Theorems.Generalization.PlateauEndToEnd.stoppingRuleEndToEnd_theoremFamily

abbrev pareto_scaleInvariantBayesRisk :=
  @Theorems.Generalization.ScaleInvariantPrior.scaleInvariantBayesRisk_theoremFamily

/-- Re-exported cross-module & flagship dominance edges in Family 6. -/
abbrev dom_rademacherPointwiseSeparable_countable :=
  @Theorems.Generalization.Complexity.rademacherPointwiseSeparable_dominates_countable

abbrev dom_dudley_dudleyIntegral :=
  @Theorems.Generalization.Complexity.dudley_dominates_dudleyIntegral

abbrev dom_coveringUniformDeviation_finiteExactSelect :=
  @Theorems.Generalization.Covering.coveringUniformDeviation_dominates_finiteExactSelect

abbrev dom_catoniGrid_occamCatoni :=
  @Theorems.Generalization.PACBayes.catoniGrid_dominates_occamCatoni

abbrev dom_ridgeRisk_via_mlpFixedDesign :=
  @Theorems.Generalization.MLPFixedDesign.ridgeRisk_dominatesVia_mlpFixedDesign

abbrev domEquiv_fixedDesignKernelMSE_primal :=
  @Theorems.Generalization.KernelRidge.fixedDesignKernelMSE_domEquiv_primal

abbrev dom_balancedEndToEnd_alignedEndToEnd :=
  @Theorems.Generalization.PlateauEndToEnd.balancedEndToEnd_dominates_alignedEndToEnd

abbrev dom_truncationRisk_strict_truncationRank :=
  @Theorems.Generalization.TruncationRank.truncationRisk_strictlyDominates_truncationRank

abbrev dom_truncationRisk_via_truncationRank :=
  @Theorems.Generalization.TruncationRank.truncationRisk_dominatesVia_truncationRank

abbrev dom_coupledStability_fintype :=
  @Theorems.Generalization.StabilityTransfer.coupledStability_dominates_fintype

abbrev dom_tvTransfer_klTransfer :=
  @Theorems.Generalization.StabilityTransfer.tvTransfer_dominates_klTransfer

abbrev dom_tvTransfer_taskDistTransfer :=
  @Theorems.Generalization.StabilityTransfer.tvTransfer_dominates_taskDistTransfer

abbrev dom_safetyIntervention_strict_exactZero :=
  @Theorems.Generalization.TransformerGeneralization.safetyIntervention_strictlyDominates_exactZero

abbrev dom_transformerDepthScaledPow_exp :=
  @Theorems.Generalization.TransformerGeneralization.transformerDepthScaledPow_dominates_exp

abbrev dom_iclEndToEndRisk_targetAccuracy :=
  @Theorems.Generalization.TransformerGeneralization.iclEndToEndRisk_dominates_targetAccuracy

abbrev dom_symLabelNoise_erm_noiseless :=
  @Theorems.Generalization.SymmetricLabelNoise.symLabelNoise_erm_dominates_noiseless

abbrev dom_symLabelNoiseERM_via_task2 :=
  @Theorems.Instances.ModArith.Task2TightAndNoise.symLabelNoiseERM_dominatesVia_task2

abbrev dom_genSetupPinsker_latentELBO :=
  @Theorems.Generalization.GenerativeModeling.genSetupPinsker_dominates_latentELBO

abbrev dom_genSetupPinsker_diffGenScore :=
  @Theorems.Generalization.GenerativeModeling.genSetupPinsker_dominates_diffGenScore

abbrev dom_groupDROPAC_singleGroup :=
  @Theorems.Generalization.GenerativeModeling.groupDROPAC_dominates_singleGroup

abbrev dom_softmaxSurrogateCalibration_tensorLogits :=
  @Theorems.Generalization.SurrogateCalibration.softmaxSurrogateCalibration_dominates_tensorLogits

abbrev dom_convUniformDeviation_convApproxERM :=
  @Theorems.Generalization.ConvolutionalGeneralization.convUniformDeviation_dominates_convApproxERM

abbrev dom_trajectoryUniformDeviation_approxERM :=
  @Theorems.Generalization.TrajectoryGeneralization.trajectoryUniformDeviation_dominates_approxERM

abbrev dom_trainedRidgeUniformExcess_fixedComparator :=
  @Theorems.Generalization.TrainedRidge.trainedRidgeUniformExcess_dominates_fixedComparator

abbrev dom_occamBinomial_finiteUniform :=
  @Theorems.Generalization.Statistics.occamBinomial_dominates_finiteUniform

abbrev dom_heldoutErrorsExact_wellPosed :=
  @Theorems.Generalization.Universality.heldoutErrorsExact_dominates_wellPosed

/-- **New Kernel-Checked Transitive Dominance (`Generalization`):** `β`-mixing (`β = 0`) dominates
`m`-dependent sampling (2-step transitive closure through block-independent sampling). -/
theorem betaMixing_dominates_mDependent
    (X Y Θ U : Type*) [Fintype X] [Fintype Θ] [DecidableEq Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [MeasurableSpace U]
    {n τ : ℕ} (hn1 : 1 ≤ n) (hτ : 1 ≤ τ) (ε : ℝ) :
    Dominates
      (Theorems.Generalization.ExpandedAssumptions.betaMixingSetupFamily
        X Y Θ U hn1 hτ 0 ε).toClaimSpec
      (Theorems.Generalization.ExpandedAssumptions.mDependentSetupSpec
        X Y Θ U hτ ε) :=
  (Theorems.Generalization.ExpandedAssumptions.betaMixing_dominates_blockIndependent
    (X := X) (Y := Y) (Θ := Θ) (U := U) hn1 hτ ε).trans
    (Theorems.Generalization.ExpandedAssumptions.blockIndependent_dominates_mDependent
      (X := X) (Y := Y) (Θ := Θ) (U := U) hn1 hτ ε)

/-- **New Kernel-Checked Transitive Dominance (`Generalization`):** `β`-mixing (`β = 0, τ = 1`)
dominates IID finite-class uniform convergence (2-step transitive closure). -/
theorem betaMixing_dominates_iid
    (X Y Θ U : Type*) [Fintype X] [Fintype Θ] [DecidableEq Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [MeasurableSpace U]
    {n : ℕ} (hn1 : 1 ≤ n) (ε : ℝ) :
    Dominates
      (Theorems.Generalization.ExpandedAssumptions.betaMixingSetupFamily
        X Y Θ U hn1 (le_refl 1) 0 ε).toClaimSpec
      (Theorems.Generalization.ExpandedAssumptions.iidSetupFiniteClassSpec
        X Y Θ U n ε) :=
  (Theorems.Generalization.ExpandedAssumptions.betaMixing_dominates_blockIndependent
    (X := X) (Y := Y) (Θ := Θ) (U := U) hn1 (le_refl 1) ε).trans
    (Theorems.Generalization.ExpandedAssumptions.blockIndependent_dominates_iid
      (X := X) (Y := Y) (Θ := Θ) (U := U) hn1 ε)

/-- **New Kernel-Checked Transitive Dominance (`Generalization`):** exact hypergeometric
without-replacement bound dominates the guarded exponential bound (2-step transitive closure). -/
theorem withoutReplacementHypergeom_dominates_guarded
    (X Y Θ U : Type*) [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [DecidableEq Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype Θ] [MeasurableSpace U]
    {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ Fintype.card X) (ε : ℝ) :
    Dominates
      (Theorems.Generalization.WithoutReplacement.withoutReplacementHypergeomFamily
        X Y Θ U hn1 hn ε).toClaimSpec
      (Theorems.Generalization.WithoutReplacement.withoutReplacementGuardedExpFamily
        X Y Θ U hn1 hn ε).toClaimSpec :=
  (Theorems.Generalization.WithoutReplacement.withoutReplacementHypergeom_dominates_exp
    (X := X) (Y := Y) (Θ := Θ) (U := U) hn1 hn ε).trans
    (Theorems.Generalization.WithoutReplacement.withoutReplacementExp_dominates_guarded
      (X := X) (Y := Y) (Θ := Θ) (U := U) hn1 hn ε)

/-- **New Kernel-Checked Transitive Dominance (`Generalization`):** general measurable-space
Catoni grid PAC-Bayes (`catoniGridFamily`) dominates finite discrete-vector Catoni PAC-Bayes
(`catoniPacBayesFiniteFamily`). -/
theorem catoniGrid_dominates_catoniPacBayesFinite
    {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    {n : ℕ} [Fintype Θ] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    (π : Θ → ℝ) (hπ : ∀ θ, 0 < π θ) (hπ1 : ∑ θ, π θ = 1) :
    Dominates
      (@Theorems.Generalization.PACBayes.catoniGridFamily X Y O Θ U _ _ _ n _
        (Theorems.Generalization.PACBayes.ofDist π)
        (Theorems.Generalization.PACBayes.ofDist_isProbabilityMeasure
          ⟨fun θ => (hπ θ).le, hπ1⟩)).toClaimSpec
      (Theorems.Generalization.PACBayes.catoniPacBayesFiniteFamily
        (X := X) (Y := Y) (O := O) (U := U) (n := n) π hπ hπ1).toClaimSpec := by
  have : IsProbabilityMeasure (Theorems.Generalization.PACBayes.ofDist π) :=
    Theorems.Generalization.PACBayes.ofDist_isProbabilityMeasure ⟨fun θ => (hπ θ).le, hπ1⟩
  exact (Theorems.Generalization.PACBayes.catoniGrid_dominates_catoniPacBayes
    (X := X) (Y := Y) (O := O) (U := U) (n := n)
    (Theorems.Generalization.PACBayes.ofDist π)).trans
    (Theorems.Generalization.PACBayes.catoniPacBayes_dominates_catoniPacBayesFinite
      (X := X) (Y := Y) (O := O) (U := U) (n := n) π hπ hπ1)

/-- **New Kernel-Checked Transitive Dominance (`Generalization`):** general measurable-space
Catoni grid PAC-Bayes dominates finite discrete-vector Occam–Catoni (3-step transitive closure). -/
theorem catoniGrid_dominates_occamCatoniFinite
    {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    {n : ℕ} [Fintype Θ] [DecidableEq Θ] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    (π : Θ → ℝ) (hπ : ∀ θ, 0 < π θ) (hπ1 : ∑ θ, π θ = 1) :
    Dominates
      (@Theorems.Generalization.PACBayes.catoniGridFamily X Y O Θ U _ _ _ n _
        (Theorems.Generalization.PACBayes.ofDist π)
        (Theorems.Generalization.PACBayes.ofDist_isProbabilityMeasure
          ⟨fun θ => (hπ θ).le, hπ1⟩)).toClaimSpec
      (Theorems.Generalization.PACBayes.occamCatoniFiniteFamily
        (X := X) (Y := Y) (O := O) (U := U) (n := n) π hπ hπ1).toClaimSpec :=
  (catoniGrid_dominates_catoniPacBayesFinite (X := X) (Y := Y) (O := O) (U := U) (n := n)
    π hπ hπ1).trans
    (Theorems.Generalization.PACBayes.catoniPacBayesFinite_dominates_occamCatoniFinite
      (X := X) (Y := Y) (O := O) (U := U) (n := n) π hπ hπ1)

end Generalization

/-! ## Family 7 — Robustness (`Theorems.Robustness`) -/

section Robustness

/-- Pareto-maximal: multi-head joint QKV perturbation & logit-margin attention stability. -/
abbrev pareto_multiHeadJointQKV :=
  @Theorems.Robustness.AttentionLogitStability.multiHeadJointQKV_theoremFamily

abbrev pareto_logitMarginStability :=
  @Theorems.Robustness.AttentionLogitStability.logitMarginStability_theoremFamily

/-- Pareto-maximal: depth-scaled residual exponential Lipschitz stability & MLP input Lipschitz. -/
abbrev pareto_depthScaledResidualExpLipschitz :=
  @Theorems.Robustness.depthScaledResidualExpLipschitzFamily

abbrev pareto_archIsMlpInputLipschitz := @Theorems.Robustness.archIsMlpInputLipschitzFamily

abbrev pareto_boundedPackMlpUniformLipschitz :=
  @Theorems.Robustness.boundedPackMlpUniformLipschitzFamily

/-- Re-exported cross-module & strict dominance edges in Family 7. -/
abbrev dom_multiHeadJointQKV_strict_valuePerturbation :=
  @Theorems.Robustness.AttentionLogitStability.multiHeadJointQKV_strictlyDominates_valuePerturbation

abbrev dom_centeredScorePerturbation_rawScorePerturbation :=
  @Theorems.Robustness.AttentionLogitStability.centeredScorePerturbation_dominates_rawScorePerturbation

abbrev dom_archIsMlp_grammarMlp := @Theorems.Robustness.archIsMlp_dominates_grammarMlp

abbrev dom_boundedPackUniform_inputLipschitz :=
  @Theorems.Robustness.boundedPackUniform_dominates_inputLipschitz

abbrev dom_depthScaledResidualExp_inputLipschitz :=
  @Theorems.Robustness.depthScaledResidualExp_dominates_inputLipschitz

/-- **New Kernel-Checked Transitive Dominance (`Robustness`):** general `DepthScaledResidual`
exponential Lipschitz stability dominates iterated residual architectures (`Arch.iterate`). -/
theorem depthScaledResidual_dominates_archIterateResidual
    {ps : List TorchLean.Shape} {s : TorchLean.Shape}
    {Y Θ U T D : Type*} [Zero T] [MeasurableSpace (Tensor ℝ s)]
    [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]
    (f : Arch ps [s] [s]) (L : ℕ) (c₀ : ℝ≥0) :
    Dominates
      (Theorems.Robustness.depthScaledResidualExpLipschitzFamily
        (E := Tensor ℝ s) (Y := Y) (Θ := Θ) (U := U) (T := T) (D := D) L c₀).toClaimSpec
      (Theorems.Robustness.archIterateResidualExpLipschitzFamily f L c₀).toClaimSpec :=
  (Theorems.Robustness.depthScaledResidual_dominates_archStackResidual f L c₀).trans
    (Theorems.Robustness.archStackResidual_dominates_archIterateResidual f L c₀)

end Robustness

/-! ## Family 8 — Limits (`Theorems.Limits`) -/

section Limits

/-- Pareto-maximal: TV-coupling minimax excess-risk lower bound (`Limits.Minimax`). -/
abbrev pareto_minimaxTV := @Theorems.Limits.Minimax.minimax_tv_family

/-- Pareto-maximal: general orthonormal CSQ & fixed-feature lower bounds. -/
abbrev pareto_orthonormalCSQ := @Theorems.Limits.CSQAndFixedFeature.orthonormal_csq_family

abbrev pareto_orthonormalFixedFeature :=
  @Theorems.Limits.CSQAndFixedFeature.orthonormal_fixed_feature_family

/-- Pareto-maximal: general symmetric label-noise Le Cam KL minimax lower bound. -/
abbrev pareto_symLabelNoiseLeCamKL :=
  @Theorems.Limits.SymmetricLabelNoise.symLabelNoise_leCam_kl_family

/-- Pareto-maximal: adversarial online minimax regret lower bound. -/
abbrev pareto_adversarialMinimaxRegretLower :=
  @Theorems.Generalization.ExpandedAssumptions.adversarialMinimaxRegretLowerFamily

/-- Re-exported cross-module & upward-lift dominance edges in Family 8. -/
abbrev dom_minimaxTV_indist := @Theorems.Limits.Minimax.minimax_tv_dominates_indist

abbrev dom_orthonormalCSQ_via_walsh :=
  @Theorems.Limits.CSQAndFixedFeature.orthonormal_csq_dominatesVia_walsh

abbrev dom_orthonormalFixedFeature_via_staircase :=
  @Theorems.Instances.SparseParity.FeatureLearning.orthonormal_fixedFeature_dominatesVia_staircase

abbrev dom_symLabelNoiseLeCam_via_task2 :=
  @Theorems.Instances.ModArith.Task2TightAndNoise.symLabelNoiseLeCam_dominatesVia_task2

end Limits

/-! ## Instances — `ModArith` & `SparseParity` (Non-Bridge Pareto Frontier & DAG) -/

section Instances

/-- Pareto-maximal (`SparseParity`): hierarchical staircase sample-complexity upper bound &
fixed-feature lower bound. -/
abbrev pareto_sparseParity_staircaseTail :=
  @Theorems.Instances.SparseParity.FeatureLearning.staircase_tail_theoremFamily

abbrev pareto_sparseParity_fixedFeatureLower :=
  @Theorems.Instances.SparseParity.FeatureLearning.staircase_fixedFeature_theoremFamily

abbrev dom_staircaseTail_via_sampleComplexity :=
  @Theorems.Instances.SparseParity.FeatureLearning.staircase_tail_dominatesVia_sampleComplexity

/-- Pareto-maximal (`ModArith`): Task 1 & Task 2 sharp recovery, noise, SOTA architectures,
dynamics, robustness, online/mixing/transfer, and exact autodiff masters. -/
abbrev pareto_modArith_relabelStratifiedRecovery :=
  @Theorems.Instances.ModArith.RelabelledModAdd.relabelStratifiedRecoveryFamily

abbrev pareto_modArith_foldedUnifiedUniform :=
  @Theorems.Instances.ModArith.FoldedModAdd.foldedUnifiedUniform_theoremFamily

abbrev pareto_modArith_foldedSharpContaminationBreakdown :=
  @Theorems.Instances.ModArith.Task2TightAndNoise.foldedSharpContaminationBreakdown_theoremFamily

abbrev pareto_modArith_foldedIIDMultiSwapLowerBudget :=
  @Theorems.Instances.ModArith.Task2TightAndNoise.foldedIIDMultiSwapLowerBudget_theoremFamily

abbrev pareto_modArith_sotaArchHierarchy :=
  @Theorems.Instances.ModArith.ExpandedMaster.sotaArchHierarchyFamily

abbrev pareto_modArith_sotaSixArchsTask1 :=
  @Theorems.Instances.ModArith.SOTAArchs.sotaSixArchsTask1Family

abbrev pareto_modArith_wdGoldilocksTask1 :=
  @Theorems.Instances.ModArith.PredictiveDynamics.wdGoldilocksTask1Family

abbrev pareto_modArith_fourierTask1CertifiedRadius :=
  @Theorems.Instances.ModArith.Robustness.fourierTask1CertifiedRadiusFamily

abbrev pareto_modArith_transferBeatsScratch :=
  @Theorems.Instances.ModArith.ExpandedAssumptions.transferBeatsScratchFamily

abbrev pareto_modArith_deepSmoothPackGradExistsUnique :=
  @Theorems.Instances.ModArith.Master.deepSmoothPackGradExistsUniqueFamily

abbrev pareto_modArith_smtJointGradExistsUnique :=
  @Theorems.Instances.ModArith.ExpandedMaster.smtJointGradExistsUniqueFamily

/-- Re-exported cross-module & strict dominance edges in `Instances.ModArith`. -/
abbrev dom_foldedSharpContamination_strict_loose :=
  @Theorems.Instances.ModArith.Task2TightAndNoise.foldedSharpContaminationBreakdown_strictlyDominates_loose

abbrev dom_foldedIIDMultiSwapBudget_strict_missingSymbol :=
  @Theorems.Instances.ModArith.Task2TightAndNoise.foldedIIDMultiSwapLowerBudget_strictlyDominates_missingSymbol

abbrev dom_generalHalving_task1AdvOnline :=
  @Theorems.Instances.ModArith.ExpandedAssumptions.generalHalving_dominates_task1AdvOnline

abbrev dom_task1SharpLower_shatteredLower :=
  @Theorems.Instances.ModArith.ExpandedAssumptions.task1SharpLower_dominates_shatteredLower

abbrev dom_task1BetaMixingPAC_blockMixing :=
  @Theorems.Instances.ModArith.ExpandedAssumptions.task1BetaMixingPAC_dominates_blockMixing

abbrev dom_sotaArchHierarchy_tractableParamOrdering :=
  @Theorems.Instances.ModArith.ExpandedMaster.sotaArchHierarchy_dominates_tractableParamOrdering

abbrev dom_foldedUnifiedUniform_wor :=
  @Theorems.Instances.ModArith.FoldedModAdd.foldedUnifiedUniform_dominates_wor

abbrev dom_foldedUnifiedUniform_iid :=
  @Theorems.Instances.ModArith.FoldedModAdd.foldedUnifiedUniform_dominates_iid

/-- **New Kernel-Checked Transitive Dominance (`ModArith`):** exact WoR single-hypothesis survival
bound dominates the exponential survival rate bound (2-step transitive closure). -/
theorem foldedWoRSingleSurvival_dominates_expRate
    {p qMod : ℕ} [NeZero p] [NeZero qMod]
    (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) (h : ZMod p × ZMod p → ZMod qMod) :
    Dominates
      (Theorems.Instances.ModArith.FoldedModAdd.foldedWoRSingleSurvival_theoremFamily
        O Θ U n h).toClaimSpec
      (Theorems.Instances.ModArith.FoldedModAdd.foldedWoRSingleExpRate_theoremFamily
        O Θ U n h).toClaimSpec :=
  (Theorems.Instances.ModArith.FoldedModAdd.foldedWoRSingleSurvival_dominates_iidRate
    (p := p) (qMod := qMod) (O := O) (Θ := Θ) (U := U) n h).trans
    (Theorems.Instances.ModArith.FoldedModAdd.foldedWoRSingleIIDRate_dominates_expRate
      (p := p) (qMod := qMod) (O := O) (Θ := Θ) (U := U) n h)

/-- **New Kernel-Checked Transitive Dominance (`ModArith`):** `SelectiveSSM` parameter budget
dominates `OneLayerAttention` parameter budget (2-step transitive closure through `QuadMLP`). -/
theorem selectiveSSMParamBudget_dominates_oneLayerAttn
    {p : ℕ} [NeZero p] (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    Dominates
      (Theorems.Instances.ModArith.Master.selectiveSSMParamBudgetFamily
        (p := p) O Θ U n).toClaimSpec
      (Theorems.Instances.ModArith.Master.oneLayerAttnParamBudgetFamily
        (p := p) O Θ U n).toClaimSpec :=
  (Theorems.Instances.ModArith.Master.selectiveSSMParamBudget_dominates_quadMlp O Θ U n).trans
    (Theorems.Instances.ModArith.Master.quadMlpParamBudget_dominates_oneLayerAttn O Θ U n)

/-- **New Kernel-Checked Transitive Dominance (`ModArith`):** `GLUNet` SOTA parameter budget
dominates `SoftmaxTransformer` SOTA parameter budget (3-step transitive closure through
`SelectiveSSM` and `QuadMLP`). -/
theorem gluNetSotaParamBudget_dominates_softmaxTransformer
    {p : ℕ} [NeZero p] (hp : 2 ≤ p) (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    Dominates
      (Theorems.Instances.ModArith.ExpandedMaster.gluNetSotaParamBudgetFamily
        (p := p) O Θ U n).toClaimSpec
      (Theorems.Instances.ModArith.ExpandedMaster.softmaxTransformerSotaParamBudgetFamily
        (p := p) hp O Θ U n).toClaimSpec :=
  ((Theorems.Instances.ModArith.ExpandedMaster.gluNetSotaParamBudget_dominates_selectiveSSM
      hp O Θ U n).trans
    (Theorems.Instances.ModArith.ExpandedMaster.selectiveSSMSotaParamBudget_dominates_quadMlp
      hp O Θ U n)).trans
    (Theorems.Instances.ModArith.ExpandedMaster.quadMlpSotaParamBudget_dominates_softmaxTransformer
      hp O Θ U n)

end Instances

end OpenTheory.Theorems.Frontiers.Core
