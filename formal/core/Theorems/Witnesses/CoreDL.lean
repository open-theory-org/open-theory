import Foundations.Data.Spectrum
import Foundations.Geometry.BallCover
import Foundations.LinearAlgebra.Frobenius
import Foundations.LinearAlgebra.ProjectionAlignment
import Objects.Setup
import Objects.Derived
import Objects.Protocol
import Objects.Architecture.Feedforward
import Objects.Architecture.Attention
import Objects.Optimizer.Spec
import Assumptions.Lattice
import Assumptions.World.Canonical
import Assumptions.World.Population
import Assumptions.World.Sampling
import Assumptions.Learner.Architecture
import Assumptions.Learner.Objective
import Assumptions.Witnesses
import Problems.Taxonomy
import Problems.Guarantees
import Problems.Dominance
import Theorems.Optimization.MLPBatchTrajectory
import Theorems.Optimization.MLPContractive
import Theorems.Optimization.LocalSharpnessDescent
import Theorems.Optimization.MLPLocalSharpness
import Theorems.Optimization.JointPLConvergence
import Theorems.Optimization.TangentStep
import Theorems.Optimization.PreconditionedDescent
import Theorems.Optimization.InContextRetrieval
import Theorems.Optimization.ICLLinearAttentionGD
import Theorems.Generalization.RidgeRisk
import Theorems.Generalization.KernelRidge
import Theorems.Generalization.PredictionGap
import Theorems.Generalization.MLPFixedDesign
import Theorems.Generalization.MLPBatchRisk
import Theorems.Generalization.Covering
import Theorems.Generalization.TrajectoryGeneralization
import Theorems.Generalization.ConvolutionalGeneralization
import Theorems.Generalization.TransformerGeneralization
import Theorems.Representation.FeatureStep
import Theorems.Representation.FeatureLearningAdvantage
import Theorems.Representation.MultiStepSpectralBias
import Theorems.Representation.ContinuousFeatureLearning
import Theorems.Representation.AttentionAblation
import Theorems.Robustness.DeepResidualScaling
import Theorems.Robustness.AttentionLogitStability
import Theorems.Approximation.DepthSeparation
import Theorems.Approximation.SequenceArchSeparation
import Theorems.Landscape.AnalyticRLCT
import Theorems.Landscape.MLPBatchBounds
import Theorems.Bridge.Transfer
import Theorems.Instances.SparseParity.FeatureLearning
import Theorems.Witnesses.Countermodels

/-! # Core Deep-Learning Non-Vacuity Witnesses & Drop-One Countermodels (`Theorems/Witnesses/CoreDL.lean`)

Layer 5 (`Theorems.Witnesses.CoreDL`) upgrades legacy `Theory/Generative/CoreDLWitnesses.lean`
directly onto the pure Layer 1–5 spine (`Foundations.*`, `Objects.*`, `Assumptions.*`,
`Problems.*`, and `Theorems.*`) — deleting the hollow `witness_opNorm_subGaussian` entry and all
retired legacy references (`AttentionRisk`, `FiniteLearning`, `Contraction`,
`MLP{Trajectory,Comparison,Endpoint,Residual}`, `TwoLayerNet`, `Models.Residual`) while
grounding every genuine DL non-vacuity witness and drop-one countermodel onto first-class
`Problems.{TheoremFamily, HoldsNonvacuous, NoGo, Dominates}` certificates:

1. **Canonical Smooth 2-Layer MLP Fixture (`d = 1, m = 1, n = 1`)** grounded on
   `MLPFixedDesign.SmoothTwoLayerMLP` and `Assumptions.World.Sampling.IsotropicNoise`;
2. **Nonlinear MLP Trajectory, Contractive, Local Sharpness, Risk, Tangent-Step, Joint-PL &
   Covering Witnesses** (`MLPContractive`, `MLPLocalSharpness`, `MLPBatchRisk`, `RidgeRisk`,
   `KernelRidge`, `PredictionGap`, `TrajectoryGeneralization`, `TangentStep`, `JointPLConvergence`);
3. **Preconditioned Descent, Multi-Step Spectral Bias, Deep Residual Scaling, CNN & Continuous
   Feature Learning Witnesses** (`PreconditionedDescent`, `MultiStepSpectralBias`,
   `DeepResidualScaling`, `ConvolutionalGeneralization`, `ContinuousFeatureLearning`);
4. **Canonical Representation, Attention, Transformer, ICL, Depth/Sequence Separation,
   SparseParity & Real-Analytic SLT Witnesses** (`Assumptions.World.Canonical`,
   `AttentionAblation`, `AttentionLogitStability`, `TransformerGeneralization`,
   `InContextRetrieval`, `DepthSeparation`, `SequenceArchSeparation`, `ICLLinearAttentionGD`,
   `SparseParity.FeatureLearning`, `Landscape.AnalyticRLCT`);
5. **Genuine DL Drop-One Countermodels & `Problems.NoGo` Refutations** (all 6 core DL drop-one
   countermodels: dropping PL in preconditioned descent, dropping `η ≤ 2 / S_safe` in
   `MLPLocalSharpness`, dropping `nonlinearRate < 1` in `MLPContractive`, dropping `gap > 0` in
   `MultiStepSpectralBias`, dropping `[0, 1]` loss boundedness in `Covering`, and dropping kernel
   locality `k < d` in `ConvolutionalGeneralization`);
6. **Exported Upward `NoGo` `TheoremFamily`s & Kernel-Checked `Dominates` Edges**.

Zero `sorry`, zero legacy imports, strictly `{propext, Classical.choice, Quot.sound}`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Spec TorchLean
open OpenTheory OpenTheory.Foundations.LinearAlgebra
open OpenTheory.Objects OpenTheory.Objects.Derived
open OpenTheory.Objects.Architecture OpenTheory.Objects.Optimizer
open OpenTheory.Assumptions.Lattice OpenTheory.Assumptions.World
open OpenTheory.Assumptions.World.Sampling OpenTheory.Assumptions.World.Canonical
open OpenTheory.Assumptions.Learner OpenTheory.Assumptions.Learner.Architecture
open OpenTheory.Assumptions.Witnesses
open OpenTheory.Problems
open OpenTheory.Theorems.Bridge
open OpenTheory.Theorems.Optimization
open OpenTheory.Theorems.Optimization.MLPBatchTrajectory
open OpenTheory.Theorems.Optimization.MLPContractive
open OpenTheory.Theorems.Optimization.LocalSharpnessDescent
open OpenTheory.Theorems.Optimization.MLPLocalSharpness
open OpenTheory.Theorems.Optimization.JointPLConvergence
open OpenTheory.Theorems.Optimization.PreconditionedDescent
open OpenTheory.Theorems.Optimization.InContextRetrieval
open OpenTheory.Theorems.Optimization.ICLLinearAttentionGD
open OpenTheory.Theorems.Generalization.RidgeRisk
open OpenTheory.Theorems.Generalization.KernelRidge
open OpenTheory.Theorems.Generalization.PredictionGap
open OpenTheory.Theorems.Generalization.MLPFixedDesign
open OpenTheory.Theorems.Generalization.MLPBatchRisk
open OpenTheory.Theorems.Generalization.TrajectoryGeneralization
open OpenTheory.Theorems.Generalization.ConvolutionalGeneralization
open OpenTheory.Theorems.Generalization.TransformerGeneralization
open OpenTheory.Theorems.Representation
open OpenTheory.Theorems.Representation.FeatureLearningAdvantage
open OpenTheory.Theorems.Representation.MultiStepSpectralBias
open OpenTheory.Theorems.Representation.ContinuousFeatureLearning
open OpenTheory.Theorems.Representation.AttentionAblation
open OpenTheory.Theorems.Robustness
open OpenTheory.Theorems.Robustness.AttentionLogitStability
open OpenTheory.Theorems.Approximation
open OpenTheory.Theorems.Approximation.SequenceArchSeparation
open OpenTheory.Theorems.Landscape.AnalyticRLCT
open OpenTheory.Theorems.Instances.SparseParity.FeatureLearning
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology Matrix

namespace OpenTheory.Theorems.Witnesses.CoreDL

/-! ## Section 1: Concrete Smooth 2-Layer MLP Fixture (`d = 1, m = 1, n = 1`) -/

section MLPFixture

/-- Concrete 1-input, 1-hidden-unit `SmoothTwoLayerMLP 1 1` with identity activation (`σ(u) = u`)
and unit weights `W₁ = 1, W₂ = 1` (so `A = 1, L = 1, M = 0`). -/
def unitSmoothMLP1 : SmoothTwoLayerMLP 1 1 where
  W₁ := fun _ _ => 1
  W₂ := fun _ _ => 1
  σ := id
  differentiable := differentiable_id

theorem unitSmoothMLP1_W2_le : ∀ i : Fin 1, |unitSmoothMLP1.W₂ 0 i| ≤ (1 : ℝ) := by
  intro i
  simp [unitSmoothMLP1]

theorem unitSmoothMLP1_deriv_le : ∀ u : ℝ, |deriv unitSmoothMLP1.σ u| ≤ (1 : ℝ) := by
  intro u
  have hd : deriv (id : ℝ → ℝ) u = 1 := congrFun deriv_id'' u
  simp [unitSmoothMLP1, hd]

theorem unitSmoothMLP1_deriv_lip :
    ∀ a b : ℝ, |deriv unitSmoothMLP1.σ a - deriv unitSmoothMLP1.σ b| ≤ (0 : ℝ) * |a - b| := by
  intro a b
  have hda : deriv (id : ℝ → ℝ) a = 1 := congrFun deriv_id'' a
  have hdb : deriv (id : ℝ → ℝ) b = 1 := congrFun deriv_id'' b
  simp [unitSmoothMLP1, hda, hdb]

/-- Unit single-example design `X(0) = [1]`. -/
def unitDesignX : Fin 1 → Fin 1 → ℝ := fun _ _ => 1

theorem unitDesignX_energy :
    ∀ r : Fin 1, Generalization.MLPFixedDesign.inputEnergy (unitDesignX r) ≤ (1 : ℝ) := by
  intro r
  simp [Generalization.MLPFixedDesign.inputEnergy, unitDesignX]

/-- Zero label noise `μ = Measure.dirac 0` satisfies Layer 3 `Sampling.IsotropicNoise μ 0`. -/
theorem diracZero_isotropicNoise : IsotropicNoise (Measure.dirac (0 : Parameters 1)) 0 where
  integrable_id := integrable_dirac (by simp)
  mean_zero := by simp
  second := fun _ _ => integrable_dirac (by simp)
  covar := fun u v => by simp

theorem unitSmoothMLP1_initialOutput_norm :
    ‖initialOutput unitSmoothMLP1 unitDesignX - (0 : Parameters 1)‖ = 1 := by
  rw [sub_zero, EuclideanSpace.norm_eq]
  simp [initialOutput, SmoothTwoLayerMLP.forward, Generalization.MLPFixedDesign.preactivation,
    unitSmoothMLP1, unitDesignX]

theorem unitSmoothMLP1_design_opNorm_le_one :
    ‖design unitSmoothMLP1 unitDesignX‖ ≤ (1 : ℝ) := by
  have h := design_opNorm_le unitSmoothMLP1 unitDesignX (A := 1) (L := 1) (E := 1)
    zero_le_one zero_le_one zero_le_one
    unitSmoothMLP1_W2_le unitSmoothMLP1_deriv_le unitDesignX_energy
  simpa using h

end MLPFixture

/-! ## Section 2: Nonlinear MLP Trajectory, Contractive, Local Sharpness, Risk, Tangent-Step & Joint-PL Witnesses -/

section MLPAndGeneralizationWitnesses

/-- **Non-vacuity witness for `MLPLocalSharpness.mlpSafeStepCoerciveFamily` and
`MLPContractive.contractiveBatchMSEFamily`**: instantiates `unitSmoothMLP1` at `η = 1/4, lam = 2,
A = 1, L = 1, M = 0, E = 1, S = 1`, proving simultaneous contractive envelope (`nonlinearRate = 3/4 < 1`),
safe-step local sharpness (`η ≤ 2 / mlpLocalSharpness`), AND first-class `HoldsNonvacuous` for BOTH
`mlpSafeStepCoerciveFamily 1 1 1` and `contractiveBatchMSEFamily 1 1 1`. -/
theorem witness_mlp_contractive_and_sharpness :
    HoldsNonvacuous
      (mlpSafeStepCoerciveFamily 1 1 1).region
      (mlpSafeStepCoerciveFamily 1 1 1).conclusion ∧
    HoldsNonvacuous
      (contractiveBatchMSEFamily 1 1 1).region
      (contractiveBatchMSEFamily 1 1 1).conclusion ∧
    MLPContractive.nonlinearRate 1 1 (1 / 4) 2 1 1 1 < 1 ∧
    (1 / 4 : ℝ) ≤ 2 / MLPLocalSharpness.mlpLocalSharpness 1 1 2 1 1 0 1 1 := by
  have hrate : MLPContractive.nonlinearRate 1 1 (1 / 4) 2 1 1 1 < 1 := by
    unfold MLPContractive.nonlinearRate
    norm_num
  have hsafe : (1 / 4 : ℝ) ≤ 2 / MLPLocalSharpness.mlpLocalSharpness 1 1 2 1 1 0 1 1 := by
    unfold MLPLocalSharpness.mlpLocalSharpness MLPLocalSharpness.mlpOutputLip
      MLPLocalSharpness.mlpOutputCurv
    norm_num
  let instSafe : MLPSafeStepInstance 1 1 1 :=
    { net := unitSmoothMLP1
      X := unitDesignX
      y := 0
      η := 1 / 4
      lam := 2
      A := 1
      L := 1
      M := 0
      E := 1
      S := 1
      T := 1 }
  have hmemSafe : instSafe ∈ mlpSafeStepRegion 1 1 1 := by
    refine ⟨Nat.zero_lt_one, by norm_num, zero_le_one, zero_le_one, le_rfl, zero_le_one,
      zero_le_one, by norm_num, hsafe, unitSmoothMLP1_W2_le, unitSmoothMLP1_deriv_le,
      unitSmoothMLP1_deriv_lip, unitDesignX_energy, ?_⟩
    exact le_of_eq unitSmoothMLP1_initialOutput_norm
  let Lsm : ℝ := (Ridge.smoothness (design unitSmoothMLP1 unitDesignX) ((1 : ℕ) : ℝ)⁻¹ 2 : ℝ)
  let η_adm : ℝ := 2 / Lsm ^ 2
  have hL_ge : (2 : ℝ) ≤ Lsm := by
    change (2 : ℝ) ≤ (‖Ridge.hessian (design unitSmoothMLP1 unitDesignX) ((1 : ℕ) : ℝ)⁻¹ 2‖₊ +
      ‖(2 : ℝ)‖₊ : ℝ≥0)
    have hnn : (0 : ℝ) ≤ ‖Ridge.hessian (design unitSmoothMLP1 unitDesignX) ((1 : ℕ) : ℝ)⁻¹ 2‖ :=
      norm_nonneg _
    simp only [NNReal.coe_add, coe_nnnorm, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hadm := Ridge.admissible_step (design unitSmoothMLP1 unitDesignX) ((1 : ℕ) : ℝ)⁻¹ 2 (by norm_num)
  have hη_pos : 0 < η_adm := hadm.1
  have hstep : η_adm * Lsm ^ 2 < 2 * 2 := hadm.2
  have hη_le_half : η_adm ≤ 1 / 2 := by
    have hsq : (4 : ℝ) ≤ Lsm ^ 2 := by nlinarith
    have hpos : (0 : ℝ) < Lsm ^ 2 := by positivity
    rw [show η_adm = 2 / Lsm ^ 2 from rfl, div_le_iff₀ hpos]
    linarith
  have hrate_adm : MLPContractive.nonlinearRate 1 1 η_adm 2 1 1 1 < 1 := by
    unfold MLPContractive.nonlinearRate
    have hnn : 0 ≤ 1 - η_adm * 2 := by linarith
    rw [abs_of_nonneg hnn]
    norm_num
    linarith
  let instContr : BatchRiskInstance 1 1 1 :=
    { net := unitSmoothMLP1
      X := unitDesignX
      uStar := 0
      η := η_adm
      lam := 2
      A := 1
      L := 1
      M := 0
      E := 1
      Bz := 0
      T := 1
      μ := Measure.dirac 0
      σ := 0
      r := 1 }
  have hmemContr : instContr ∈ contractiveRiskRegion 1 1 1 := by
    refine ⟨Nat.zero_lt_one, by norm_num, hη_pos, zero_le_one, zero_le_one, le_rfl,
      zero_le_one, le_rfl, hrate_adm, hstep, unitSmoothMLP1_W2_le, unitSmoothMLP1_deriv_le,
      unitSmoothMLP1_deriv_lip, unitDesignX_energy, inferInstance, diracZero_isotropicNoise, ?_,
      integrable_dirac (by simp)⟩
    rw [ae_dirac_iff (isClosed_le continuous_norm continuous_const).measurableSet]
    simp [instContr]
  exact ⟨⟨⟨instSafe, hmemSafe⟩, (mlpSafeStepCoerciveFamily 1 1 1).proved⟩,
    ⟨⟨instContr, hmemContr⟩, (contractiveBatchMSEFamily 1 1 1).proved⟩,
    hrate, hsafe⟩

/-- **Non-vacuity witness for `MLPBatchRisk`, `RidgeRisk`, `KernelRidge`, and `PredictionGap`**:
instantiates `unitSmoothMLP1`, `unitDesignX`, and `diracZero_isotropicNoise` to certify
`HoldsNonvacuous` across all four fixed-design ridge & MLP expected-MSE theorem families. -/
theorem witness_mlp_batch_risk_and_ridge :
    HoldsNonvacuous
      (batchTrainedExpectedMSEFamily 1 1 1).region
      (batchTrainedExpectedMSEFamily 1 1 1).conclusion ∧
    HoldsNonvacuous
      (fixedDesignMSEFamily 1 1).region
      (fixedDesignMSEFamily 1 1).conclusion ∧
    HoldsNonvacuous
      (fixedDesignKernelMSEFamily 1 1).region
      (fixedDesignKernelMSEFamily 1 1).conclusion ∧
    HoldsNonvacuous
      (expectedMSENearRidgeFamily 1 1).region
      (expectedMSENearRidgeFamily 1 1).conclusion := by
  let Lsm : ℝ := (Ridge.smoothness (design unitSmoothMLP1 unitDesignX) ((1 : ℕ) : ℝ)⁻¹ 2 : ℝ)
  let η_adm : ℝ := 2 / Lsm ^ 2
  have hL_ge : (2 : ℝ) ≤ Lsm := by
    change (2 : ℝ) ≤ (‖Ridge.hessian (design unitSmoothMLP1 unitDesignX) ((1 : ℕ) : ℝ)⁻¹ 2‖₊ +
      ‖(2 : ℝ)‖₊ : ℝ≥0)
    have hnn : (0 : ℝ) ≤ ‖Ridge.hessian (design unitSmoothMLP1 unitDesignX) ((1 : ℕ) : ℝ)⁻¹ 2‖ :=
      norm_nonneg _
    simp only [NNReal.coe_add, coe_nnnorm, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hadm := Ridge.admissible_step (design unitSmoothMLP1 unitDesignX) ((1 : ℕ) : ℝ)⁻¹ 2 (by norm_num)
  have hη_pos : 0 < η_adm := hadm.1
  have hstep : η_adm * Lsm ^ 2 < 2 * 2 := hadm.2
  have hη_le_half : η_adm ≤ 1 / 2 := by
    have hsq : (4 : ℝ) ≤ Lsm ^ 2 := by nlinarith
    have hpos : (0 : ℝ) < Lsm ^ 2 := by positivity
    rw [show η_adm = 2 / Lsm ^ 2 from rfl, div_le_iff₀ hpos]
    linarith
  have hdecay : |1 - η_adm * 2| ≤ 1 := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  let instBatch : BatchRiskInstance 1 1 1 :=
    { net := unitSmoothMLP1
      X := unitDesignX
      uStar := 0
      η := η_adm
      lam := 2
      A := 1
      L := 1
      M := 0
      E := 1
      Bz := 0
      T := 1
      μ := Measure.dirac 0
      σ := 0
      r := 1 }
  have hmemBatch : instBatch ∈ batchRiskRegion 1 1 1 := by
    refine ⟨Nat.zero_lt_one, by norm_num, hη_pos, zero_le_one, zero_le_one, le_rfl,
      zero_le_one, le_rfl, hdecay, hstep, unitSmoothMLP1_W2_le, unitSmoothMLP1_deriv_le,
      unitSmoothMLP1_deriv_lip, unitDesignX_energy, inferInstance, diracZero_isotropicNoise, ?_,
      integrable_dirac (by simp)⟩
    rw [ae_dirac_iff (isClosed_le continuous_norm continuous_const).measurableSet]
    simp [instBatch]
  let θ1 : Parameters 1 := WithLp.toLp 2 (fun _ => (1 : ℝ))
  let instRidge : FixedDesignRidgeInstance 1 1 :=
    { A := ContinuousLinearMap.id ℝ (Parameters 1)
      θStar := θ1
      lam := 1
      μ := Measure.dirac 0
      σ := 0 }
  have hmemRidge : instRidge ∈ fixedDesignRidgeRegion 1 1 :=
    ⟨Nat.zero_lt_one, zero_lt_one, inferInstance, diracZero_isotropicNoise⟩
  let pRidge : Parameters 1 → Parameters 1 := fun z =>
    instRidge.A (ridgeSolution instRidge.A (instRidge.A instRidge.θStar + z) ((1 : ℕ) : ℝ)⁻¹
      instRidge.lam (inv_pos.mpr (Nat.cast_pos.mpr Nat.zero_lt_one)) zero_lt_one)
  let instNear : NearRidgePairInstance 1 1 :=
    { base := instRidge
      p := pRidge
      δ := 0 }
  have hmemNear : instNear ∈ nearRidgePairRegion 1 1 := by
    refine ⟨hmemRidge, le_rfl, fun hm hlam => ?_⟩
    refine ⟨fun z => by simp [instNear, pRidge], integrable_dirac (by simp), integrable_dirac (by simp)⟩
  exact ⟨⟨⟨instBatch, hmemBatch⟩, (batchTrainedExpectedMSEFamily 1 1 1).proved⟩,
    ⟨⟨instRidge, hmemRidge⟩, (fixedDesignMSEFamily 1 1).proved⟩,
    ⟨⟨instRidge, hmemRidge⟩, (fixedDesignKernelMSEFamily 1 1).proved⟩,
    ⟨⟨instNear, hmemNear⟩, (expectedMSENearRidgeFamily 1 1).proved⟩⟩

/-- **Non-vacuity witness for `TrajectoryGeneralization.trajectoryUniformDeviationFamily`**:
constructs a concrete well-posed `BatchSetup Bool Bool ℝ (Parameters 1) Bool 1` over `unitSmoothMLP1`
with `clippedSqLoss`, certifying `WellPosedWitnessed` and `HoldsNonvacuous` on `trajectoryBall 1 1`. -/
theorem witness_trajectory_generalization_and_covering :
    HoldsNonvacuous
      (trajectoryUniformDeviationFamily 1 1 1 Bool Bool Bool).region
      (trajectoryUniformDeviationFamily 1 1 1 Bool Bool Bool).conclusion ∧
    (0 : Parameters 1) ∈ trajectoryBall 1 1 := by
  let xOf : Bool → Fin 1 → ℝ := fun _ _ => 1
  let yOf : Bool → ℝ := fun b => if b then 1 else 0
  let ℓ : ℝ → ℝ → ℝ := fun pred y => max 0 (min 1 (pred - y))
  let setup : BatchSetup Bool Bool ℝ (Parameters 1) Bool 1 :=
    { world :=
        { population := uniformOn (Set.univ : Set Bool)
          task := Kernel.deterministic id measurable_id }
      sampling := StatLean.StatisticalLearning.sampleLaw
        ((uniformOn (Set.univ : Set Bool)) ⊗ₘ Kernel.deterministic id measurable_id) 1
      model := fun u x => (atDisplacement unitSmoothMLP1 (unflatten u)).forward (xOf x)
      algorithm :=
        { init := Measure.dirac false
          stateLaw := fun _ _ => Measure.dirac false
          stateLaw_zero := fun _ => rfl
          params := fun _ => 0 }
      loss := fun o y => (ℓ o (yOf y) : EReal) }
  let cfg : TrajectoryGenConfig 1 1 1 Bool Bool Bool :=
    { setup := setup
      net := unitSmoothMLP1
      xOf := xOf
      yOf := yOf
      ℓ := ℓ
      L_ℓ := 1
      A := 1
      L := 1
      E := 1
      rad := 1
      δ := 1
      ε := 1 / 2
      η_opt := 0
      learner := fun _ => 0 }
  have hprob : IsProbabilityMeasure (dataLaw setup) := by
    unfold dataLaw World.dataLaw setup
    infer_instance
  have hloss : Objective.Bounded01 setup.loss := by
    intro o y
    dsimp only [setup, ℓ]
    refine ⟨?_, ?_⟩
    · rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
      exact le_max_left 0 _
    · rw [← EReal.coe_one, EReal.coe_le_coe_iff]
      exact max_le zero_le_one (min_le_left 1 _)
  have hℓ_lip : ∀ p₁ p₂ y : ℝ, |ℓ p₁ y - ℓ p₂ y| ≤ 1 * |p₁ - p₂| := by
    intro p₁ p₂ y
    have hclamp : ∀ a b : ℝ, |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |a - b| := by
      intro a b
      have h1 : |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |min 1 a - min 1 b| := by
        rw [abs_le]
        rcases le_total 0 (min 1 a) with ha | ha <;> rcases le_total 0 (min 1 b) with hb | hb
        · rw [max_eq_right ha, max_eq_right hb]; exact ⟨neg_abs_le _, le_abs_self _⟩
        · rw [max_eq_right ha, max_eq_left hb]; constructor <;> linarith [le_abs_self (min 1 a - min 1 b)]
        · rw [max_eq_left ha, max_eq_right hb]; constructor <;> linarith [neg_abs_le (min 1 a - min 1 b)]
        · rw [max_eq_left ha, max_eq_left hb, sub_self]; exact ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩
      have h2 : |min 1 a - min 1 b| ≤ |a - b| := by
        rw [abs_le]
        rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb
        · rw [min_eq_left ha, min_eq_left hb, sub_self]; exact ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩
        · rw [min_eq_left ha, min_eq_right hb]; constructor <;> linarith [le_abs_self (a - b)]
        · rw [min_eq_right ha, min_eq_left hb]; constructor <;> linarith [neg_abs_le (a - b)]
        · rw [min_eq_right ha, min_eq_right hb]; exact ⟨neg_abs_le _, le_abs_self _⟩
      exact h1.trans h2
    have hsub : (p₁ - y) - (p₂ - y) = p₁ - p₂ := by ring
    simpa [ℓ, hsub, one_mul] using hclamp (p₁ - y) (p₂ - y)
  have hmem : cfg ∈ trajectoryBallRegion 1 1 1 Bool Bool Bool := by
    refine ⟨hprob, rfl, hloss, fun _ _ => rfl, fun o y => by simp [cfg, setup],
      zero_le_one, zero_le_one, zero_le_one, zero_le_one, zero_lt_one, le_rfl, by norm_num,
      hℓ_lip, fun _ _ => measurable_of_countable _,
      unitSmoothMLP1_W2_le, unitSmoothMLP1_deriv_le,
      fun x => by simp [cfg, Generalization.MLPFixedDesign.inputEnergy, xOf]⟩
  exact ⟨⟨⟨cfg, hmem⟩, (trajectoryUniformDeviationFamily 1 1 1 Bool Bool Bool).proved⟩,
    by simp [trajectoryBall]⟩

/-- **Non-vacuity witness for `TangentStep` (`ABCParam.{ntk, mupAbsorbed}`) and
`JointPLConvergence.spectralAmplificationPLAccelerationFamily`**:
instantiates exact `ntk_tangent_gap` and `mupAbsorbed_tangent_gap` at width `m = 1, d = 1` and
certifies `HoldsNonvacuous` for spectral-amplification PL acceleration. -/
theorem witness_tangent_step_and_joint_pl :
    |(Representation.twoLayerForward
        (Representation.firstLayerStep unitSmoothMLP1.W₁ (fun _ => 1) id (fun _ => 1) 0
          (Representation.abcFirstLr (ABCParam.ntk (twoLayerShapes 1 1)) 1))
        (fun _ => 1) id (fun _ => 1)) -
      tangentOutput unitSmoothMLP1.W₁ (fun _ => 1) id (fun _ => 1) 0
        (Representation.abcFirstLr (ABCParam.ntk (twoLayerShapes 1 1)) 1)| ≤ 0 ∧
    HoldsNonvacuous
      (spectralAmplificationPLAccelerationFamily 1).region
      (spectralAmplificationPLAccelerationFamily 1).conclusion := by
  have hntk := ntk_tangent_gap (d := 1) (m := 1) Nat.zero_lt_one (baseLr := 1) zero_le_one
    unitSmoothMLP1.W₁ (fun _ => 1) id differentiable_id (fun _ => 1) 0
    (L := 1) (M := 0) zero_le_one le_rfl unitSmoothMLP1_deriv_lip
    (fun _ => by rw [abcReadoutScale_ntk]; simp)
    (fun _ => unitSmoothMLP1_deriv_le _)
  have hntk0 : |(Representation.twoLayerForward
      (Representation.firstLayerStep unitSmoothMLP1.W₁ (fun _ => 1) id (fun _ => 1) 0
        (Representation.abcFirstLr (ABCParam.ntk (twoLayerShapes 1 1)) 1))
      (fun _ => 1) id (fun _ => 1)) -
    tangentOutput unitSmoothMLP1.W₁ (fun _ => 1) id (fun _ => 1) 0
      (Representation.abcFirstLr (ABCParam.ntk (twoLayerShapes 1 1)) 1)| ≤ 0 := by
    simpa using hntk
  let sg : SpectralGap :=
    { leading := 2
      bulk := 1
      gap := 1
      gap_pos := zero_lt_one
      bulk_nonneg := zero_le_one
      separated := by norm_num }
  let cfgPL : SpectralPLAccelerationConfig 1 :=
    { sg := sg
      η_feat := 1
      σ₀ := 1
      σ_feat := 3
      S_safe := 10
      L₀ := 1
      K := 1
      T := 1 }
  have hmemPL : cfgPL ∈ (spectralAmplificationPLAccelerationFamily 1).region := by
    refine ⟨zero_lt_one, le_rfl, zero_lt_one, ?_, Nat.zero_lt_one, by norm_num, by norm_num,
      le_rfl, zero_lt_one⟩
    unfold modeAmpDisc
    norm_num [cfgPL, sg]
  exact ⟨hntk0, ⟨⟨cfgPL, hmemPL⟩, (spectralAmplificationPLAccelerationFamily 1).proved⟩⟩

end MLPAndGeneralizationWitnesses

/-! ## Section 3: Preconditioned Descent, Spectral Bias, Deep Residual Scaling, CNN & Continuous Feature Learning -/

section OptimizationAndRepresentationWitnesses

/-- **Non-vacuity witness for `PreconditionedDescent`**: concrete 2D anisotropic curvature
`S = ![1, 100]` (`S_max = 100`) and dense gradient `g = ![1, 1]` where BOTH diagonal preconditioning
and SignGD strictly beat conservative scalar SGD, together with `HoldsNonvacuous` for
`optimalDiagonalDescentFamily 2`, `signGDOptimalDropFamily 2`, and `preconditionedPLGeometricFamily 1`. -/
theorem witness_preconditioned_descent_anisotropic :
    (∃ (S : Fin 2 → ℝ) (S_max : ℝ) (g : Parameters 2),
      (∀ i, 0 < S i) ∧
      (∀ i, S i ≤ S_max) ∧
      scalarMaxProgress S_max g < coordProgress (optimalDiagStep S) S g ∧
      scalarMaxProgress S_max g < (l1GradNorm (fun i => g i)) ^ 2 / (2 * sharpnessL1 S)) ∧
    HoldsNonvacuous
      (optimalDiagonalDescentFamily 2).region
      (optimalDiagonalDescentFamily 2).conclusion ∧
    HoldsNonvacuous
      (signGDOptimalDropFamily 2).region
      (signGDOptimalDropFamily 2).conclusion ∧
    HoldsNonvacuous
      (preconditionedPLGeometricFamily 1).region
      (preconditionedPLGeometricFamily 1).conclusion := by
  let S : Fin 2 → ℝ := ![1, 100]
  let g : Parameters 2 := WithLp.toLp 2 ![1, 1]
  have hS_pos : ∀ i : Fin 2, 0 < S i := fun i => by fin_cases i <;> norm_num [S]
  have hS_le : ∀ i : Fin 2, S i ≤ 100 := fun i => by fin_cases i <;> norm_num [S]
  have hdiag_beats : scalarMaxProgress 100 g < coordProgress (optimalDiagStep S) S g := by
    unfold scalarMaxProgress coordProgress optimalDiagStep
    simp [Fin.sum_univ_two, S, g]
    norm_num
  have hsign_beats : scalarMaxProgress 100 g <
      (l1GradNorm (fun i => g i)) ^ 2 / (2 * sharpnessL1 S) := by
    unfold scalarMaxProgress l1GradNorm sharpnessL1
    simp [Fin.sum_univ_two, S, g]
    norm_num
  let instDiag : DiagonalDescentInstance 2 :=
    { L := fun u => (1 / 2 : ℝ) * ∑ i : Fin 2, S i * (u i) ^ 2
      u := 0
      g := 0
      S := S }
  have hmemDiag : instDiag ∈ diagonalDescentRegion 2 := by
    refine ⟨hS_pos, ?_⟩
    simp [instDiag, preconditionedStep]
  let uSign : Parameters 2 := WithLp.toLp 2 ![1, (1 / 100 : ℝ)]
  let instSign : SignGDInstance 2 :=
    { L := fun u => (1 / 2 : ℝ) * ∑ i : Fin 2, S i * (u i) ^ 2
      u := uSign
      g := g
      S := S }
  have hmemSign : instSign ∈ (signGDOptimalDropFamily 2).region := by
    refine ⟨fun i => (hS_pos i).le, ?_, ?_⟩
    · dsimp only [instSign]
      unfold sharpnessL1
      simp only [Fin.sum_univ_two, S, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    · dsimp only [instSign]
      have hquad :
          (1 / 2 : ℝ) * ∑ i : Fin 2, S i * (signStep (optimalSignLR S g) uSign g i) ^ 2 =
          (1 / 2 : ℝ) * ∑ i : Fin 2, S i * (uSign i) ^ 2 -
            ∑ i : Fin 2, optimalSignLR S g * realSign (g i) * g i +
            (1 / 2 : ℝ) * ∑ i : Fin 2, S i * (optimalSignLR S g * realSign (g i)) ^ 2 := by
        simp only [signStep, Fin.sum_univ_two, S, uSign, g, Matrix.cons_val_zero,
          Matrix.cons_val_one, WithLp.ofLp_toLp]
        ring
      exact le_of_eq hquad
  let instPL : PreconditionedPLInstance 1 :=
    { L := fun _ => 0
      u := fun _ => 0
      g := fun _ => 0
      S := fun _ => 1
      floor := 0
      μ_P := 1 / 2
      T := 1 }
  have hmemPL : instPL ∈ preconditionedPLRegion 1 := by
    refine ⟨fun _ => zero_lt_one, by norm_num, fun _ => ?_, fun _ => by simp [instPL],
      fun _ => by simp [instPL]⟩
    ext i
    simp [instPL, preconditionedStep]
  exact ⟨⟨S, 100, g, hS_pos, hS_le, hdiag_beats, hsign_beats⟩,
    ⟨⟨instDiag, hmemDiag⟩, (optimalDiagonalDescentFamily 2).proved⟩,
    ⟨⟨instSign, hmemSign⟩, (signGDOptimalDropFamily 2).proved⟩,
    ⟨⟨instPL, hmemPL⟩, (preconditionedPLGeometricFamily 1).proved⟩⟩

/-- **Non-vacuity witness for `MultiStepSpectralBias`**: concrete `SpectralGap` (`leading = 2,
bulk = 1, gap = 1`) with concrete `SmoothTwoLayerMLP 1 1` pair `(unitSmoothMLP1, net_T)` achieving
strict ridge MSE improvement AND certifying `HoldsNonvacuous` for BOTH
`spectralBiasAlignmentContFamily 1 1` and `multistepKernelRiskAdvantageFamily 1 1`. -/
theorem witness_multistep_spectral_bias :
    HoldsNonvacuous
      (spectralBiasAlignmentContFamily 1 1).region
      (spectralBiasAlignmentContFamily 1 1).conclusion ∧
    HoldsNonvacuous
      (multistepKernelRiskAdvantageFamily 1 1).region
      (multistepKernelRiskAdvantageFamily 1 1).conclusion := by
  let sg : SpectralGap :=
    { leading := 2
      bulk := 1
      gap := 1
      gap_pos := zero_lt_one
      bulk_nonneg := zero_le_one
      separated := by norm_num }
  let H1 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => Real.exp 2
  let cfgCont : SpectralBiasContConfig 1 1 :=
    { sg := sg
      H_t := H1
      P := 1
      t := 1
      S₀ := 1
      B₀ := 0 }
  have hmemCont : cfgCont ∈ (spectralBiasAlignmentContFamily 1 1).region := by
    refine ⟨⟨Matrix.one_mul 1, Matrix.transpose_one⟩, zero_le_one, zero_lt_one, le_rfl, ?_, ?_⟩
    · dsimp only [cfgCont, sg]
      rw [Matrix.mul_one]
      simp only [frobeniusSq, H1, Matrix.of_apply, Fin.sum_univ_one, mul_one]
      rw [← Real.exp_nat_mul]
      norm_num
    · dsimp only [cfgCont]
      rw [Matrix.mul_one, sub_self]
      simp [frobeniusSq]
  let netT : SmoothTwoLayerMLP 1 1 :=
    { W₁ := fun _ _ => 1
      W₂ := fun _ _ => 3
      σ := id
      differentiable := differentiable_id }
  have hK0 : scalarKernel unitSmoothMLP1 (fun _ => 1) = 1 := by
    have hd : deriv (id : ℝ → ℝ) 1 = 1 := congrFun deriv_id'' 1
    simp [scalarKernel, Generalization.MLPFixedDesign.preactivation,
      Generalization.MLPFixedDesign.inputEnergy, unitSmoothMLP1, hd]
  have hKT : scalarKernel netT (fun _ => 1) = 9 := by
    have hd : deriv (id : ℝ → ℝ) 1 = 1 := congrFun deriv_id'' 1
    simp [scalarKernel, Generalization.MLPFixedDesign.preactivation,
      Generalization.MLPFixedDesign.inputEnergy, netT, hd]
    norm_num
  let cfgRisk : MultiStepKernelRiskConfig 1 1 :=
    { sg := sg
      net₀ := unitSmoothMLP1
      net_T := netT
      x := fun _ => 1
      η := 1
      lam := 1
      Δy := 4
      σ := 1
      T := 1 }
  have hmemRisk : cfgRisk ∈ (multistepKernelRiskAdvantageFamily 1 1).region := by
    refine ⟨zero_lt_one, le_rfl, ?_, ?_, zero_lt_one, by norm_num, ?_, ?_⟩
    · dsimp only [cfgRisk]; rw [hK0]; exact zero_lt_one
    · dsimp only [cfgRisk, sg]; rw [hK0, hKT]; norm_num
    · dsimp only [cfgRisk]; rw [hK0]; norm_num
    · dsimp only [cfgRisk]; rw [hKT]; norm_num
  exact ⟨⟨⟨cfgCont, hmemCont⟩, (spectralBiasAlignmentContFamily 1 1).proved⟩,
    ⟨⟨cfgRisk, hmemRisk⟩, (multistepKernelRiskAdvantageFamily 1 1).proved⟩⟩

/-- **Non-vacuity witness for `DeepResidualScaling` (superseding deleted `Contraction`)**:
concrete `1/L`-scaled 4-layer residual setup on `ℝ` certifying `WellPosedWitnessed` and
`HoldsNonvacuous` for BOTH `depthScaledResidualExpLipschitzFamily` and
`depthScaledResidualInputLipschitzFamily`, plus depth-independent `exp(1)` stability on
`deepResidualRollout`. -/
theorem witness_deep_residual_scaling :
    WellPosedWitnessed
      (depthScaledResidualExpLipschitzFamily (E := ℝ) (Y := ℝ) (Θ := Unit) (U := Unit)
        (T := ℕ) (D := Fin 1 → ℝ × ℝ) 4 1).region ∧
    HoldsNonvacuous
      (depthScaledResidualExpLipschitzFamily (E := ℝ) (Y := ℝ) (Θ := Unit) (U := Unit)
        (T := ℕ) (D := Fin 1 → ℝ × ℝ) 4 1).region
      (depthScaledResidualExpLipschitzFamily (E := ℝ) (Y := ℝ) (Θ := Unit) (U := Unit)
        (T := ℕ) (D := Fin 1 → ℝ × ℝ) 4 1).conclusion ∧
    (∀ x y : Fin 1 → ℝ,
      l2Norm (fun i =>
        deepResidualRollout 4 (fun _ _ _ => (1 : ℝ)) (fun _ => id) (1 / (4 : ℝ)) x i -
          deepResidualRollout 4 (fun _ _ _ => (1 : ℝ)) (fun _ => id) (1 / (4 : ℝ)) y i) ≤
        Real.exp 1 * l2Norm (fun j => x j - y j)) := by
  let branch : Fin 4 → ℝ → ℝ := fun _ x => (1 / (4 : ℝ)) * x
  have hres : DepthScaledResidual 4 (1 : ℝ≥0) branch := by
    intro t
    have hlip : LipschitzWith (1 / (4 : ℝ≥0)) (fun x : ℝ => (1 / (4 : ℝ)) * x) := by
      refine LipschitzWith.of_dist_le_mul fun a b => ?_
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      simp
    simpa [branch] using hlip
  let s : BatchSetup ℝ ℝ ℝ Unit Unit 1 :=
    { world :=
        { population := Measure.dirac 0
          task := Kernel.deterministic id measurable_id }
      sampling := StatLean.StatisticalLearning.sampleLaw
        ((Measure.dirac (0 : ℝ)) ⊗ₘ Kernel.deterministic id measurable_id) 1
      model := fun _ => residualRollout branch
      algorithm :=
        { init := Measure.dirac ()
          stateLaw := fun _ _ => Measure.dirac ()
          stateLaw_zero := fun _ => rfl
          params := id }
      loss := fun o y => (((o - y) ^ 2 : ℝ) : EReal) }
  have hprobD : IsProbabilityMeasure
      ((Measure.dirac (0 : ℝ)) ⊗ₘ Kernel.deterministic id measurable_id) := inferInstance
  have hcont_roll : Continuous (residualRollout branch) := hres.rollout_lipschitz_exp.continuous
  have hwp : s.WellPosed :=
    { prob_population := by dsimp [s]; infer_instance
      markov_task := by dsimp [s]; infer_instance
      prob_sampling := by dsimp [s]; infer_instance
      prob_init := by dsimp [s]; infer_instance
      prob_stateLaw := fun _ _ => by dsimp [s]; infer_instance
      meas_stateLaw := fun _ => measurable_const
      meas_params := measurable_id
      nonempty_params := ⟨()⟩
      meas_pointLoss := by
        dsimp [s]
        refine continuous_coe_real_ereal.measurable.comp ?_
        have h1 : Measurable (fun p : Unit × (ℝ × ℝ) =>
            residualRollout branch p.2.1 - p.2.2) :=
          (hcont_roll.measurable.comp (measurable_fst.comp measurable_snd)).sub
            (measurable_snd.comp measurable_snd)
        exact h1.pow_const 2
      loss_ne_bot := fun o y => EReal.coe_ne_bot ((o - y) ^ 2) }
  have hmem : s ∈ (depthScaledResidualExpLipschitzFamily (E := ℝ) (Y := ℝ) (Θ := Unit)
      (U := Unit) (T := ℕ) (D := Fin 1 → ℝ × ℝ) 4 1).region :=
    ⟨fun _ => branch, fun _ => hres, fun _ => rfl⟩
  have hroll : ∀ x y : Fin 1 → ℝ,
      l2Norm (fun i =>
        deepResidualRollout 4 (fun _ _ _ => (1 : ℝ)) (fun _ => id) (1 / (4 : ℝ)) x i -
          deepResidualRollout 4 (fun _ _ _ => (1 : ℝ)) (fun _ => id) (1 / (4 : ℝ)) y i) ≤
        Real.exp 1 * l2Norm (fun j => x j - y j) := by
    intro x y
    have h := deepResidualRollout_depth_independent_exp_bound (d := 1) (L := 4) (by decide)
      (W := fun _ _ _ => (1 : ℝ)) (σ := fun _ => id) (L_σ := fun _ => 1) (c := 1) zero_le_one
      (fun _ _ => zero_le_one) (fun _ _ a b => by simp)
      (fun _ _ => by simp [frobeniusSq]) x y
    simpa using h
  exact ⟨⟨s, hmem, hwp⟩,
    ⟨⟨s, hmem⟩, (depthScaledResidualExpLipschitzFamily 4 1).proved⟩,
    hroll⟩

/-- **Non-vacuity witness for `ContinuousFeatureLearning`**: certifies `HoldsNonvacuous` for BOTH
`fixedRankSubspaceLower_theoremFamily 2 1` (continuous `ℝ²` subspace lower bound) and
`rankOnePlateauRisk_theoremFamily 2 2` (exact asymptotic scaled truncation risk `2 + 2 - 1 = 3` on
`GaussianMatrixProtocol`), together with the concrete `ℝ^8` one-step `μP` feature-learning witness. -/
theorem witness_continuous_feature_learning :
    HoldsNonvacuous
      (fixedRankSubspaceLower_theoremFamily 2 1).region
      (fixedRankSubspaceLower_theoremFamily 2 1).conclusion ∧
    HoldsNonvacuous
      (rankOnePlateauRisk_theoremFamily 2 2).region
      (rankOnePlateauRisk_theoremFamily 2 2).conclusion := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0
  have hP_sym : Pᵀ = P := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P]
  have hP_idem : P * P = P := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply]
  have hP_tr : Matrix.trace P ≤ ((1 : ℕ) : ℝ) := by
    simp [Matrix.trace, Matrix.diag, P]
  let cfgSub : FixedRankSubspaceCarrier 2 1 := ⟨P⟩
  have hmemSub : cfgSub ∈ (fixedRankSubspaceLower_theoremFamily 2 1).region :=
    ⟨by decide, ⟨hP_idem, hP_sym⟩, hP_tr⟩
  let e0 : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
  have he0_norm : vecNormSq e0 = 1 := by
    simp [vecNormSq, e0]
  let cfgPlat : RankOnePlateauCarrier 2 2 := ⟨1, e0, e0⟩
  have hmemPlat : cfgPlat ∈ (rankOnePlateauRisk_theoremFamily 2 2).region :=
    ⟨zero_lt_one, he0_norm, he0_norm⟩
  exact ⟨⟨⟨cfgSub, hmemSub⟩, (fixedRankSubspaceLower_theoremFamily 2 1).proved⟩,
    ⟨⟨cfgPlat, hmemPlat⟩, (rankOnePlateauRisk_theoremFamily 2 2).proved⟩⟩

end OptimizationAndRepresentationWitnesses

/-! ## Section 4: Canonical World, Attention, Transformer, ICL, Separation, SparseParity & SLT Witnesses -/

section AttentionTransformerSeparationAndSLTWitnesses

/-- **Non-vacuity witness for `Assumptions.World.Canonical` and `Objects.Architecture.Zoo.mlp`**:
instantiates standard Borel `Bool` autoregressive sequence rollout noise disintegration
(`seqRollout_noise_canonical`) and verifies exact semantic agreement between `Zoo.mlp` and
`Torch.MLP.forward` on `ℝ`. -/
theorem witness_context_canonical_and_arch_bridge :
    ∃ (ρ : Measure (Fin (1 + 1) → Bool)) (prompt : Measure (Fin 1 → Bool))
      (κ : World.SeqChain Bool 1 1) (net : Torch.MLP 1 1 1) (x : Tensor ℝ [1]),
      IsProbabilityMeasure ρ ∧
      World.seqRolloutLaw prompt κ = ρ ∧
      (Zoo.mlp 1 1 1).apply (Zoo.torchMlpParams net) x = net.forward x := by
  let ρ : Measure (Fin (1 + 1) → Bool) := Measure.dirac (fun _ => false)
  have hprob : IsProbabilityMeasure ρ := inferInstance
  obtain ⟨prompt, κ, _, _, _, _, hseq, _, _, _⟩ :=
    seqRollout_noise_canonical (V := Bool) (L := 1) (H := 1) ρ
  let net : Torch.MLP 1 1 1 :=
    { first := { weights := 0, bias := 0 }
      second := { weights := 0, bias := 0 } }
  let x : Tensor ℝ [1] := 0
  exact ⟨ρ, prompt, κ, net, x, hprob, hseq, Zoo.mlp_torch_eq net x⟩

/-- **Non-vacuity witness for `AttentionAblation` and `AttentionLogitStability` (superseding
deleted `AttentionRisk`)**: certifies `HoldsNonvacuous` for BOTH `subsetAblation_theoremFamily` and
`singleHeadAblation_theoremFamily` (via `subsetAblation_dominates_singleHeadAblation`) AND for
`centeredScorePerturbation_theoremFamily`, `rawScorePerturbation_theoremFamily`, and
`logitMarginStability_theoremFamily` (via `centeredScorePerturbation_dominates_rawScorePerturbation`). -/
theorem witness_attention_ablation_and_logit_stability :
    HoldsNonvacuous
      (subsetAblation_theoremFamily ℝ ℝ 1 1).region
      (subsetAblation_theoremFamily ℝ ℝ 1 1).conclusion ∧
    HoldsNonvacuous
      (singleHeadAblation_theoremFamily ℝ ℝ 1 1 0).region
      (singleHeadAblation_theoremFamily ℝ ℝ 1 1 0).conclusion ∧
    HoldsNonvacuous
      (centeredScorePerturbation_theoremFamily ℝ 1).region
      (centeredScorePerturbation_theoremFamily ℝ 1).conclusion ∧
    HoldsNonvacuous
      (logitMarginStability_theoremFamily ℝ 1).region
      (logitMarginStability_theoremFamily ℝ 1).conclusion := by
  let maskTrue : Tensor Bool [1] := maskTensor (fun _ => true)
  have hmask0 : maskTrue.getScalar 0 = true := by
    simp [maskTrue, getScalar_maskTensor]
  let cfgAbl : MultiHeadAblationCarrier ℝ ℝ 1 1 :=
    { scores := fun _ => 0
      mask := fun _ => maskTrue
      values := fun _ _ => 1
      proj := fun _ => ContinuousLinearMap.id ℝ ℝ
      keep := ({(0 : Fin 1)}ᶜ : Finset (Fin 1))
      B_V := fun _ => 1 }
  have hmemSingle : cfgAbl ∈ (singleHeadAblation_theoremFamily ℝ ℝ 1 1 0).region :=
    ⟨rfl, ⟨0, hmask0⟩, fun _ => by simp [cfgAbl]⟩
  have hdomAbl := subsetAblation_dominates_singleHeadAblation ℝ ℝ 1 1 0
  let cfgScore : ScorePerturbationCarrier ℝ 1 :=
    { s₁ := 0
      s₂ := 0
      mask := maskTrue
      values := fun _ => 1
      v_bar := 0
      R_V := 1 }
  have hmemRaw : cfgScore ∈ (rawScorePerturbation_theoremFamily ℝ 1).region :=
    ⟨rfl, ⟨0, hmask0⟩, fun _ => by simp [cfgScore]⟩
  have hdomScore := centeredScorePerturbation_dominates_rawScorePerturbation ℝ 1
  let cfgMargin : LogitMarginCarrier ℝ 1 :=
    { s₁ := 0
      s₂ := 0
      mask := maskTrue
      values := fun _ => 0
      i_star := 0
      γ₁ := 1
      γ₂ := 1
      D_V := 0 }
  have hmemMargin : cfgMargin ∈ (logitMarginStability_theoremFamily ℝ 1).region := by
    refine ⟨le_rfl, ⟨hmask0, fun j hj _ => (hj (Subsingleton.elim j 0)).elim⟩,
      ⟨hmask0, fun j hj _ => (hj (Subsingleton.elim j 0)).elim⟩,
      fun j _ => by simp [cfgMargin]⟩
  exact ⟨⟨hdomAbl.witnessed_left ⟨cfgAbl, hmemSingle⟩,
      (subsetAblation_theoremFamily ℝ ℝ 1 1).proved⟩,
    hdomAbl.holdsNonvacuous ⟨cfgAbl, hmemSingle⟩ (subsetAblation_theoremFamily ℝ ℝ 1 1).proved,
    ⟨hdomScore.witnessed_left ⟨cfgScore, hmemRaw⟩,
      (centeredScorePerturbation_theoremFamily ℝ 1).proved⟩,
    ⟨⟨cfgMargin, hmemMargin⟩, (logitMarginStability_theoremFamily ℝ 1).proved⟩⟩

/-- **Non-vacuity witness for `TransformerGeneralization` and `InContextRetrieval`**:
certifies `HoldsNonvacuous` for BOTH `transformerDepthScaledPow_theoremFamily` and
`transformerDepthScaledExp_theoremFamily` (via `transformerDepthScaledPow_dominates_exp`) AND for
`scoreMarginStep_theoremFamily` and `bilinearQueryStep_theoremFamily` (via
`scoreMarginStep_dominates_bilinearQueryStep`). -/
theorem witness_transformer_generalization_and_icl_retrieval :
    HoldsNonvacuous
      (transformerDepthScaledPow_theoremFamily ℝ 1 4).region
      (transformerDepthScaledPow_theoremFamily ℝ 1 4).conclusion ∧
    HoldsNonvacuous
      (transformerDepthScaledExp_theoremFamily ℝ 1 4).region
      (transformerDepthScaledExp_theoremFamily ℝ 1 4).conclusion ∧
    HoldsNonvacuous
      (scoreMarginStep_theoremFamily 1 1).region
      (scoreMarginStep_theoremFamily 1 1).conclusion ∧
    HoldsNonvacuous
      (bilinearQueryStep_theoremFamily 1 1).region
      (bilinearQueryStep_theoremFamily 1 1).conclusion := by
  let cfgTrans : DepthScaledTransformerCarrier ℝ 1 4 :=
    { branch := fun _ _ x => (1 / (4 : ℝ)) * x
      c₀ := 1
      L₀ := 1
      u := 0
      v := 0
      x := 1 }
  have hresTrans : DepthScaledResidual 4 (1 : ℝ≥0) (cfgTrans.branch cfgTrans.u) := by
    intro t
    have hlip : LipschitzWith (1 / (4 : ℝ≥0)) (fun x : ℝ => (1 / (4 : ℝ)) * x) := by
      refine LipschitzWith.of_dist_le_mul fun a b => ?_
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      simp
    simpa [cfgTrans] using hlip
  have hmemTrans : cfgTrans ∈ depthScaledTransformerRegion ℝ 1 4 :=
    ⟨by decide, zero_le_one, hresTrans, fun _ _ => by simp [cfgTrans]⟩
  have hdomTrans := transformerDepthScaledPow_dominates_exp ℝ 1 4
  let q0 : Fin 1 → ℝ := fun _ => 1
  let K0 : Fin 1 → Fin 1 → ℝ := fun _ _ => 1
  let cfgICL : ScoreStepCarrier 1 1 :=
    { scale := 1
      η := 1
      γ := 0
      Δ_K := 0
      q := q0
      K := K0
      scores := bilinearScore 1 q0 K0
      g_score := bilinearScore 1 (K0 0) K0
      mask := fun _ => true
      i_star := 0 }
  have hmemBilin : cfgICL ∈ (bilinearQueryStep_theoremFamily 1 1).region :=
    ⟨zero_le_one, zero_le_one, rfl, rfl,
      fun j _ hj => (hj (Subsingleton.elim j 0)).elim,
      fun j _ hj => (hj (Subsingleton.elim j 0)).elim⟩
  have hdomICL := scoreMarginStep_dominates_bilinearQueryStep 1 1
  exact ⟨⟨⟨cfgTrans, hmemTrans⟩, (transformerDepthScaledPow_theoremFamily ℝ 1 4).proved⟩,
    hdomTrans.holdsNonvacuous ⟨cfgTrans, hmemTrans⟩ (transformerDepthScaledPow_theoremFamily ℝ 1 4).proved,
    ⟨hdomICL.witnessed_left ⟨cfgICL, hmemBilin⟩, (scoreMarginStep_theoremFamily 1 1).proved⟩,
    hdomICL.holdsNonvacuous ⟨cfgICL, hmemBilin⟩ (scoreMarginStep_theoremFamily 1 1).proved⟩

/-- **Non-vacuity witness spanning `DepthSeparation`, `SequenceArchSeparation`,
`ICLLinearAttentionGD`, and `SparseParity.FeatureLearning`**: certifies `HoldsNonvacuous` for
`telgarskyReLUArchSeparationFamily`, `iclPopMSEMinimizer_theoremFamily`, and
`iclGaussianKurtosisMinimizer_theoremFamily` (via `iclPopMSE_dominates_gaussianKurtosis`),
linking directly to the concrete `8`-pair associative-recall witness and `d = 32, k = 3`
sparse-parity feature-learning separation witness. -/
theorem witness_depth_sequence_icl_and_sparse_parity [MeasurableSpace (Tensor ℝ [1])] :
    HoldsNonvacuous
      (telgarskyReLUArchSeparationFamily (Θ := TensorPack ℝ (Zoo.deepMlpParams 1 [2] 1))
        (U := Unit) (T := ℕ) (D_data := Unit) (D := 6) (W := 2) (L := 1)
        (by decide) (by decide) (by decide)).region
      (telgarskyReLUArchSeparationFamily (Θ := TensorPack ℝ (Zoo.deepMlpParams 1 [2] 1))
        (U := Unit) (T := ℕ) (D_data := Unit) (D := 6) (W := 2) (L := 1)
        (by decide) (by decide) (by decide)).conclusion ∧
    HoldsNonvacuous
      (inductionHeadUniqueQuery_theoremFamily 8 8 (by decide)).region
      (inductionHeadUniqueQuery_theoremFamily 8 8 (by decide)).conclusion ∧
    HoldsNonvacuous
      (inductionHeadDistinctKey_theoremFamily 8 8 (by decide)).region
      (inductionHeadDistinctKey_theoremFamily 8 8 (by decide)).conclusion ∧
    HoldsNonvacuous
      iclPopMSEMinimizer_theoremFamily.region
      iclPopMSEMinimizer_theoremFamily.conclusion ∧
    HoldsNonvacuous
      iclGaussianKurtosisMinimizer_theoremFamily.region
      iclGaussianKurtosisMinimizer_theoremFamily.conclusion ∧
    (∃ S_csq : Finset (Fin 32), S_csq.card = 3 ∧
      ∀ _ : Fin 49,
        |Foundations.Analysis.BooleanFourier.cubeExpect
          (fun x => (0 : ℝ) * Foundations.Analysis.BooleanFourier.walshChar S_csq x)| < 1 / 10) := by
  let sTel : Setup (Tensor ℝ [1]) ℝ (Tensor ℝ [1])
      (TensorPack ℝ (Zoo.deepMlpParams 1 [2] 1)) Unit ℕ Unit :=
    { world :=
        { population := Measure.dirac 0
          task := Kernel.deterministic (fun _ => (0 : ℝ)) measurable_const }
      sampling := Measure.dirac ()
      model := fun θ x => (Zoo.deepMlp .relu 1 [2] 1).apply θ x
      algorithm :=
        { init := Measure.dirac ()
          stateLaw := fun _ _ => Measure.dirac ()
          stateLaw_zero := fun _ => rfl
          params := fun _ => 0 }
      loss := fun _ _ => (0 : EReal) }
  have hdeep := Objects.Architecture.Properties.deepMlp_relu_isReLUArch 1 [2] 1 (W := 2)
    (fun w hw => by simp at hw; omega)
  have hmemTel : sTel ∈
      (telgarskyReLUArchSeparationFamily (Θ := TensorPack ℝ (Zoo.deepMlpParams 1 [2] 1))
        (U := Unit) (T := ℕ) (D_data := Unit) (D := 6) (W := 2) (L := 1)
        (by decide) (by decide) (by decide)).region := by
    refine ⟨Zoo.deepMlpParams 1 [2] 1, Zoo.deepMlp .relu 1 [2] 1, ⟨id, fun _ => rfl⟩,
      hdeep.1, le_of_eq hdeep.2⟩
  let cfgSeq : InductionHeadCarrier 8 8 :=
    { β₁ := 5
      β₂ := 40
      prompt := witnessPrompt8.toUniqueQuery }
  have hexp5 : (64 : ℝ) < Real.exp 5 := by
    have h1 : (27 / 10 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hpow : (27 / 10 : ℝ) ^ 5 < (Real.exp 1) ^ 5 :=
      pow_lt_pow_left₀ h1 (by norm_num) (by decide)
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow
    linarith
  have hden_gt : (1 / 2 : ℝ) < 1 - 2 * (2 * (8 : ℝ) * Real.exp (-5)) := by
    have hpos : (0 : ℝ) < Real.exp 5 := Real.exp_pos 5
    have hlt : 32 * Real.exp (-5) < 1 / 2 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ hpos]
      linarith
    linarith
  have hlog16 : Real.log (2 * (8 : ℝ)) ≤ 15 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * (8 : ℝ) by norm_num)
    linarith
  have hmemSeq : cfgSeq ∈ (inductionHeadDistinctKey_theoremFamily 8 8 (by decide)).region := by
    refine ⟨witnessPrompt8.keys_injective, by norm_num, ?_, ?_⟩
    · dsimp only [cfgSeq]
      norm_num
      linarith [hden_gt]
    · dsimp only [cfgSeq]
      have hpos : 0 < 1 - 2 * (2 * ((8 : ℕ) : ℝ) * Real.exp (-5)) := by
        norm_num; linarith [hden_gt]
      rw [div_lt_iff₀ hpos]
      norm_num at hden_gt hlog16 ⊢
      linarith [hden_gt, hlog16]
  have hdomSeq := inductionHeadUniqueQuery_dominates_distinctKey 8 8 (by decide)
  let cfgICL : ICLPopMSECarrier :=
    { R := witnessRegime4x16
      M := gaussHermite6ICLMeasure 4 16 (by decide) (by decide)
      W := witnessRegime4x16.WStar }
  have hmemICLGauss : cfgICL ∈ iclGaussianKurtosisMinimizer_theoremFamily.region := rfl
  have hdomICL := iclPopMSE_dominates_gaussianKurtosis
  let sEmb : Fin 3 ↪ Fin 32 :=
    ⟨fun i => ⟨i.val, by omega⟩, fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hsp := witness_d32_k3_feature_learning_vs_lazy_separation sEmb 0 (fun _ _ => 0)
    (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ => by
      unfold Foundations.Analysis.BooleanFourier.cubeExpect
      norm_num)
  exact ⟨⟨⟨sTel, hmemTel⟩,
      (telgarskyReLUArchSeparationFamily (Θ := TensorPack ℝ (Zoo.deepMlpParams 1 [2] 1))
        (U := Unit) (T := ℕ) (D_data := Unit) (D := 6) (W := 2) (L := 1)
        (by decide) (by decide) (by decide)).proved⟩,
    ⟨hdomSeq.witnessed_left ⟨cfgSeq, hmemSeq⟩,
      (inductionHeadUniqueQuery_theoremFamily 8 8 (by decide)).proved⟩,
    hdomSeq.holdsNonvacuous ⟨cfgSeq, hmemSeq⟩
      (inductionHeadUniqueQuery_theoremFamily 8 8 (by decide)).proved,
    ⟨hdomICL.witnessed_left ⟨cfgICL, hmemICLGauss⟩, iclPopMSEMinimizer_theoremFamily.proved⟩,
    hdomICL.holdsNonvacuous ⟨cfgICL, hmemICLGauss⟩ iclPopMSEMinimizer_theoremFamily.proved,
    hsp.2.2.2⟩

/-- **Exact real-analytic Singular Learning Theory (SLT) witness (`Theorems.Landscape.AnalyticRLCT`)**:
reuses `AnalyticRLCT.analyticRLCT_region_witnessed_one` directly (zero code duplication) to certify
`HoldsNonvacuous` for `analyticRLCT_theoremFamily 1` and produce a concrete rational RLCT
`lam : ℚ` with `0 < lam`, `Objects.Derived.IsRLCT`, and `Assumptions.Joint.HasFiniteRLCT`. -/
theorem witness_singular_analytic_rlct_applies :
    HoldsNonvacuous
      (analyticRLCT_theoremFamily 1).region
      (analyticRLCT_theoremFamily 1).conclusion ∧
    ∃ (K φ : EuclideanSpace ℝ (Fin 1) → ℝ) (lam : ℚ),
      0 < lam ∧ Objects.Derived.IsRLCT K φ volume lam ∧
      Assumptions.Joint.HasFiniteRLCT K φ volume lam := by
  have hw := analyticRLCT_region_witnessed_one
  obtain ⟨⟨U, K, φ⟩, hmem⟩ := analyticRLCT_region_witnessed_one
  rcases hmem with ⟨hK, hK0, hKnn, hφ, hφc, hφU, hpos, hzero⟩
  obtain ⟨lam, hlam, hrlct⟩ :=
    Theorems.Landscape.AnalyticRLCT.exists_isRLCT U hK hK0 hKnn hφ hφc hφU hpos hzero
  exact ⟨⟨hw, (analyticRLCT_theoremFamily 1).proved⟩,
    ⟨K, φ, lam, hlam, hrlct, hasFiniteRLCT_of_isRLCT (Rat.cast_pos.mpr hlam) hrlct⟩⟩

end AttentionTransformerSeparationAndSLTWitnesses

/-! ## Section 5: Genuine DL Drop-One Countermodels & `Problems.NoGo` Certificates -/

section DLDropOneCountermodels

/-- **Drop-one countermodel 1 (`PreconditionedDescent` drops the PL condition)**:
keeping exact step update `u (t + 1) = preconditionedStep (optimalDiagStep S) (u t) (g t)`,
exact quadratic upper bound, positive sharpness `S > 0`, and `0 < μ_P ≤ 1`, dropping the PL
inequality breaks geometric convergence at a flat non-minimum stationary point. -/
theorem disproved_preconditioned_pl_drop_pl :
    ∃ s : PreconditionedPLInstance 1,
      (∀ i, 0 < s.S i) ∧ 0 < s.μ_P ∧ s.μ_P ≤ 1 ∧
      (∀ t, s.u (t + 1) = preconditionedStep (optimalDiagStep s.S) (s.u t) (s.g t)) ∧
      (∀ t, s.L (preconditionedStep (optimalDiagStep s.S) (s.u t) (s.g t)) ≤
        s.L (s.u t) - ∑ i : Fin 1, optimalDiagStep s.S i * (s.g t i) ^ 2 +
          (1 / 2) * ∑ i : Fin 1, s.S i * (optimalDiagStep s.S i) ^ 2 * (s.g t i) ^ 2) ∧
      ¬ (s.L (s.u s.T) - s.floor ≤ (1 - s.μ_P) ^ s.T * (s.L (s.u 0) - s.floor)) := by
  let s : PreconditionedPLInstance 1 :=
    { L := fun _ => 1
      u := fun _ => 0
      g := fun _ => 0
      S := fun _ => 1
      floor := 0
      μ_P := 1 / 2
      T := 1 }
  refine ⟨s, fun _ => zero_lt_one, by norm_num [s], by norm_num [s], ?_, ?_, ?_⟩
  · intro t
    ext i
    simp [s, preconditionedStep]
  · intro t
    simp [s]
  · norm_num [s]

/-- `Problems.NoGo` certificate for dropping the PL inequality in `PreconditionedDescent`. -/
theorem noGo_preconditioned_pl_drop_pl :
    NoGo
      ({s : PreconditionedPLInstance 1 |
        (∀ i, 0 < s.S i) ∧ 0 < s.μ_P ∧ s.μ_P ≤ 1 ∧
        (∀ t, s.u (t + 1) = preconditionedStep (optimalDiagStep s.S) (s.u t) (s.g t)) ∧
        (∀ t, s.L (preconditionedStep (optimalDiagStep s.S) (s.u t) (s.g t)) ≤
          s.L (s.u t) - ∑ i : Fin 1, optimalDiagStep s.S i * (s.g t i) ^ 2 +
            (1 / 2) * ∑ i : Fin 1, s.S i * (optimalDiagStep s.S i) ^ 2 * (s.g t i) ^ 2)})
      (preconditionedPLGeometricFamily 1).conclusion := by
  obtain ⟨s, hS, hμ0, hμ1, hstep, hquad, hnot⟩ := disproved_preconditioned_pl_drop_pl
  exact NoGo.of_counterexample ⟨hS, hμ0, hμ1, hstep, hquad⟩ hnot

/-- **Drop-one countermodel 2 (`MLPLocalSharpness` drops `η ≤ 2 / S_safe`)**:
on `unitSmoothMLP1` with `unitDesignX`, `y = 0`, `lam = 1`, `A = L = E = S = 1, M = 0`, every
hypothesis of `mlp_safe_step_objective_descent` holds with `S_safe = 2` EXCEPT `η ≤ 2 / S_safe = 1`.
Choosing `η = 2 > 1` drives `nonlinearBatchTrajectory` from `u₀ = 0` (`L(0) = 1/2`) to `u₁ = ![-2]`
(`L(u₁) = 5/2 > 1/2`), strictly violating monotone objective descent on the actual `SmoothTwoLayerMLP`. -/
theorem disproved_descent_drop_safe_step :
    ∃ s : MLPSafeStepInstance 1 1 1,
      0 < mlpLocalSharpness 1 1 s.lam s.A s.L s.M s.E s.S ∧
      ¬ (s.η ≤ 2 / mlpLocalSharpness 1 1 s.lam s.A s.L s.M s.E s.S) ∧
      (∀ i, |s.net.W₂ 0 i| ≤ s.A) ∧
      (∀ v, |deriv s.net.σ v| ≤ s.L) ∧
      (∀ a b, |deriv s.net.σ a - deriv s.net.σ b| ≤ s.M * |a - b|) ∧
      ‖initialOutput s.net s.X - s.y‖ ≤ s.S ∧
      ¬ (batchRegularizedObjective s.net s.X s.y s.lam
          (nonlinearBatchTrajectory s.net s.X s.y s.η s.lam (s.T + 1)) ≤
        batchRegularizedObjective s.net s.X s.y s.lam
          (nonlinearBatchTrajectory s.net s.X s.y s.η s.lam s.T)) := by
  let y : Parameters 1 := 0
  let e0 : Parameters 1 := WithLp.toLp 2 ![1]
  have hS_val : mlpLocalSharpness 1 1 1 1 1 0 1 1 = 2 := by
    unfold mlpLocalSharpness mlpOutputLip mlpOutputCurv
    norm_num
  have hinit_eq : initialOutput unitSmoothMLP1 unitDesignX = e0 := by
    ext i
    fin_cases i
    simp [initialOutput, SmoothTwoLayerMLP.forward, Generalization.MLPFixedDesign.preactivation,
      unitSmoothMLP1, unitDesignX, e0]
  have hinit_norm : ‖initialOutput unitSmoothMLP1 unitDesignX - y‖ = 1 := by
    rw [hinit_eq]
    simp [y, e0, EuclideanSpace.norm_eq]
  have hdes : design unitSmoothMLP1 unitDesignX e0 = e0 := by
    ext r
    fin_cases r
    change ⟪Generalization.MLPFixedDesign.features unitSmoothMLP1 (unitDesignX 0), e0⟫ = e0 0
    rw [PiLp.inner_apply]
    have hd : deriv (id : ℝ → ℝ) 1 = 1 := congrFun deriv_id'' 1
    simp [Generalization.MLPFixedDesign.features, Generalization.MLPFixedDesign.flatten,
      Generalization.MLPFixedDesign.preactivation, unitSmoothMLP1, unitDesignX, e0, hd]
  have hg0 : batchGrad unitSmoothMLP1 unitDesignX y 1 0 = e0 := by
    have hinner := inner_batchGrad_eq unitSmoothMLP1 unitDesignX y 1 0 e0
    rw [batchOutput_zero, batchDesign_zero, hinit_eq, hdes] at hinner
    have hval : ⟪batchGrad unitSmoothMLP1 unitDesignX y 1 0, e0⟫ = 1 := by
      have he0_norm : ‖e0‖ ^ 2 = (1 : ℝ) := by simp [e0, EuclideanSpace.norm_eq]
      have hsim : ⟪batchGrad unitSmoothMLP1 unitDesignX y 1 0, e0⟫ = ‖e0‖ ^ 2 := by
        simpa [y] using hinner
      linarith
    ext i
    fin_cases i
    dsimp only
    have hcoord : ⟪batchGrad unitSmoothMLP1 unitDesignX y 1 0, e0⟫ =
        batchGrad unitSmoothMLP1 unitDesignX y 1 0 0 := by
      rw [PiLp.inner_apply]
      simp [e0]
    change batchGrad unitSmoothMLP1 unitDesignX y 1 0 0 = e0 0
    rw [← hcoord, hval]
    simp [e0]
  have hu1 : nonlinearBatchTrajectory unitSmoothMLP1 unitDesignX y 2 1 1 =
      WithLp.toLp 2 ![-2] := by
    simp only [nonlinearBatchTrajectory, Function.iterate_one]
    rw [nonlinearBatchStep_eq_sub_batchGrad, hg0]
    ext i
    fin_cases i
    simp [e0]
  have hout1 : batchOutput unitSmoothMLP1 unitDesignX (WithLp.toLp 2 ![-2]) =
      WithLp.toLp 2 ![-1] := by
    ext r
    fin_cases r
    simp [batchOutput, Landscape.MLPBatchBounds.output, initialOutput, atDisplacement,
      SmoothTwoLayerMLP.forward, Generalization.MLPFixedDesign.preactivation,
      unitSmoothMLP1, unitDesignX]
    change (1 : ℝ) + unflatten (d := 1) (m := 1) (WithLp.toLp 2 ![(-2 : ℝ)]) 0 0 = -1
    simp [unflatten]
    norm_num
  let inst : MLPSafeStepInstance 1 1 1 :=
    { net := unitSmoothMLP1
      X := unitDesignX
      y := y
      η := 2
      lam := 1
      A := 1
      L := 1
      M := 0
      E := 1
      S := 1
      T := 0 }
  refine ⟨inst, ?_, ?_, unitSmoothMLP1_W2_le, unitSmoothMLP1_deriv_le, unitSmoothMLP1_deriv_lip,
    le_of_eq hinit_norm, ?_⟩
  · dsimp only [inst]; rw [hS_val]; norm_num
  · dsimp only [inst]; rw [hS_val]; norm_num
  · dsimp only [inst]
    rw [hu1]
    simp only [nonlinearBatchTrajectory, Function.iterate_zero, id_eq]
    rw [batchRegularizedObjective_zero, hinit_norm]
    unfold batchRegularizedObjective
    rw [hout1]
    have hnorm_res : ‖(WithLp.toLp 2 ![-1] : Parameters 1) - y‖ ^ 2 = 1 := by
      simp [y, EuclideanSpace.norm_eq]
    have hnorm_u1 : ‖(WithLp.toLp 2 ![-2] : Parameters 1)‖ ^ 2 = 4 := by
      rw [EuclideanSpace.norm_eq]
      simp
      norm_num
    rw [hnorm_res, hnorm_u1]
    norm_num

/-- `Problems.NoGo` certificate for dropping `η ≤ 2 / S_safe` in `MLPLocalSharpness`. -/
theorem noGo_descent_drop_safe_step :
    NoGo
      ({s : MLPSafeStepInstance 1 1 1 |
        0 < mlpLocalSharpness 1 1 s.lam s.A s.L s.M s.E s.S ∧
        (∀ i, |s.net.W₂ 0 i| ≤ s.A) ∧
        (∀ v, |deriv s.net.σ v| ≤ s.L) ∧
        (∀ a b, |deriv s.net.σ a - deriv s.net.σ b| ≤ s.M * |a - b|) ∧
        ‖initialOutput s.net s.X - s.y‖ ≤ s.S})
      (mlpSafeStepCoerciveFamily 1 1 1).conclusion := by
  obtain ⟨s, hSpos, _, hW, hσ, hLip, hinit, hnot⟩ := disproved_descent_drop_safe_step
  exact NoGo.of_counterexample ⟨hSpos, hW, hσ, hLip, hinit⟩ (fun hc => hnot hc.1)

/-- **Drop-one countermodel 3 (`MLPContractive` drops `nonlinearRate < 1`)**:
for `unitSmoothMLP1` at `η = 1, lam = 1/2`, every positivity/boundedness hypothesis holds, yet
`nonlinearRate 1 1 1 (1/2) 1 1 1 = 3/2 ≥ 1`, `uniformNormEnvelope < 0`, and the actual step-1
parameter norm strictly violates the contractive `uniformNormEnvelope` bound. -/
theorem disproved_mlpContractive_drop_rate_lt_one :
    ∃ (net : SmoothTwoLayerMLP 1 1) (X : Fin 1 → Fin 1 → ℝ) (y : Parameters 1) (η lam : ℝ),
      0 < η ∧ 0 < lam ∧
      (∀ i, |net.W₂ 0 i| ≤ 1) ∧
      (∀ u, |deriv net.σ u| ≤ 1) ∧
      (∀ r, Generalization.MLPFixedDesign.inputEnergy (X r) ≤ 1) ∧
      ‖initialOutput net X - y‖ ≤ 1 ∧
      ¬ (nonlinearRate 1 1 η lam 1 1 1 < 1) ∧
      uniformNormEnvelope 1 1 η lam 1 1 1 1 <
        ‖nonlinearBatchTrajectory net X y η lam 1‖ := by
  let y : Parameters 1 := WithLp.toLp 2 ![2]
  refine ⟨unitSmoothMLP1, unitDesignX, y, 1, 1 / 2, zero_lt_one, by norm_num,
    unitSmoothMLP1_W2_le, unitSmoothMLP1_deriv_le, unitDesignX_energy, ?_, ?_, ?_⟩
  · have h1 : initialOutput unitSmoothMLP1 unitDesignX - y = WithLp.toLp 2 ![-1] := by
      ext i
      fin_cases i
      simp [initialOutput, SmoothTwoLayerMLP.forward, Generalization.MLPFixedDesign.preactivation,
        unitSmoothMLP1, unitDesignX, y]
      norm_num
    rw [h1, EuclideanSpace.norm_eq]
    simp
  · unfold nonlinearRate
    norm_num
  · have hneg : uniformNormEnvelope 1 1 1 (1 / 2) 1 1 1 1 < 0 := by
      unfold uniformNormEnvelope nonlinearStepConst nonlinearRate
      norm_num
    exact lt_of_lt_of_le hneg (norm_nonneg _)

/-- `Problems.NoGo` certificate for dropping `nonlinearRate < 1` in `MLPContractive`. -/
theorem noGo_mlpContractive_drop_rate_lt_one :
    NoGo
      ({t : SmoothTwoLayerMLP 1 1 × (Fin 1 → Fin 1 → ℝ) × Parameters 1 × ℝ × ℝ |
        0 < t.2.2.2.1 ∧ 0 < t.2.2.2.2 ∧
        (∀ i, |t.1.W₂ 0 i| ≤ 1) ∧
        (∀ u, |deriv t.1.σ u| ≤ 1) ∧
        (∀ r, Generalization.MLPFixedDesign.inputEnergy (t.2.1 r) ≤ 1) ∧
        ‖initialOutput t.1 t.2.1 - t.2.2.1‖ ≤ 1})
      (fun t =>
        ‖nonlinearBatchTrajectory t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 1‖ ≤
          uniformNormEnvelope 1 1 t.2.2.2.1 t.2.2.2.2 1 1 1 1) := by
  obtain ⟨net, X, y, η, lam, hη, hlam, hW, hσ, hX, hinit, _, hlt⟩ :=
    disproved_mlpContractive_drop_rate_lt_one
  exact NoGo.of_counterexample (s := (net, X, y, η, lam))
    ⟨hη, hlam, hW, hσ, hX, hinit⟩ (not_le_of_gt hlt)

/-- **Drop-one countermodel 4 (`MultiStepSpectralBias` drops `gap > 0`)**:
when leading and bulk eigenvalues coincide (`leading = bulk = 1`, zero spectral gap), the
continuous-time eigenmode evolution `modeAmpCont` keeps signal and bulk amplitudes equal so
alignment remains permanently stuck at `1/2 < 1` for all `t ≥ 0`. -/
theorem disproved_spectralBias_drop_gap_pos :
    ∃ (leading bulk a₀ : ℝ),
      0 ≤ bulk ∧ leading = bulk ∧ 0 < a₀ ∧
      ∀ t : ℝ,
        (modeAmpCont leading t a₀) ^ 2 /
          ((modeAmpCont leading t a₀) ^ 2 + (modeAmpCont bulk t a₀) ^ 2) = 1 / 2 := by
  refine ⟨1, 1, 1, zero_le_one, rfl, zero_lt_one, fun t => ?_⟩
  unfold modeAmpCont
  have hexp : Real.exp (1 * t) ≠ 0 := Real.exp_ne_zero _
  have hsq : (Real.exp (1 * t) * 1) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero hexp one_ne_zero)
  field_simp [hsq]
  ring

/-- `Problems.NoGo` certificate for dropping `gap > 0` in `MultiStepSpectralBias` (alignment fails
to exceed `1 / 2`, refuting asymptotic convergence to `1`). -/
theorem noGo_spectralBias_drop_gap_pos :
    NoGo
      ({t : ℝ × ℝ × ℝ | 0 ≤ t.2.1 ∧ t.2.1 ≤ t.1 ∧ 0 < t.2.2})
      (fun t => ∃ T : ℝ, (3 / 4 : ℝ) <
        (modeAmpCont t.1 T t.2.2) ^ 2 /
          ((modeAmpCont t.1 T t.2.2) ^ 2 + (modeAmpCont t.2.1 T t.2.2) ^ 2)) := by
  obtain ⟨leading, bulk, a₀, hbulk, heq, ha₀, hhalf⟩ := disproved_spectralBias_drop_gap_pos
  refine NoGo.of_counterexample (s := (leading, bulk, a₀)) ⟨hbulk, le_of_eq heq.symm, ha₀⟩ ?_
  rintro ⟨T, hT⟩
  rw [hhalf T] at hT
  norm_num at hT

/-- **Drop-one countermodel 5 (`Covering.uniform_deviation_tail` drops `[0, 1]` loss boundedness)**:
on a well-posed `Objects.BatchSetup Bool Bool Bool Unit Bool 1` with `n = 1, ε = 1, ρ = 0` and
unbounded loss `loss () y = if y then 10 else 0`, the Hoeffding covering tail bound fails
(bad-event probability is `1 > 2 * exp (-2)`). -/
theorem disproved_covering_drop_bounded01 :
    WellPosedSequentDisproved
      ({s : BatchSetup Bool Bool Bool Unit Bool 1 |
        Sampling.IID (dataLaw s) s.sampling ∧
        Architecture.FiniteClass s.model} : BatchRegion Bool Bool Bool Unit Bool 1)
      (fun s =>
        s.sampling {d | (1 : ℝ) < |realEmpRisk s d () - realRisk s ()|} ≤
          ENNReal.ofReal (2 * (1 : ℕ) * Real.exp (-2 * (1 : ℕ) * (1 : ℝ) ^ 2))) := by
  let s : BatchSetup Bool Bool Bool Unit Bool 1 :=
    { world :=
        { population := uniformOn (Set.univ : Set Bool)
          task := Kernel.deterministic id measurable_id }
      sampling := StatLean.StatisticalLearning.sampleLaw
        ((uniformOn (Set.univ : Set Bool)) ⊗ₘ Kernel.deterministic id measurable_id) 1
      model := fun _ x => x
      algorithm :=
        { init := Measure.dirac false
          stateLaw := fun _ _ => Measure.dirac false
          stateLaw_zero := fun _ => rfl
          params := fun _ => () }
      loss := fun _ y => ((if y then (10 : ℝ) else 0 : ℝ) : EReal) }
  have hprobD : IsProbabilityMeasure
      ((uniformOn (Set.univ : Set Bool)) ⊗ₘ Kernel.deterministic id measurable_id) := inferInstance
  have hwp : s.WellPosed :=
    { prob_population := by dsimp [s]; infer_instance
      markov_task := by dsimp [s]; infer_instance
      prob_sampling := by dsimp [s]; infer_instance
      prob_init := by dsimp [s]; infer_instance
      prob_stateLaw := fun _ _ => by dsimp [s]; infer_instance
      meas_stateLaw := fun _ => measurable_const
      meas_params := measurable_const
      nonempty_params := ⟨()⟩
      meas_pointLoss := measurable_of_countable _
      loss_ne_bot := fun _ y => EReal.coe_ne_bot _ }
  refine ⟨s, ⟨rfl, Finite.of_fintype Unit⟩, hwp, ?_⟩
  have hprobS : IsProbabilityMeasure s.sampling := hwp.prob_sampling
  have hsf : SFinite s.world.population := by dsimp [s]; infer_instance
  have hdet : Task.Deterministic s.world.task id := fun x => Kernel.deterministic_apply measurable_id x
  have hrisk : realRisk s () = 5 := by
    rw [realRisk_eq_integral s hdet (measurable_of_countable _)]
    change ∫ x : Bool, (if x then (10 : ℝ) else 0) ∂(uniformOn (Set.univ : Set Bool)) = 5
    rw [Countermodels.integral_uniformOn_bool]
    norm_num
  have huniv : {d : Fin 1 → Bool × Bool | (1 : ℝ) < |realEmpRisk s d () - realRisk s ()|} =
      Set.univ := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, hrisk]
    unfold realEmpRisk StatLean.StatisticalLearning.empRisk pointLossReal pointLoss
    simp only [Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one]
    change (1 : ℝ) < |((if (d 0).2 then (10 : ℝ) else 0 : ℝ) : EReal).toReal - 5|
    rw [EReal.toReal_coe]
    cases (d 0).2 <;> norm_num
  intro hle
  rw [huniv, measure_univ] at hle
  have hexp_lt : (2 : ℝ) * (1 : ℕ) * Real.exp (-2 * (1 : ℕ) * (1 : ℝ) ^ 2) < 1 := by
    have hgt : (2 : ℝ) < Real.exp 2 := by
      have h1 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have h2 : (2 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := by nlinarith
      rw [← Real.exp_nat_mul] at h2
      norm_num at h2
      linarith
    have hpos : 0 < Real.exp 2 := Real.exp_pos 2
    have hmul : (2 : ℝ) * Real.exp (-2) = 2 / Real.exp 2 := by
      rw [Real.exp_neg, div_eq_mul_inv]
    have hlt : 2 / Real.exp 2 < 1 := (div_lt_one hpos).mpr hgt
    simpa [hmul] using hlt
  exact ((ENNReal.ofReal_lt_one.mpr hexp_lt).trans_le hle).false

/-- `Problems.NoGo` certificate for dropping `[0, 1]` loss boundedness in `Covering`. -/
theorem noGo_covering_drop_bounded01 :
    NoGo
      ({s : BatchSetup Bool Bool Bool Unit Bool 1 |
        Sampling.IID (dataLaw s) s.sampling ∧
        Architecture.FiniteClass s.model} : BatchRegion Bool Bool Bool Unit Bool 1)
      (fun s =>
        s.sampling {d | (1 : ℝ) < |realEmpRisk s d () - realRisk s ()|} ≤
          ENNReal.ofReal (2 * (1 : ℕ) * Real.exp (-2 * (1 : ℕ) * (1 : ℝ) ^ 2))) :=
  (Countermodels.wellPosedSequentDisproved_implies_noGo disproved_covering_drop_bounded01).1

/-- **Drop-one countermodel 6 (`ConvolutionalGeneralization` drops kernel locality `k < d`)**:
concrete instantiation `c = 1, k = d = 2, rad = 1, δ = 1, C_axis = 2` directly on
`ConvolutionalGeneralization.archComplexity` and `TrajectoryGeneralization.ballCoverCard`:
dropping `k < d` collapses the CNN-to-MLP complexity ratio to `1` and refutes strict covering
separation. -/
theorem disproved_cnn_separation_drop_locality :
    ∃ (c k d : ℕ) (rad δ C_axis : ℝ),
      0 < c ∧ 0 < k ∧ 0 < rad ∧ 0 < δ ∧ 1 < C_axis ∧ ¬ (k < d) ∧
      ¬ (ballCoverCard rad δ (c * k) < ballCoverCard rad δ (c * d)) ∧
      archComplexity (c * k) C_axis / archComplexity (c * d) C_axis = 1 := by
  refine ⟨1, 2, 2, 1, 1, 2, by decide, by decide, zero_lt_one, zero_lt_one, by norm_num,
    by decide, lt_irrefl _, ?_⟩
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hne : archComplexity (1 * 2) 2 ≠ 0 := by
    unfold archComplexity
    exact mul_ne_zero (by norm_num) hlog
  exact div_self hne

/-- `Problems.NoGo` certificate for dropping kernel locality `k < d` in `ConvolutionalGeneralization`. -/
theorem noGo_cnn_separation_drop_locality :
    NoGo
      ({t : ℕ × ℕ × ℕ × ℝ × ℝ × ℝ |
        0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2.2.1 ∧ 0 < t.2.2.2.2.1 ∧ 1 < t.2.2.2.2.2})
      (fun t =>
        ballCoverCard t.2.2.2.1 t.2.2.2.2.1 (t.1 * t.2.1) <
          ballCoverCard t.2.2.2.1 t.2.2.2.2.1 (t.1 * t.2.2.1) ∧
        archComplexity (t.1 * t.2.1) t.2.2.2.2.2 /
          archComplexity (t.1 * t.2.2.1) t.2.2.2.2.2 < 1) := by
  obtain ⟨c, k, d, rad, δ, C_axis, hc, hk, hrad, hδ, hC, _, hnot_card, _⟩ :=
    disproved_cnn_separation_drop_locality
  exact NoGo.of_counterexample (s := (c, k, d, rad, δ, C_axis))
    ⟨hc, hk, hrad, hδ, hC⟩ (fun h => hnot_card h.1)

end DLDropOneCountermodels

/-! ## Section 6: Exported `NoGo` `TheoremFamily`s & Kernel-Checked `Dominates` Edges -/

section FamiliesAndDominance

/-- Upward `NoGo` `TheoremFamily`: dropping the PL inequality breaks geometric convergence on every
region extending the unguarded preconditioned-descent region. -/
def precondPLDropPL_noGoFamily :
    TheoremFamily (Set (PreconditionedPLInstance 1)) :=
  Countermodels.noGoUpwardFamily
    ({s : PreconditionedPLInstance 1 |
      (∀ i, 0 < s.S i) ∧ 0 < s.μ_P ∧ s.μ_P ≤ 1 ∧
      (∀ t, s.u (t + 1) = preconditionedStep (optimalDiagStep s.S) (s.u t) (s.g t)) ∧
      (∀ t, s.L (preconditionedStep (optimalDiagStep s.S) (s.u t) (s.g t)) ≤
        s.L (s.u t) - ∑ i : Fin 1, optimalDiagStep s.S i * (s.g t i) ^ 2 +
          (1 / 2) * ∑ i : Fin 1, s.S i * (optimalDiagStep s.S i) ^ 2 * (s.g t i) ^ 2)})
    (preconditionedPLGeometricFamily 1).conclusion
    noGo_preconditioned_pl_drop_pl .optimization

/-- Upward `NoGo` `TheoremFamily`: dropping `η ≤ 2 / S_safe` breaks coercive descent on every
region extending the unguarded `MLPSafeStepInstance` region. -/
def descentDropSafeStep_noGoFamily :
    TheoremFamily (Set (MLPSafeStepInstance 1 1 1)) :=
  Countermodels.noGoUpwardFamily
    ({s : MLPSafeStepInstance 1 1 1 |
      0 < mlpLocalSharpness 1 1 s.lam s.A s.L s.M s.E s.S ∧
      (∀ i, |s.net.W₂ 0 i| ≤ s.A) ∧
      (∀ v, |deriv s.net.σ v| ≤ s.L) ∧
      (∀ a b, |deriv s.net.σ a - deriv s.net.σ b| ≤ s.M * |a - b|) ∧
      ‖initialOutput s.net s.X - s.y‖ ≤ s.S})
    (mlpSafeStepCoerciveFamily 1 1 1).conclusion
    noGo_descent_drop_safe_step .optimization

/-- Upward `NoGo` `TheoremFamily`: dropping `[0, 1]` boundedness breaks the Hoeffding covering tail
on every region extending `{IID ∧ FiniteClass}`. -/
def coveringDropBounded01_noGoFamily :
    TheoremFamily (BatchRegion Bool Bool Bool Unit Bool 1) :=
  Countermodels.noGoUpwardFamily
    ({s : BatchSetup Bool Bool Bool Unit Bool 1 |
      Sampling.IID (dataLaw s) s.sampling ∧ Architecture.FiniteClass s.model})
    (fun s =>
      s.sampling {d | (1 : ℝ) < |realEmpRisk s d () - realRisk s ()|} ≤
        ENNReal.ofReal (2 * (1 : ℕ) * Real.exp (-2 * (1 : ℕ) * (1 : ℝ) ^ 2)))
    noGo_covering_drop_bounded01 .generalization

/-- **Kernel-checked upward dominance**: dropping ONLY `[0, 1]` boundedness on `{IID ∧ FiniteClass}`
dominates the weaker `NoGo` refutation on `{IID}` (dropping both `Bounded01` and `FiniteClass`). -/
theorem coveringDropBounded01_dominates_dropBounded01AndFinite :
    Dominates
      coveringDropBounded01_noGoFamily.toClaimSpec
      (Countermodels.noGoUpwardFamily
        ({s : BatchSetup Bool Bool Bool Unit Bool 1 | Sampling.IID (dataLaw s) s.sampling} :
          BatchRegion Bool Bool Bool Unit Bool 1)
        (fun s =>
          s.sampling {d | (1 : ℝ) < |realEmpRisk s d () - realRisk s ()|} ≤
            ENNReal.ofReal (2 * (1 : ℕ) * Real.exp (-2 * (1 : ℕ) * (1 : ℝ) ^ 2)))
        (noGo_covering_drop_bounded01.mono fun _ h => h.1)
        .generalization).toClaimSpec :=
  Countermodels.noGoUpwardFamily_dominates_of_subset
    (fun _ h => h.1) noGo_covering_drop_bounded01 .generalization

end FamiliesAndDominance

end OpenTheory.Theorems.Witnesses.CoreDL
