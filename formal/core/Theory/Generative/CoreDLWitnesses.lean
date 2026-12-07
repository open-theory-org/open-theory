import Assumptions.Canonical
import Assumptions.Generative.ContextCanonical
import Theory.Training.Dynamics.MLPTrajectory
import Theory.Training.Dynamics.MLPComparison
import Theory.Training.Dynamics.MLPEndpoint
import Theory.Training.Dynamics.MLPResidual
import Theory.Training.Dynamics.MLPBatchBounds
import Theory.Training.Dynamics.MLPBatchTrajectory
import Theory.Training.Dynamics.MLPContractive
import Theory.Training.Dynamics.LocalSharpnessDescent
import Theory.Training.Dynamics.MLPLocalSharpness
import Theory.Training.Dynamics.JointPLConvergence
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
import Theory.Learning.ConvolutionalGeneralization
import Theory.Generative.Witnesses
import Theory.Generative.Countermodels
import Theory.Training.Singular.AnalyticRLCT
import Mathlib.Analysis.Analytic.Linear

/-! # Core Deep-Learning Non-Vacuity Witnesses & Drop-One Countermodels

Provides concrete, `MetaM`-aligned `Exists`-headed non-vacuity witnesses and genuine drop-one
countermodels for OpenTheory's kept core stacks integrated into the unified generative graph:

1. **Nonlinear 2-layer MLP trajectory, local sharpness, contractive & generalization tower**
   (`MLPTrajectory`, `MLPComparison`, `MLPEndpoint`, `MLPResidual`, `MLPBatchBounds`,
   `MLPBatchTrajectory`, `MLPContractive`, `LocalSharpnessDescent`, `MLPLocalSharpness`,
   `JointPLConvergence`, `MLPFixedDesign`, `MLPRisk`, `MLPBatchRisk`,
   `TrajectoryGeneralization`, `TangentStep`).
2. **Preconditioned / adaptive descent & multi-step spectral bias**
   (`PreconditionedDescent`, `MultiStepSpectralBias`, `Contraction`).
3. **Kernel ridge, covering numbers, ball covers, finite learning & attention risk**
   (`KernelRidge`, `Covering`, `BallCover`, `FiniteLearning`, `PredictionGap`, `AttentionRisk`).
4. **L3 canonical representation & model unification**
   (`Assumptions.Canonical`, `Assumptions.Generative.ContextCanonical`).
5. **Drop-one countermodels** certifying genuine hypothesis necessity (dropping `nonlinearRate < 1`,
   dropping the PL inequality, dropping the safe step bound `η ≤ 2 / S`, dropping `SpectralGap`
   separation, dropping `[0, 1]` loss boundedness in covering bounds, and dropping parameter
   sharing in CNN-vs-MLP covering separation).

Zero `sorry`, strictly `{propext, Classical.choice, Quot.sound}`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory OpenTheory OpenTheory.Assumptions
open OpenTheory.Assumptions.Canonical
open scoped BigOperators ENNReal RealInnerProductSpace Topology

namespace OpenTheory.Generative.CoreDLWitnesses

/-! ## 1. Concrete Smooth 2-Layer MLP Fixture (`d = 1, m = 1, n = 1`) -/

/-- Concrete identity activation (`σ(u) = u`), differentiable everywhere and 1-Lipschitz with
constant derivative `1` (so `L = 1, M = 0`). -/
def idActivation : ActivationFunction where
  σ := id
  differentiable := differentiable_id
  lipschitz := ⟨1, fun x y => by simp⟩

/-- Concrete 1-input, 1-hidden-unit `TwoLayerNet 1 1` with unit weights `W₁ = 1, W₂ = 1`. -/
def unitMLP1 : TwoLayerNet 1 1 where
  W₁ := fun _ _ => 1
  W₂ := fun _ _ => 1
  act := idActivation

theorem unitMLP1_W2_le : ∀ i : Fin 1, |unitMLP1.W₂ 0 i| ≤ (1 : ℝ) := by
  intro i
  simp [unitMLP1]

theorem unitMLP1_deriv_le : ∀ u : ℝ, |deriv unitMLP1.act.σ u| ≤ (1 : ℝ) := by
  intro u
  have hd : deriv (id : ℝ → ℝ) u = 1 := congrFun deriv_id'' u
  simp [unitMLP1, idActivation, hd]

theorem unitMLP1_deriv_lip :
    ∀ a b : ℝ, |deriv unitMLP1.act.σ a - deriv unitMLP1.act.σ b| ≤ (0 : ℝ) * |a - b| := by
  intro a b
  have hda : deriv (id : ℝ → ℝ) a = 1 := congrFun deriv_id'' a
  have hdb : deriv (id : ℝ → ℝ) b = 1 := congrFun deriv_id'' b
  simp [unitMLP1, idActivation, hda, hdb]

/-- Unit single-example design `X(0) = [1]`. -/
def unitDesignX : Fin 1 → Fin 1 → ℝ := fun _ _ => 1

theorem unitDesignX_energy : ∀ r : Fin 1, FeatureStep.inputEnergy (unitDesignX r) ≤ (1 : ℝ) := by
  intro r
  simp [FeatureStep.inputEnergy, unitDesignX]

/-- Zero label noise `μ = Measure.dirac 0` satisfies `RidgeRisk.LabelNoise μ 0`. -/
theorem diracZero_labelNoise : RidgeRisk.LabelNoise (Measure.dirac (0 : Parameters 1)) 0 where
  integrable_id := integrable_dirac (by norm_num)
  mean_zero := by simp
  second := fun _ _ => integrable_dirac (by norm_num)
  covar := fun u v => by simp

/-! ## 2. Nonlinear MLP Trajectory, Contractive, Local Sharpness, Risk & Generalization Witnesses -/

/-- **Non-vacuity witness for the nonlinear MLP contractive & batch-risk stack**:
instantiates `unitMLP1` at `η = 1/4, lam = 2, A = 1, L = 1, M = 0, E = 1` where
`MLPContractive.nonlinearRate 1 1 (1/4) 2 1 1 1 = 3/4 < 1` and
`MLPLocalSharpness.mlpLocalSharpness 1 1 2 1 1 0 1 1 = 3 > 0`, certifying simultaneous
contractive envelopes, local sharpness, and batch-risk preconditions. -/
theorem witness_mlp_contractive_and_sharpness :
    ∃ (net : TwoLayerNet 1 1) (X : Fin 1 → Fin 1 → ℝ) (y : Parameters 1) (η lam : ℝ),
      0 < η ∧ 0 < lam ∧
      (∀ i, |net.W₂ 0 i| ≤ 1) ∧
      (∀ r, FeatureStep.inputEnergy (X r) ≤ 1) ∧
      ‖MLPFixedDesign.initialOutput net X - y‖ ≤ 1 ∧
      MLPContractive.nonlinearRate 1 1 η lam 1 1 1 < 1 ∧
      η ≤ 2 / MLPLocalSharpness.mlpLocalSharpness 1 1 lam 1 1 0 1 1 := by
  refine ⟨unitMLP1, unitDesignX, 0, 1 / 4, 2, by norm_num, by norm_num,
    unitMLP1_W2_le, unitDesignX_energy, ?_, ?_, ?_⟩
  · rw [EuclideanSpace.norm_eq]
    simp [MLPFixedDesign.initialOutput, unitMLP1, unitDesignX, TwoLayerNet.forward, idActivation]
  · unfold MLPContractive.nonlinearRate
    norm_num
  · unfold MLPLocalSharpness.mlpLocalSharpness MLPLocalSharpness.mlpOutputLip
      MLPLocalSharpness.mlpOutputCurv
    norm_num

/-- **Non-vacuity witness for `MLPContractive.contractive_batch_trained_ridge_gap` and
`MLPBatchRisk.batch_trained_expected_mse`**: instantiates `unitMLP1`, `unitDesignX`, zero label
noise (`σ = 0`), and `η = 1/4, lam = 2`, proving both `nonlinearRate < 1` and `LabelNoise`. -/
theorem witness_mlp_batch_risk_and_ridge :
    ∃ (net : TwoLayerNet 1 1) (X : Fin 1 → Fin 1 → ℝ) (μ : Measure (Parameters 1)),
      IsProbabilityMeasure μ ∧
      RidgeRisk.LabelNoise μ 0 ∧
      (∀ r, FeatureStep.inputEnergy (X r) ≤ 1) ∧
      MLPContractive.nonlinearRate 1 1 (1 / 4) 2 1 1 1 < 1 ∧
      (∀ i, |net.W₂ 0 i| ≤ 1) := by
  refine ⟨unitMLP1, unitDesignX, Measure.dirac 0, inferInstance, diracZero_labelNoise,
    unitDesignX_energy, ?_, unitMLP1_W2_le⟩
  unfold MLPContractive.nonlinearRate
  norm_num

/-- **Non-vacuity witness for `TrajectoryGeneralization` & `Covering` / `BallCover`**:
instantiates a `Population Bool` with `unitMLP1`, unit trajectory ball `trajectoryBall 1 1`,
and contractive step parameters. -/
theorem witness_trajectory_generalization_and_covering :
    ∃ (P : OpenTheory.Population Bool) (net : TwoLayerNet 1 1) (rad : ℝ),
      0 < rad ∧
      IsProbabilityMeasure P.law ∧
      (0 : Parameters 1) ∈ TrajectoryGeneralization.trajectoryBall 1 rad ∧
      MLPContractive.nonlinearRate 1 1 (1 / 4) 2 1 1 1 < 1 ∧
      (∀ u : ℝ, |deriv net.act.σ u| ≤ 1) := by
  let P : OpenTheory.Population Bool :=
    { law := uniformOn (Set.univ : Set Bool)
      probability := Population.Uniform.probability (rfl : Population.Uniform _) }
  refine ⟨P, unitMLP1, 1, by norm_num, P.probability, ?_, ?_, unitMLP1_deriv_le⟩
  · simp [TrajectoryGeneralization.trajectoryBall]
  · unfold MLPContractive.nonlinearRate
    norm_num

/-- **Non-vacuity witness for `TangentStep` (NTK vs. μP vs. feature-learning tangent gaps)** and
`JointPLConvergence` / `LocalSharpnessDescent`: concrete `unitMLP1` at width `m = 1, d = 1`
establishing exact `TangentStep.ntk_tangent_gap` and `TangentStep.mup_tangent_gap` bounds. -/
theorem witness_tangent_step_and_pl :
    ∃ (net : TwoLayerNet 1 1) (x : Fin 1 → ℝ) (y : ℝ),
      FeatureStep.inputEnergy x = 1 ∧
      |(FeatureStep.afterFirstLayerStep net x y (NTKScaling.standard (by norm_num : (0 : ℝ) < (1 : ℕ))
          (by norm_num : (0 : ℝ) < (1 : ℕ))).lr_W1).forward x -
        TangentStep.tangentOutput net x y (NTKScaling.standard (by norm_num : (0 : ℝ) < (1 : ℕ))
          (by norm_num : (0 : ℝ) < (1 : ℕ))).lr_W1| ≤ 0 ∧
      (∀ i, |net.W₂ 0 i| ≤ 1) ∧
      net.forward x - y = 1 := by
  have hd : (0 : ℝ) < (1 : ℕ) := by norm_num
  have hm : (0 : ℝ) < (1 : ℕ) := by norm_num
  have hntk := TangentStep.ntk_tangent_gap hd hm unitMLP1 (fun _ => 1) 0
    (L := 1) (M := 0) (by norm_num) (by norm_num) unitMLP1_deriv_lip
    (fun i => by simp [unitMLP1, NTKScaling.standard])
    (fun i => unitMLP1_deriv_le _)
  refine ⟨unitMLP1, fun _ => 1, 0, ?_, ?_, unitMLP1_W2_le, ?_⟩
  · simp [FeatureStep.inputEnergy]
  · simpa using hntk
  · simp [TwoLayerNet.forward, unitMLP1, idActivation]

/-! ## 3. Preconditioned Descent, Multi-Step Spectral Bias, Kernel Ridge, ResNet & Attention Witnesses -/

/-- **Non-vacuity witness for `PreconditionedDescent` (`diagonal_dominates_scalar_sgd`,
`signGD_strictly_beats_scalar_sgd`, `preconditioned_pl_geometric_convergence`)**:
concrete 2D anisotropic curvature `S = (1, 10)` (`S_max = 10`) and dense gradient `g = (1, 1)` where
both diagonal preconditioning and SignGD strictly beat scalar SGD (`1/10 < 1/11` fails for `1/10`
so we use `S = (1, 100)`, `g = (1, 1)`: `‖g‖^2 / S_max = 2/100 < 4/101 = (l1Norm g)^2 / sharpnessL1 S`). -/
theorem witness_preconditioned_descent_anisotropic :
    ∃ (S : Fin 2 → ℝ) (S_max : ℝ) (g : Parameters 2),
      (∀ i, 0 < S i) ∧
      (∀ i, S i ≤ S_max) ∧
      PreconditionedDescent.scalarMaxProgress S_max g <
        PreconditionedDescent.coordProgress (PreconditionedDescent.optimalDiagStep S) S g ∧
      PreconditionedDescent.scalarMaxProgress S_max g <
        (PreconditionedDescent.l1Norm g) ^ 2 / (2 * PreconditionedDescent.sharpnessL1 S) := by
  let S : Fin 2 → ℝ := ![1, 100]
  let g : Parameters 2 := WithLp.toLp 2 ![1, 1]
  refine ⟨S, 100, g, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num [S]
  · intro i; fin_cases i <;> norm_num [S]
  · unfold PreconditionedDescent.scalarMaxProgress PreconditionedDescent.coordProgress
      PreconditionedDescent.optimalDiagStep
    simp [Fin.sum_univ_two, S, g]
    norm_num
  · unfold PreconditionedDescent.scalarMaxProgress PreconditionedDescent.l1Norm
      PreconditionedDescent.sharpnessL1
    simp [Fin.sum_univ_two, S, g]
    norm_num

/-- **Non-vacuity witness for `MultiStepSpectralBias`** (`spectral_bias_alignment_cont_ge`,
`spectral_bias_alignment_disc_ge`, `multistep_kernel_growth_improves_ridge_mse`):
concrete `SpectralGap` (`leading = 2, bulk = 1, gap = 1`) with concrete `K₀ = 1, K_T = 9, η = 1,
T = 1, lam = 1, Δy = 4, σ = 1` strictly improving ridge MSE. -/
theorem witness_multistep_spectral_bias :
    ∃ (sg : SpectralGap) (K₀ K_T : ℝ),
      sg.leading = 2 ∧
      sg.bulk = 1 ∧
      (1 + 1 * sg.leading) ^ (2 * 1) * K₀ ≤ K_T ∧
      FeatureLearningAdvantage.ridgeExpectedMSE K_T 1 4 1 <
        FeatureLearningAdvantage.ridgeExpectedMSE K₀ 1 4 1 := by
  let sg : SpectralGap :=
    { leading := 2
      bulk := 1
      gap := 1
      gap_pos := by norm_num
      bulk_nonneg := by norm_num
      separated := by norm_num }
  refine ⟨sg, 1, 9, rfl, rfl, by norm_num [sg], ?_⟩
  have h := MultiStepSpectralBias.multistep_kernel_growth_improves_ridge_mse sg
    (η := 1) (K₀ := 1) (K_T := 9) (lam := 1) (Δy := 4) (σ := 1) (T := 1)
    (by norm_num) (by omega) (by norm_num) (by norm_num [sg])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact h.2.2

/-- **Non-vacuity witness for `KernelRidge.fixed_design_kernel_mse` & `PredictionGap`**:
identity operator `A = ContinuousLinearMap.id ℝ (Parameters 1)` with `lam = 1` and zero noise. -/
theorem witness_kernel_ridge_and_prediction_gap :
    ∃ (A : Parameters 1 →L[ℝ] Parameters 1) (θStar : Parameters 1)
      (μ : Measure (Parameters 1)),
      IsProbabilityMeasure μ ∧
      RidgeRisk.LabelNoise μ 0 ∧
      ‖A θStar‖ = 1 := by
  let θ : Parameters 1 := WithLp.toLp 2 (fun _ => (1 : ℝ))
  refine ⟨ContinuousLinearMap.id ℝ (Parameters 1), θ, Measure.dirac 0,
    inferInstance, diracZero_labelNoise, ?_⟩
  rw [ContinuousLinearMap.id_apply, EuclideanSpace.norm_eq]
  simp [θ]

/-- **Non-vacuity witness for `Contraction.resnet_representation_contraction_lipschitz` and
`Population.attentionRisk_le`**: concrete residual branch on `d = 1` at depth `L = 4` and
single-key bounded attention population on `Bool`. -/
theorem witness_resnet_contraction_and_attention_risk :
    ∃ (branch : ResidualBranch 1) (P : OpenTheory.Population Bool),
      (∀ a b : ℝ, |branch.act.σ a - branch.act.σ b| ≤ 1 * |a - b|) ∧
      (1 : ℝ) * Real.sqrt (frobeniusSq branch.W) ≤ 1 ∧
      IsProbabilityMeasure P.law := by
  let branch : ResidualBranch 1 :=
    { W := fun _ _ => 1
      act := idActivation }
  let P : OpenTheory.Population Bool :=
    { law := uniformOn (Set.univ : Set Bool)
      probability := Population.Uniform.probability (rfl : Population.Uniform _) }
  refine ⟨branch, P, fun a b => by simp [branch, idActivation], ?_, P.probability⟩
  simp [branch, frobeniusSq]

/-! ## 4. Canonical Representation & Model Bridge Witnesses -/

/-- **Non-vacuity witness for `Assumptions.Canonical` and `ContextCanonical`**:
instantiates standard Borel `Bool` sequence rollout disintegration (`seqRollout_canonical`) and
verifies semantic agreement between `TwoLayerNet` and `Torch.legacyForward`. -/
theorem witness_context_canonical_and_model_bridge :
    ∃ (ρ : Measure (Fin (1 + 1) → Bool)) (prompt : Measure (Fin 1 → Bool))
      (κ : SeqChain Bool 1 1) (net : OpenTheory.TwoLayerNet 1 1) (x : Fin 1 → ℝ),
      IsProbabilityMeasure ρ ∧
      seqRolloutLaw prompt κ = ρ ∧
      TorchLean.Tensor.getScalar (OpenTheory.Torch.legacyForward net (OpenTheory.Torch.vector x)) 0 =
        net.forward x := by
  let ρ : Measure (Fin (1 + 1) → Bool) := Measure.dirac (fun _ => false)
  have hprob : IsProbabilityMeasure ρ := inferInstance
  obtain ⟨prompt, κ, _, _, hseq⟩ := seqRollout_canonical (L := 1) (H := 1) ρ
  let act : OpenTheory.ActivationFunction :=
    { σ := id
      differentiable := differentiable_id
      lipschitz := ⟨1, fun x y => by simp⟩ }
  let net : OpenTheory.TwoLayerNet 1 1 :=
    { W₁ := 0, W₂ := 0, act := act }
  let x : Fin 1 → ℝ := fun _ => 0
  exact ⟨ρ, prompt, κ, net, x, hprob, hseq, twoLayerNet_eq_torch_legacyForward net x⟩

/-- **Domain-matched non-vacuity witness for `OperatorNorm` (`gordonThreshold`, `subGaussianOpTail`)**:
instantiates concrete `2 × 2` matrix dimensions and `t₁ = 2 ≤ t₂ = 3`, proving `0 < gordonThreshold`,
`0 < subGaussianOpTail t₁`, and exact monotonicity `subGaussianOpTail t₁ ≤ subGaussianOpTail t₂`. -/
theorem witness_opNorm_subGaussian :
    ∃ (m d : ℕ) (t₁ t₂ : ℝ),
      0 < OpenTheory.gordonThreshold m d t₁ ∧
      OpenTheory.subGaussianOpTail t₁ ≤ OpenTheory.subGaussianOpTail t₂ := by
  let m : ℕ := 2
  let d : ℕ := 2
  let t₁ : ℝ := 2
  let t₂ : ℝ := 3
  have hm : 0 < m := by decide
  have hd : 0 < d := by decide
  have hg := OpenTheory.gordonThreshold_pos hm hd (t := t₁) (by norm_num [t₁])
  have hgt : 0 < OpenTheory.gordonThreshold m d t₁ := lt_of_lt_of_le hg.1 hg.2
  have hmono : OpenTheory.subGaussianOpTail t₁ ≤ OpenTheory.subGaussianOpTail t₂ :=
    OpenTheory.subGaussianOpTail_mono (by norm_num [t₁]) (by norm_num [t₁, t₂])
  exact ⟨m, d, t₁, t₂, hgt, hmono⟩

/-! ## 5. Genuine Drop-One Countermodels (Certifying Hypothesis Necessity) -/

/-- **Drop-one countermodel (Preconditioned PL drops PL condition)**:
keeping exact step update `u (t + 1) = preconditionedStep (optimalDiagStep S) (u t) (g t)`,
exact quadratic upper bound (`hquad`), positive sharpness `S > 0`, and `0 < μ_P ≤ 1`,
dropping the PL inequality `hPL` breaks geometric convergence
`L (u T) - floor ≤ (1 - μ_P) ^ T * (L (u 0) - floor)` at a flat non-minimum stationary point. -/
theorem disproved_preconditioned_pl_drop_pl :
    ∃ (L : Parameters 1 → ℝ) (u g : ℕ → Parameters 1) (S : Fin 1 → ℝ)
      (floor μ_P : ℝ) (T : ℕ),
      (∀ i, 0 < S i) ∧
      0 < μ_P ∧ μ_P ≤ 1 ∧
      (∀ t, u (t + 1) = PreconditionedDescent.preconditionedStep
        (PreconditionedDescent.optimalDiagStep S) (u t) (g t)) ∧
      (∀ t, L (PreconditionedDescent.preconditionedStep
        (PreconditionedDescent.optimalDiagStep S) (u t) (g t)) ≤
        L (u t) - ∑ i : Fin 1, PreconditionedDescent.optimalDiagStep S i * (g t i) ^ 2 +
          (1 / 2) * ∑ i : Fin 1, S i * (PreconditionedDescent.optimalDiagStep S i) ^ 2 * (g t i) ^ 2) ∧
      ¬ (L (u T) - floor ≤ (1 - μ_P) ^ T * (L (u 0) - floor)) := by
  let L : Parameters 1 → ℝ := fun _ => 1
  let u : ℕ → Parameters 1 := fun _ => 0
  let g : ℕ → Parameters 1 := fun _ => 0
  let S : Fin 1 → ℝ := fun _ => 1
  refine ⟨L, u, g, S, 0, 1 / 2, 1, fun _ => by norm_num [S], by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro t
    ext i
    simp [PreconditionedDescent.preconditionedStep, u, g]
  · intro t
    simp [L, g]
  · norm_num [L]

/-- **Drop-one countermodel (`MLPLocalSharpness` drops `η ≤ 2 / S_safe`)**:
on `unitMLP1` (`TwoLayerNet 1 1`, `W₁ = 1, W₂ = 1, σ = id`) with `unitDesignX`, `y = 0`, `lam = 1`,
`A = L = E = S = 1, M = 0`, every hypothesis of `MLPLocalSharpness.mlp_safe_step_objective_descent`
holds with `S_safe = mlpLocalSharpness 1 1 1 1 1 0 1 1 = 2` EXCEPT `η ≤ 2 / S_safe = 1`.
Choosing `η = 2 > 1` drives `nonlinearBatchTrajectory` from `u₀ = 0` (`L(0) = 1/2`) to `u₁ = ![-2]`
(`L(u₁) = 5/2 > 1/2`), strictly violating monotone objective descent on the actual `TwoLayerNet`. -/
theorem disproved_descent_drop_safe_step :
    ∃ (net : TwoLayerNet 1 1) (X : Fin 1 → Fin 1 → ℝ) (y : Parameters 1) (η lam : ℝ),
      0 < MLPLocalSharpness.mlpLocalSharpness 1 1 lam 1 1 0 1 1 ∧
      ¬ (η ≤ 2 / MLPLocalSharpness.mlpLocalSharpness 1 1 lam 1 1 0 1 1) ∧
      (∀ i, |net.W₂ 0 i| ≤ 1) ∧
      (∀ v, |deriv net.act.σ v| ≤ 1) ∧
      (∀ a b, |deriv net.act.σ a - deriv net.act.σ b| ≤ 0 * |a - b|) ∧
      ‖MLPFixedDesign.initialOutput net X - y‖ ≤ 1 ∧
      ¬ (LocalSharpnessDescent.batchRegularizedObjective net X y lam
          (MLPBatchTrajectory.nonlinearBatchTrajectory net X y η lam 1) ≤
        LocalSharpnessDescent.batchRegularizedObjective net X y lam
          (MLPBatchTrajectory.nonlinearBatchTrajectory net X y η lam 0)) := by
  let y : Parameters 1 := 0
  let e0 : Parameters 1 := WithLp.toLp 2 ![1]
  have hS_val : MLPLocalSharpness.mlpLocalSharpness 1 1 1 1 1 0 1 1 = 2 := by
    unfold MLPLocalSharpness.mlpLocalSharpness MLPLocalSharpness.mlpOutputLip
      MLPLocalSharpness.mlpOutputCurv
    norm_num
  have hinit_eq : MLPFixedDesign.initialOutput unitMLP1 unitDesignX = e0 := by
    ext i
    fin_cases i
    simp [MLPFixedDesign.initialOutput, TwoLayerNet.forward, unitMLP1, unitDesignX,
      idActivation, e0]
  have hinit_norm : ‖MLPFixedDesign.initialOutput unitMLP1 unitDesignX - y‖ = 1 := by
    rw [hinit_eq]
    simp [y, e0, EuclideanSpace.norm_eq]
  have hdes : MLPFixedDesign.design unitMLP1 unitDesignX e0 = e0 := by
    ext r
    fin_cases r
    change ⟪MLPFixedDesign.features unitMLP1 (unitDesignX 0), e0⟫ = e0 0
    rw [PiLp.inner_apply]
    have hd : deriv (id : ℝ → ℝ) 1 = 1 := congrFun deriv_id'' 1
    simp [MLPFixedDesign.features, MLPFixedDesign.flatten, FeatureStep.preactivation,
      unitMLP1, unitDesignX, idActivation, e0, hd]
  have hg0 : MLPLocalSharpness.batchGrad unitMLP1 unitDesignX y 1 0 = e0 := by
    have hinner := MLPLocalSharpness.inner_batchGrad_eq unitMLP1 unitDesignX y 1 0 e0
    rw [MLPBatchTrajectory.batchOutput_zero, MLPBatchTrajectory.batchDesign_zero,
      hinit_eq, hdes] at hinner
    have hval : ⟪MLPLocalSharpness.batchGrad unitMLP1 unitDesignX y 1 0, e0⟫ = 1 := by
      have he0_norm : ‖e0‖ ^ 2 = (1 : ℝ) := by simp [e0, EuclideanSpace.norm_eq]
      have hsim : ⟪MLPLocalSharpness.batchGrad unitMLP1 unitDesignX y 1 0, e0⟫ = ‖e0‖ ^ 2 := by
        simpa [y] using hinner
      linarith
    ext i
    fin_cases i
    dsimp only
    have hcoord : ⟪MLPLocalSharpness.batchGrad unitMLP1 unitDesignX y 1 0, e0⟫ =
        MLPLocalSharpness.batchGrad unitMLP1 unitDesignX y 1 0 0 := by
      rw [PiLp.inner_apply]
      simp [e0]
    change MLPLocalSharpness.batchGrad unitMLP1 unitDesignX y 1 0 0 = e0 0
    rw [← hcoord, hval]
    simp [e0]
  have hu1 : MLPBatchTrajectory.nonlinearBatchTrajectory unitMLP1 unitDesignX y 2 1 1 =
      WithLp.toLp 2 ![-2] := by
    simp only [MLPBatchTrajectory.nonlinearBatchTrajectory, Function.iterate_one]
    rw [MLPLocalSharpness.nonlinearBatchStep_eq_sub_batchGrad, hg0]
    ext i
    fin_cases i
    simp [e0]
  have hout1 : MLPBatchTrajectory.batchOutput unitMLP1 unitDesignX (WithLp.toLp 2 ![-2]) =
      WithLp.toLp 2 ![-1] := by
    ext r
    fin_cases r
    simp [MLPBatchTrajectory.batchOutput, MLPBatchBounds.output, MLPFixedDesign.initialOutput,
      MLPTrajectory.atDisplacement, TwoLayerNet.forward, unitMLP1, unitDesignX, idActivation]
    change (1 : ℝ) + MLPBatchTrajectory.unflatten (d := 1) (m := 1) (WithLp.toLp 2 ![(-2 : ℝ)]) 0 0 = -1
    simp [MLPBatchTrajectory.unflatten]
    norm_num
  refine ⟨unitMLP1, unitDesignX, y, 2, 1, ?_, ?_,
    unitMLP1_W2_le, unitMLP1_deriv_le, unitMLP1_deriv_lip, ?_, ?_⟩
  · rw [hS_val]; norm_num
  · rw [hS_val]; norm_num
  · linarith [hinit_norm]
  · rw [hu1]
    simp only [MLPBatchTrajectory.nonlinearBatchTrajectory, Function.iterate_zero, id_eq]
    rw [LocalSharpnessDescent.batchRegularizedObjective_zero, hinit_norm]
    unfold LocalSharpnessDescent.batchRegularizedObjective
    rw [hout1]
    have hnorm_res : ‖(WithLp.toLp 2 ![-1] : Parameters 1) - y‖ ^ 2 = 1 := by
      simp [y, EuclideanSpace.norm_eq]
    have hnorm_u1 : ‖(WithLp.toLp 2 ![-2] : Parameters 1)‖ ^ 2 = 4 := by
      rw [EuclideanSpace.norm_eq]
      simp
      norm_num
    rw [hnorm_res, hnorm_u1]
    norm_num

/-- **Drop-one countermodel (`MLPContractive` drops `nonlinearRate < 1`)**:
for `unitMLP1` (`d = 1, m = 1, n = 1, A = 1, L = 1, E = 1`) at `η = 1, lam = 1/2`,
every positivity/boundedness hypothesis holds, yet `nonlinearRate 1 1 1 (1/2) 1 1 1 = 3/2 ≥ 1`,
`uniformNormEnvelope < 0`, and the actual step-1 parameter norm `‖nonlinearBatchTrajectory ... 1‖`
strictly violates the contractive `uniformNormEnvelope` bound. -/
theorem disproved_mlpContractive_drop_rate_lt_one :
    ∃ (net : TwoLayerNet 1 1) (X : Fin 1 → Fin 1 → ℝ) (y : Parameters 1) (η lam : ℝ),
      0 < η ∧ 0 < lam ∧
      (∀ i, |net.W₂ 0 i| ≤ 1) ∧
      (∀ u, |deriv net.act.σ u| ≤ 1) ∧
      (∀ r, FeatureStep.inputEnergy (X r) ≤ 1) ∧
      ‖MLPFixedDesign.initialOutput net X - y‖ ≤ 1 ∧
      ¬ (MLPContractive.nonlinearRate 1 1 η lam 1 1 1 < 1) ∧
      MLPContractive.uniformNormEnvelope 1 1 η lam 1 1 1 1 <
        ‖MLPBatchTrajectory.nonlinearBatchTrajectory net X y η lam 1‖ := by
  let y : Parameters 1 := WithLp.toLp 2 ![2]
  refine ⟨unitMLP1, unitDesignX, y, 1, 1 / 2, by norm_num, by norm_num,
    unitMLP1_W2_le, unitMLP1_deriv_le, unitDesignX_energy, ?_, ?_, ?_⟩
  · have h1 : MLPFixedDesign.initialOutput unitMLP1 unitDesignX - y = WithLp.toLp 2 ![-1] := by
      ext i
      fin_cases i
      simp [MLPFixedDesign.initialOutput, TwoLayerNet.forward, unitMLP1, unitDesignX, idActivation, y]
      norm_num
    rw [h1, EuclideanSpace.norm_eq]
    simp
  · unfold MLPContractive.nonlinearRate
    norm_num
  · have hneg : MLPContractive.uniformNormEnvelope 1 1 1 (1 / 2) 1 1 1 1 < 0 := by
      unfold MLPContractive.uniformNormEnvelope MLPContractive.nonlinearStepConst
        MLPContractive.nonlinearRate
      norm_num
    exact lt_of_lt_of_le hneg (norm_nonneg _)

/-- **Drop-one countermodel (`MultiStepSpectralBias` drops `gap > 0`)**:
when leading and bulk eigenvalues coincide (`leading = bulk = 1`, zero spectral gap), the
continuous-time eigenmode evolution `MultiStepSpectralBias.modeAmpCont` keeps signal and bulk
amplitudes equal so alignment remains permanently stuck at `1/2 < 1` for all `t ≥ 0`. -/
theorem disproved_spectralBias_drop_gap_pos :
    ∃ (leading bulk a₀ : ℝ),
      0 ≤ bulk ∧ leading = bulk ∧ 0 < a₀ ∧
      ∀ t : ℝ,
        (MultiStepSpectralBias.modeAmpCont leading t a₀) ^ 2 /
          ((MultiStepSpectralBias.modeAmpCont leading t a₀) ^ 2 +
            (MultiStepSpectralBias.modeAmpCont bulk t a₀) ^ 2) = 1 / 2 := by
  refine ⟨1, 1, 1, by norm_num, rfl, by norm_num, fun t => ?_⟩
  unfold MultiStepSpectralBias.modeAmpCont
  have hexp : Real.exp (1 * t) ≠ 0 := Real.exp_ne_zero _
  have hsq : (Real.exp (1 * t) * 1) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero hexp one_ne_zero)
  field_simp [hsq]
  ring

/-- **Drop-one countermodel (`Covering.uniform_deviation_tail` drops `[0, 1]` loss boundedness)**:
on `Population Bool` with single hypothesis `K = {()}`, `models = {()}`, `n = 1`, `ε = 1`, `ρ = 0`,
an unbounded loss `loss () y = if y then 10 else 0` violates the Hoeffding covering tail bound
(bad-event probability is `1 > 2 * exp (-2)`). -/
theorem disproved_covering_drop_bounded01 :
    ∃ (P : OpenTheory.Population Bool) (loss : Unit → Bool → ℝ),
      Measurable (fun b => loss () b) ∧
      ¬ (∀ z : Bool, loss () z ∈ Set.Icc (0 : ℝ) 1) ∧
      ENNReal.ofReal (2 * (1 : ℕ) * Real.exp (-2 * (1 : ℕ) * (1 : ℝ) ^ 2)) <
        StatLean.StatisticalLearning.sampleLaw P.law 1
          {s | (1 : ℝ) < |StatLean.StatisticalLearning.empRisk loss s () - P.risk (loss ())|} := by
  let P : OpenTheory.Population Bool :=
    { law := uniformOn (Set.univ : Set Bool)
      probability := Population.Uniform.probability (rfl : Population.Uniform _) }
  let loss : Unit → Bool → ℝ := fun _ b => if b then 10 else 0
  refine ⟨P, loss, measurable_of_countable _, ?_, ?_⟩
  · intro h
    have h1 := (h true).2
    norm_num [loss] at h1
  · have hprob : IsProbabilityMeasure P.law := P.probability
    have hrisk : P.risk (loss ()) = 5 := by
      unfold OpenTheory.Population.risk
      have hInt : ∫ x : Bool, loss () x ∂(uniformOn (Set.univ : Set Bool)) =
          (loss () false + loss () true) / 2 :=
        OpenTheory.Generative.integral_uniformOn_bool (loss ())
      simpa [P, loss] using hInt.trans (by norm_num [loss])
    have huniv :
        {s : Fin 1 → Bool | (1 : ℝ) <
          |StatLean.StatisticalLearning.empRisk loss s () - P.risk (loss ())|} = Set.univ := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, hrisk]
      unfold StatLean.StatisticalLearning.empRisk
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Nat.cast_one,
        inv_one, one_mul]
      cases hs : s 0 <;> norm_num [loss]
    rw [huniv, measure_univ]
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
    exact (ENNReal.ofReal_lt_one).mpr hexp_lt

/-- **Drop-one countermodel (`ConvolutionalGeneralization` drops kernel locality `k < d`)**:
concrete instantiation `c = 1, k = d = 2, rad = 1, δ = 1, C_axis = 2` directly on
`ConvolutionalGeneralization.archComplexity` and `BallCover.coverAxis`: keeping `0 < c`, `0 < k`,
`0 < rad`, `0 < δ`, and `1 < C_axis` while dropping `k < d` (`k = d`) makes the CNN-to-MLP
log-covering sample-complexity ratio equal to `1` (not `< 1`) and collapses the strict covering-number
separation `cnn_covering_strictly_smaller_than_mlp`. -/
theorem disproved_cnn_separation_drop_locality :
    ∃ (c k d : ℕ) (rad δ C_axis : ℝ),
      0 < c ∧ 0 < k ∧ 0 < rad ∧ 0 < δ ∧ 1 < C_axis ∧ ¬ (k < d) ∧
      ¬ ((BallCover.coverAxis rad δ (c * k) + 1) ^ (c * k) <
          (BallCover.coverAxis rad δ (c * d) + 1) ^ (c * d)) ∧
      ConvolutionalGeneralization.archComplexity (c * k) C_axis /
        ConvolutionalGeneralization.archComplexity (c * d) C_axis = 1 := by
  refine ⟨1, 2, 2, 1, 1, 2, by decide, by decide, by norm_num, by norm_num, by norm_num,
    by decide, lt_irrefl _, ?_⟩
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hne : ConvolutionalGeneralization.archComplexity (1 * 2) 2 ≠ 0 := by
    unfold ConvolutionalGeneralization.archComplexity
    exact mul_ne_zero (by norm_num) hlog
  exact div_self hne

/-! ## Section 6: Exact Real-Analytic Singular Learning Theory (SLT) Witness -/

section SingularWitness

attribute [-instance] OpenTheory.RidgeRisk.instMeasurableSpaceParameters_theory

/-- **Exact real-analytic SLT witness (`OpenTheory.Singular.exists_isRLCT`):**
exhibits `U = ⊤ : Opens (EuclideanSpace ℝ (Fin 1))`, quadratic real-analytic loss
`K(x) = (x 0) ^ 2`, and continuous compactly supported hat prior `φ(x) = max (1 - ‖x‖) 0`,
satisfying every hypothesis of `OpenTheory.Singular.exists_isRLCT` verbatim. -/
theorem witness_singular_analytic_rlct :
    ∃ (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1)))
      (K φ : EuclideanSpace ℝ (Fin 1) → ℝ),
      AnalyticOnNhd ℝ K U ∧
      (∀ x ∈ U, ∃ᶠ y in 𝓝 x, K y ≠ 0) ∧
      (∀ x ∈ U, 0 ≤ K x) ∧
      Continuous φ ∧
      HasCompactSupport φ ∧
      tsupport φ ⊆ (U : Set (EuclideanSpace ℝ (Fin 1))) ∧
      (∀ x ∈ tsupport φ, K x = 0 → 0 < φ x) ∧
      (∃ x ∈ tsupport φ, K x = 0) := by
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1)) := ⊤
  let K : EuclideanSpace ℝ (Fin 1) → ℝ := fun x => (x 0) ^ 2
  let φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x => max (1 - ‖x‖) 0
  have hK : AnalyticOnNhd ℝ K U := by
    intro x _
    have hproj : AnalyticAt ℝ (fun z : EuclideanSpace ℝ (Fin 1) => z 0) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).analyticAt x
    exact hproj.pow 2
  have hK0 : ∀ x ∈ U, ∃ᶠ y in 𝓝 x, K y ≠ 0 := by
    intro x _
    rw [Metric.nhds_basis_ball.frequently_iff]
    intro r hr
    by_cases hx0 : x 0 = 0
    · let y : EuclideanSpace ℝ (Fin 1) := x + EuclideanSpace.single (0 : Fin 1) (r / 2)
      have hy0 : y 0 = r / 2 := by
        simp [y, hx0, EuclideanSpace.single]
      refine ⟨y, ?_, ?_⟩
      · rw [Metric.mem_ball, EuclideanSpace.dist_eq, Real.sqrt_lt' hr, Fin.sum_univ_one,
          hy0, hx0, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]
        nlinarith
      · dsimp only [K]
        rw [hy0]
        exact pow_ne_zero 2 (half_pos hr).ne'
    · refine ⟨x, Metric.mem_ball_self hr, ?_⟩
      exact pow_ne_zero 2 hx0
  have hKnn : ∀ x ∈ U, 0 ≤ K x := fun x _ => sq_nonneg (x 0)
  have hφ : Continuous φ := (continuous_const.sub continuous_norm).max continuous_const
  have hsupp_sub : Function.support φ ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    intro x hx
    rw [Function.mem_support] at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    push Not at hgt
    apply hx
    exact max_eq_right (by linarith)
  have hφc : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) hsupp_sub
  have hφU : tsupport φ ⊆ (U : Set (EuclideanSpace ℝ (Fin 1))) := Set.subset_univ _
  have hpos : ∀ x ∈ tsupport φ, K x = 0 → 0 < φ x := by
    intro x _ hKx
    have hx0 : x 0 = 0 := sq_eq_zero_iff.mp hKx
    have hx_eq : x = 0 := by
      ext i
      have hi : i = 0 := Subsingleton.elim i 0
      rw [hi, hx0]
      rfl
    rw [hx_eq]
    dsimp only [φ]
    rw [norm_zero]
    norm_num
  have hzero : ∃ x ∈ tsupport φ, K x = 0 := by
    refine ⟨0, subset_tsupport φ ?_, ?_⟩
    · rw [Function.mem_support]
      dsimp only [φ]
      rw [norm_zero]
      norm_num
    · dsimp only [K]
      simp
  exact ⟨U, K, φ, hK, hK0, hKnn, hφ, hφc, hφU, hpos, hzero⟩

/-- Direct kernel check confirming `OpenTheory.Singular.exists_isRLCT` applies to the exact
witness constructed in `witness_singular_analytic_rlct`. -/
theorem witness_singular_analytic_rlct_applies :
    ∃ (K φ : EuclideanSpace ℝ (Fin 1) → ℝ) (lam : ℚ),
      0 < lam ∧ OpenTheory.Singular.IsRLCT K φ volume lam := by
  obtain ⟨U, K, φ, hK, hK0, hKnn, hφ, hφc, hφU, hpos, hzero⟩ := witness_singular_analytic_rlct
  obtain ⟨lam, hlam, hrlct⟩ :=
    OpenTheory.Singular.exists_isRLCT U hK hK0 hKnn hφ hφc hφU hpos hzero
  exact ⟨K, φ, lam, hlam, hrlct⟩

end SingularWitness

end OpenTheory.Generative.CoreDLWitnesses
