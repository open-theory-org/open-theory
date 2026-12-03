import Specs.Generative.ModArithMaster
import Theory.Generative.SparseParityFeatureLearning
import Theory.Generative.ContinuousFeatureLearning
import Theory.Generative.MeasureStabilityTransfer
import Theory.Generative.SequenceArchSeparation
import Theory.Generative.ICLLinearAttentionGD
import Theory.Generative.DepthSeparationAndHierarchy
import Theory.Generative.GenerativeModelingTheory
import Bridge.Generative.EmpiricalBridgeCert
import Theory.Training.Dynamics.FeatureStep
import Theory.Representation.FeatureLearningAdvantage
import Theory.Training.Singular.PlateauEndToEnd
import Theory.Training.Dynamics.InContextRetrieval
import Theory.Learning.TransformerGeneralization
import Theory.Training.Dynamics.DeepResidualScaling
import Assumptions.Canonical
import Assumptions.Generative.ContextCanonical
import Theory.Generative.CoreDLWitnesses
import Bridge.Generative.BridgePropagation
import Theory.Training.Dynamics.MLPContractive
import Theory.Training.Dynamics.MLPLocalSharpness
import Theory.Training.Dynamics.LocalSharpnessDescent
import Theory.Training.Dynamics.JointPLConvergence
import Theory.Training.Dynamics.PreconditionedDescent
import Theory.Training.Dynamics.MultiStepSpectralBias
import Theory.Training.Dynamics.TangentStep
import Theory.Training.Dynamics.Contraction
import Theory.Learning.MLPBatchRisk
import Theory.Learning.TrajectoryGeneralization
import Theory.Learning.KernelRidge
import Theory.Learning.ConvolutionalGeneralization

/-! # Unified Multi-Rung Predictive Theory of Deep Learning

Top-layer `Specs` integration (`namespace OpenTheory.Specs.Generative.PredictiveTheoryMaster`)
uniting Rungs 1–5 of the OpenTheory predictive deep learning theory with the pre-existing core
training-dynamics, representation, singular-learning, attention/ICL, residual-depth, and
empirical-bridge library into a single kernel-checked predictive certificate
(`full_predictive_dl_theorem`), concrete joint non-vacuity witness
(`full_predictive_dl_nonvacuous_witness`), and cleanly typed Open Frontier targets (zero `sorry`,
strictly `{propext, Classical.choice, Quot.sound}`):

- **Rung 1 (Discrete Group Structure & Composition):**
  `Specs.Generative.ModArithMaster` (`task1_predictive_theorem` + `task2_predictive_theorem`,
  non-vacuously witnessed at `(p = 67, q = 3)`).
- **Rung 2 (End-to-End Unknown-Feature Discovery & Lazy/NTK Separation):**
  `Theory.Generative.SparseParityFeatureLearning` (Rung 2A discrete `S`-blind hypercube staircase
  discovery vs. fixed-feature / additive / CSQ lower bounds) +
  `Theory.Generative.ContinuousFeatureLearning` (Rung 2B continuous `ℝ^d` `w*`-blind zero-init μP
  alignment vs. vanishing `O(1/√m)` NTK / linear / fixed-rank subspace lower bounds + `TrainedRidge`
  & `PlateauEndToEnd` bridges) + pre-existing `FeatureStep`, `FeatureLearningAdvantage`, and
  `PlateauEndToEnd`.
- **Rung 3 (Variable-Length Sequences, Attention vs. SSM Separation & In-Context Learning):**
  `Theory.Generative.SequenceArchSeparation` (Rung 3A constant-width 2-layer causal softmax
  Induction Head with `O(K²)` params independent of `M` vs. `K^M ≤ |S|`, `M ≤ d_s`, and
  `M * (K - 1) ≤ d_s` SSM memory/dimension lower bounds + `Filter.Tendsto` / `ScaleContext`
  asymptotic separation) +
  `Theory.Generative.ICLLinearAttentionGD` (Rung 3B exact Bochner-integral population ICL MSE,
  `HasDerivAt` gradients, zero-init multi-step GD convergence + `1/N` emergent scaling law, and
  finite-`B` empirical ridge GD stability generalization) + pre-existing `InContextRetrieval` and
  `TransformerGeneralization`.
- **Rung 4 (Exponential Depth Separation, Hierarchy & Continuous-Space Zero-`[Fintype]` Transfer):**
  `Theory.Generative.DepthSeparationAndHierarchy` (Rung 4A Telgarsky `O(D)` vs. `Ω(2^D)` ReLU depth
  separation via `Models.Grammar.Arch` & `Zoo.mlp` with discrete `≥ 1/4` and continuous `L₁ ≥ 1/8`
  lower bounds + nonlinear hierarchical tree composition, `DeepResidualScaling` error propagation,
  Walsh degree-`< 2^D` `MSE ≥ 1` barrier, and bottom-up Hoeffding layerwise GD) +
  `Theory.Generative.MeasureStabilityTransfer` (Rung 4B zero-`[Fintype]` general measurable-space
  Bousquet–Elisseeff stability, PureDP Markov kernels, Hahn maximal-coupling TV / KL / `taskDist` /
  `n`-independent Wasserstein-1 `W₁` transfer) + pre-existing `DeepResidualScaling`.
- **Rung 5 (Generative Modeling, Group-DRO & End-to-End Empirical Bridge):**
  `Theory.Generative.GenerativeModelingTheory` (Rung 5B exact ELBO decomposition, KL-DPI/Pinsker,
  `W₁` decoder/prior pushforward bounds, T-step reverse-chain diffusion score bounds, exact
  Group-DRO mixture duality, sharp factor-`K` ERM-vs-DRO separation, worst-group PAC) +
  `Bridge.Generative.EmpiricalBridgeCert` (Rung 5A coupled product-space localization + ridge
  stability McDiarmid guarantee, strict `n`-independent vs. naive dataset-TV blowup separation,
  perturbed mod-17 and real digits-8x8 certificates, and explicit residual IID-vs-mixture
  untestability).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Matrix StatLean.StatisticalLearning
open scoped Classical ENNReal Topology

namespace OpenTheory.Specs.Generative.PredictiveTheoryMaster

open OpenTheory
open OpenTheory.Assumptions
open OpenTheory.Assumptions.Instances.RelabelledModularAddition
open OpenTheory.Assumptions.Instances.FoldedModularAddition
open OpenTheory.Plateau OpenTheory.HilbertSchmidt OpenTheory.RankTruncation
open OpenTheory.TruncationRisk OpenTheory.TruncationRank
open OpenTheory.Generative
open OpenTheory.Generative.CoupledStabilityAndRobustness
open OpenTheory.Generative.SparseParityFeatureLearning
open OpenTheory.Generative.ContinuousFeatureLearning
open OpenTheory.Generative.MeasureStabilityTransfer
open OpenTheory.Generative.DepthSeparationAndHierarchy
open OpenTheory.Generative.GenerativeModelingTheory
open OpenTheory.Bridge
open OpenTheory.Bridge.Generative.GroupLawTester
open OpenTheory.Bridge.Generative.EmpiricalBridgeCert
open OpenTheory.Specs.Generative.ModArithMaster

/-! ## Section 1: Rung 1 — Discrete Group Structure & Composition Certificate -/

/-- **Rung 1 Predictive Certificate (`Rung1DiscreteGroupCert`):**
Unites Task 1 (Relabelled Modular Addition) and Task 2 (Folded Modular Addition composition)
across all three tractable architecture families (`quadMLP`, `oneLayerAttention`, `selectiveSSM`),
covering identifiability, exact expressivity/cost, 4-optimizer gauge equivariance & implicit bias,
internal emergence dynamics, all-4-sampling minimax brackets, and π-invariant Bridge localization. -/
structure Rung1DiscreteGroupCert (p q : ℕ) [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (δ η wd a_lo a_hi ε : ℝ) : Prop where
  task1_all_archs :
    ∀ arch : TractableArch, Task1PredictiveCert arch p π_in δ η wd a_lo a_hi ε
  task2_all_archs :
    ∀ arch : TractableArch, Task2PredictiveCert arch p q π_in π_out δ η wd a_lo a_hi ε

/-- **Rung 1 Predictive Theorem:** proves `Rung1DiscreteGroupCert` for all primes `q < p` with
`17 ≤ p`, arbitrary relabellings `(π_in, π_out)`, and valid hyperparameter regimes. -/
theorem rung1_discrete_group_theorem {p q : ℕ} [NeZero p] [NeZero q]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hp17 : 17 ≤ p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    {δ η wd a_lo a_hi ε : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hη0 : 0 < η) (hη_half : η ≤ 1 / 2)
    (hwd0 : 0 < wd) (hηwd : η * (1 + wd) < 1)
    (ha_lo : 0 < a_lo) (ha_lt : a_lo < a_hi) (ha_hi_sq : a_hi ^ 2 < 1 / 2)
    (hε0 : 0 < ε) (hε_le : ε ≤ 1 / (6 * (p : ℝ))) :
    Rung1DiscreteGroupCert p q π_in π_out δ η wd a_lo a_hi ε where
  task1_all_archs arch :=
    have hε_half : ε < 1 / 2 := by
      have hp_real : (17 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp17
      have hdiv : 1 / (6 * (p : ℝ)) < 1 / 2 := by
        rw [one_div_lt_one_div (by linarith) (by norm_num)]
        linarith
      exact lt_of_le_of_lt hε_le hdiv
    task1_predictive_theorem hp hp17 π_in arch hδ0 hδ1 hη0 hη_half hwd0 hηwd ha_lo ha_lt ha_hi_sq hε0 hε_half
  task2_all_archs arch :=
    task2_predictive_theorem hp hq hqp hp17 π_in π_out arch hδ0 hδ1 hη0 hη_half hwd0 hηwd
      ha_lo ha_lt ha_hi_sq hε0 hε_le

/-! ## Section 2: Rung 2 — End-to-End Unknown-Feature Discovery & Lazy/NTK Separation -/

/-- **Rung 2 Predictive Certificate (`Rung2FeatureLearningCert`):**
Unites:
1. Discrete `S`-blind feature learning on sparse staircase parity (`SparseParityFeatureLearning`),
   including exact permutation equivariance, finite-sample generalization, and fixed-feature /
   CSQ lower bounds;
2. Continuous `ℝ^d` `w*`-blind zero-init μP feature alignment (`ContinuousFeatureLearning`),
   including vanishing `O(1/√m)` batch NTK drift and fixed-rank `1 - r/d` subspace lower bounds;
3. Core single-step μP/NTK dynamics (`FeatureStep`), representation alignment advantage
   (`FeatureLearningAdvantage`), and rank-1 singular learning plateau (`PlateauEndToEnd`). -/
structure Rung2FeatureLearningCert : Prop where
  discrete_s_blind_equivariance :
    ∀ {d n : ℕ} (k : ℕ) (π : Equiv.Perm (Fin d))
      (D : Fin n → (Fin d → ZMod 2) × ℝ) (τ : ℝ) (x : Fin d → ZMod 2),
      (trainedStaircaseNet k (permuteDataset π D) τ).forward
          (SparseParityFeatureLearning.embedBool (permuteInput π x)) =
        (trainedStaircaseNet k D τ).forward (SparseParityFeatureLearning.embedBool x)
  discrete_staircase_generalization :
    ∀ {d k n : ℕ}, 1 ≤ k → 1 ≤ d →
      ∀ (s : Fin k ↪ Fin d) (α : Fin k → ℝ) {B_f α_min ε δ : ℝ},
      0 < B_f → (∀ x, |staircaseTarget s α x| ≤ B_f) →
      0 < α_min → (∀ r : Fin k, α_min ≤ |α r|) →
      0 < ε → 0 < δ → 1 ≤ n →
      18 * B_f ^ 2 / α_min ^ 2 * Real.log (4 * ((k * d : ℕ) : ℝ) / δ) ≤ (n : ℝ) →
      2 * (k : ℝ) * B_f ^ 2 / ε * Real.log (4 * (k : ℝ) / δ) ≤ (n : ℝ) →
      1 - δ ≤
        (StatLean.StatisticalLearning.sampleLaw (SparseParityFeatureLearning.unifCube d) n).real
          {samples |
            (∀ j : Fin d,
              j ∈ staircaseSupport s ↔
                learnedWeightsAfter (labelSamples (staircaseTarget s α) samples) (α_min / 3) k j =
                  Real.pi / 2) ∧
            (popMSE
              (fun x => (trainedStaircaseNet k
                (labelSamples (staircaseTarget s α) samples) (α_min / 3)).forward
                  (SparseParityFeatureLearning.embedBool x))
              (staircaseTarget s α) ≤ ε)}
  discrete_fixed_feature_lower_bound :
    ∀ {d M k : ℕ} (hk1 : 1 ≤ k), k ≤ d →
      ∀ (α : Fin k → ℝ) (Φ : (Fin d → ZMod 2) → Fin M → ℝ) (W : (Fin k ↪ Fin d) → Fin M → ℝ),
      ∃ s : Fin k ↪ Fin d,
        (α ⟨k - 1, by omega⟩) ^ 2 * (1 - (M : ℝ) / (d.choose k : ℝ)) ≤
          popMSE (fun x => ∑ j : Fin M, W s j * Φ x j) (staircaseTarget s α)
  discrete_csq_lower_bound :
    ∀ {d Q k : ℕ} (queries : Fin Q → (Fin d → ZMod 2) → ℝ),
      (∀ t : Fin Q, cubeExpect (fun x => (queries t x) ^ 2) ≤ 1) →
      ∀ {τ : ℝ}, 0 < τ → (Q : ℝ) < τ ^ 2 * (d.choose k : ℝ) →
      ∃ S : Finset (Fin d), S.card = k ∧
        ∀ t : Fin Q, |cubeExpect (fun x => queries t x * SparseParityFeatureLearning.walshChar S x)| < τ
  continuous_mup_one_step_alignment :
    ∀ {d m n : ℕ}, 0 < m → 1 ≤ n →
      ∀ (P : Measure ((Fin d → ℝ) × ℝ)) [IsProbabilityMeasure P]
      (act : ActivationFunction), act.σ 0 = 0 →
      ∀ {α : ℝ}, 0 < α → deriv act.σ 0 = α →
      ∀ (s : Fin m → ℝ) (i : Fin m), 0 < s i →
      ∀ (wStar : Fin d → ℝ), vecNormSq wStar = 1 →
      ∀ {c₁ σ_g ε δ : ℝ}, 0 < c₁ → 0 < ε → ε ≤ 1 → 0 < δ →
      (∀ j : Fin d, Measurable (fun z : (Fin d → ℝ) × ℝ => z.2 * z.1 j)) →
      (∀ j : Fin d, Integrable (fun z : (Fin d → ℝ) × ℝ => z.2 * z.1 j) P) →
      (∀ j : Fin d, Integrable (fun z : (Fin d → ℝ) × ℝ => (z.2 * z.1 j - c₁ * wStar j) ^ 2) P) →
      (∀ j : Fin d, ∫ z, z.2 * z.1 j ∂P = c₁ * wStar j) →
      (∀ j : Fin d, ∫ z, (z.2 * z.1 j - c₁ * wStar j) ^ 2 ∂P ≤ σ_g ^ 2) →
      4 * (d : ℝ) * σ_g ^ 2 / (c₁ ^ 2 * ε * δ) ≤ (n : ℝ) →
      StatLean.StatisticalLearning.sampleLaw P n
          {S | ¬ (1 - ε ≤ cosSim
              ((afterBatchFirstLayerStep (blindZeroInitNet d m act (fun a => s a / (m : ℝ))) S
                (FeatureStep.featureLearningRate m)).W₁ i) wStar ∧
            vecNormSq (fun j =>
              normalizeVec ((afterBatchFirstLayerStep
                (blindZeroInitNet d m act (fun a => s a / (m : ℝ))) S
                (FeatureStep.featureLearningRate m)).W₁ i) j - wStar j) ≤ 2 * ε)} ≤
        ENNReal.ofReal δ
  continuous_ntk_drift_vanishes :
    (∀ {d m n : ℕ} (hd : 0 < (d : ℝ)) (hm : 0 < (m : ℝ))
      (net : TwoLayerNet d m) (S : Fin n → (Fin d → ℝ) × ℝ) (x : Fin d → ℝ) (i : Fin m)
      {L : ℝ}, 0 ≤ L →
      |net.W₂ 0 i| ≤ (NTKScaling.standard hd hm).init_std_W2 →
      (∀ k : Fin n, |deriv net.act.σ (FeatureStep.preactivation net (S k).1 i)| ≤ L) →
      |FeatureStep.preactivation
            (afterBatchFirstLayerStep net S (NTKScaling.standard hd hm).lr_W1) x i -
          FeatureStep.preactivation net x i| ≤
        ((1 / (n : ℝ)) * ∑ k : Fin n,
            |FeatureStep.outputResidual net (S k).1 (S k).2| * L *
              (vecNorm (S k).1 * vecNorm x)) / Real.sqrt (m : ℝ)) ∧
    (∀ C : ℝ, Tendsto (fun m : ℕ => C / Real.sqrt (m : ℝ)) atTop (𝓝 0))
  continuous_fixed_rank_lower_bound :
    ∀ {d r : ℕ}, 0 < d → ∀ (P_U : Matrix (Fin d) (Fin d) ℝ),
      IsOrthoProjector P_U → Matrix.trace P_U ≤ (r : ℝ) →
      ∃ wStar : Fin d → ℝ, vecNormSq wStar = 1 ∧
        ∀ (P_X : Measure (Fin d → ℝ)), IsIsotropicPop P_X →
          ∀ v : Fin d → ℝ, P_U.mulVec v = v →
            1 - (r : ℝ) / (d : ℝ) ≤ ∫ x, (vecDot v x - vecDot wStar x) ^ 2 ∂P_X
  core_featureStep_and_advantage :
    (∀ {d m : ℕ}, 0 < m → ∀ (net : TwoLayerNet d m) (x : Fin d → ℝ)
      (y α : ℝ) (s : Fin m → ℝ) (i : Fin m),
      net.forward x = 0 → net.W₂ 0 i = s i / (m : ℝ) →
      deriv net.act.σ (FeatureStep.preactivation net x i) = α →
      FeatureStep.preactivation
          (FeatureStep.afterFirstLayerStep net x y (FeatureStep.featureLearningRate m)) x i -
        FeatureStep.preactivation net x i =
        y * α * s i * FeatureStep.inputEnergy x) ∧
    (∀ {n m : ℕ} {K₀ K₁ lam Δy σ : ℝ},
      0 ≤ K₀ → K₀ < K₁ → 0 < lam →
      K₀ * σ ^ 2 < lam * Δy ^ 2 → K₁ * σ ^ 2 ≤ lam * Δy ^ 2 →
      ∀ (H₀ H₁ : Matrix (Fin n) (Fin m) ℝ) (P_tgt : Matrix (Fin m) (Fin m) ℝ),
      IsOrthoProjector P_tgt → frobeniusSq H₀ = frobeniusSq H₁ →
      0 < frobeniusSq H₀ → alignment H₀ P_tgt < alignment H₁ P_tgt →
      FeatureLearningAdvantage.ridgeExpectedMSE K₁ lam Δy σ <
          FeatureLearningAdvantage.ridgeExpectedMSE K₀ lam Δy σ ∧
        frobeniusSq (H₁ - H₁ * P_tgt) < frobeniusSq (H₀ - H₀ * P_tgt))
  singular_plateau_rankOne_bridge :
    ∀ {M N H : ℕ}, H ≤ M → H ≤ N → 1 < M → 1 < N → 1 < H →
      ∀ {s : ℝ}, 0 < s →
      ∀ (u : EuclideanSpace ℝ (Fin N)) (wStar : EuclideanSpace ℝ (Fin M)),
      vecNormSq u.ofLp = 1 → vecNormSq wStar.ofLp = 1 →
      (Tendsto (fun n : ℕ => ∫⁻ x, ENNReal.ofReal
          (n * HilbertSchmidt.hs (EuclideanSpace.basisFun (Fin M) ℝ)
            (trunc finrank_EN (Plateau.dataOp (rankOneTeacher s u.ofLp wStar.ofLp) n x)
              (s ^ 2 / 2) -
              toEuclideanLin (rankOneTeacher s u.ofLp wStar.ofLp)) ^ 2)
          ∂stdGaussian (EuclideanSpace ℝ (Fin N × Fin M)))
        atTop (𝓝 (ENNReal.ofReal ((M : ℝ) + N - 1)))) ∧
      (4 * (1 : ℤ) * ((M : ℤ) + (N : ℤ) - 1) + 4 ≤ RRR.rlct8 M N H 1)

/-- **Rung 2 Predictive Theorem:** proves `Rung2FeatureLearningCert` unconditionally by combining
`SparseParityFeatureLearning`, `ContinuousFeatureLearning`, `FeatureStep`,
`FeatureLearningAdvantage`, and `PlateauEndToEnd`. -/
theorem rung2_feature_learning_theorem : Rung2FeatureLearningCert := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d n k π D τ x
    exact trainedStaircaseNet_permute_equivariant k π D τ x
  · intro d k n hk hd s α B_f α_min ε δ hBf hbound hα_pos hα hε hδ hn hn1 hn2
    exact staircase_sample_complexity_generalization hk hd s α hBf hbound hα_pos hα hε hδ hn hn1 hn2
  · intro d M k hk1 hkd α Φ W
    exact fixed_feature_staircase_worstCase_mse_lower_bound hk1 hkd α Φ W
  · intro d Q k queries hunit τ hτ hQ
    exact csq_query_complexity_lower_bound queries hunit hτ hQ
  · intro d m n hm hn P _ act hact0 α hα hderiv s i hsi wStar hw c₁ σ_g ε δ
      hc₁ hε0 hε1 hδ hmeas hint hint2 hmean hvar hsample
    exact mup_one_step_continuous_alignment_prob hm hn P act hact0 hα hderiv s i hsi wStar hw
      hc₁ hε0 hε1 hδ hmeas hint hint2 hmean hvar hsample
  · exact ⟨fun hd hm net S x i L hL hW hσ =>
        batch_ntk_preactivation_step_le hd hm net S x i hL hW hσ,
      fun C => batch_ntk_preactivation_bound_tendsto_zero C⟩
  · intro d r hd P_U hP hrank
    exact (fixed_rank_subspace_worst_case_lower_bound hd P_U hP hrank).2
  · exact ⟨fun hm net x y α s i hf0 hW₂ hσ =>
        FeatureLearningAdvantage.feature_learning_preactivation_shift_exact
          hm net x y α s i hf0 hW₂ hσ,
      fun hK₀ hK hlam hsnr₀ hsnr₁ H₀ H₁ P_tgt hP hE hpos halign =>
        continuous_feature_learning_advantage_bridge
          hK₀ hK hlam hsnr₀ hsnr₁ H₀ H₁ P_tgt hP hE hpos halign⟩
  · intro M N H hHM hHN hM hN hH s hs_pos u wStar hu hw
    exact rankOne_single_index_plateau_end_to_end hHM hHN hM hN hH hs_pos u wStar hu hw

/-! ## Section 3: Rung 3 — Variable-Length Sequences, Attention vs. SSM Separation & ICL GD -/

/-- **Rung 3 Predictive Certificate (`Rung3SequencesICLCert`):**
Unites:
1. Variable-length Associative Recall architectural separation (`SequenceArchSeparation`):
   constant-width 2-layer causal softmax Induction Head (`O(K²)` params independent of `M`,
   exact retrieval decay and zero 0-1 error) vs. fixed-state (`K^M ≤ |S|`) and linear-readout
   (`M ≤ d_s`, `M * (K - 1) ≤ d_s`) SSM memory/dimension bottlenecks + unbounded `Filter.Tendsto`
   asymptotic separation as `M → ∞`;
2. End-to-end zero-initialized Gradient Descent learning In-Context Linear Regression
   (`ICLLinearAttentionGD`): exact closed-form Bochner-integral population ICL MSE, unique
   Bayes-optimal 1-step-GD mesa-optimizer `W*`, geometric convergence from `W₀ = 0`, emergent
   `O((d + σ²)/N)` scaling law, and finite-`B` empirical ridge GD stability generalization;
3. Core attention logit-margin trajectory growth (`InContextRetrieval`) and depth-scaled
   Transformer Lipschitz generalization (`TransformerGeneralization`). -/
structure Rung3SequencesICLCert : Prop where
  icl_logit_margin_growth :
    ∀ {n : ℕ} (η γ₀ Δ_g : ℝ) (scores₀ : Fin n → ℝ) (g_seq : ℕ → Fin n → ℝ)
      (mask : Fin n → Bool) (i_star : Fin n),
      0 ≤ η →
      (∀ j : Fin n, mask j = true → j ≠ i_star → scores₀ j ≤ scores₀ i_star - γ₀) →
      (∀ t : ℕ, ∀ j : Fin n, mask j = true → j ≠ i_star →
        g_seq t j ≤ g_seq t i_star - Δ_g) →
      ∀ (t : ℕ) (j : Fin n), mask j = true → j ≠ i_star →
        InContextRetrieval.scoreTrajectory η scores₀ g_seq t j ≤
          InContextRetrieval.scoreTrajectory η scores₀ g_seq t i_star -
            (γ₀ + (t : ℝ) * η * Δ_g)
  transformer_depth_scaled_lipschitz :
    ∀ {L : ℕ}, 0 < L → ∀ (c L_param : Fin L → ℝ) {c_0 L_0 : ℝ},
      0 ≤ c_0 → 0 ≤ L_0 →
      (∀ t, 0 ≤ c t) → (∀ t, 0 ≤ L_param t) →
      (∀ t, c t ≤ c_0 / (L : ℝ)) → (∀ t, L_param t ≤ L_0 / (L : ℝ)) →
      TransformerGeneralization.transformerStackLip L c L_param ≤
          L_0 * (1 + c_0 / (L : ℝ)) ^ L ∧
        TransformerGeneralization.transformerStackLip L c L_param ≤
          L_0 * Real.exp c_0
  induction_head_constant_width_recall :
    (∀ (K : ℕ) (β₁ β₂ : ℝ),
      (SequenceArchSeparation.twoLayerAttnCost
        (SequenceArchSeparation.inductionHeadAttn K β₁ β₂)).params =
        ((12 * K * K + 48 * K + 50 : ℕ) : ℝ≥0∞)) ∧
    (∀ {K M : ℕ} [NeZero K], 1 ≤ M → ∀ (β₁ β₂ : ℝ), 0 ≤ β₁ →
      0 < 1 - 2 * ((2 * M : ℝ) * Real.exp (-β₁)) →
      Real.log (2 * (M : ℝ)) / (1 - 2 * ((2 * M : ℝ) * Real.exp (-β₁))) < β₂ →
      ∀ (p : SequenceArchSeparation.UniqueQueryPrompt K M),
        SequenceArchSeparation.argmaxToken
          (SequenceArchSeparation.attnLogits
            (SequenceArchSeparation.inductionHeadAttn K β₁ β₂)
            (SequenceArchSeparation.arPromptSeq p)) =
          SequenceArchSeparation.arTarget p)
  ssm_memory_and_dim_lower_bounds :
    (∀ {K M : ℕ}, M ≤ K → ∀ {S : Type} [Fintype S]
      (m : SequenceArchSeparation.CausalRecurrentModel K S),
      (∀ p : SequenceArchSeparation.AssociativeRecallPrompt K M,
        SequenceArchSeparation.causalRecurrentPred m
          (SequenceArchSeparation.arPromptSeq p.toUniqueQuery) =
        SequenceArchSeparation.arTarget p.toUniqueQuery) →
      K ^ M ≤ Fintype.card S) ∧
    (∀ {K M d_s : ℕ}, 2 ≤ K → M ≤ K →
      ∀ (m : SequenceArchSeparation.LinearReadoutSSM K d_s),
      (∀ p : SequenceArchSeparation.AssociativeRecallPrompt K M,
        ∀ v : Fin K, v ≠ SequenceArchSeparation.arTarget p.toUniqueQuery →
          SequenceArchSeparation.linearSSMLogit m
            (SequenceArchSeparation.arPromptSeq p.toUniqueQuery) v <
          SequenceArchSeparation.linearSSMLogit m
            (SequenceArchSeparation.arPromptSeq p.toUniqueQuery)
            (SequenceArchSeparation.arTarget p.toUniqueQuery)) →
      M ≤ d_s) ∧
    (∀ {K M d_s : ℕ}, 2 ≤ K → M ≤ K →
      ∀ (m : SequenceArchSeparation.LinearReadoutSSM K d_s) (α : ℝ), α ≠ 0 →
      (∀ p : SequenceArchSeparation.AssociativeRecallPrompt K M, ∀ v : Fin K,
        SequenceArchSeparation.linearSSMLogit m
          (SequenceArchSeparation.arPromptSeq p.toUniqueQuery) v =
          if v = SequenceArchSeparation.arTarget p.toUniqueQuery then α else 0) →
      M * (K - 1) ≤ d_s)
  attention_vs_ssm_asymptotic_separation :
    ∀ (K : ℕ) [NeZero K], 2 ≤ K →
      ∀ (fam : SequenceArchSeparation.FixedAlphabetSSMFamily K),
      (∀ M : ℕ, 1 ≤ M → ∀ (vals : Fin M → Fin K) (q : Fin M),
        SequenceArchSeparation.argmaxToken
          (SequenceArchSeparation.indexedAttnLogits (Real.log (M : ℝ) + 1) vals q) = vals q) ∧
      Filter.Tendsto
        (fun M : ℕ =>
          Real.log (@Fintype.card (fam.S M) (fam.instFintype M) : ℝ) / ((K + 3 : ℕ) : ℝ))
        Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun M : ℕ => (fam.d_s M : ℝ) / ((K + 3 : ℕ) : ℝ))
        Filter.atTop Filter.atTop
  icl_linear_attention_pop_gd_and_scaling :
    (∀ {R : ICLLinearAttentionGD.ICLRegime} (M : ICLLinearAttentionGD.IsotropicICLMeasure R)
      {η : ℝ}, 0 < η → 2 * η * R.cEff ≤ 1 → ∀ (t : ℕ),
      ICLLinearAttentionGD.frobNormSq (R.popGDTraj η t - R.WStar) ≤
        (1 - η * (2 * R.cEff)) ^ t * ICLLinearAttentionGD.frobNormSq R.WStar ∧
      ICLLinearAttentionGD.iclPopMSE M (R.popGDTraj η t) - R.optMSE =
        R.cEff * (1 - 2 * η * R.cEff) ^ (2 * t) * ICLLinearAttentionGD.frobNormSq R.WStar) ∧
    (∀ (B : ICLLinearAttentionGD.ICLScaleBase) (T : ℕ → ℕ),
      (∀ N : ℕ, 1 ≤ N →
        Real.log ((B.d : ℝ) * (N : ℝ)) / (4 * B.uniformStep) ≤ (T N : ℝ)) →
      Filter.Tendsto
        (fun N : ℕ => if hN : 1 ≤ N then (N : ℝ) * (B.atContextLen N hN).optMSE else 0)
        Filter.atTop (𝓝 ((B.d : ℝ) * ((B.d : ℝ) + B.κ₄ - 2 + B.σ₂))) ∧
      Filter.Tendsto
        (fun N : ℕ =>
          if hN : 1 ≤ N then
            (B.atContextLen N hN).quadLoss
              ((B.atContextLen N hN).popGDTraj B.uniformStep (T N))
          else 0)
        Filter.atTop (𝓝 0))
  icl_finite_metaTask_empirical_gd_excess_risk :
    ∀ {d N B : ℕ} {Z : Type} [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z],
      1 ≤ B → ∀ (P : Measure Z) [IsProbabilityMeasure P]
      (bp : ICLLinearAttentionGD.BoundedPromptSpace d N Z) {lam η : ℝ},
      0 < lam → 0 < η → η * (lam + 2 * bp.R_Φ ^ 2) ≤ 1 → ∀ (T : ℕ)
      (W_ref : Matrix (Fin d) (Fin d) ℝ),
      ∫ S, StatLean.StatisticalLearning.risk P
            (fun W z => ICLLinearAttentionGD.iclPromptLoss W (bp.toPrompt z))
            (ICLLinearAttentionGD.empRidgeGDTraj (fun m => bp.toPrompt (S m)) lam η T)
          ∂(StatLean.StatisticalLearning.sampleLaw P B) ≤
        StatLean.StatisticalLearning.risk P
            (fun W z => ICLLinearAttentionGD.iclPromptLoss W (bp.toPrompt z)) W_ref +
          (lam / 2) * ICLLinearAttentionGD.frobNormSq W_ref +
          2 * (bp.lossLip lam) ^ 2 / (lam * (B : ℝ)) +
          bp.lossLip lam * bp.radiusW lam * Real.sqrt ((1 - η * lam) ^ T)

/-- **Rung 3 Predictive Theorem:** proves `Rung3SequencesICLCert` from `InContextRetrieval`,
`TransformerGeneralization`, `SequenceArchSeparation`, and `ICLLinearAttentionGD`. -/
theorem rung3_sequences_icl_theorem : Rung3SequencesICLCert := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n η γ₀ Δ_g scores₀ g_seq mask i_star hη hmargin₀ hgap t j hmj hj
    exact InContextRetrieval.logitMargin_trajectory_ge
      η γ₀ Δ_g scores₀ g_seq mask i_star hη hmargin₀ hgap t j hmj hj
  · intro L hL c L_param c_0 L_0 hc0 hL0 hc hLp hcb hLpb
    exact TransformerGeneralization.transformer_depth_scaled_lip_bound
      hL c L_param hc0 hL0 hc hLp hcb hLpb
  · refine ⟨fun K β₁ β₂ => SequenceArchSeparation.inductionHeadAttn_params_independent_of_M K β₁ β₂,
      fun {K M} _ hM β₁ β₂ hβ₁ hΔ hβ₂ p => ?_⟩
    exact (SequenceArchSeparation.inductionHead_zero_classification_error hM β₁ β₂ hβ₁ hΔ hβ₂ p).2
  · refine ⟨fun {K M} hMK {S} _ m hsolve => ?_,
      fun {K M d_s} hK hMK m hcls => ?_,
      fun {K M d_s} hK hMK m α hα hexact => ?_⟩
    · exact (SequenceArchSeparation.finiteState_ssm_card_lower_bound hMK m hsolve).1
    · exact SequenceArchSeparation.linearReadout_ssm_argmax_dim_lower_bound hK hMK m hcls
    · exact SequenceArchSeparation.linearReadout_ssm_exact_dim_lower_bound hK hMK m α hα hexact
  · intro K _ hK fam
    exact SequenceArchSeparation.attentionVsSSM_separation_fixed_alphabet K hK fam
  · refine ⟨fun {R} M {η} hη0 hη1 t => ?_, fun B T hT => ?_⟩
    · have h := ICLLinearAttentionGD.popGDTraj_convergence M hη0 hη1 t
      exact ⟨h.2.1, h.2.2.1⟩
    · exact ICLLinearAttentionGD.icl_emergent_scaling_law B T hT
  · intro d N B Z _ _ _ hB P _ bp lam η hlam hη0 hηL T W_ref
    exact ICLLinearAttentionGD.finiteMetaTask_empiricalGD_excess_risk_bound
      hB P bp hlam hη0 hηL T W_ref

/-! ## Section 4: Rung 4 — Exponential Depth Separation, Hierarchy & Continuous-Space Transfer -/

/-- **Rung 4 Predictive Certificate (`Rung4DepthAndContinuousTransferCert`):**
Unites:
1. Telgarsky exponential depth separation for ReLU networks (`O(D)` / `10` weight-shared params vs.
   `Ω(2^D)` shallow / depth-`(L+1)` discrete `≥ 1/4` & continuous `L₁ ≥ 1/8` lower bounds via
   `Models.Grammar.Arch` & `Zoo.mlp`) and nonlinear hierarchical compositional trees (doubly
   exponential `2^D` vs. `2^(2^D)` flat lookup, Walsh degree-`< 2^D` `MSE ≥ 1`, `DeepResidualScaling`
   layerwise error propagation, and Hoeffding bottom-up layerwise GD recovery)
   (`DepthSeparationAndHierarchy`);
2. Pre-existing `1/L`-scaled deep residual depth-independent exponential Lipschitz bound
   (`DeepResidualScaling`);
3. Zero-`[Fintype]` general measurable-space Bousquet–Elisseeff stability, PureDP Markov kernels,
   Hahn maximal-coupling `n`-independent TV transfer, and continuous metric `n`-independent
   Wasserstein-1 (`W₁`) trained-learner transfer (`MeasureStabilityTransfer`). -/
structure Rung4DepthAndContinuousTransferCert : Prop where
  telgarsky_exponential_depth_separation :
    (∀ {D m : ℕ}, 2 ≤ D → m + 1 ≤ 2 ^ (D - 2) → ∀ (net : ShallowReLUNet m),
      OpenTheory.Grammar.Arch.numParams (sawtoothABI D) ≤ 12 * D ∧
      (∫ x in Set.Icc (0 : ℝ) 1,
        |evalArch1D (sawtoothArch D) (sawtoothPack D) x - sawtooth D x| = 0) ∧
      2 ^ (D - 1) - (m + 1) ≤ dyadicMisclassCount D net.eval ∧
      (1 / 4 : ℝ) ≤ dyadicMisclassRate D net.eval ∧
      (1 / 8 : ℝ) ≤ ∫ x in Set.Icc (0 : ℝ) 1, |net.eval x - sawtooth D x|) ∧
    (∀ {D L m : ℕ}, 2 ≤ D → (m + 1) ^ (L + 1) ≤ 2 ^ (D - 2) → ∀ (net : DeepReLUNet1D L m),
      2 ^ (D - 1) - (m + 1) ^ (L + 1) ≤ dyadicMisclassCount D net.eval ∧
      (1 / 4 : ℝ) ≤ dyadicMisclassRate D net.eval ∧
      (1 / 8 : ℝ) ≤ ∫ x in Set.Icc (0 : ℝ) 1, |net.eval x - sawtooth D x|)
  hierarchical_composition_and_flat_barrier :
    (∀ {D : ℕ} (spec : HierTreeSpec D), spec.IsSignTree →
      (hierTreeCost D).params = (spec.paramCount : ℝ≥0∞) ∧
      (hierTreeReLUCost D).params ≤ ((9 * 2 ^ D : ℕ) : ℝ≥0∞) ∧
      (∀ x : HBool D, spec.evalReLU (DepthSeparationAndHierarchy.embedBool x) =
        spec.eval (DepthSeparationAndHierarchy.embedBool x))) ∧
    (∀ {D : ℕ} (spec : HierTreeSpec D), spec.IsSignTree →
      ∀ {f : HBool D → ℝ}, IsDegreeLtFullPoly D f →
      (1 : ℝ) ≤ hypercubeMean (fun x =>
        (f x - spec.eval (DepthSeparationAndHierarchy.embedBool x)) ^ 2)) ∧
    (∀ (D : ℕ) (spec : HierTreeSpec D),
      Fintype.card (HBool D) = 2 ^ (2 ^ D) ∧
      Module.finrank ℝ (HBool D → ℝ) = 2 ^ (2 ^ D) ∧
      spec.paramCount = 2 ^ D ∧
      spec.paramCount < 2 ^ (2 ^ D))
  deep_residual_depth_independent_lipschitz :
    ∀ {d L : ℕ}, 0 < L → ∀ (branches : ℕ → ResidualBranch d) (L_σ : ℕ → ℝ) {c : ℝ},
      0 ≤ c → (∀ t < L, 0 ≤ L_σ t) →
      (∀ t < L, ∀ a b : ℝ,
        |(branches t).act.σ a - (branches t).act.σ b| ≤ L_σ t * |a - b|) →
      (∀ t < L, L_σ t * Real.sqrt (frobeniusSq (branches t).W) ≤ c) →
      ∀ x y : Fin d → ℝ,
        l2Norm (fun i =>
            DeepResidualScaling.deepResidual L branches (1 / (L : ℝ)) x i -
              DeepResidualScaling.deepResidual L branches (1 / (L : ℝ)) y i) ≤
          Real.exp c * l2Norm (fun j => x j - y j)
  general_bousquet_elisseeff_stability :
    ∀ {n : ℕ}, 1 ≤ n → ∀ {Z Θ : Type} [MeasurableSpace Z]
      (P : Measure Z) [IsProbabilityMeasure P]
      (A : (Fin n → Z) → Θ) (loss : Θ → Z → ℝ) {B β : ℝ},
      Measurable (fun p : (Fin n → Z) × Z => loss (A p.1) p.2) →
      (∀ θ z, 0 ≤ loss θ z ∧ loss θ z ≤ B) →
      UniformLossStable A loss β →
      |∫ S, (StatLean.StatisticalLearning.risk P loss (A S) -
            StatLean.StatisticalLearning.empRisk loss S (A S))
          ∂(StatLean.StatisticalLearning.sampleLaw P n)| ≤ β
  general_pureDPKernel_generalization :
    ∀ {n : ℕ}, 1 ≤ n → ∀ {Z Θ : Type} [MeasurableSpace Z] [MeasurableSpace Θ]
      (P : Measure Z) [IsProbabilityMeasure P]
      (K : Kernel (Fin n → Z) Θ) [IsMarkovKernel K]
      (loss : Θ → Z → ℝ) {B ε_dp : ℝ},
      0 ≤ ε_dp →
      Measurable (Function.uncurry loss) →
      (∀ θ z, 0 ≤ loss θ z ∧ loss θ z ≤ B) →
      PureDPKernel K ε_dp →
      |∫ S, (∫ θ, (StatLean.StatisticalLearning.risk P loss θ -
              StatLean.StatisticalLearning.empRisk loss S θ) ∂(K S))
          ∂(StatLean.StatisticalLearning.sampleLaw P n)| ≤
        B * (Real.exp ε_dp - 1)
  general_ridge_tv_n_independent_transfer :
    ∀ {n : ℕ}, 1 ≤ n → ∀ {Z Θ : Type} [MeasurableSpace Z]
      (ρ ρ' : Measure Z) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ']
      (A : (Fin n → Z) → Θ) (loss : Θ → Z → ℝ) {B C wd ε : ℝ},
      0 ≤ C → 0 < wd →
      Measurable (fun p : (Fin n → Z) × Z => loss (A p.1) p.2) →
      (∀ θ z, 0 ≤ loss θ z ∧ loss θ z ≤ B) →
      UniformLossStable A loss (C / ((n : ℝ) * wd)) →
      (Probability.tvDist ρ ρ').toReal ≤ ε →
      |∫ S', StatLean.StatisticalLearning.risk ρ' loss (A S')
          ∂(StatLean.StatisticalLearning.sampleLaw ρ' n) -
        ∫ S, StatLean.StatisticalLearning.risk ρ loss (A S)
          ∂(StatLean.StatisticalLearning.sampleLaw ρ n)| ≤
        (B + C / wd) * ε
  general_ridge_wasserstein1_n_independent_transfer :
    ∀ {n : ℕ}, 1 ≤ n → ∀ {Z Θ : Type} [PseudoMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
      (ρ ρ' : Measure Z) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ']
      (A : (Fin n → Z) → Θ) (loss : Θ → Z → ℝ) {B C wd : ℝ} {L_z : NNReal},
      0 ≤ C → 0 < wd →
      Measurable (fun p : (Fin n → Z) × Z => loss (A p.1) p.2) →
      Measurable (fun p : Z × Z => edist p.1 p.2) →
      (∀ θ z, 0 ≤ loss θ z ∧ loss θ z ≤ B) →
      (∀ θ, LipschitzWith L_z (loss θ)) →
      MetricLipschitzStable A loss (C / ((n : ℝ) * wd)) →
      Probability.wasserstein1 ρ ρ' ≠ ⊤ →
      |∫ S', StatLean.StatisticalLearning.risk ρ' loss (A S')
          ∂(StatLean.StatisticalLearning.sampleLaw ρ' n) -
        ∫ S, StatLean.StatisticalLearning.risk ρ loss (A S)
          ∂(StatLean.StatisticalLearning.sampleLaw ρ n)| ≤
        ((L_z : ℝ) + C / wd) * (Probability.wasserstein1 ρ ρ').toReal

/-- **Rung 4 Predictive Theorem:** proves `Rung4DepthAndContinuousTransferCert` from
`DepthSeparationAndHierarchy`, `DeepResidualScaling`, and `MeasureStabilityTransfer`. -/
theorem rung4_depth_and_continuous_transfer_theorem :
    Rung4DepthAndContinuousTransferCert := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun hD hm net => telgarsky_exponential_depth_separation_shallow hD hm net,
      fun hD hmL net => telgarsky_exponential_depth_separation_deep hD hmL net⟩
  · exact ⟨fun spec hs => hierTree_compositional_upper_bound spec hs,
      fun spec hs f hf => (hierTree_low_degree_orthogonality_and_mse spec hs hf).2.2,
      fun D spec => hierTree_vs_flatLookup_doubly_exponential D spec⟩
  · intro d L hL branches L_σ c hc hLσ hLip hW x y
    exact DeepResidualScaling.deepResidualChain_depth_independent_exp_bound
      hL branches L_σ hc hLσ hLip hW x y
  · intro n hn Z Θ _ P _ A loss B β hmeas hbound hstab
    have habs : ∀ θ z, |loss θ z| ≤ B := fun θ z => by
      rw [abs_of_nonneg (hbound θ z).1]
      exact (hbound θ z).2
    exact uniformStability_expected_genGap_le_bounded hn P A loss hmeas habs hstab
  · intro n hn Z Θ _ _ P _ K _ loss B ε_dp hε hmeas hbound hdp
    exact pureDPKernel_expected_genGap_le_general hn P K loss hε hmeas hbound hdp
  · intro n hn Z Θ _ ρ ρ' _ _ A loss B C wd ε hC hwd hmeas hbound hstab htv
    exact ridge_trained_learner_n_independent_near_transfer_general
      hn ρ ρ' A loss hC hwd hmeas hbound hstab htv
  · intro n hn Z Θ _ _ _ ρ ρ' _ _ A loss B C wd L_z hC hwd hmeas hmeas_edist hbound hlip hmstab hw_fin
    exact ridge_trained_learner_wasserstein1_n_independent_transfer
      hn ρ ρ' A loss hC hwd hmeas hmeas_edist hbound hlip hmstab hw_fin

/-! ## Section 5: Rung 5 — Generative Modeling, Group-DRO & End-to-End Empirical Bridge -/

/-- **Rung 5 Predictive Certificate (`Rung5GenerativeDROAndBridgeCert`):**
Unites:
1. Generative modeling (`GenerativeModelingTheory`): exact ELBO decomposition, `W₁`
   pushforward/decoder shift bound, and T-step reverse-chain diffusion score-error TV bound;
2. Multi-distribution Group-DRO (`GenerativeModelingTheory`): sharp factor-`K` ERM-vs-DRO
   separation (`∀ K ≥ 2`) and worst-group PAC generalization;
3. End-to-end Empirical Bridge (`EmpiricalBridgeCert`): coupled product-space localization + ridge
   stability McDiarmid guarantee, strict `n`-independent vs. naive dataset-TV blowup ratio (`→ ∞`),
   and explicit residual IID-vs-mixture untestability. -/
structure Rung5GenerativeDROAndBridgeCert : Prop where
  elbo_exact_identity :
    ∀ {X Z Θ Φ : Type} [Fintype X] [Fintype Z] [MeasurableSpace X] [MeasurableSpace Z]
      [MeasurableSingletonClass X] [MeasurableSingletonClass Z]
      (ctx : GenLatentContext X Z Θ Φ) (θ : Θ) (φ : Φ)
      [IsProbabilityMeasure ctx.dataLaw] [IsProbabilityMeasure ctx.latentPrior]
      [IsMarkovKernel (ctx.decoder θ)] [IsMarkovKernel (ctx.encoder φ)],
      (∀ x z, 0 < dataProb ctx x → 0 < encoderProb ctx φ x z →
        0 < priorProb ctx z ∧ 0 < decoderProb ctx θ z x) →
      discreteExpectedLogLik ctx θ =
          discreteELBO ctx θ φ + discretePosteriorKL ctx θ φ ∧
        discreteMarginalKL ctx θ + discretePosteriorKL ctx θ φ =
          -discreteEntropy ctx - discreteELBO ctx θ φ
  wasserstein1_decoder_and_prior :
    ∀ {Z X : Type} [PseudoEMetricSpace Z] [MeasurableSpace Z]
      [PseudoEMetricSpace X] [MeasurableSpace X]
      (μ ν : Measure Z) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      {L : NNReal} {g₁ g₂ : Z → X},
      Measurable g₁ → Measurable g₂ → LipschitzWith L g₁ →
      ∀ {δ : ℝ≥0∞}, (∀ z : Z, edist (g₁ z) (g₂ z) ≤ δ) →
      Probability.wasserstein1 (μ.map g₁) (ν.map g₂) ≤
        (L : ℝ≥0∞) * Probability.wasserstein1 μ ν + δ
  diffusion_reverse_chain_score_bound :
    ∀ {E Θ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [MeasurableSpace E] [BorelSpace E]
      (ctx : GenDiffContext E Θ) (θ : Θ)
      (p₀ q₀ : Measure E) [IsProbabilityMeasure p₀] [IsProbabilityMeasure q₀]
      (pStep qStep : ℕ → Kernel E E)
      [∀ t, IsMarkovKernel (pStep t)] [∀ t, IsMarkovKernel (qStep t)]
      (T : ℕ) (τ : ℕ → ℝ),
      ctx.toMetric.toMeas.dataLaw = markovChainMarginal p₀ pStep T →
      ctx.toMetric.toMeas.genLaw θ = markovChainMarginal q₀ qStep T →
      ∀ {ε_prior : ℝ}, 0 ≤ ε_prior →
      InformationTheory.klDiv p₀ q₀ ≤ ENNReal.ofReal ε_prior →
      ∀ {ε_step : ℕ → ℝ}, (∀ t < T, 0 ≤ ε_step t) →
      (∀ t < T,
        InformationTheory.klDiv (markovChainMarginal p₀ pStep t ⊗ₘ pStep t)
          (markovChainMarginal p₀ pStep t ⊗ₘ qStep t) ≤
        ctx.timeWeight (τ t) *
          ∫⁻ x, ENNReal.ofReal (‖ctx.scoreNet θ (τ t) x - ctx.trueScore (τ t) x‖ ^ 2)
            ∂(markovChainMarginal p₀ pStep t)) →
      (∀ t < T,
        ctx.timeWeight (τ t) *
          ∫⁻ x, ENNReal.ofReal (‖ctx.scoreNet θ (τ t) x - ctx.trueScore (τ t) x‖ ^ 2)
            ∂(markovChainMarginal p₀ pStep t) ≤ ENNReal.ofReal (ε_step t)) →
      (Probability.tvDist ctx.toMetric.toMeas.dataLaw (ctx.toMetric.toMeas.genLaw θ)).toReal ≤
        Real.sqrt ((ε_prior + ∑ t ∈ Finset.range T, ε_step t) / 2)
  group_dro_factorK_separation :
    ∀ (K : ℕ) [NeZero K], 2 ≤ K →
      (factorKSepContext K).worstGroupEnnRisk false =
          (Fintype.card (Fin K) : ℝ≥0∞) * uniformAvgEnnRisk (factorKSepContext K) false ∧
        uniformAvgEnnRisk (factorKSepContext K) false <
          uniformAvgEnnRisk (factorKSepContext K) true ∧
        (factorKSepContext K).worstGroupEnnRisk true <
          (factorKSepContext K).worstGroupEnnRisk false
  group_dro_worstGroup_pac :
    ∀ {G X Y O Θ : Type} [Fintype G] [Nonempty G]
      [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ}
      (ctx : MultiDistContext G X Y O Θ n)
      [∀ g, IsProbabilityMeasure (ctx.populations g)]
      [∀ g, IsMarkovKernel (ctx.tasks g)]
      [∀ g, IsProbabilityMeasure (ctx.samplings g)],
      (∀ g : G, Sampling.IID (ctx.groupLaw g) (ctx.samplings g)) →
      ∀ (𝓗 : Finset Θ), 𝓗.Nonempty →
      (∀ θ ∈ 𝓗, ∀ z : X × Y, groupPointLoss ctx θ z ∈ Set.Icc (0 : ℝ) 1) →
      (∀ θ ∈ 𝓗, Measurable (groupPointLoss ctx θ)) →
      ∀ {ε δ : ℝ}, 0 < ε → 0 < δ → δ < 1 →
      ⌈Real.log (2 * (Fintype.card G : ℝ) * (𝓗.card : ℝ) / δ) / (2 * ε ^ 2)⌉₊ ≤ n →
      ENNReal.ofReal (1 - δ) ≤
        multiGroupSampleLaw ctx
          {D | (∀ g : G, ∀ θ ∈ 𝓗, |groupEmpRisk ctx (D g) θ - groupRisk ctx g θ| ≤ ε) ∧
               (∀ θ ∈ 𝓗, |worstGroupEmpRisk ctx D θ - worstGroupRisk ctx θ| ≤ ε) ∧
               (∀ θ_hat ∈ 𝓗,
                  (∀ θ ∈ 𝓗, worstGroupEmpRisk ctx D θ_hat ≤ worstGroupEmpRisk ctx D θ) →
                  ∀ θ ∈ 𝓗, worstGroupRisk ctx θ_hat ≤ worstGroupRisk ctx θ + 2 * ε)}
  empirical_bridge_e2e_coupled :
    ∀ {n m_loc : ℕ}, 1 ≤ n →
      ∀ {X Y O Θ U 𝒬 : Type}
      [Fintype X] [Fintype Y]
      [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace 𝒬]
      [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
      (s_emp : Setting X Y O Θ U n) (Q : Measure 𝒬) (f : X → Y),
      ResidualAssumptions s_emp Q f →
      ∀ {check : (X → Y) → 𝒬 → Prop} {R : Set (X → Y)} {c : ℝ≥0∞}, c ≠ ⊤ →
      LocalToGlobal s_emp.population Q check R c →
      MeasurableSet {q | ¬ check f q} →
      ∀ (A : (Fin n → X × Y) → Θ) {B C wd b τ t η : ℝ},
      0 < C → 0 < wd → 0 ≤ t → 0 ≤ η →
      (∀ θ z, 0 ≤ s_emp.pointLoss θ z ∧ s_emp.pointLoss θ z ≤ B) →
      UniformLossStable A s_emp.pointLoss (C / ((n : ℝ) * wd)) →
      (∀ g ∈ R,
        ∫ S, risk (dataLaw s_emp.population (Kernel.deterministic g (measurable_of_countable g)))
            s_emp.pointLoss (A S)
          ∂(sampleLaw (dataLaw s_emp.population
            (Kernel.deterministic g (measurable_of_countable g))) n) ≤ b) →
      ((sampleLaw Q m_loc).prod s_emp.sampling)
          {p | Bridge.Accepts check f τ p.1 ∧
            b + (B + C / wd) * (c * ENNReal.ofReal (τ + t)).toReal + η < s_emp.risk (A p.2)} ≤
        ENNReal.ofReal (Real.exp (-2 * (m_loc : ℝ) * t ^ 2)) +
        ENNReal.ofReal (Real.exp (-2 * (n : ℝ) * wd ^ 2 * η ^ 2 / C ^ 2))
  empirical_bridge_ridge_beats_naive_tv :
    ∀ {B C wd ε : ℝ}, 0 < B → 0 ≤ C → 0 < wd → 0 < ε →
      Tendsto (fun n : ℕ => (B * ((n : ℝ) + 1) * ε) / ((B + C / wd) * ε)) atTop atTop
  empirical_bridge_residual_untestable :
    ∀ {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (m : ℕ)
      {laws : Set (Measure (X × Y))} {M : Measure (Measure (X × Y))} [IsProbabilityMeasure M]
      {S : Measure (Fin m → X × Y)},
      (∀ᵐ ρ ∂M, ρ ∈ laws ∧ IsProbabilityMeasure ρ) →
      Sampling.MixtureOfIID M S →
      ∀ {φ : (Fin m → X × Y) → ℝ≥0∞}, Measurable φ → (∀ d, φ d ≤ 1) →
      ∀ {α : ℝ≥0∞},
      (∀ ρ ∈ laws, IsProbabilityMeasure ρ → (∫⁻ d, φ d ∂sampleLaw ρ m) ≤ α) →
      (∫⁻ d, φ d ∂S) ≤ α

/-- **Rung 5 Predictive Theorem:** proves `Rung5GenerativeDROAndBridgeCert` from
`GenerativeModelingTheory` and `EmpiricalBridgeCert`. -/
theorem rung5_generative_dro_and_bridge_theorem : Rung5GenerativeDROAndBridgeCert := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X Z Θ Φ _ _ _ _ _ _ ctx θ φ _ _ _ _ hpos
    have h := elbo_exact_decomposition ctx θ φ hpos
    exact ⟨h.1, h.2.1⟩
  · intro Z X _ _ _ _ μ ν _ _ L g₁ g₂ hg₁ hg₂ hlip δ hδ
    exact wasserstein1_decoder_error_and_prior_shift μ ν hg₁ hg₂ hlip hδ
  · intro E Θ _ _ _ _ ctx θ p₀ q₀ _ _ pStep qStep _ _ T τ hdata hgen
      ε_prior hεp hprior ε_step hεs hlocal hscore
    exact (genDiff_scoreError_tv_and_expectation_bound ctx θ p₀ q₀ pStep qStep T τ hdata hgen
      hεp hprior hεs hlocal hscore).1
  · intro K _ hK
    have h := multiDist_erm_vs_dro_factorK_separation K hK
    exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  · intro G X Y O Θ _ _ _ _ n ctx _ _ _ hiid 𝓗 h𝓗 hrange hmeas ε δ hε hδ hδ1 hn
    exact multiDist_worstGroup_pac_bound ctx hiid 𝓗 h𝓗 hrange hmeas hε hδ hδ1 hn
  · intro n m_loc hn X Y O Θ U 𝒬 _ _ _ _ _ _ _ _ s_emp Q f hres check R c hc hL hE A
      B C wd b τ t η hC hwd ht hη hbound hstab hR
    exact empirical_bridge_end_to_end_guarantee
      hn s_emp Q f hres hc hL hE A hC hwd ht hη hbound hstab hR
  · intro B C wd ε hB hC hwd hε
    exact ridge_vs_naive_tv_ratio_tendsto_atTop hB hC hwd hε
  · intro X Y _ _ m laws M _ S hM hS φ hφ hφ1 α hLevel
    exact empirical_dataset_iid_vs_mixture_untestable m hM hS hφ hφ1 hLevel

/-! ## Section 6: Unified Multi-Rung Certificate, Joint Non-Vacuity Witness & Open Frontiers -/

/-- **Unified Multi-Rung Predictive Theory of Deep Learning Certificate (`FullPredictiveDLCert`):**
Combines all five rungs (Rung 1 discrete group structure & composition, Rung 2 discrete + continuous
end-to-end unknown-feature discovery & lazy/NTK/CSQ separation, Rung 3 attention/ICL & Transformer
generalization, Rung 4 Telgarsky exponential ReLU depth separation + hierarchical composition +
zero-`[Fintype]` general measurable-space stability/TV/`W₁` transfer, and Rung 5 generative
ELBO/diffusion/Group-DRO & coupled empirical Bridge certification) into one structured certificate. -/
structure FullPredictiveDLCert (p q : ℕ) [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (δ η wd a_lo a_hi ε : ℝ) : Prop where
  rung1 : Rung1DiscreteGroupCert p q π_in π_out δ η wd a_lo a_hi ε
  rung2 : Rung2FeatureLearningCert
  rung3 : Rung3SequencesICLCert
  rung4 : Rung4DepthAndContinuousTransferCert
  rung5 : Rung5GenerativeDROAndBridgeCert

/-- **Unified Multi-Rung Predictive Theory of Deep Learning Theorem
(`full_predictive_dl_theorem`):**
Proves all five rungs simultaneously with zero `sorry` and strictly standard Lean axioms
`{propext, Classical.choice, Quot.sound}`. -/
theorem full_predictive_dl_theorem {p q : ℕ} [NeZero p] [NeZero q]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hp17 : 17 ≤ p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    {δ η wd a_lo a_hi ε : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hη0 : 0 < η) (hη_half : η ≤ 1 / 2)
    (hwd0 : 0 < wd) (hηwd : η * (1 + wd) < 1)
    (ha_lo : 0 < a_lo) (ha_lt : a_lo < a_hi) (ha_hi_sq : a_hi ^ 2 < 1 / 2)
    (hε0 : 0 < ε) (hε_le : ε ≤ 1 / (6 * (p : ℝ))) :
    FullPredictiveDLCert p q π_in π_out δ η wd a_lo a_hi ε where
  rung1 :=
    rung1_discrete_group_theorem hp hq hqp hp17 π_in π_out
      hδ0 hδ1 hη0 hη_half hwd0 hηwd ha_lo ha_lt ha_hi_sq hε0 hε_le
  rung2 := rung2_feature_learning_theorem
  rung3 := rung3_sequences_icl_theorem
  rung4 := rung4_depth_and_continuous_transfer_theorem
  rung5 := rung5_generative_dro_and_bridge_theorem

/-- Structured joint non-vacuity witness instantiating concrete non-vacuous regimes across
Rungs 1, 2A, 2B, 3A, 3B, 4A, 4B, 5A, and 5B simultaneously. -/
structure FullPredictiveDLWitness : Prop where
  rung1_p67_wellposed :
    WellPosedSetting (foldedModAddSetting 67 3 1 1 3500)
  rung1_to_5_cert :
    FullPredictiveDLCert 67 3
      (1 : Equiv.Perm (ZMod 67)) (1 : Equiv.Perm (ZMod 3))
      (1 / 10) (1 / 4) (1 / 2) (1 / 4) (1 / 2) (1 / 600)
  rung2a_d32_k3_separation :
    ∀ (s : Fin 3 ↪ Fin 32) (b : ℝ) (g : Fin 32 → ZMod 2 → ℝ)
      (Φ : (Fin 32 → ZMod 2) → Fin 2480 → ℝ) (W : (Fin 3 ↪ Fin 32) → Fin 2480 → ℝ)
      (queries : Fin 49 → (Fin 32 → ZMod 2) → ℝ),
      (∀ t : Fin 49, cubeExpect (fun x => (queries t x) ^ 2) ≤ 1) →
      ((99 / 100 : ℝ) ≤
        (StatLean.StatisticalLearning.sampleLaw (SparseParityFeatureLearning.unifCube 32) 6000).real
          {samples |
            (∀ j : Fin 32,
              j ∈ staircaseSupport s ↔
                learnedWeightsAfter (labelSamples (staircaseTarget s (fun _ => 1)) samples)
                  (1 / 3) 3 j = Real.pi / 2) ∧
            (popMSE
              (fun x => (trainedStaircaseNet 3
                (labelSamples (staircaseTarget s (fun _ => 1)) samples) (1 / 3)).forward
                  (SparseParityFeatureLearning.embedBool x))
              (staircaseTarget s (fun _ => 1)) ≤ (1 / 10 : ℝ)) ∧
            (popZeroOneRisk
              (fun x => (trainedStaircaseNet 3
                (labelSamples (staircaseTarget s (fun _ => 1)) samples) (1 / 3)).forward
                  (SparseParityFeatureLearning.embedBool x))
              (staircaseTarget s (fun _ => 1)) = 0)}) ∧
      ((2 : ℝ) ≤ popMSE (fun x => b + ∑ j : Fin 32, g j (x j)) (staircaseTarget s (fun _ => 1))) ∧
      (∃ s_adv : Fin 3 ↪ Fin 32,
        (1 / 2 : ℝ) ≤
          popMSE (fun x => ∑ j : Fin 2480, W s_adv j * Φ x j)
            (staircaseTarget s_adv (fun _ => 1)))
  rung2b_r8_continuous_mup :
    StatLean.StatisticalLearning.sampleLaw witnessDataLaw8 3200
        {S | ¬ ((1 - (1 / 10 : ℝ)) ≤ cosSim
            ((afterBatchFirstLayerStep
              (blindZeroInitNet 8 16 arctanActivation (fun _ => (1 : ℝ) / 16)) S
              (FeatureStep.featureLearningRate 16)).W₁ 0) (stdBasisVec 0) ∧
          vecNormSq (fun j =>
            normalizeVec ((afterBatchFirstLayerStep
              (blindZeroInitNet 8 16 arctanActivation (fun _ => (1 : ℝ) / 16)) S
              (FeatureStep.featureLearningRate 16)).W₁ 0) j - stdBasisVec 0 j) ≤
            2 * (1 / 10 : ℝ))} ≤ ENNReal.ofReal (1 / 10)
  rung3a_associative_recall_8_8 :
    ∀ {S : Type} [Fintype S] (mFin : SequenceArchSeparation.CausalRecurrentModel 8 S),
      (∀ p : SequenceArchSeparation.AssociativeRecallPrompt 8 8,
        SequenceArchSeparation.causalRecurrentPred mFin
          (SequenceArchSeparation.arPromptSeq p.toUniqueQuery) =
        SequenceArchSeparation.arTarget p.toUniqueQuery) →
      ∀ {d_s d_exact : ℕ} (mArg : SequenceArchSeparation.LinearReadoutSSM 8 d_s),
      (∀ p : SequenceArchSeparation.AssociativeRecallPrompt 8 8,
        ∀ v : Fin 8, v ≠ SequenceArchSeparation.arTarget p.toUniqueQuery →
          SequenceArchSeparation.linearSSMLogit mArg
            (SequenceArchSeparation.arPromptSeq p.toUniqueQuery) v <
          SequenceArchSeparation.linearSSMLogit mArg
            (SequenceArchSeparation.arPromptSeq p.toUniqueQuery)
            (SequenceArchSeparation.arTarget p.toUniqueQuery)) →
      ∀ (mEx : SequenceArchSeparation.LinearReadoutSSM 8 d_exact) (α : ℝ), α ≠ 0 →
      (∀ p : SequenceArchSeparation.AssociativeRecallPrompt 8 8, ∀ v : Fin 8,
        SequenceArchSeparation.linearSSMLogit mEx
          (SequenceArchSeparation.arPromptSeq p.toUniqueQuery) v =
          if v = SequenceArchSeparation.arTarget p.toUniqueQuery then α else 0) →
      (SequenceArchSeparation.twoLayerAttnCost
        (SequenceArchSeparation.inductionHeadAttn 8 5 6)).params = (1202 : ℝ≥0∞) ∧
      16777216 ≤ Fintype.card S ∧ 8 ≤ d_s ∧ 56 ≤ d_exact
  rung3b_icl_linear_attn_d4_N16 :
    ICLLinearAttentionGD.witnessRegime4x16.WStar =
        ((16 / 21 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) ∧
      ICLLinearAttentionGD.iclPopMSE
        (ICLLinearAttentionGD.gaussHermite6ICLMeasure 4 16 (by omega) (by omega))
        (ICLLinearAttentionGD.witnessRegime4x16.popGDTraj (1 / 4) 6) < 1
  rung4a_telgarsky_depth6_and_hierTree3 :
    (∀ net : ShallowReLUNet 10,
      OpenTheory.Grammar.Arch.numParams (sawtoothABI 6) = 70 ∧
      (1 / 4 : ℝ) ≤ dyadicMisclassRate 6 net.eval ∧
      (1 / 8 : ℝ) ≤ ∫ x in Set.Icc (0 : ℝ) 1, |net.eval x - sawtooth 6 x|) ∧
    (∀ (b : ℝ) (wt : Fin 8 → ℝ),
      witnessTree3.paramCount = 8 ∧
      Fintype.card (HBool 3) = 256 ∧
      (1 : ℝ) ≤ hypercubeMean (fun x =>
        ((b + ∑ i : Fin 8, wt i * pm1 (x i)) -
          witnessTree3.eval (DepthSeparationAndHierarchy.embedBool x)) ^ 2))
  rung4b_continuous_real_pureDP :
    |∫ S, (∫ θ, (StatLean.StatisticalLearning.risk (unifInterval 0)
            (clampedSqLossOn (id : ℝ → ℝ)) θ -
          StatLean.StatisticalLearning.empRisk (clampedSqLossOn (id : ℝ → ℝ)) S θ)
          ∂(continuousMixtureDPKernel 10 S))
        ∂(StatLean.StatisticalLearning.sampleLaw (unifInterval 0) 10)| ≤
      Real.exp (1 / 2) - 1
  rung5b_elbo_and_dro_zmod2 :
    ∃ (ctx : GenLatentContext (ZMod 2) (ZMod 2) Unit Unit) (θ φ : Unit) (ε : ℝ),
      0 < ε ∧ 0 < Probability.tvDist ctx.dataLaw (ctx.marginalGen θ) ∧
      discreteMarginalKL ctx θ + discretePosteriorKL ctx θ φ =
        -discreteEntropy ctx - discreteELBO ctx θ φ
  rung5a_perturbed_mod17_empirical_bridge :
    ∀ (π : Equiv.Perm (ZMod 17)) (f_emp : ZMod 17 × ZMod 17 → ZMod 17),
      ((sampleLaw (uniformOn (Set.univ : Set (ZMod 17 × ZMod 17 × ZMod 17))) 400000000000).prod
          (perturbedModAdd17Setting π f_emp).sampling)
          {p | Bridge.Accepts relabelGroupCheck f_emp 0 p.1 ∧
            (8008 / 10000 : ℝ) < (perturbedModAdd17Setting π f_emp).risk (ridgeLearner17 π p.2)} ≤
        ENNReal.ofReal (1 / 10) ∧
      ((8008 / 10000 : ℝ) < (16 / 17 : ℝ))

/-- **Joint Multi-Rung Concrete Non-Vacuity Witness (`full_predictive_dl_nonvacuous_witness`):**
Proves `FullPredictiveDLWitness` with zero `sorry` and strictly standard axioms. -/
theorem full_predictive_dl_nonvacuous_witness : FullPredictiveDLWitness := by
  have hp67 : Nat.Prime 67 := by decide
  have hq3 : Nat.Prime 3 := by decide
  have hw1 := task1_and_task2_nonvacuous_p67_witness
  have hcert :
      FullPredictiveDLCert 67 3
        (1 : Equiv.Perm (ZMod 67)) (1 : Equiv.Perm (ZMod 3))
        (1 / 10) (1 / 4) (1 / 2) (1 / 4) (1 / 2) (1 / 600) :=
    full_predictive_dl_theorem hp67 hq3 (by decide) (by decide)
      (1 : Equiv.Perm (ZMod 67)) (1 : Equiv.Perm (ZMod 3))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hw1.1, hcert, ?_, continuous_r8_feature_learning_witness.1, ?_, ?_, ?_,
    continuous_real_pureDP_witness, ?_, ?_⟩
  · intro s b g Φ W queries hunit
    have h2 := witness_d32_k3_feature_learning_vs_lazy_separation s b g Φ W queries hunit
    exact ⟨h2.1, h2.2.1, h2.2.2.1⟩
  · intro S _ mFin hFin d_s d_exact mArg hArg mEx α hα hEx
    have h3a := SequenceArchSeparation.associative_recall_concrete_witness_8_8
      mFin hFin mArg hArg mEx α hα hEx
    exact ⟨h3a.1, h3a.2.2.2.1, h3a.2.2.2.2.1, h3a.2.2.2.2.2⟩
  · have h3b := ICLLinearAttentionGD.icl_concrete_witness_d4_N16
    exact ⟨h3b.1, h3b.2.2.2.2.2⟩
  · refine ⟨fun net => ?_, fun b wt => ?_⟩
    · have ht := witness_telgarsky_depth6_width10 net
      exact ⟨ht.1, ht.2.2.2.2.1, ht.2.2.2.2.2⟩
    · have hh := witness_hierTree_depth3_dim8_separation
        (f := fun x : HBool 3 => b + ∑ i : Fin 8, wt i * pm1 (x i))
        (linearModel_isDegreeLtFullPoly (D := 3) (by decide) b wt) b wt
      exact ⟨hh.1, hh.2.1, hh.2.2.2.2.2⟩
  · rcases witness_genLatent_elbo_pinsker_zmod2 with ⟨ctx, θ, φ, ε, _, hε, htv, helbo, _⟩
    exact ⟨ctx, θ, φ, ε, hε, htv, helbo⟩
  · intro π f_emp
    have h5 := perturbedModAdd17_end_to_end_cert π f_emp
    exact ⟨h5.1, h5.2.1⟩

/-! ### Open Frontier Conjecture Targets (Formally Typed `Prop`, Zero `sorry`) -/

/-- **Open Frontier (Continuous Multi-Index Joint SGD):**
Unrestricted joint multi-step SGD (updating both `W₁` and `W₂` simultaneously without layerwise
stage splitting) recovers an arbitrary `r`-dimensional continuous multi-index target
`g_star (U *ᵥ x)` on isotropic `ℝ^d` in `O(d · poly(r, 1/ε, log(1/δ)))` samples. Tracked as a
formally typed open frontier `Prop` (zero `sorry`). -/
def OpenFrontier_ContinuousMultiIndex_JointMultiStepSGD (d m r : ℕ) : Prop :=
  ∃ (C : ℝ) (α_exp : ℕ), 0 < C ∧
    ∀ (P_X : Measure (Fin d → ℝ)) [IsProbabilityMeasure P_X]
      (U : Matrix (Fin r) (Fin d) ℝ) (g_star : (Fin r → ℝ) → ℝ)
      {ε δ : ℝ}, 0 < ε → 0 < δ →
      ∀ (n : ℕ),
        C * (d : ℝ) * ((r : ℝ) ^ α_exp) / (ε ^ 2 * δ) ≤ (n : ℝ) →
        ∃ (net_train : (Fin n → (Fin d → ℝ) × ℝ) → TwoLayerNet d m),
          StatLean.StatisticalLearning.sampleLaw
            (P_X.map (fun x => (x, g_star (U.mulVec x)))) n
            {S | ε < ∫ x, ((net_train S).forward x - g_star (U.mulVec x)) ^ 2 ∂P_X} ≤
          ENNReal.ofReal δ

/-- **Open Frontier (Minimax Continuous Wasserstein-1 Trained-Learner Transfer Lower Bound):**
Sharp matching continuous-space minimax lower bound showing that `(L_z + C / wd) * W₁(ρ, ρ')`
is tight up to universal constants for `MetricLipschitzStable` learners under Wasserstein-1 shift.
Tracked as a formally typed open frontier `Prop` (zero `sorry`). -/
def OpenFrontier_Wasserstein1_StabilityTransfer_MinimaxLower : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (L_z : NNReal) (C wd : ℝ), 0 < (L_z : ℝ) → 0 < C → 0 < wd →
    ∀ (ε : ℝ), 0 < ε →
      ∃ (ρ ρ' : Measure ℝ) (_ : IsProbabilityMeasure ρ) (_ : IsProbabilityMeasure ρ')
        (A : (Fin n → ℝ) → ℝ) (loss : ℝ → ℝ → ℝ),
        (∀ θ, LipschitzWith L_z (loss θ)) ∧
        MetricLipschitzStable A loss (C / ((n : ℝ) * wd)) ∧
        (Probability.wasserstein1 ρ ρ').toReal ≤ ε ∧
        c * ((L_z : ℝ) + C / wd) * ε ≤
          |∫ S', StatLean.StatisticalLearning.risk ρ' loss (A S')
              ∂(StatLean.StatisticalLearning.sampleLaw ρ' n) -
            ∫ S, StatLean.StatisticalLearning.risk ρ loss (A S)
              ∂(StatLean.StatisticalLearning.sampleLaw ρ n)|

/-! ## Section 7: Core Nonlinear MLP, Adaptive Preconditioning, Spectral Bias, Kernel & L3 Canonical Certificate -/

/-- **Core Nonlinear 2-Layer MLP, Dynamics, Kernel & L3 Canonical Certificate
(`CoreNonlinearMLPAndDynamicsCert`):**
Unites the kept core non-SLT deep-learning stack alongside Rungs 1–5:
1. Horizon-free contractive nonlinear 2-layer MLP ridge gap (`MLPContractive`),
2. Derived local-sharpness adaptive step descent (`MLPLocalSharpness`),
3. Horizon-free out-of-sample trajectory-ball generalization (`TrajectoryGeneralization`),
4. Anisotropic SignGD strict speedup & diagonal preconditioned PL convergence (`PreconditionedDescent`),
5. Multi-step µP spectral bias kernel growth & ridge MSE reduction (`MultiStepSpectralBias`),
6. Kernel ridge dual fixed-design MSE (`KernelRidge`),
7. CNN vs. dense MLP exact `(k / d)` sample-complexity separation (`ConvolutionalGeneralization`),
8. L3 sibling context canonical representations & exact `Grammar.Arch`/`Torch`/`Exact`/`TwoLayerNet`
   bridges (`ContextCanonical`). -/
structure CoreNonlinearMLPAndDynamicsCert : Prop where
  contractive_mlp_ridge_gap :
    ∀ {d m n : ℕ} (net : TwoLayerNet d m) (X : Fin n → Fin d → ℝ)
      (y : Parameters n) (η lam : ℝ) {A L M E S : ℝ},
      0 < n → 0 < lam → 0 < η →
      0 ≤ A → 0 ≤ L → 0 ≤ M → 0 ≤ E → 0 ≤ S →
      MLPContractive.nonlinearRate m n η lam A L E < 1 →
      η * (Ridge.smoothness (MLPFixedDesign.design net X) (n : ℝ)⁻¹ lam : ℝ) ^ 2 < 2 * lam →
      (∀ i, |net.W₂ 0 i| ≤ A) → (∀ u, |deriv net.act.σ u| ≤ L) →
      (∀ a b, |deriv net.act.σ a - deriv net.act.σ b| ≤ M * |a - b|) →
      (∀ r, FeatureStep.inputEnergy (X r) ≤ E) →
      ‖MLPFixedDesign.initialOutput net X - y‖ ≤ S →
      ∀ (T : ℕ) (hn : 0 < n) (hlam : 0 < lam),
        ‖MLPBatchTrajectory.batchOutput net X (MLPBatchTrajectory.nonlinearBatchTrajectory net X y η lam T) -
          MLPFixedDesign.ridgePrediction net X y lam hn hlam‖ ≤
          MLPContractive.uniformBatchGap T m n η lam A L M E ‖MLPFixedDesign.design net X‖
            (Optim.GD.q η lam (Ridge.smoothness (MLPFixedDesign.design net X) (n : ℝ)⁻¹ lam)) S
  local_sharpness_adaptive_drop :
    ∀ {d m n : ℕ} (net : TwoLayerNet d m) (X : Fin n → Fin d → ℝ)
      (y : Parameters n) (lam : ℝ) (u : Parameters (m * d)) {A L M E R : ℝ},
      0 < n → 0 < lam → 0 ≤ A → 0 ≤ L → 0 ≤ M → 0 ≤ E →
      (∀ i, |net.W₂ 0 i| ≤ A) → (∀ v, |deriv net.act.σ v| ≤ L) →
      (∀ a b, |deriv net.act.σ a - deriv net.act.σ b| ≤ M * |a - b|) →
      (∀ r, FeatureStep.inputEnergy (X r) ≤ E) →
      ‖MLPBatchTrajectory.batchOutput net X u - y‖ ≤ R →
      let S_loc := MLPLocalSharpness.mlpLocalSharpness m n lam A L M E R
      LocalSharpnessDescent.batchRegularizedObjective net X y lam
          (MLPBatchTrajectory.nonlinearBatchStep net X y (LocalSharpnessDescent.adaptiveStep S_loc) lam u) ≤
        LocalSharpnessDescent.batchRegularizedObjective net X y lam u -
          ‖MLPLocalSharpness.batchGrad net X y lam u‖ ^ 2 / (2 * S_loc)
  trajectory_ball_generalization :
    ∀ {d m n n_train : ℕ} {Z : Type} [MeasurableSpace Z]
      (P : OpenTheory.Population Z) (net : TwoLayerNet d m)
      (X : Fin n_train → Fin d → ℝ) (y : Parameters n_train) (η lam : ℝ)
      (xOf : Z → Fin d → ℝ) (yOf : Z → ℝ) (ℓ : ℝ → ℝ → ℝ)
      {L_ℓ A L E S δ ε : ℝ},
      0 ≤ η → 0 ≤ L_ℓ → 0 ≤ A → 0 ≤ L → 0 ≤ E → 0 ≤ S →
      MLPContractive.nonlinearRate m n_train η lam A L E < 1 →
      0 < δ → 1 ≤ n → 0 < ε →
      (∀ p₁ p₂ y', |ℓ p₁ y' - ℓ p₂ y'| ≤ L_ℓ * |p₁ - p₂|) →
      (∀ u ∈ TrajectoryGeneralization.trajectoryBall (m * d)
          (MLPContractive.uniformNormEnvelope m n_train η lam A L E S), ∀ z,
        TrajectoryGeneralization.paramLoss net xOf yOf ℓ u z ∈ Set.Icc (0 : ℝ) 1) →
      (∀ u ∈ TrajectoryGeneralization.trajectoryBall (m * d)
          (MLPContractive.uniformNormEnvelope m n_train η lam A L E S),
        Measurable (TrajectoryGeneralization.paramLoss net xOf yOf ℓ u)) →
      (∀ i, |net.W₂ 0 i| ≤ A) → (∀ s, |deriv net.act.σ s| ≤ L) →
      (∀ r, FeatureStep.inputEnergy (X r) ≤ E) → (∀ z, FeatureStep.inputEnergy (xOf z) ≤ E) →
      ‖MLPFixedDesign.initialOutput net X - y‖ ≤ S →
      let rad := MLPContractive.uniformNormEnvelope m n_train η lam A L E S
      let ρ := TrajectoryGeneralization.paramLossLipConst m L_ℓ A L E * δ
      let N := (BallCover.coverAxis rad δ (m * d) + 1) ^ (m * d)
      sampleLaw P.law n {s | ∃ T : ℕ,
        ε + 2 * ρ < |empRisk (TrajectoryGeneralization.paramLoss net xOf yOf ℓ) s
          (MLPBatchTrajectory.nonlinearBatchTrajectory net X y η lam T) -
          P.risk (TrajectoryGeneralization.paramLoss net xOf yOf ℓ
            (MLPBatchTrajectory.nonlinearBatchTrajectory net X y η lam T))|} ≤
        ENNReal.ofReal (2 * (N : ℝ) * Real.exp (-2 * n * ε ^ 2))
  preconditioned_signGD_and_pl :
    (∀ {p : ℕ} (S : Fin p → ℝ) (S_max : ℝ) (g : Parameters p),
      ‖g‖ ^ 2 / S_max < (PreconditionedDescent.l1Norm g) ^ 2 / PreconditionedDescent.sharpnessL1 S →
      PreconditionedDescent.scalarMaxProgress S_max g <
        (PreconditionedDescent.l1Norm g) ^ 2 / (2 * PreconditionedDescent.sharpnessL1 S)) ∧
    (∀ {p : ℕ} (L : Parameters p → ℝ) (u g : ℕ → Parameters p) (S : Fin p → ℝ) (floor μ_P : ℝ),
      (∀ i, 0 < S i) → 0 < μ_P → μ_P ≤ 1 →
      (∀ t, u (t + 1) = PreconditionedDescent.preconditionedStep
        (PreconditionedDescent.optimalDiagStep S) (u t) (g t)) →
      (∀ t, L (PreconditionedDescent.preconditionedStep
          (PreconditionedDescent.optimalDiagStep S) (u t) (g t)) ≤
        L (u t) - ∑ i : Fin p, PreconditionedDescent.optimalDiagStep S i * (g t i) ^ 2 +
          (1 / 2) * ∑ i : Fin p, S i * (PreconditionedDescent.optimalDiagStep S i) ^ 2 * (g t i) ^ 2) →
      (∀ t, 2 * μ_P * (L (u t) - floor) ≤ ∑ i : Fin p, (g t i) ^ 2 / S i) →
      ∀ T : ℕ, L (u T) - floor ≤ (1 - μ_P) ^ T * (L (u 0) - floor))
  multistep_spectral_bias_advantage :
    ∀ (sg : OpenTheory.SpectralGap) {η K₀ K_T lam Δy σ : ℝ} {T : ℕ},
      0 < η → 1 ≤ T → 0 < K₀ →
      (1 + η * sg.leading) ^ (2 * T) * K₀ ≤ K_T →
      0 < lam → Δy ≠ 0 →
      K₀ * σ ^ 2 < lam * Δy ^ 2 → K_T * σ ^ 2 ≤ lam * Δy ^ 2 →
      K₀ < K_T ∧
      FeatureLearningAdvantage.biasSq K_T lam Δy < FeatureLearningAdvantage.biasSq K₀ lam Δy ∧
      FeatureLearningAdvantage.ridgeExpectedMSE K_T lam Δy σ <
        FeatureLearningAdvantage.ridgeExpectedMSE K₀ lam Δy σ
  kernel_ridge_fixed_design :
    ∀ {d m : ℕ} (A : Parameters d →L[ℝ] Parameters m) (θStar : Parameters d)
      (lam : ℝ) (hm : 0 < m) (hlam : 0 < lam) {μ : Measure (Parameters m)} {σ : ℝ}
      [IsProbabilityMeasure μ], RidgeRisk.LabelNoise μ σ →
      (∫ z, ‖KernelRidge.kernelSmoother A ((m : ℝ)⁻¹) lam
          (inv_pos.mpr (Nat.cast_pos.mpr hm)).le hlam (A θStar + z) - A θStar‖ ^ 2 ∂μ) / m ≤
        (lam / 4) * ‖θStar‖ ^ 2 +
          σ ^ 2 * RidgeRisk.degreesOfFreedom A ((m : ℝ)⁻¹) lam
            (inv_pos.mpr (Nat.cast_pos.mpr hm)) hlam / m
  cnn_vs_mlp_sample_ratio :
    ∀ {c k d : ℕ} {C_axis : ℝ}, 0 < c → 0 < k → k < d → 1 < C_axis →
      ConvolutionalGeneralization.archComplexity (c * k) C_axis /
          ConvolutionalGeneralization.archComplexity (c * d) C_axis = (k : ℝ) / (d : ℝ) ∧
        (k : ℝ) / (d : ℝ) < 1
  l3_canonical_and_model_bridge :
    (∀ {X Θ : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
      (ctx : GenMeasContext X Θ) [IsProbabilityMeasure ctx.dataLaw]
      [∀ θ, IsProbabilityMeasure (ctx.genLaw θ)],
      ∃ (f_data : unitInterval → X) (f_gen : Θ → unitInterval → X),
        Measurable f_data ∧ volume.map f_data = ctx.dataLaw ∧
        (∀ θ, Measurable (f_gen θ) ∧ volume.map (f_gen θ) = ctx.genLaw θ)) ∧
    (∀ {d m : ℕ} (net : TwoLayerNet d m) (x : Fin d → ℝ),
      TorchLean.Tensor.getScalar (OpenTheory.Torch.legacyForward net (OpenTheory.Torch.vector x)) 0 =
        net.forward x)

/-- **Core Nonlinear MLP, Preconditioning, Spectral Bias, Kernel & Canonical Representation Theorem:**
Proves `CoreNonlinearMLPAndDynamicsCert` with zero `sorry` and strictly standard axioms. -/
theorem core_nonlinear_mlp_and_dynamics_theorem : CoreNonlinearMLPAndDynamicsCert where
  contractive_mlp_ridge_gap := by
    intro d m n net X y η lam A L M E S _ _ hη hA hL hM hE hS hq hstep hW hσ hLip hX hinit T hn hlam
    exact MLPContractive.contractive_batch_trained_ridge_gap net X y η lam hn hlam hη hA hL hM hE hS
      hq hstep hW hσ hLip hX hinit T
  local_sharpness_adaptive_drop := by
    intro d m n net X y lam u A L M E R hn hlam hA hL hM hE hW hσ hLip hX hres
    exact MLPLocalSharpness.mlp_adaptive_step_optimal_drop net X y lam u hn hlam hA hL hM hE hW hσ hLip hX hres
  trajectory_ball_generalization := by
    intro d m n n_train Z _ P net X y η lam xOf yOf ℓ L_ℓ A L E S δ ε hη hLℓ hA hL hE hS hq hδ hn hε
      hℓ hrange hmeas hW hσ hX hx hinit
    exact TrajectoryGeneralization.contractive_trajectory_generalization_tail P net X y η lam xOf yOf ℓ
      hη hLℓ hA hL hE hS hq hδ hn hε hℓ hrange hmeas hW hσ hX hx hinit
  preconditioned_signGD_and_pl :=
    ⟨fun S S_max g h => PreconditionedDescent.signGD_strictly_beats_scalar_sgd S S_max g h,
     fun L u g S floor μ_P hS hμ0 hμ1 hstep hquad hPL T =>
       PreconditionedDescent.preconditioned_pl_geometric_convergence L u g S floor μ_P
         hS hμ0 hμ1 hstep hquad hPL T⟩
  multistep_spectral_bias_advantage := by
    intro sg η K₀ K_T lam Δy σ T hη hT hK0 hKT hlam hΔy h0 hT'
    exact MultiStepSpectralBias.multistep_kernel_growth_improves_ridge_mse sg hη hT hK0 hKT hlam hΔy h0 hT'
  kernel_ridge_fixed_design := by
    intro d m A θStar lam hm hlam μ σ _ hnoise
    exact KernelRidge.fixed_design_kernel_mse A θStar lam hm hlam hnoise
  cnn_vs_mlp_sample_ratio := by
    intro c k d C_axis hc hk hkd hC
    exact ConvolutionalGeneralization.cnn_vs_mlp_sample_complexity_ratio hc hk hkd hC
  l3_canonical_and_model_bridge :=
    ⟨fun ctx => OpenTheory.Generative.genMeas_canonical ctx,
     fun net x => OpenTheory.Generative.twoLayerNet_eq_torch_legacyForward net x⟩

/-- **Open Frontier (Non-Contractive Arbitrary-Depth Random-Design MLP Generalization):**
Closing the gap beyond `nonlinearRate < 1` and fixed-design trajectory balls: establishing sharp
dimension-free generalization for deep (`L ≥ 3`) non-contractive ReLU MLPs trained by joint SGD on
random-design continuous tasks without assuming `nonlinearRate < 1` or global PL curvature.
Tracked as a formally typed open frontier `Prop` (zero `sorry`). -/
def OpenFrontier_NonContractive_DeepMLP_RandomDesign_Generalization (d L : ℕ) : Prop :=
  ∃ (C : ℝ), 0 < C ∧
    ∀ (P : Measure ((Fin d → ℝ) × ℝ)) [IsProbabilityMeasure P]
      {ε δ : ℝ}, 0 < ε → 0 < δ →
      ∀ (n : ℕ), C * (L : ℝ) * Real.log (1 / δ) / ε ^ 2 ≤ (n : ℝ) →
      ∃ (train : (Fin n → (Fin d → ℝ) × ℝ) → (Fin d → ℝ) → ℝ),
        StatLean.StatisticalLearning.sampleLaw P n
          {S | ε < |∫ z, min 1 ((train S z.1 - z.2) ^ 2) ∂P -
            (1 / (n : ℝ)) * ∑ i : Fin n, min 1 ((train S (S i).1 - (S i).2) ^ 2)|} ≤
          ENNReal.ofReal δ

end OpenTheory.Specs.Generative.PredictiveTheoryMaster
