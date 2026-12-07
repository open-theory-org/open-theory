import Atlas.Instances.ModArith.ModArithMaster
import Theory.Instances.ModArith.ModArithSOTAArchs
import Theory.Instances.ModArith.Task2TightAndNoise
import Theory.Instances.ModArith.ModArithPredictiveDynamics
import Theory.Generative.CoupledStabilityAndRobustness
import Theory.Generative.EmpiricalRidgeAndSpectralGD
import Theory.Generative.ExpandedAssumptionsTheory
import Theory.Instances.ModArith.ModArithRobustness
import Theory.Instances.ModArith.ModArithExpandedAssumptions
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.NormNum.Prime

/-! # Expanded Predictive Theory for Modular Arithmetic Across 12 SOTA Architectures & 5 Wave-1 Breakthroughs

Top-layer `Specs` integration uniting `Specs.Generative.ModArithMaster` with all five Wave 1
theory modules (`ModArithSOTAArchs`, `Task2TightAndNoise`, `ModArithPredictiveDynamics`,
`CoupledStabilityAndRobustness`, `ExpandedAssumptionsTheory`) into a complete, plug-in,
non-vacuous predictive theory with zero `sorry` and strictly standard axioms:

1. **Full 12-Family SOTA Architecture Plug-In Selector & Exact Evaluators (`SOTAArch`,
   `sotaTask1Params`, `sotaTask2Params`, `sotaActiveFlops`, `SOTATwelveArchCert`,
   `sota_twelve_arch_predictive_theorem`):**
   * Unifies all 12 architecture families (`QuadMLP`, `DeepReLUMLP`, `OneLayerAttention`,
     `DepthLTransformer`, `SelectiveSSM`, `LTISSM`, `SoftmaxTransformer`, `GLUNet` / `SwiGLUNet`,
     `SparseMoE`, genuine sequential `ScaledResNet`, canonical `π = 1` `CircularConvNet`,
     `CayleyGNN`) with proved exact `CostVector` alignment lemmas, full Task 1 & Task 2
     expressivity, strict parameter & active-FLOP hierarchies (`SparseMoE` `>4×` dense-expert
     active-FLOP savings `2p²+p` vs `8p(p+1)` at `2p³+p²` params), genuine sequential
     `1/L`-`ScaledResNet` discrete Gronwall `(1+K/L)^L ≤ exp K` stability + two-register Fourier
     witness + simultaneous frozen-feature multi-branch readout GD, `CircularConvNet` Convolution
     Theorem & `Ω(p)` parameter separation on canonical known-group `π = 1` ONLY (`p²` FLOPs,
     with provable impossibility on arbitrary unknown relabellings `π`), `SoftmaxTransformer` RoPE
     & finite-`β` concentration (with honest constant-`(1/2, 1/2)` DC-coordinate attention &
     `R(0) = I` RoPE caveat on `fourierSoftmaxTransformer` + frozen-backbone readout GD), and
     `CayleyGNN` permutation symmetry.
2. **Sharp Task 2 Bounds & Symmetric Label Noise (`Task2TightAndNoiseCert`,
   `task2_tight_bounds_and_noise_theorem`):**
   * Unites Task 2 sharp `Θ(q / p²)` Huber contamination breakdown (exact same expected-risk
     observable `< q/p²` vs `≥ q/p²`), strict `144 * q < p` contamination separation vs. Task 1,
     sharp `Ω(p² / q)` WoR/IID and `Ω((p² / q) log (p / q))` hypercube minimax exact-recovery
     lower bounds, strict Task 2 vs. Task 1 exact-recovery hardness separation, and Symmetric Label
     Noise exact excess risk `(1 - η) * disagreeFrac`, ERM PAC `O(log(|H| / δ) / ((1 - η)² ε²))`,
     and KL/Pinsker Le Cam `Ω(1 / (1 - η)²)` lower bounds for both Task 1 and Task 2.
3. **Finite-Sample Coupled Dynamics, 3-Axis Phase Diagrams & Coupled Matrix Factorization
   (`CoupledDynamicsPhaseCert`, `coupled_dynamics_and_phase_diagram_theorem`):**
   * Unites exact finite-sample empirical ridge GD on fixed Fourier features (`HasDerivAt`,
     `wd`-strong convexity, `(1 - η * wd)^t` contraction on ANY dataset `S`, replace-one
     algorithmic stability `2 R M_err / (n * wd)`, and deterministic 3-term population excess-risk
     decomposition leaving the empirical-to-population minimizer gap explicit on Task 1 & Task 2),
     complete 3-axis `(η, wd, a₀)` phase diagrams, and coupled 2-layer matrix factorization
     (continuous Noether conservation `deriv (Aᵀ A - B Bᵀ) = 0` + discrete coupled SVD-aligned
     convergence).
4. **Trained-Learner Stability `NearTransfer`, Pure DP, Surrogate Calibration & Adversarial
   Robustness (`StabilityTransferRobustnessCert`, `stability_transfer_and_robustness_theorem`):**
   * Unites Bousquet–Elisseeff stability (including on `CoupledContext`), maximal-coupling
     trained-learner `NearTransfer` `(B + n * β) * ε`, `n`-independent ridge trained-learner
     `NearTransfer` (`O(p² / wd²) * ε` for unclipped squared loss), pure-DP generalization &
     transfer, exact Softmax CE → 0-1 calibration (`≤ CE / log 2`, tight on `Fin 2`), and certified
     adversarial robustness brackets `[1 / (50 √p), √2]` (Task 1) and `[1 / (50 (p / q + 1) √p), √2]`
     (Task 2).
5. **Expanded Assumptions (`ExpandedAssumptionsCert`, `expanded_assumptions_predictive_theorem`):**
   * Unites general finite abelian group Orbit–Stabilizer + XOR hypercube + `ZMod p₁ × ZMod p₂`,
     adversarial online Halving `O(p log p)` & `p - 3` minimax lower bound, block/`β`-mixing
     non-IID PAC bounds + strict non-IID witness, asymptotic `Filter.Tendsto` scaling-law phase
     transition (`ScaleContext`), and Task 1 → Task 2 `AdaptContext` transfer under the
     **gauge-fixed Stage-1 backbone precondition** supplying exact `π_in` (`q!` class,
     `Matrix.rank ≤ q`, `p`-independent `O(q² log(q / δ))` beating from-scratch by unbounded ratio).
6. **Unified Integration, Concrete Non-Vacuity Witnesses & Typed Open Frontier Conjectures
   (ZERO `sorry`):**
   * `ExpandedModArithPredictiveCert` + `expanded_modArith_predictive_theorem` integrating
     `Specs.Generative.ModArithMaster` with all 5 Wave 1 certificates.
   * `expanded_predictive_p17_q3_witness` on concrete `(p = 17, q = 3)`.
   * `expanded_predictive_p293_q2_contamination_separation_witness` firing the strict
     `144 * 2 < 293` Task 1 vs. Task 2 Huber contamination separation and `16 * 2 ≤ 293`
     hypercube minimax lower bound on concrete `(p = 293, q = 2)`.
   * Two formally typed, non-vacuous Open Frontier `Prop` targets (zero `sorry`):
     - `OpenFrontier_SoftmaxTransformer_JointAttentionGD` (backed by kernel-proved unique full-parameter
       `HasDerivAt` gradient theorem `exists_unique_exactSmtJointGrad`)
     - `OpenFrontier_Task2_TightWorExactRecoveryUpper`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Finset StatLean.StatisticalLearning
open scoped Classical ENNReal Matrix

namespace OpenTheory.Specs.Generative.ModArithExpandedMaster

open OpenTheory.Assumptions
open OpenTheory.Assumptions.Instances.RelabelledModularAddition
open OpenTheory.Assumptions.Instances.FoldedModularAddition
open OpenTheory.Generative
open OpenTheory.Generative.FiniteWithoutReplacement
open OpenTheory.Generative.RelabelledModAdd
open OpenTheory.Generative.RelabelledModAddSampling
open OpenTheory.Generative.RelabelledModAddNeural
open OpenTheory.Generative.ModArithArchitectures
open OpenTheory.Generative.FoldedModAdd
open OpenTheory.Generative.ModArithDynamics
open OpenTheory.Generative.ModArithSOTAArchs
open OpenTheory.Generative.Task2TightAndNoise
open OpenTheory.Generative.ModArithPredictiveDynamics
open OpenTheory.Generative.CoupledStabilityAndRobustness
open OpenTheory.Generative.EmpiricalRidgeAndSpectralGD
open OpenTheory.Generative.ExpandedAssumptionsTheory
open OpenTheory.Instances.ModArith.Robustness
open OpenTheory.Instances.ModArith.ExpandedAssumptions
open OpenTheory.Specs.Generative.ModArithMaster
open OpenTheory.Grammar.Properties
open OpenTheory.Probability

/-! ## Section 1: Full 12-Family SOTA Architecture Plug-In Selector & Exact Evaluators -/

/-- Full plug-in selector covering all 12 SOTA modular-arithmetic architecture families
(including both `GLUNet` and `SwiGLUNet` variants of the gated-MLP family). -/
inductive SOTAArch
  | quadMLP
  | deepReLUMLP (depth width : ℕ)
  | oneLayerAttention
  | depthLTransformer (depth width : ℕ)
  | selectiveSSM
  | ltiSSM
  | softmaxTransformer
  | gluNet
  | swiGLUNet
  | sparseMoE
  | scaledResNet (depth : ℕ)
  | circularConvNet
  | cayleyGNN
  deriving DecidableEq, Repr

/-- Canonical embedding of `ModArithMaster.TractableArch` into `SOTAArch`. -/
def SOTAArch.ofTractable : TractableArch → SOTAArch
  | .quadMLP => .quadMLP
  | .oneLayerAttention => .oneLayerAttention
  | .selectiveSSM => .selectiveSSM

/-- Exact Task-1 `CostVector` for every `a : SOTAArch` matched directly to the constructive
definitions in `ModArithArchitectures` and `ModArithSOTAArchs`.
* `.swiGLUNet` uses exact `swiGLUNetCost p (4 * p)` (`12 * p² + 1` params, `8 * p * (p + 2)` FLOPs);
* `.sparseMoE` uses honest `sparseMoECost p p p 1` (`2 * p³ + p²` params, `2 * p² + p` active FLOPs);
* `.scaledResNet depth` uses genuine sequential `scaledResNetCost p depth (4 * p) (2 * p)`
  (`24 * depth * p² + 4 * p²` params, `depth * (48 * p² + 10 * p) + 8 * p²` FLOPs);
* `.circularConvNet` uses `circConvNetCost p` (`p` params, `p²` direct-conv FLOPs; **canonical
  known-group `π = 1` ONLY** — provably impossible on arbitrary unknown `π` by
  `circularConvNet_cannot_solve_arbitrary_relabel`). -/
def sotaTask1Cost (a : SOTAArch) (p : ℕ) : CostVector :=
  match a with
  | .quadMLP => quadMLPCost p (4 * p)
  | .deepReLUMLP depth width => deepReLUMLPCost p depth width
  | .oneLayerAttention => oneLayerAttnCost p (2 * p) (2 * p) 2 1
  | .depthLTransformer depth width => depthLTransformerCost p depth width (4 * p) 2 1
  | .selectiveSSM => selectiveSSMCost p (2 * p)
  | .ltiSSM => ltiSSMCost p (2 * p) (3 * p)
  | .softmaxTransformer => softmaxTransformerCost p (2 * p) (2 * p)
  | .gluNet => gluNetCost p (2 * p)
  | .swiGLUNet => swiGLUNetCost p (4 * p)
  | .sparseMoE => sparseMoECost p p p 1
  | .scaledResNet depth => scaledResNetCost p depth (4 * p) (2 * p)
  | .circularConvNet => circConvNetCost p
  | .cayleyGNN => cayleyGNNCost p (2 * p)

/-- Exact Task-2 `CostVector` formed by composing the shared Stage-1 backbone `sotaTask1Cost a p`
with the `p * q`-parameter, `p`-FLOP sparse `foldModHeadCost p q`. -/
def sotaTask2Cost (a : SOTAArch) (p q : ℕ) : CostVector :=
  sotaTask1Cost a p + foldModHeadCost p q

/-- Exact Task-1 parameter count evaluator across all 12 SOTA architecture families. -/
def sotaTask1Params (a : SOTAArch) (p : ℕ) : ℕ :=
  match a with
  | .quadMLP => 12 * p * p
  | .deepReLUMLP depth width => (depth - 1) * (width * width + width) + (p * width + p)
  | .oneLayerAttention => 28 * p * p + 4 * p
  | .depthLTransformer depth width => 2 * p * width + 2 * width + 24 * depth * p * width
  | .selectiveSSM => 6 * p * p + 2 * p
  | .ltiSSM => 13 * p * p + 4 * p
  | .softmaxTransformer => 32 * p * p + p + 1
  | .gluNet => 6 * p * p
  | .swiGLUNet => 12 * p * p + 1
  | .sparseMoE => 2 * p * p * p + p * p
  | .scaledResNet depth => 24 * depth * p * p + 4 * p * p
  | .circularConvNet => p
  | .cayleyGNN => 12 * p * p

/-- Exact Task-2 parameter count evaluator (`sotaTask1Params a p + p * q`). -/
def sotaTask2Params (a : SOTAArch) (p q : ℕ) : ℕ :=
  sotaTask1Params a p + p * q

/-- Exact active forward FLOP count evaluator across all 12 SOTA architecture families. -/
def sotaActiveFlops (a : SOTAArch) (p : ℕ) : ℕ :=
  match a with
  | .quadMLP => 8 * p * (p + 1)
  | .deepReLUMLP depth width => 2 * (depth - 1) * (width * width + width) + 2 * (p * width + p)
  | .oneLayerAttention => 60 * p * p + 40 * p
  | .depthLTransformer depth width => 56 * depth * p * width + 80 * depth * p + 2 * p * width
  | .selectiveSSM => 4 * p * p + 16 * p
  | .ltiSSM => 22 * p * p + 11 * p
  | .softmaxTransformer => 60 * p * p + 10 * p
  | .gluNet => 4 * p * (p + 1)
  | .swiGLUNet => 8 * p * (p + 2)
  | .sparseMoE => 2 * p * p + p
  | .scaledResNet depth => depth * (48 * p * p + 10 * p) + 8 * p * p
  | .circularConvNet => p * p
  | .cayleyGNN => 36 * p * p + 6 * p

/-- Exact alignment between `sotaTask1Cost` and both scalar evaluators `sotaTask1Params` and
`sotaActiveFlops` for EVERY `a : SOTAArch` and `p : ℕ`. -/
theorem sotaTask1Cost_exact (a : SOTAArch) (p : ℕ) :
    (sotaTask1Cost a p).params = (sotaTask1Params a p : ℝ≥0∞) ∧
    (sotaTask1Cost a p).flops = (sotaActiveFlops a p : ℝ≥0∞) := by
  cases a with
  | quadMLP =>
    constructor
    · simp only [sotaTask1Cost, sotaTask1Params, quadMLPCost]; congr 1; ring
    · simp only [sotaTask1Cost, sotaActiveFlops, quadMLPCost]; congr 1; ring
  | deepReLUMLP depth width =>
    constructor
    · simp only [sotaTask1Cost, sotaTask1Params, deepReLUMLPCost]
    · simp only [sotaTask1Cost, sotaActiveFlops, deepReLUMLPCost]
  | oneLayerAttention =>
    constructor
    · simp only [sotaTask1Cost, sotaTask1Params, oneLayerAttnCost]; congr 1; ring
    · simp only [sotaTask1Cost, sotaActiveFlops, oneLayerAttnCost]; congr 1; ring
  | depthLTransformer depth width =>
    constructor
    · simp only [sotaTask1Cost, sotaTask1Params, depthLTransformerCost]; congr 1; ring
    · simp only [sotaTask1Cost, sotaActiveFlops, depthLTransformerCost]; congr 1; ring
  | selectiveSSM =>
    constructor
    · simp only [sotaTask1Cost, sotaTask1Params, selectiveSSMCost]; congr 1; ring
    · simp only [sotaTask1Cost, sotaActiveFlops, selectiveSSMCost]; congr 1; ring
  | ltiSSM =>
    constructor
    · simp only [sotaTask1Cost, sotaTask1Params, ltiSSMCost]; congr 1; ring
    · simp only [sotaTask1Cost, sotaActiveFlops, ltiSSMCost]; congr 1; ring
  | softmaxTransformer =>
    constructor
    · simp only [sotaTask1Cost, sotaTask1Params, softmaxTransformerCost]; congr 1; ring
    · simp only [sotaTask1Cost, sotaActiveFlops, softmaxTransformerCost]; congr 1; ring
  | gluNet =>
    constructor
    · simp only [sotaTask1Cost, sotaTask1Params, gluNetCost]; congr 1; ring
    · simp only [sotaTask1Cost, sotaActiveFlops, gluNetCost]; congr 1; ring
  | swiGLUNet =>
    constructor
    · simp only [sotaTask1Cost, sotaTask1Params, swiGLUNetCost]; congr 1; ring
    · simp only [sotaTask1Cost, sotaActiveFlops, swiGLUNetCost]; congr 1; ring
  | sparseMoE =>
    constructor
    · simp only [sotaTask1Cost, sotaTask1Params, sparseMoECost]; congr 1; ring
    · simp only [sotaTask1Cost, sotaActiveFlops, sparseMoECost]; congr 1; ring
  | scaledResNet depth =>
    constructor
    · simp only [sotaTask1Cost, sotaTask1Params, scaledResNetCost]; congr 1; ring
    · simp only [sotaTask1Cost, sotaActiveFlops, scaledResNetCost]; congr 1; ring
  | circularConvNet =>
    constructor
    · simp only [sotaTask1Cost, sotaTask1Params, circConvNetCost]
    · simp only [sotaTask1Cost, sotaActiveFlops, circConvNetCost]
  | cayleyGNN =>
    constructor
    · simp only [sotaTask1Cost, sotaTask1Params, cayleyGNNCost]; congr 1; ring
    · simp only [sotaTask1Cost, sotaActiveFlops, cayleyGNNCost]; congr 1; ring

/-- Exact alignment between `sotaTask2Cost` and `sotaTask2Params` / `sotaActiveFlops a p + p` for
EVERY `a : SOTAArch` and `p q : ℕ`. -/
theorem sotaTask2Cost_exact (a : SOTAArch) (p q : ℕ) :
    (sotaTask2Cost a p q).params = (sotaTask2Params a p q : ℝ≥0∞) ∧
    (sotaTask2Cost a p q).flops = ((sotaActiveFlops a p + p : ℕ) : ℝ≥0∞) := by
  have h1 := sotaTask1Cost_exact a p
  refine ⟨?_, ?_⟩
  · change (sotaTask1Cost a p).params + (foldModHeadCost p q).params = _
    rw [h1.1]
    unfold sotaTask2Params foldModHeadCost
    dsimp only
    rw [Nat.cast_add]
  · change (sotaTask1Cost a p).flops + (foldModHeadCost p q).flops = _
    rw [h1.2]
    unfold foldModHeadCost
    dsimp only
    rw [Nat.cast_add]

/-- Exact alignment between `SOTAArch.ofTractable` and `ModArithMaster`'s tractable evaluators. -/
theorem sotaArch_tractable_alignment (arch : TractableArch) (p q : ℕ) :
    sotaTask1Cost (SOTAArch.ofTractable arch) p = task1PredictedCost arch p ∧
    sotaTask2Cost (SOTAArch.ofTractable arch) p q = task2PredictedCost arch p q ∧
    sotaTask1Params (SOTAArch.ofTractable arch) p = task1PredictedParams arch p ∧
    sotaTask2Params (SOTAArch.ofTractable arch) p q = task2PredictedParams arch p q ∧
    sotaActiveFlops (SOTAArch.ofTractable arch) p = task1PredictedFlops arch p := by
  cases arch <;> refine ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Exact Task-1 & Task-2 strict parameter and active-FLOP hierarchy on `sotaTask1Params` /
`sotaTask2Params` / `sotaActiveFlops` across the canonical fixed-width SOTA architectures for every
`p ≥ 2`, cleanly separating known-group (`π = 1` ONLY) `CircularConvNet` (`p` params, `p²` FLOPs)
from the permutation-agnostic relabelled architectures (`GLUNet < SelectiveSSM < QuadMLP = CayleyGNN
< SwiGLUNet < LTISSM < ScaledResNet[L=1] < OneLayerAttention < SoftmaxTransformer`, plus
`SoftmaxTransformer < SparseMoE = 2 p³ + p²` for all `p ≥ 16`) and active FLOPs
(`CircularConvNet [π=1] < SparseMoE < GLUNet < QuadMLP`). -/
structure SOTAArchHierarchy (p q : ℕ) : Prop where
  /-- Known-group (`π = 1` ONLY) `CircularConvNet` (`p` params) vs permutation-agnostic `GLUNet` (`6 p²`). -/
  circConv_knownGroup_lt_glu :
    sotaTask1Params .circularConvNet p < sotaTask1Params .gluNet p
  glu_lt_selectiveSSM :
    sotaTask1Params .gluNet p < sotaTask1Params .selectiveSSM p
  selectiveSSM_lt_quadMLP :
    sotaTask1Params .selectiveSSM p < sotaTask1Params .quadMLP p
  quadMLP_eq_cayleyGNN :
    sotaTask1Params .quadMLP p = sotaTask1Params .cayleyGNN p
  quadMLP_lt_swiGLUNet :
    sotaTask1Params .quadMLP p < sotaTask1Params .swiGLUNet p
  swiGLUNet_lt_ltiSSM :
    sotaTask1Params .swiGLUNet p < sotaTask1Params .ltiSSM p
  ltiSSM_lt_scaledResNet1 :
    sotaTask1Params .ltiSSM p < sotaTask1Params (.scaledResNet 1) p
  scaledResNet1_lt_oneLayerAttn :
    sotaTask1Params (.scaledResNet 1) p < sotaTask1Params .oneLayerAttention p
  oneLayerAttn_lt_softmaxTransformer :
    sotaTask1Params .oneLayerAttention p < sotaTask1Params .softmaxTransformer p
  /-- For all `p ≥ 16` (in particular every `p ≥ 17`), `SparseMoE` (`2 p³ + p²`) sits strictly
  above `SoftmaxTransformer` (`32 p² + p + 1`) in total parameters. -/
  softmaxTransformer_lt_sparseMoE_of_ge16 :
    16 ≤ p → sotaTask1Params .softmaxTransformer p < sotaTask1Params .sparseMoE p
  /-- Honest active-FLOP strict ordering (`p² < 2p²+p < 4p(p+1) < 8p(p+1)`). -/
  activeFlops_chain :
    sotaActiveFlops .circularConvNet p < sotaActiveFlops .sparseMoE p ∧
    sotaActiveFlops .sparseMoE p < sotaActiveFlops .gluNet p ∧
    sotaActiveFlops .gluNet p < sotaActiveFlops .quadMLP p
  task2_strict_chain :
    sotaTask2Params .circularConvNet p q < sotaTask2Params .gluNet p q ∧
    sotaTask2Params .gluNet p q < sotaTask2Params .selectiveSSM p q ∧
    sotaTask2Params .selectiveSSM p q < sotaTask2Params .quadMLP p q ∧
    sotaTask2Params .quadMLP p q < sotaTask2Params .swiGLUNet p q ∧
    sotaTask2Params .swiGLUNet p q < sotaTask2Params .ltiSSM p q ∧
    sotaTask2Params .ltiSSM p q < sotaTask2Params (.scaledResNet 1) p q ∧
    sotaTask2Params (.scaledResNet 1) p q < sotaTask2Params .oneLayerAttention p q ∧
    sotaTask2Params .oneLayerAttention p q < sotaTask2Params .softmaxTransformer p q ∧
    (16 ≤ p → sotaTask2Params .softmaxTransformer p q < sotaTask2Params .sparseMoE p q)
  costVector_chain :
    ((circConvNetCost p).params < (gluNetCost p (2 * p)).params) ∧
    ((gluNetCost p (2 * p)).params < (selectiveSSMCost p (2 * p)).params) ∧
    ((selectiveSSMCost p (2 * p)).params < (quadMLPCost p (4 * p)).params) ∧
    ((quadMLPCost p (4 * p)).params = (cayleyGNNCost p (2 * p)).params) ∧
    ((quadMLPCost p (4 * p)).params < (swiGLUNetCost p (4 * p)).params) ∧
    ((swiGLUNetCost p (4 * p)).params < (ltiSSMCost p (2 * p) (3 * p)).params) ∧
    ((ltiSSMCost p (2 * p) (3 * p)).params < (scaledResNetCost p 1 (4 * p) (2 * p)).params) ∧
    ((scaledResNetCost p 1 (4 * p) (2 * p)).params <
      (oneLayerAttnCost p (2 * p) (2 * p) 2 1).params) ∧
    ((oneLayerAttnCost p (2 * p) (2 * p) 2 1).params <
      (softmaxTransformerCost p (2 * p) (2 * p)).params) ∧
    (16 ≤ p → (softmaxTransformerCost p (2 * p) (2 * p)).params <
      (sparseMoECost p p p 1).params) ∧
    ((circConvNetCost p).flops < (sparseMoECost p p p 1).flops) ∧
    ((sparseMoECost p p p 1).flops < (gluNetCost p (2 * p)).flops) ∧
    ((gluNetCost p (2 * p)).flops < (quadMLPCost p (4 * p)).flops)

/-- Proved 12-architecture parameter & active-FLOP hierarchy linking `sotaTask1Params`,
`sotaTask2Params`, `sotaActiveFlops`, and `CostVector` for every `p ≥ 2` and `q : ℕ`. -/
theorem sotaArch_param_hierarchy {p q_out : ℕ} [NeZero p] (hp : 2 ≤ p) :
    SOTAArchHierarchy p q_out := by
  have hcmp := sota_twelve_arch_comparison (p := p) hp
  have hfl := sota_twelve_arch_flops_and_moe_crossover (p := p) hp
  have h1 : sotaTask1Params .circularConvNet p < sotaTask1Params .gluNet p := by
    simp only [sotaTask1Params]; nlinarith
  have h2 : sotaTask1Params .gluNet p < sotaTask1Params .selectiveSSM p := by
    simp only [sotaTask1Params]; omega
  have h3 : sotaTask1Params .selectiveSSM p < sotaTask1Params .quadMLP p := by
    simp only [sotaTask1Params]; nlinarith
  have h4 : sotaTask1Params .quadMLP p = sotaTask1Params .cayleyGNN p := rfl
  have h5 : sotaTask1Params .quadMLP p < sotaTask1Params .swiGLUNet p := by
    simp only [sotaTask1Params]; omega
  have h6 : sotaTask1Params .swiGLUNet p < sotaTask1Params .ltiSSM p := by
    simp only [sotaTask1Params]; nlinarith
  have h7 : sotaTask1Params .ltiSSM p < sotaTask1Params (.scaledResNet 1) p := by
    simp only [sotaTask1Params]; nlinarith
  have h8 : sotaTask1Params (.scaledResNet 1) p < sotaTask1Params .oneLayerAttention p := by
    simp only [sotaTask1Params]; nlinarith
  have h9 : sotaTask1Params .oneLayerAttention p < sotaTask1Params .softmaxTransformer p := by
    simp only [sotaTask1Params]; nlinarith
  have h10 : 16 ≤ p → sotaTask1Params .softmaxTransformer p < sotaTask1Params .sparseMoE p := by
    intro hp16; simp only [sotaTask1Params]; nlinarith
  have hfl_chain :
      sotaActiveFlops .circularConvNet p < sotaActiveFlops .sparseMoE p ∧
      sotaActiveFlops .sparseMoE p < sotaActiveFlops .gluNet p ∧
      sotaActiveFlops .gluNet p < sotaActiveFlops .quadMLP p := by
    simp only [sotaActiveFlops]; refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hfl_chain, ?_, ?_⟩
  · unfold sotaTask2Params
    exact ⟨Nat.add_lt_add_right h1 _, Nat.add_lt_add_right h2 _,
      Nat.add_lt_add_right h3 _, Nat.add_lt_add_right h5 _, Nat.add_lt_add_right h6 _,
      Nat.add_lt_add_right h7 _, Nat.add_lt_add_right h8 _, Nat.add_lt_add_right h9 _,
      fun hp16 => Nat.add_lt_add_right (h10 hp16) _⟩
  · exact ⟨hcmp.1, hcmp.2.1, hcmp.2.2.1, hcmp.2.2.2.1, hfl.1, hfl.2.1,
      hcmp.2.2.2.2.2.1, hcmp.2.2.2.2.2.2.1, hcmp.2.2.2.2.2.2.2,
      hfl.2.2.1, hfl.2.2.2.1, hfl.2.2.2.2.1, hfl.2.2.2.2.2⟩

/-- Structured predictive certificate uniting ALL 12 SOTA modular-arithmetic architecture families:
exact Task 1 & Task 2 expressivity, strict parameter & active-FLOP hierarchy, `SparseMoE` `>4×`
dense-expert active-FLOP advantage (`2 p² + p` FLOPs, `2 p³ + p²` params), genuine sequential
`1/L`-`ScaledResNet` discrete Gronwall `(1+K/L)^L ≤ exp K` stability + all-layers-active +
two-register Fourier witness + simultaneous frozen-feature multi-branch readout GD,
`CircularConvNet` Convolution Theorem & `Ω(p)` param separation on canonical known-group `π = 1`
ONLY (plus provable impossibility on arbitrary unknown relabellings `π`), `SoftmaxTransformer`
RoPE & finite-`β` concentration (constant `(1/2, 1/2)` DC-coordinate attention & `R(0) = I` RoPE
on `fourierSoftmaxTransformer`), `CayleyGNN` permutation symmetry, and capacity lower bounds. -/
structure SOTATwelveArchCert (p q : ℕ) [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) : Prop where
  evaluator_alignment :
    ∀ a : SOTAArch,
      (sotaTask1Cost a p).params = (sotaTask1Params a p : ℝ≥0∞) ∧
      (sotaTask1Cost a p).flops = (sotaActiveFlops a p : ℝ≥0∞) ∧
      (sotaTask2Cost a p q).params = (sotaTask2Params a p q : ℝ≥0∞) ∧
      (sotaTask2Cost a p q).flops = ((sotaActiveFlops a p + p : ℕ) : ℝ≥0∞)
  original_six_exact_task1 :
    ∀ {L_mlp m_mlp L_tr d_tr : ℕ}, 2 ≤ L_mlp → 2 * p ≤ m_mlp → 1 ≤ L_tr → 2 * p ≤ d_tr →
      ∀ a b c : ZMod p,
        (quadLogits (fourierQuadMLP π_in) (a, b) c =
          if c = relabelTarget π_in (a, b) then (p : ℝ) else 0) ∧
        (deepReLULogits (constructDeepReLUMLP L_mlp m_mlp π_in) (a, b) c =
          oneHot (relabelTarget π_in (a, b)) c) ∧
        (attnLogits (fourierOneLayerAttn π_in) (a, b) c =
          if c = relabelTarget π_in (a, b) then (p : ℝ) else 0) ∧
        (depthLTransformerLogits (fourierDepthLTransformer L_tr d_tr π_in) (a, b) c =
          if c = relabelTarget π_in (a, b) then (p : ℝ) else 0) ∧
        (selectiveSSMLogits (fourierSelectiveSSM π_in) (a, b) c =
          if c = relabelTarget π_in (a, b) then (p : ℝ) else 0) ∧
        (ltiSSMLogits (fourierLTISSM π_in) (a, b) c =
          if c = relabelTarget π_in (a, b) then (p : ℝ) else 0)
  new_sota_exact_task1 :
    ∀ {L_res : ℕ}, 1 ≤ L_res → ∀ a b c : ZMod p,
      (smtLogits (fourierSoftmaxTransformer π_in) (a, b) c =
        if c = relabelTarget π_in (a, b) then (p : ℝ) else 0) ∧
      (gluLogits (fourierGLUNet π_in) (a, b) c =
        if c = relabelTarget π_in (a, b) then (p : ℝ) else 0) ∧
      (swiGLULogits (fourierSwiGLUNet π_in 1) (a, b) c =
        if c = relabelTarget π_in (a, b) then (p : ℝ) else 0) ∧
      (sparseMoELogits (tokenRoutedMoE π_in) (a, b) c =
        if c = relabelTarget π_in (a, b) then (1 : ℝ) else 0) ∧
      (scaledResNetLogits (fourierScaledResNet L_res π_in) (a, b) c =
        if c = relabelTarget π_in (a, b) then (p : ℝ) else 0) ∧
      (circConvNetLogits (canonicalConvNet p) (a, b) c =
        if c = addMod p (a, b) then (1 : ℝ) else 0) ∧
      (cayleyGNNLogits (fourierCayleyGNN π_in) (a, b) c =
        if c = relabelTarget π_in (a, b) then (p : ℝ) else 0)
  original_six_exact_task2 :
    ∀ {L_mlp m_mlp L_tr d_tr : ℕ}, 2 ≤ L_mlp → 2 * p ≤ m_mlp → 1 ≤ L_tr → 2 * p ≤ d_tr →
      Continuous ((deepReluMlpFoldArch L_mlp m_mlp p q).apply
        (deepReluMlpFoldPack L_mlp m_mlp π_in π_out)) ∧
      IsPiecewiseAffine ((deepReluMlpFoldArch L_mlp m_mlp p q).apply
        (deepReluMlpFoldPack L_mlp m_mlp π_in π_out)) ∧
      ∀ a b : ZMod p, ∀ y : ZMod q,
        (foldModHead p q π_in π_out (quadLogits (fourierQuadMLP π_in) (a, b)) y =
          if y = relabelFoldedTarget π_in π_out (a, b) then (p : ℝ) else 0) ∧
        (foldModHead p q π_in π_out (attnLogits (fourierOneLayerAttn π_in) (a, b)) y =
          if y = relabelFoldedTarget π_in π_out (a, b) then (p : ℝ) else 0) ∧
        (foldModHead p q π_in π_out
            (depthLTransformerLogits (fourierDepthLTransformer L_tr d_tr π_in) (a, b)) y =
          if y = relabelFoldedTarget π_in π_out (a, b) then (p : ℝ) else 0) ∧
        (foldModHead p q π_in π_out (selectiveSSMLogits (fourierSelectiveSSM π_in) (a, b)) y =
          if y = relabelFoldedTarget π_in π_out (a, b) then (p : ℝ) else 0) ∧
        (foldModHead p q π_in π_out (ltiSSMLogits (fourierLTISSM π_in) (a, b)) y =
          if y = relabelFoldedTarget π_in π_out (a, b) then (p : ℝ) else 0)
  new_sota_exact_task2 :
    ∀ {L_res : ℕ}, 1 ≤ L_res → ∀ (a b : ZMod p) (y : ZMod q),
      (foldModHead p q π_in π_out (smtLogits (fourierSoftmaxTransformer π_in) (a, b)) y =
        if y = relabelFoldedTarget π_in π_out (a, b) then (p : ℝ) else 0) ∧
      (foldModHead p q π_in π_out (gluLogits (fourierGLUNet π_in) (a, b)) y =
        if y = relabelFoldedTarget π_in π_out (a, b) then (p : ℝ) else 0) ∧
      (foldModHead p q π_in π_out (swiGLULogits (fourierSwiGLUNet π_in 1) (a, b)) y =
        if y = relabelFoldedTarget π_in π_out (a, b) then (p : ℝ) else 0) ∧
      (foldModHead p q π_in π_out (sparseMoELogits (tokenRoutedMoE π_in) (a, b)) y =
        if y = relabelFoldedTarget π_in π_out (a, b) then (1 : ℝ) else 0) ∧
      (foldModHead p q π_in π_out
          (scaledResNetLogits (fourierScaledResNet L_res π_in) (a, b)) y =
        if y = relabelFoldedTarget π_in π_out (a, b) then (p : ℝ) else 0) ∧
      (foldModHead p q 1 1 (circConvNetLogits (canonicalConvNet p) (a, b)) y =
        if y = foldedModAdd p q (a, b) then (1 : ℝ) else 0) ∧
      (foldModHead p q π_in π_out (cayleyGNNLogits (fourierCayleyGNN π_in) (a, b)) y =
        if y = relabelFoldedTarget π_in π_out (a, b) then (p : ℝ) else 0)
  hierarchy : SOTAArchHierarchy p q
  glu_half_width_advantage :
    (gluNetCost p (2 * p)).params * 2 = (quadMLPCost p (4 * p)).params ∧
    (gluNetCost p (2 * p)).flops * 2 = (quadMLPCost p (4 * p)).flops ∧
    (gluNetCost p (2 * p)).params < (quadMLPCost p (4 * p)).params ∧
    gluFourierFeatures π_in = fourierFeatureMap π_in
  sparseMoE_active_flops_advantage :
    IsValidTopKRouter (tokenRoutedMoE π_in) 1 ∧
    (∀ x : ZMod p × ZMod p,
      routerScore (tokenRoutedMoE π_in) x (zmodEquivFin p (π_in.symm x.1)) = 1 ∧
      (∀ e' : Fin p, e' ≠ zmodEquivFin p (π_in.symm x.1) →
        routerScore (tokenRoutedMoE π_in) x e' = 0 ∧
        routerScore (tokenRoutedMoE π_in) x e' <
          routerScore (tokenRoutedMoE π_in) x (zmodEquivFin p (π_in.symm x.1)))) ∧
    (sparseMoECost p p p 1).flops = ((2 * p * p + p : ℕ) : ℝ≥0∞) ∧
    (sparseMoECost p p p 1).params = ((2 * p * p * p + p * p : ℕ) : ℝ≥0∞) ∧
    ((4 : ℕ) : ℝ≥0∞) * (sparseMoECost p p p 1).flops < (quadMLPCost p (4 * p)).flops ∧
    (∀ {m_exp : ℕ} (θ : SparseMoE p p m_exp) (a b c : ZMod p),
      sparseMoELogits (moeGaugeAct π_in θ) (π_in a, π_in b) (π_in c) =
        sparseMoELogits θ (a, b) c)
  scaledResNet_depth_independent_gd :
    ∀ {L_res : ℕ}, 1 ≤ L_res →
      (∀ (ℓ : Fin L_res) (x : ZMod p × ZMod p),
        resL2Norm (fun t =>
          scaledResNetStateAt (fourierScaledResNet L_res π_in) x (ℓ.val + 1) ℓ.isLt t -
            scaledResNetStateAt (fourierScaledResNet L_res π_in) x ℓ.val (Nat.le_of_lt ℓ.isLt) t) =
          Real.sqrt (p : ℝ) / (L_res : ℝ)) ∧
      (∀ {d m_blk : ℕ} (θ : ScaledResNet p L_res d m_blk) (x y : ZMod p × ZMod p) (K : ℝ),
        0 ≤ K →
        (∀ (ℓ : Fin L_res) (h h' : Fin d → ℝ),
          resL2Norm (fun t => resBlockOut (θ.blocks ℓ) h t - resBlockOut (θ.blocks ℓ) h' t) ≤
            K * resL2Norm (fun t => h t - h' t)) →
        resL2Norm (fun t => scaledResNetState θ x t - scaledResNetState θ y t) ≤
          (1 + K / (L_res : ℝ)) ^ L_res * resL2Norm (fun t => θ.E_in x t - θ.E_in y t) ∧
        resL2Norm (fun t => scaledResNetState θ x t - scaledResNetState θ y t) ≤
          Real.exp K * resL2Norm (fun t => θ.E_in x t - θ.E_in y t)) ∧
      ((fun x => resFeatureSlice (scaledResNetState (fourierScaledResNet L_res π_in) x)) =
        fourierFeatureMap π_in) ∧
      (∀ {η wd : ℝ}, 0 ≤ wd → 0 < η * (1 + wd) → η * (1 + wd) < 1 →
        ∀ t : ℕ, Real.log 2 / (η * (1 + wd)) < (t : ℝ) →
          (∀ x : ZMod p × ZMod p, ∀ c : ZMod p, c ≠ relabelTarget π_in x →
            spectralPred (scaledResNetLayerFeatures L_res π_in)
              (spectralGDTrajectory (scaledResNetLayerFeatures L_res π_in)
                (fun z c' => if c' = relabelTarget π_in z then 1 else 0) η wd (fun _ _ => 0) t) x c <
            spectralPred (scaledResNetLayerFeatures L_res π_in)
              (spectralGDTrajectory (scaledResNetLayerFeatures L_res π_in)
                (fun z c' => if c' = relabelTarget π_in z then 1 else 0) η wd (fun _ _ => 0) t) x
              (relabelTarget π_in x)) ∧
          (∀ x : ZMod p × ZMod p, ∀ y : ZMod q, y ≠ relabelFoldedTarget π_in π_out x →
            spectralPred (scaledResNetLayerFeatures L_res π_in)
              (spectralGDTrajectory (scaledResNetLayerFeatures L_res π_in)
                (fun z y' => if y' = relabelFoldedTarget π_in π_out z then 1 else 0)
                η wd (fun _ _ => 0) t) x y <
            spectralPred (scaledResNetLayerFeatures L_res π_in)
              (spectralGDTrajectory (scaledResNetLayerFeatures L_res π_in)
                (fun z y' => if y' = relabelFoldedTarget π_in π_out z then 1 else 0)
                η wd (fun _ _ => 0) t) x
              (relabelFoldedTarget π_in π_out x)))
  /-- Canonical known-group (`π = 1` ONLY) `CircularConvNet` (`p` params, `p²` direct-conv FLOPs),
  paired explicitly with impossibility on arbitrary unknown relabellings `π ∈ S_p` for `p ≥ 4`. -/
  circularConv_fourier_and_separation :
    (∀ (w x : ZMod p → ℝ) (k : Fin p), dftC (circConv w x) k = dftC w k * dftC x k) ∧
    (∀ (θ : CircularConvNet p) (a b c s : ZMod p),
      circConvNetLogits θ (a + s, b) (c + s) = circConvNetLogits θ (a, b) c) ∧
    ((circConvNetCost p).params = ((p : ℕ) : ℝ≥0∞)) ∧
    ((circConvNetCost p).flops = ((p * p : ℕ) : ℝ≥0∞)) ∧
    ((circConvNetCost p).params * ((12 * p : ℕ) : ℝ≥0∞) = (quadMLPCost p (4 * p)).params) ∧
    ((circConvNetCost p).params < (quadMLPCost p (4 * p)).params) ∧
    (4 ≤ p → ∃ π : Equiv.Perm (ZMod p), ∀ θ : CircularConvNet p,
      ¬ (∀ a b c : ZMod p, c ≠ relabelTarget π (a, b) →
        circConvNetLogits θ (a, b) c < circConvNetLogits θ (a, b) (relabelTarget π (a, b))))
  softmaxTransformer_rope_and_concentration :
    (∀ (θ₁ θ₂ : ℝ) (u v : Fin 2 → ℝ),
      ((ropeRotate2D θ₁ u 0) ^ 2 + (ropeRotate2D θ₁ u 1) ^ 2 = (u 0) ^ 2 + (u 1) ^ 2) ∧
      (ropeRotate2D θ₁ (ropeRotate2D θ₂ u) = ropeRotate2D (θ₁ + θ₂) u) ∧
      (ropeRotate2D θ₁ u 0 * ropeRotate2D θ₂ v 0 + ropeRotate2D θ₁ u 1 * ropeRotate2D θ₂ v 1 =
        u 0 * ropeRotate2D (θ₂ - θ₁) v 0 + u 1 * ropeRotate2D (θ₂ - θ₁) v 1)) ∧
    (∀ (β Δ : ℝ) (scores : Fin 2 → ℝ) (j other : Fin 2),
      j ≠ other → 0 < β → Δ ≤ scores j - scores other →
      1 / (1 + Real.exp (-β * Δ)) ≤ softmaxAttnWeight β scores j) ∧
    (smtHidden (fourierSoftmaxTransformer π_in) = fourierFeatureMap π_in)
  cayleyGNN_symmetry_and_fourier :
    (∀ {d : ℕ} (θ : CayleyGNN p d) (a b c : ZMod p),
      cayleyGNNLogits θ (a, b) c = cayleyGNNLogits θ (b, a) c) ∧
    (cayleyGNNAgg (fourierCayleyGNN π_in) = fourierFeatureMap π_in) ∧
    (∀ {d : ℕ} (θ : CayleyGNN p d) (α : ℝ), α ≠ 0 →
      (∀ a b c : ZMod p, cayleyGNNLogits θ (a, b) c = if c = relabelTarget π_in (a, b) then α else 0) →
      p ≤ d)

/-- **12-Family SOTA Architecture Predictive Theorem (`sota_twelve_arch_predictive_theorem`):**
for any `p ≥ 2`, `q ≥ 1`, and permutations `(π_in, π_out)`, proves simultaneously exact Task 1 &
Task 2 expressivity across all 12 SOTA architecture families, exact `CostVector` alignment, the
strict parameter & active-FLOP hierarchy (`SparseMoE` `>4×` dense-expert active-FLOP savings
`2p²+p` vs `8p(p+1)` at `2p³+p²` total params), genuine sequential `1/L`-`ScaledResNet` discrete
Gronwall `exp K` Lipschitz stability + all-layers-active + two-register Fourier witness +
simultaneous frozen-feature multi-branch readout GD, `CircularConvNet` Fourier diagonalization &
`Ω(p)` parameter separation on canonical known-group `π = 1` ONLY (plus provable impossibility on
arbitrary unknown relabellings `π` for `p ≥ 4`), `SoftmaxTransformer` RoPE & finite-`β`
concentration (honest constant `(1/2, 1/2)` DC-coordinate attention & `R(0) = I` RoPE caveat on
`fourierSoftmaxTransformer`), and `CayleyGNN` permutation symmetry & capacity lower bound. -/
theorem sota_twelve_arch_predictive_theorem {p q : ℕ} [NeZero p] [NeZero q]
    (hp : 2 ≤ p) (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) :
    SOTATwelveArchCert p q π_in π_out where
  evaluator_alignment a :=
    ⟨(sotaTask1Cost_exact a p).1, (sotaTask1Cost_exact a p).2,
     (sotaTask2Cost_exact a p q).1, (sotaTask2Cost_exact a p q).2⟩
  original_six_exact_task1 hL_mlp hm_mlp hL_tr hd_tr a b c :=
    ⟨quadMLP_exact_logits π_in a b c,
     deepReLUMLP_exact_logits hL_mlp hm_mlp π_in a b c,
     transformer_exact_logits π_in a b c,
     depthL_transformer_exact_logits hL_tr hd_tr π_in a b c,
     selectiveSSM_exact_logits π_in a b c,
     ltiSSM_exact_logits π_in a b c⟩
  new_sota_exact_task1 hL_res a b c :=
    sota_six_new_archs_exact_task1 hL_res π_in a b c
  original_six_exact_task2 hL_mlp hm_mlp hL_tr hd_tr := by
    have hg := deepReLUMLP_foldMod_grammar_exact (p := p) (q := q) hL_mlp hm_mlp π_in π_out
    refine ⟨hg.2.1, hg.2.2, fun a b y => ?_⟩
    rw [← OpenTheory.Instances.ModArith.ExpandedAssumptions.relabelFoldTarget_eq_relabelFoldedTarget π_in π_out]
    exact ⟨quadMLP_foldMod_exact π_in π_out a b y,
      oneLayerAttn_foldMod_exact π_in π_out a b y,
      depthLTransformer_foldMod_exact hL_tr hd_tr π_in π_out a b y,
      selectiveSSM_foldMod_exact π_in π_out a b y,
      ltiSSM_foldMod_exact π_in π_out a b y⟩
  new_sota_exact_task2 hL_res a b y :=
    sota_six_new_archs_exact_task2 hL_res π_in π_out a b y
  hierarchy := sotaArch_param_hierarchy hp
  glu_half_width_advantage := by
    have hglu := gluNet_half_width_of_quadMLP π_in
    exact ⟨hglu.2.1, hglu.2.2.1, hglu.2.2.2.1, gluNet_internal_fourier_rep π_in⟩
  sparseMoE_active_flops_advantage := by
    have hmoe := sparseMoE_active_flops_strictly_less_than_dense π_in
    exact ⟨tokenRoutedMoE_valid_top1 π_in, tokenRoutedMoE_router_strict_max π_in,
      hmoe.1, hmoe.2.1, hmoe.2.2.2.2.1,
      fun θ a b c =>
        (sparseMoE_router_gauge_equivariant π_in θ a b c ⟨0, Nat.pos_of_ne_zero (NeZero.ne p)⟩).2.2⟩
  scaledResNet_depth_independent_gd hL_res := by
    refine ⟨fun ℓ x => (scaledResNet_all_layers_active hL_res π_in ℓ x).2.2,
      fun {d m_blk} θ x y K hK hblk =>
        (scaledResNet_depth_independent_lipschitz (d := d) (m_blk := m_blk) hL_res π_in).1
          θ x y K hK hblk,
      (scaledResNet_depth_independent_lipschitz (d := 4 * p) (m_blk := 2 * p) hL_res π_in).2.2,
      fun hwd hr0 hr1 t ht => ?_⟩
    have hgd := scaledResNet_all_layers_simultaneous_gd_convergence hL_res π_in π_out hwd hr0 hr1 t ht
    exact ⟨hgd.2.1, hgd.2.2⟩
  circularConv_fourier_and_separation := by
    have hsep := circularConvNet_param_separation_vs_dense_mlp (p := p) (q := q) hp
    exact ⟨circularConv_fourier_diagonalization, circularConvNet_shift_equivariant,
      hsep.1, rfl, hsep.2.1, hsep.2.2.1,
      fun hp4 => circularConvNet_cannot_solve_arbitrary_relabel hp4⟩
  softmaxTransformer_rope_and_concentration :=
    ⟨ropeRotate2D_orthogonal_and_relative,
     fun _ _ scores _ _ hne hβ hgap => (softmaxAttn_sharp_concentration scores hne hβ hgap).1,
     softmaxTransformer_internal_fourier_rep π_in⟩
  cayleyGNN_symmetry_and_fourier :=
    ⟨fun θ a b c => cayleyGNN_permutation_symmetric θ a b c,
     cayleyGNN_internal_fourier_rep π_in,
     fun θ α hα hex => cayleyGNN_dim_lower_bound π_in θ α hα hex⟩

/-! ## Section 2: Sharp Task 2 Bounds & Symmetric Label Noise Predictive Certificate -/

/-- Predictive certificate uniting Task 2's sharp `Θ(q / p²)` Huber contamination breakdown,
strict `144 * q < p` contamination separation vs. Task 1, sharp `Ω(p² / q)` WoR/IID and
`Ω((p² / q) log (p / q))` hypercube minimax exact-recovery lower bounds, strict Task 2 vs. Task 1
exact-recovery hardness separation, and Symmetric Label Noise exact excess risk, ERM PAC upper
bounds, and KL/Pinsker Le Cam lower bounds for both Task 1 and Task 2. -/
structure Task2TightAndNoiseCert (p q : ℕ) [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) : Prop where
  sharp_huber_contamination_breakdown :
    ∀ (n : ℕ) {ε : ℝ≥0∞},
      ENNReal.ofReal (4 * (q : ℝ) / ((p : ℝ) * (p : ℝ))) ≤ ε → ε ≤ 1 →
      ∃ (Q₁ Q₂ : Measure ((ZMod p × ZMod p) × ZMod q))
        (S₁ S₂ : Measure (Fin n → (ZMod p × ZMod p) × ZMod q)),
        GuardedContaminated (foldedIidExampleLaw p q π_in π_out) Q₁ ε S₁ ∧
        GuardedContaminated (foldedIidExampleLaw p q
          (Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in) π_out) Q₂ ε S₂ ∧
        Probability.tvDist S₁ S₂ = 0 ∧
        (∀ A : (Fin n → (ZMod p × ZMod p) × ZMod q) → (ZMod p × ZMod p → ZMod q),
          ENNReal.ofReal (1 / 2) ≤
            max (S₁ {d | A d ≠ relabelFoldedTarget π_in π_out})
                (S₂ {d | A d ≠ relabelFoldedTarget
                  (Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in) π_out})) ∧
        (∀ A : (Fin n → (ZMod p × ZMod p) × ZMod q) → (ZMod p × ZMod p → ZMod q),
          ENNReal.ofReal ((q : ℝ) / ((p : ℝ) * (p : ℝ))) ≤
            max (∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d)
                  (relabelFoldedTarget π_in π_out)) ∂S₁)
                (∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d)
                  (relabelFoldedTarget
                    (Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in) π_out)) ∂S₂))
  sharp_huber_contamination_theta_bracket :
    (∃ n : ℕ, 1 ≤ n ∧
      ∀ (π₁ : Equiv.Perm (ZMod p)) (π₂ : Equiv.Perm (ZMod q))
        {ε : ℝ≥0∞}, ε ≤ ENNReal.ofReal ((q : ℝ) / (6 * ((p : ℝ) * (p : ℝ)))) →
      ∀ (Q : Measure ((ZMod p × ZMod p) × ZMod q))
        (S : Measure (Fin n → (ZMod p × ZMod p) × ZMod q)),
        GuardedContaminated (foldedIidExampleLaw p q π₁ π₂) Q ε S →
      ∀ (erm : (Fin n → (ZMod p × ZMod p) × ZMod q) → (ZMod p × ZMod p → ZMod q)),
        (∀ d, erm d ∈ foldedHypothesisClass p q) →
        (∀ d, foldedEmpErrRate d (erm d) ≤
          foldedEmpErrRate d (relabelFoldedTarget π₁ π₂)) →
        (∫ d, foldedDisagreeFrac (erm d) (relabelFoldedTarget π₁ π₂) ∂S <
          (q : ℝ) / ((p : ℝ) * (p : ℝ))) ∧
        (∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (erm d) (relabelFoldedTarget π₁ π₂)) ∂S <
          ENNReal.ofReal ((q : ℝ) / ((p : ℝ) * (p : ℝ))))) ∧
    (∀ {ε : ℝ≥0∞}, ENNReal.ofReal (4 * (q : ℝ) / ((p : ℝ) * (p : ℝ))) ≤ ε → ε ≤ 1 →
      ∀ (n : ℕ) (A : (Fin n → (ZMod p × ZMod p) × ZMod q) → (ZMod p × ZMod p → ZMod q)),
      ∃ (π₁ : Equiv.Perm (ZMod p)) (π₂ : Equiv.Perm (ZMod q))
        (Q : Measure ((ZMod p × ZMod p) × ZMod q))
        (S : Measure (Fin n → (ZMod p × ZMod p) × ZMod q)),
        GuardedContaminated (foldedIidExampleLaw p q π₁ π₂) Q ε S ∧
        ((q : ℝ) / ((p : ℝ) * (p : ℝ)) ≤
          ∫ d, foldedDisagreeFrac (A d) (relabelFoldedTarget π₁ π₂) ∂S) ∧
        (ENNReal.ofReal ((q : ℝ) / ((p : ℝ) * (p : ℝ))) ≤
          ∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d) (relabelFoldedTarget π₁ π₂)) ∂S))
  strict_contamination_separation_vs_task1 :
    144 * q < p →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      ∀ {n : ℕ}, 48 * (p : ℝ) * Real.log (6 * (p : ℝ) / δ) ≤ (n : ℝ) →
      ∃ ε ∈ Set.Ioo (0 : ℝ≥0∞) (ENNReal.ofReal (1 / (36 * (p : ℝ)))),
        (∀ (Q : Measure ((ZMod p × ZMod p) × ZMod p))
          (S : Measure (Fin n → (ZMod p × ZMod p) × ZMod p)),
          GuardedContaminated (iidExampleLaw p π_in) Q ε S →
          S {d | ∃ f ∈ hypothesisClass p, f ≠ relabelTarget π_in ∧
            empErrRate d f ≤ empErrRate d (relabelTarget π_in)} ≤ ENNReal.ofReal δ) ∧
        (∃ (Q₁ Q₂ : Measure ((ZMod p × ZMod p) × ZMod q))
          (S₁ S₂ : Measure (Fin n → (ZMod p × ZMod p) × ZMod q)),
          GuardedContaminated (foldedIidExampleLaw p q π_in π_out) Q₁ ε S₁ ∧
          GuardedContaminated (foldedIidExampleLaw p q
            (Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in) π_out) Q₂ ε S₂ ∧
          Probability.tvDist S₁ S₂ = 0 ∧
          (∀ A : (Fin n → (ZMod p × ZMod p) × ZMod q) → (ZMod p × ZMod p → ZMod q),
            ENNReal.ofReal (1 / 2) ≤
              max (S₁ {d | A d ≠ relabelFoldedTarget π_in π_out})
                  (S₂ {d | A d ≠ relabelFoldedTarget
                    (Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in) π_out})) ∧
          (∀ A : (Fin n → (ZMod p × ZMod p) × ZMod q) → (ZMod p × ZMod p → ZMod q),
            ENNReal.ofReal ((q : ℝ) / ((p : ℝ) * (p : ℝ))) ≤
              max (∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d)
                    (relabelFoldedTarget π_in π_out)) ∂S₁)
                  (∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d)
                    (relabelFoldedTarget
                      (Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in) π_out)) ∂S₂)))
  sharp_iid_and_wor_swap_lower_bounds :
    ∀ {n : ℕ}, (n : ℝ) ≤ ((p : ℝ) * (p : ℝ)) / (8 * (q : ℝ)) →
      (∀ A : (Fin n → (ZMod p × ZMod p) × ZMod q) → (ZMod p × ZMod p → ZMod q),
        ENNReal.ofReal (1 / 4) ≤
          max (foldedIidDatasetLaw p q π_in π_out n {d | A d ≠ relabelFoldedTarget π_in π_out})
              (foldedIidDatasetLaw p q
                  (Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in) π_out n
                {d | A d ≠ relabelFoldedTarget
                  (Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in) π_out}) ∧
        ENNReal.ofReal ((q : ℝ) / (2 * (p : ℝ) * (p : ℝ))) ≤
          max (∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d) (relabelFoldedTarget π_in π_out))
                ∂foldedIidDatasetLaw p q π_in π_out n)
              (∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d)
                  (relabelFoldedTarget (Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in) π_out))
                ∂foldedIidDatasetLaw p q
                  (Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in) π_out n)) ∧
      (∀ {S₁ S₂ : Measure (Fin n → (ZMod p × ZMod p) × ZMod q)},
        Sampling.WithoutReplacement (relabelFoldedTask π_in π_out) S₁ →
        Sampling.WithoutReplacement
          (relabelFoldedTask (Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in) π_out) S₂ →
        ∀ A : (Fin n → (ZMod p × ZMod p) × ZMod q) → (ZMod p × ZMod p → ZMod q),
          ENNReal.ofReal (1 / 4) ≤
            max (S₁ {d | A d ≠ relabelFoldedTarget π_in π_out})
                (S₂ {d | A d ≠ relabelFoldedTarget
                  (Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in) π_out}) ∧
          ENNReal.ofReal ((q : ℝ) / (2 * (p : ℝ) * (p : ℝ))) ≤
            max (∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d) (relabelFoldedTarget π_in π_out)) ∂S₁)
                (∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d)
                  (relabelFoldedTarget (Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in) π_out)) ∂S₂))
  sharp_hypercube_log_minimax_lower_bound :
    16 * q ≤ p →
      ∀ {n : ℕ},
        (n : ℝ) ≤ ((p : ℝ) * (p : ℝ)) / (16 * (q : ℝ)) * Real.log ((p : ℝ) / (8 * (q : ℝ))) →
        ENNReal.ofReal (1 / 2) ≤
          foldedIidDatasetLaw p q π_in π_out n
            {d | ∃ h ∈ foldedHypothesisClass p q, h ≠ relabelFoldedTarget π_in π_out ∧
              ∀ i, h (d i).1 = (d i).2} ∧
        (∀ A : (Fin n → (ZMod p × ZMod p) × ZMod q) → (ZMod p × ZMod p → ZMod q),
          ENNReal.ofReal (1 / 4) ≤
            ⨆ σ : Equiv.Perm (ZMod p),
              foldedIidDatasetLaw p q σ π_out n {d | A d ≠ relabelFoldedTarget σ π_out} ∧
          ENNReal.ofReal ((q : ℝ) / ((p : ℝ) * (p : ℝ))) ≤
            ⨆ σ : Equiv.Perm (ZMod p),
              ∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d) (relabelFoldedTarget σ π_out))
                ∂foldedIidDatasetLaw p q σ π_out n)
  strict_task2_harder_than_task1_exact_recovery :
    ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      64 * (q : ℝ) * Real.log (4 * (p : ℝ) / δ) + 1 ≤ (p : ℝ) →
      ∃ n : ℕ,
        8 * (p : ℝ) * Real.log (4 * (p : ℝ) / δ) ≤ (n : ℝ) ∧
        (n : ℝ) ≤ ((p : ℝ) * (p : ℝ)) / (8 * (q : ℝ)) ∧
        iidDatasetLaw p π_in n
          {d | ∃ f ∈ hypothesisClass p, f ≠ relabelTarget π_in ∧ ∀ i, f (d i).1 = (d i).2} ≤
          ENNReal.ofReal δ ∧
        (∀ A : (Fin n → (ZMod p × ZMod p) × ZMod q) → (ZMod p × ZMod p → ZMod q),
          ENNReal.ofReal (1 / 4) ≤
            max (foldedIidDatasetLaw p q π_in π_out n {d | A d ≠ relabelFoldedTarget π_in π_out})
                (foldedIidDatasetLaw p q
                    (Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in) π_out n
                  {d | A d ≠ relabelFoldedTarget
                    (Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in) π_out}))
  symLabelNoise_task1_exact_and_pac :
    (∀ {κ : Kernel (ZMod p × ZMod p) (ZMod p)} {η : ℝ≥0∞},
      GuardedSymmetricLabelNoise κ (relabelTarget π_in) η →
      ∀ h : ZMod p × ZMod p → ZMod p,
        StatLean.StatisticalLearning.risk
            (dataLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p))) κ) zeroOnePointLoss h -
          StatLean.StatisticalLearning.bestRisk
            (dataLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p))) κ)
            {g : ZMod p × ZMod p → ZMod p | Measurable g} zeroOnePointLoss =
          (1 - η.toReal) * disagreeFrac h (relabelTarget π_in)) ∧
    (∀ {κ : Kernel (ZMod p × ZMod p) (ZMod p)} {η : ℝ≥0∞},
      GuardedSymmetricLabelNoise κ (relabelTarget π_in) η → η < 1 →
      ∀ {n : ℕ}, 1 ≤ n → ∀ {ε δ : ℝ}, 0 < ε → 0 < δ →
      (2 / ((1 - η.toReal) ^ 2 * ε ^ 2)) *
        Real.log (2 * ((task1HypothesisFinset p).card : ℝ) / δ) ≤ (n : ℝ) →
      ∀ erm : (Fin n → (ZMod p × ZMod p) × ZMod p) → (ZMod p × ZMod p → ZMod p),
        (∀ d, erm d ∈ hypothesisClass p) →
        (∀ d, ∀ h ∈ hypothesisClass p,
          StatLean.StatisticalLearning.empRisk zeroOnePointLoss d (erm d) ≤
            StatLean.StatisticalLearning.empRisk zeroOnePointLoss d h) →
        StatLean.StatisticalLearning.sampleLaw
            (dataLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p))) κ) n
            {d | ε < disagreeFrac (erm d) (relabelTarget π_in)} ≤ ENNReal.ofReal δ) ∧
    (∀ {u v : ZMod p}, u ≠ v →
      ∀ {κ₁ κ₂ : Kernel (ZMod p × ZMod p) (ZMod p)} {η : ℝ≥0∞},
      GuardedSymmetricLabelNoise κ₁ (relabelTarget π_in) η →
      GuardedSymmetricLabelNoise κ₂ (relabelTarget (Equiv.swap u v * π_in)) η →
      0 < η → ∀ {n : ℕ}, (n : ℝ) * (12 * (1 - η.toReal) ^ 2) ≤ η.toReal →
      ∀ A : (Fin n → (ZMod p × ZMod p) × ZMod p) → (ZMod p × ZMod p → ZMod p),
        ENNReal.ofReal (1 / 4) ≤
          max (StatLean.StatisticalLearning.sampleLaw
                (dataLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p))) κ₁) n
                {d | A d ≠ relabelTarget π_in})
              (StatLean.StatisticalLearning.sampleLaw
                (dataLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p))) κ₂) n
                {d | A d ≠ relabelTarget (Equiv.swap u v * π_in)}))
  symLabelNoise_task2_exact_and_pac :
    (∀ {κ : Kernel (ZMod p × ZMod p) (ZMod q)} {η : ℝ≥0∞},
      GuardedSymmetricLabelNoise κ (relabelFoldedTarget π_in π_out) η →
      ∀ h : ZMod p × ZMod p → ZMod q,
        StatLean.StatisticalLearning.risk
            (dataLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p))) κ) zeroOnePointLoss h -
          StatLean.StatisticalLearning.bestRisk
            (dataLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p))) κ)
            {g : ZMod p × ZMod p → ZMod q | Measurable g} zeroOnePointLoss =
          (1 - η.toReal) * foldedDisagreeFrac h (relabelFoldedTarget π_in π_out)) ∧
    (∀ {κ : Kernel (ZMod p × ZMod p) (ZMod q)} {η : ℝ≥0∞},
      GuardedSymmetricLabelNoise κ (relabelFoldedTarget π_in π_out) η → η < 1 →
      ∀ {n : ℕ}, 1 ≤ n → ∀ {ε δ : ℝ}, 0 < ε → 0 < δ →
      (2 / ((1 - η.toReal) ^ 2 * ε ^ 2)) *
        Real.log (2 * ((foldedHypothesisFinset p q).card : ℝ) / δ) ≤ (n : ℝ) →
      ∀ erm : (Fin n → (ZMod p × ZMod p) × ZMod q) → (ZMod p × ZMod p → ZMod q),
        (∀ d, erm d ∈ foldedHypothesisClass p q) →
        (∀ d, ∀ h ∈ foldedHypothesisClass p q,
          StatLean.StatisticalLearning.empRisk zeroOnePointLoss d (erm d) ≤
            StatLean.StatisticalLearning.empRisk zeroOnePointLoss d h) →
        StatLean.StatisticalLearning.sampleLaw
            (dataLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p))) κ) n
            {d | ε < foldedDisagreeFrac (erm d) (relabelFoldedTarget π_in π_out)} ≤
          ENNReal.ofReal δ) ∧
    (∀ {κ₁ κ₂ : Kernel (ZMod p × ZMod p) (ZMod q)} {η : ℝ≥0∞},
      GuardedSymmetricLabelNoise κ₁ (relabelFoldedTarget π_in π_out) η →
      GuardedSymmetricLabelNoise κ₂
        (relabelFoldedTarget (Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in) π_out) η →
      0 < η → ∀ {n : ℕ},
      (n : ℝ) * (8 * (q : ℝ) ^ 2 * (1 - η.toReal) ^ 2) ≤ η.toReal * ((p : ℝ) * (p : ℝ)) →
      ∀ A : (Fin n → (ZMod p × ZMod p) × ZMod q) → (ZMod p × ZMod p → ZMod q),
        ENNReal.ofReal (1 / 4) ≤
          max (StatLean.StatisticalLearning.sampleLaw
                (dataLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p))) κ₁) n
                {d | A d ≠ relabelFoldedTarget π_in π_out})
              (StatLean.StatisticalLearning.sampleLaw
                (dataLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p))) κ₂) n
                {d | A d ≠ relabelFoldedTarget
                  (Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in) π_out}))

/-- **Sharp Task 2 Bounds & Symmetric Label Noise Predictive Theorem
(`task2_tight_bounds_and_noise_theorem`):** for every prime pair `q < p` with `5 ≤ p` and
permutations `(π_in, π_out)`, certifies sharp `Θ(q / p²)` Huber breakdown, `144 * q < p`
contamination separation vs. Task 1, `Ω(p² / q)` WoR/IID & `Ω((p² / q) log (p / q))` hypercube
minimax lower bounds, strict Task 2 vs. Task 1 exact-recovery hardness, and complete Symmetric
Label Noise upper & KL/Pinsker lower bounds on both Task 1 and Task 2. -/
theorem task2_tight_bounds_and_noise_theorem {p q : ℕ} [NeZero p] [NeZero q]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hp5 : 5 ≤ p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) :
    Task2TightAndNoiseCert p q π_in π_out where
  sharp_huber_contamination_breakdown := by
    intro n ε hε_lo hε_hi
    exact folded_contaminated_sharp_breakdown_leCam_lower_bound hp hq hqp hp5 π_in π_out n hε_lo hε_hi
  sharp_huber_contamination_theta_bracket :=
    folded_contaminated_sharp_theta_q_div_psq_bracket hp hq hqp hp5
  strict_contamination_separation_vs_task1 := by
    intro hsep δ hδ0 hδ1 n hsample
    exact folded_contaminated_separation_vs_task1 hp hq hsep π_in π_out hδ0 hδ1 hsample
  sharp_iid_and_wor_swap_lower_bounds := by
    intro n hn
    refine ⟨fun A => ?_, ?_⟩
    · have h := folded_iid_twoPoint_sharp_swap0q_lower_bound hp hq hqp hp5 π_in π_out hn A
      exact ⟨le_trans h.1 h.2.1, le_trans h.2.2.1 h.2.2.2⟩
    · intro S₁ S₂ hS₁ hS₂ A
      have h := folded_wor_twoPoint_sharp_swap0q_lower_bound hp hq hqp hp5 π_in π_out hn hS₁ hS₂ A
      exact ⟨le_trans h.1 h.2.1, le_trans h.2.2.1 h.2.2.2⟩
  sharp_hypercube_log_minimax_lower_bound := by
    intro h16 n hn
    exact ⟨folded_iid_multiSwap_log_lower_bound hp hq h16 π_in π_out hn,
      fun A => folded_iid_multiSwap_minimax_log_lower_bound hp hq h16 π_out hn A⟩
  strict_task2_harder_than_task1_exact_recovery := by
    intro δ hδ0 hδ1 hgap
    obtain ⟨n, h1, h2, h3, h4, _⟩ :=
      task2_strictly_harder_than_task1_exact_recovery hp hq hqp π_in π_out hδ0 hδ1 hgap
    exact ⟨n, h1, h2, h3, h4⟩
  symLabelNoise_task1_exact_and_pac := by
    refine ⟨?_, ?_, ?_⟩
    · intro κ η hG h
      exact (task1_symLabelNoise_exact_excessRisk π_in hG h).2.2
    · intro κ η hG hη n hn ε δ hε hδ hsample erm herm_mem herm_min
      have hmem_fin : relabelTarget π_in ∈ task1HypothesisFinset p := by
        simp [task1HypothesisFinset]
      exact symLabelNoise_minEmpErr_sample_complexity hG hη (task1HypothesisFinset p) hmem_fin
        hn hε hδ hsample erm
        (fun d => by simpa [task1HypothesisFinset, hypothesisClass] using herm_mem d)
        (fun d h hh => herm_min d h (by simpa [task1HypothesisFinset, hypothesisClass] using hh))
    · intro u v huv κ₁ κ₂ η hG₁ hG₂ hη n hn A
      exact (task1_symLabelNoise_leCam_lower_bound hp5 π_in huv hG₁ hG₂ hη hn A).1
  symLabelNoise_task2_exact_and_pac := by
    refine ⟨?_, ?_, ?_⟩
    · intro κ η hG h
      exact (task2_symLabelNoise_exact_excessRisk π_in π_out hG h).2.2
    · intro κ η hG hη n hn ε δ hε hδ hsample erm herm_mem herm_min
      have hmem_fin : relabelFoldedTarget π_in π_out ∈ foldedHypothesisFinset p q :=
        (mem_foldedHypothesisFinset _).mpr ⟨(π_in, π_out), rfl⟩
      have hset : {d : Fin n → (ZMod p × ZMod p) × ZMod q |
          ε < foldedDisagreeFrac (erm d) (relabelFoldedTarget π_in π_out)} =
          {d | ε < disagreeFrac (erm d) (relabelFoldedTarget π_in π_out)} := by
        ext d; simp [foldedDisagreeFrac_eq_disagreeFrac]
      rw [hset]
      exact symLabelNoise_minEmpErr_sample_complexity hG hη (foldedHypothesisFinset p q)
        hmem_fin hn hε hδ hsample erm
        (fun d => (mem_foldedHypothesisFinset _).mpr (herm_mem d))
        (fun d h hh => herm_min d h ((mem_foldedHypothesisFinset _).mp hh))
    · intro κ₁ κ₂ η hG₁ hG₂ hη n hn A
      exact (task2_symLabelNoise_leCam_lower_bound hp hq hqp hp5 π_in π_out hG₁ hG₂ hη hn A).1

/-! ## Section 3: Finite-Sample Coupled Dynamics, 3-Axis Phase Diagrams & Matrix Factorization -/

/-- Predictive certificate uniting finite-sample coupled empirical ridge GD (`HasDerivAt`,
`wd`-strong convexity, `(1 - η * wd)^t` contraction on ANY dataset `S`, replace-one stability,
and deterministic optimization + uncollapsed empirical-to-population estimation-error
decomposition on Task 1 & Task 2 — with `‖W_S - W_pop*‖_F²` left explicit rather than
probabilistically bounded in `n`), complete 3-axis `(η, wd, a₀)` phase diagrams (on population
`SpectralProjGram`), and coupled 2-layer matrix factorization (Noether balance conservation
`deriv (Aᵀ A - B Bᵀ) = 0` + discrete coupled SVD convergence). -/
structure CoupledDynamicsPhaseCert (p q : ℕ) [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (η_init a_lo a_hi ε_init : ℝ) : Prop where
  empRidge_calculus_and_uniqueness :
    ∀ {n : ℕ}, 1 ≤ n → ∀ {wd : ℝ}, 0 < wd →
      ∀ (S : Fin n → (ZMod p × ZMod p) × (ZMod p → ℝ)),
        (∀ (W : ZMod p → Fin (2 * p) → ℝ) (c₀ : ZMod p) (j₀ : Fin (2 * p)),
          HasDerivAt
            (fun t : ℝ => empRidgeLoss (fourierFeatureMap π_in) wd S
              (fun c j => if c = c₀ ∧ j = j₀ then t else W c j))
            (empRidgeGrad (fourierFeatureMap π_in) wd S W c₀ j₀)
            (W c₀ j₀)) ∧
        (∀ W W' : ZMod p → Fin (2 * p) → ℝ,
          (wd / 2) * frobNormSq (fun c j => W' c j - W c j) ≤
            empRidgeLoss (fourierFeatureMap π_in) wd S W' -
              empRidgeLoss (fourierFeatureMap π_in) wd S W -
              frobInner (empRidgeGrad (fourierFeatureMap π_in) wd S W)
                (fun c j => W' c j - W c j)) ∧
        (∃! W_star : ZMod p → Fin (2 * p) → ℝ,
          (∀ c j, empRidgeGrad (fourierFeatureMap π_in) wd S W_star c j = 0) ∧
          (∀ W : ZMod p → Fin (2 * p) → ℝ,
            empRidgeLoss (fourierFeatureMap π_in) wd S W_star ≤
              empRidgeLoss (fourierFeatureMap π_in) wd S W))
  finiteSample_endToEnd_task1 :
    ∀ {n : ℕ}, 1 ≤ n → ∀ {wd η : ℝ}, 0 < wd → 0 < η → η ≤ 1 / ((p : ℝ) + wd) →
      ∀ (S S' : Fin n → (ZMod p × ZMod p) × (ZMod p → ℝ)) (i₀ : Fin n),
        (∀ i : Fin n, i ≠ i₀ → S i = S' i) →
        (∀ i : Fin n, ∑ c : ZMod p, ((S i).2 c) ^ 2 ≤ 1) →
        (∀ i : Fin n, ∑ c : ZMod p, ((S' i).2 c) ^ 2 ≤ 1) →
        ∀ (W₀ W_S W_S' : ZMod p → Fin (2 * p) → ℝ),
          (∀ c j, empRidgeGrad (fourierFeatureMap π_in) wd S W_S c j = 0) →
          (∀ c j, empRidgeGrad (fourierFeatureMap π_in) wd S' W_S' c j = 0) →
          (∀ t : ℕ,
            frobNormSq (fun c j =>
              empRidgeGDTrajectory (fourierFeatureMap π_in) η wd S W₀ t c j - W_S c j) ≤
            (1 - η * wd) ^ t * frobNormSq (fun c j => W₀ c j - W_S c j)) ∧
          (Real.sqrt (frobNormSq (fun c j => W_S c j - W_S' c j)) ≤
            (2 * Real.sqrt (p : ℝ) * (1 + Real.sqrt (p : ℝ) / Real.sqrt wd)) / ((n : ℝ) * wd)) ∧
          (∀ t : ℕ,
            popSqRisk (fourierFeatureMap π_in)
                (fun x c => if c = relabelTarget π_in x then 1 else 0)
                (empRidgeGDTrajectory (fourierFeatureMap π_in) η wd S W₀ t) ≤
              (3 / 2 : ℝ) *
                ((1 - η * wd) ^ t * frobNormSq (fun c j => W₀ c j - W_S c j) +
                 frobNormSq (fun c j => W_S c j - (1 / (1 + wd)) * fourierTask1Readout π_in c j) +
                 (wd / (1 + wd)) ^ 2))
  finiteSample_endToEnd_task2 :
    ∀ {n : ℕ}, 1 ≤ n → ∀ {wd η : ℝ}, 0 < wd → 0 < η → η ≤ 1 / ((p : ℝ) + wd) →
      ∀ (S S' : Fin n → (ZMod p × ZMod p) × (ZMod q → ℝ)) (i₀ : Fin n),
        (∀ i : Fin n, i ≠ i₀ → S i = S' i) →
        (∀ i : Fin n, ∑ y : ZMod q, ((S i).2 y) ^ 2 ≤ 1) →
        (∀ i : Fin n, ∑ y : ZMod q, ((S' i).2 y) ^ 2 ≤ 1) →
        ∀ (W₀ W_S W_S' : ZMod q → Fin (2 * p) → ℝ),
          (∀ y j, empRidgeGrad (fourierFeatureMap π_in) wd S W_S y j = 0) →
          (∀ y j, empRidgeGrad (fourierFeatureMap π_in) wd S' W_S' y j = 0) →
          (∀ t : ℕ,
            frobNormSq (fun y j =>
              empRidgeGDTrajectory (fourierFeatureMap π_in) η wd S W₀ t y j - W_S y j) ≤
            (1 - η * wd) ^ t * frobNormSq (fun y j => W₀ y j - W_S y j)) ∧
          (Real.sqrt (frobNormSq (fun y j => W_S y j - W_S' y j)) ≤
            (2 * Real.sqrt (p : ℝ) * (1 + Real.sqrt (p : ℝ) / Real.sqrt wd)) / ((n : ℝ) * wd)) ∧
          (∀ t : ℕ,
            popSqRisk (fourierFeatureMap π_in)
                (fun x y => if y = relabelFoldedTarget π_in π_out x then 1 else 0)
                (empRidgeGDTrajectory (fourierFeatureMap π_in) η wd S W₀ t) ≤
              (3 / 2 : ℝ) *
                ((1 - η * wd) ^ t * frobNormSq (fun y j => W₀ y j - W_S y j) +
                 frobNormSq (fun y j =>
                   W_S y j - (1 / (1 + wd)) * fourierTask2Readout π_in π_out y j) +
                 (wd / (1 + wd)) ^ 2))
  lr_axis_phase_diagram :
    ∀ {wd : ℝ}, 0 ≤ wd → ∀ (W₀ : ZMod p → Fin (2 * p) → ℝ),
      (∀ η : ℝ, 0 < η → η ≤ 1 / (1 + wd) → ∀ (t : ℕ) (c : ZMod p) (j : Fin (2 * p)),
        0 ≤ (fourierSymProj (spectralGDTrajectory (fourierFeatureMap π_in)
              (fun x c' => if c' = relabelTarget π_in x then 1 else 0) η wd W₀ t c) j -
            (1 / (1 + wd)) * fourierTask1Readout π_in c j) *
          (fourierSymProj (W₀ c) j - (1 / (1 + wd)) * fourierTask1Readout π_in c j)) ∧
      (∀ η : ℝ, 1 / (1 + wd) < η → η < 2 / (1 + wd) → ∀ (t : ℕ) (c : ZMod p) (j : Fin (2 * p)),
        (fourierSymProj (spectralGDTrajectory (fourierFeatureMap π_in)
              (fun x c' => if c' = relabelTarget π_in x then 1 else 0) η wd W₀ (t + 1) c) j -
            (1 / (1 + wd)) * fourierTask1Readout π_in c j) *
          (fourierSymProj (spectralGDTrajectory (fourierFeatureMap π_in)
              (fun x c' => if c' = relabelTarget π_in x then 1 else 0) η wd W₀ t c) j -
            (1 / (1 + wd)) * fourierTask1Readout π_in c j) ≤ 0) ∧
      (∀ (t : ℕ) (c : ZMod p) (j : Fin (2 * p)),
        fourierSymProj (spectralGDTrajectory (fourierFeatureMap π_in)
            (fun x c' => if c' = relabelTarget π_in x then 1 else 0) (2 / (1 + wd)) wd W₀ (t + 2) c) j =
          fourierSymProj (spectralGDTrajectory (fourierFeatureMap π_in)
            (fun x c' => if c' = relabelTarget π_in x then 1 else 0) (2 / (1 + wd)) wd W₀ t c) j) ∧
      (∀ η : ℝ, 2 / (1 + wd) < η → ∀ (c : ZMod p) (j : Fin (2 * p)),
        fourierSymProj (W₀ c) j ≠ (1 / (1 + wd)) * fourierTask1Readout π_in c j →
        Filter.Tendsto
          (fun t : ℕ =>
            |fourierSymProj (spectralGDTrajectory (fourierFeatureMap π_in)
              (fun x c' => if c' = relabelTarget π_in x then 1 else 0) η wd W₀ t c) j -
              (1 / (1 + wd)) * fourierTask1Readout π_in c j|)
          Filter.atTop Filter.atTop)
  wd_axis_phase_diagram :
    (∀ (η : ℝ) (W₀ : ZMod p → Fin (2 * p) → ℝ) (t : ℕ) (c : ZMod p) (j : Fin (2 * p)),
      spectralGDTrajectory (fourierFeatureMap π_in)
          (fun x c' => if c' = relabelTarget π_in x then 1 else 0) η 0 W₀ t c j -
        fourierSymProj (spectralGDTrajectory (fourierFeatureMap π_in)
          (fun x c' => if c' = relabelTarget π_in x then 1 else 0) η 0 W₀ t c) j =
        W₀ c j - fourierSymProj (W₀ c) j) ∧
    (∀ {η wd : ℝ}, 0 < wd → wd < 1 → 0 < η → η * (1 + wd) < 1 →
      ∀ (t : ℕ), Real.log 2 / (η * (1 + wd)) < (t : ℝ) →
        (∀ x : ZMod p × ZMod p, ∀ c : ZMod p, c ≠ relabelTarget π_in x →
          spectralPred (fourierFeatureMap π_in)
            (spectralGDTrajectory (fourierFeatureMap π_in)
              (fun x c' => if c' = relabelTarget π_in x then 1 else 0) η wd (fun _ _ => 0) t) x c <
          spectralPred (fourierFeatureMap π_in)
            (spectralGDTrajectory (fourierFeatureMap π_in)
              (fun x c' => if c' = relabelTarget π_in x then 1 else 0) η wd (fun _ _ => 0) t) x
            (relabelTarget π_in x)) ∧
        (∀ x : ZMod p × ZMod p, ∀ y : ZMod q, y ≠ relabelFoldedTarget π_in π_out x →
          spectralPred (fourierFeatureMap π_in)
            (spectralGDTrajectory (fourierFeatureMap π_in)
              (fun x y' => if y' = relabelFoldedTarget π_in π_out x then 1 else 0)
              η wd (fun _ _ => 0) t) x y <
          spectralPred (fourierFeatureMap π_in)
            (spectralGDTrajectory (fourierFeatureMap π_in)
              (fun x y' => if y' = relabelFoldedTarget π_in π_out x then 1 else 0)
              η wd (fun _ _ => 0) t) x
            (relabelFoldedTarget π_in π_out x))) ∧
    Filter.Tendsto (fun wd : ℝ => (1 : ℝ) / (1 + wd)) Filter.atTop (nhds 0)
  init_scale_axis_phase_diagram :
    (∀ x : ZMod p × ZMod p,
      (∑ i : Fin (2 * p),
        balancedFourierHidden π_in (nonUniformBalancedInit p a_lo a_hi) x i *
          fourierFeatureMap π_in x i) /
      (Real.sqrt (∑ i : Fin (2 * p),
          (balancedFourierHidden π_in (nonUniformBalancedInit p a_lo a_hi) x i) ^ 2) *
        Real.sqrt (∑ i : Fin (2 * p), (fourierFeatureMap π_in x i) ^ 2)) < 1) ∧
    (∀ t : ℕ,
      Nat.ceil (Real.log (Real.sqrt (1 / 2) / a_lo) / Real.log (1 + η_init / 2)) + 1 +
      Nat.ceil (Real.log (1 / (2 * ε_init)) / η_init) ≤ t →
      ∀ x : ZMod p × ZMod p,
        1 - ε_init ≤
          (∑ i : Fin (2 * p),
            balancedFourierHidden π_in
              (twoLayerFactorGDTrajectory η_init (fun _ => (1 : ℝ))
                (nonUniformBalancedInit p a_lo a_hi) t) x i *
              fourierFeatureMap π_in x i) /
          (Real.sqrt (∑ i : Fin (2 * p),
              (balancedFourierHidden π_in
                (twoLayerFactorGDTrajectory η_init (fun _ => (1 : ℝ))
                  (nonUniformBalancedInit p a_lo a_hi) t) x i) ^ 2) *
            Real.sqrt (∑ i : Fin (2 * p), (fourierFeatureMap π_in x i) ^ 2))) ∧
    (∀ (s_star : Fin p → ℝ) (k : Fin p), 0 ≤ s_star k → ∀ t : ℕ,
      (twoLayerFactorGDTrajectory η_init s_star
        ⟨fun j => Real.sqrt (s_star j), fun j => Real.sqrt (s_star j)⟩ t).a k =
        Real.sqrt (s_star k)) ∧
    (∀ u v : ZMod p → ZMod p → ℝ,
      ((p : ℝ) - 1) / (p : ℝ) ≤
        (1 / (p : ℝ) ^ 2) * ∑ a : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p,
          (u c a + v c b - oneHot (relabelTarget π_in (a, b)) c) ^ 2) ∧
    (∀ u v : ZMod q → ZMod p → ℝ,
      1 / (4 * (p : ℝ) ^ 2) ≤
        (1 / (p : ℝ) ^ 2) * ∑ a : ZMod p, ∑ b : ZMod p, ∑ y : ZMod q,
          (u y a + v y b - oneHot (relabelFoldedTarget π_in π_out (a, b)) y) ^ 2)
  coupled_matrix_factorization_noether_and_svd :
    ∀ {d₁ r d₂ : ℕ}, 1 ≤ r →
      ∀ (U : Matrix (Fin d₁) (Fin r) ℝ) (V : Matrix (Fin d₂) (Fin r) ℝ),
        Uᵀ * U = 1 → Vᵀ * V = 1 →
        ∀ (σ_star : Fin r → ℝ) {η ε : ℝ} (st₀ : TwoLayerFactorState (Fin r)),
          (∀ k : Fin r, st₀.a k = st₀.b k) →
          (∀ k : Fin r, 0 < σ_star k) →
          0 < η → (∀ k : Fin r, η * σ_star k ≤ 1 / 2) →
          (∀ k : Fin r, 0 < st₀.a k) →
          (∀ k : Fin r, (st₀.a k) ^ 2 < σ_star k / 2) →
          0 < ε →
          ∀ (A_flow : ℝ → Matrix (Fin d₁) (Fin r) ℝ) (B_flow : ℝ → Matrix (Fin r) (Fin d₂) ℝ),
            (∀ t : ℝ, ∀ i : Fin d₁, ∀ j : Fin r,
              HasDerivAt (fun s => A_flow s i j)
                (-((A_flow t * B_flow t - U * Matrix.diagonal σ_star * Vᵀ) * (B_flow t)ᵀ) i j) t) →
            (∀ t : ℝ, ∀ j : Fin r, ∀ k : Fin d₂,
              HasDerivAt (fun s => B_flow s j k)
                (-((A_flow t)ᵀ * (A_flow t * B_flow t - U * Matrix.diagonal σ_star * Vᵀ)) j k) t) →
            (∀ t : ℝ, deriv (fun s => (A_flow s)ᵀ * A_flow s - B_flow s * (B_flow s)ᵀ) t = 0) ∧
            (∀ t : ℝ, (A_flow t)ᵀ * A_flow t - B_flow t * (B_flow t)ᵀ =
              (A_flow 0)ᵀ * A_flow 0 - B_flow 0 * (B_flow 0)ᵀ) ∧
            (∀ t : ℕ,
              (Finset.univ.sup fun k : Fin r =>
                Nat.ceil (Real.log (Real.sqrt (σ_star k / 2) / st₀.a k) /
                  Real.log (1 + η * σ_star k / 2)) + 1) +
              (Finset.univ.sup fun k : Fin r =>
                Nat.ceil (Real.log (σ_star k / (2 * Real.sqrt (ε / (r : ℝ)))) / (η * σ_star k))) ≤ t →
              matFrobNormSq
                ((matrixFactorGDTrajectory η (U * Matrix.diagonal σ_star * Vᵀ)
                    (U * Matrix.diagonal st₀.a, Matrix.diagonal st₀.b * Vᵀ) t).1 *
                 (matrixFactorGDTrajectory η (U * Matrix.diagonal σ_star * Vᵀ)
                    (U * Matrix.diagonal st₀.a, Matrix.diagonal st₀.b * Vᵀ) t).2 -
                 U * Matrix.diagonal σ_star * Vᵀ) ≤ ε)

/-- **Finite-Sample Coupled Dynamics & 3-Axis Phase Diagram Predictive Theorem
(`coupled_dynamics_and_phase_diagram_theorem`):** unites finite-sample empirical ridge GD
(`HasDerivAt`, `wd`-strong convexity, `(1 - η * wd)^t` contraction, replace-one stability,
deterministic optimization + uncollapsed empirical-to-population estimation-error decomposition
on Task 1 & Task 2 — leaving `‖W_S - W_pop*‖_F²` explicit, with probabilistic generalization
handled separately via `empRidge_uniform_replaceOne_stability` + `uniformStability_expected_genGap_le`),
the complete 3-axis `(η, wd, a₀)` phase diagrams (on population `SpectralProjGram`), and coupled
2-layer matrix factorization (Noether balance conservation + discrete SVD convergence). -/
theorem coupled_dynamics_and_phase_diagram_theorem {p q : ℕ} [NeZero p] [NeZero q]
    (hp2 : 2 ≤ p) (hq2 : 2 ≤ q) (hqp : q < p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    {η_init a_lo a_hi ε_init : ℝ}
    (hη_pos : 0 < η_init) (hη_le : η_init ≤ 1 / 2)
    (ha_lo : 0 < a_lo) (ha_lt : a_lo < a_hi) (ha_hi_sq : a_hi ^ 2 < 1 / 2)
    (hε0 : 0 < ε_init) (hε1 : ε_init < 1 / 2) :
    CoupledDynamicsPhaseCert p q π_in π_out η_init a_lo a_hi ε_init where
  empRidge_calculus_and_uniqueness := by
    intro n hn wd hwd S
    have hΦ : ∀ x : ZMod p × ZMod p, ∑ j : Fin (2 * p), (fourierFeatureMap π_in x j) ^ 2 ≤ (p : ℝ) :=
      fun x => le_of_eq (fourierFeatureMap_normSq π_in x)
    refine ⟨fun W c₀ j₀ => by convert empRidgeLoss_hasDerivAt (fourierFeatureMap π_in) wd S W c₀ j₀,
      fun W W' => (empRidgeLoss_stronglyConvex_and_smooth hn (fourierFeatureMap π_in)
        hwd (Nat.cast_nonneg p) hΦ S W W').1,
      existsUnique_empRidgeMinimizer hn (fourierFeatureMap π_in) hwd S⟩
  finiteSample_endToEnd_task1 := by
    intro n hn wd η hwd hη0 hη_le S S' i₀ hdiff hSy hS'y W₀ W_S W_S' hopt hopt'
    exact finiteSample_gd_endToEnd_task1 hn π_in hwd hη0 hη_le S S' i₀ hdiff hSy hS'y W₀ W_S W_S' hopt hopt'
  finiteSample_endToEnd_task2 := by
    intro n hn wd η hwd hη0 hη_le S S' i₀ hdiff hSy hS'y W₀ W_S W_S' hopt hopt'
    exact finiteSample_gd_endToEnd_task2 hn π_in π_out hwd hη0 hη_le S S' i₀ hdiff hSy hS'y W₀ W_S W_S' hopt hopt'
  lr_axis_phase_diagram := by
    intro wd hwd W₀
    have hG := fourierFeatureMap_isSpectralProjGram π_in
    have hW := fourierTask1Readout_proj π_in
    have hreal : ∀ x c, (if c = relabelTarget π_in x then (1 : ℝ) else 0) =
        spectralPred (fourierFeatureMap π_in) (fourierTask1Readout π_in) x c :=
      fourierTask1Readout_realizes π_in
    have hlr := lr_phase_diagram hG hW hreal hwd W₀
    have hmo := lr_phase_monotone_vs_oscillatory hG hW hreal hwd W₀
    exact ⟨hmo.1, hmo.2.1, hmo.2.2.1, fun η hη c j hne => (hlr.2.2 η hη).2 c j hne⟩
  wd_axis_phase_diagram := by
    have hG := fourierFeatureMap_isSpectralProjGram π_in
    have hW := fourierTask1Readout_proj π_in
    have hreal : ∀ x c, (if c = relabelTarget π_in x then (1 : ℝ) else 0) =
        spectralPred (fourierFeatureMap π_in) (fourierTask1Readout π_in) x c :=
      fourierTask1Readout_realizes π_in
    have hwd3 := wd_three_regime_phase_diagram hG hW hreal
    refine ⟨hwd3.1, ?_, hwd3.2.2.2.2⟩
    intro η wd hwd0 hwd1 hη0 hη_lt t ht
    have hgold := wd_goldilocks_zero_error_task1_task2 π_in π_in π_out hwd0 hwd1 hη0 hη_lt t ht
    exact ⟨hgold.2.2.1, hgold.2.2.2⟩
  init_scale_axis_phase_diagram := by
    have hinit := init_scale_phase_diagram hp2 hq2 hqp π_in π_in π_out
      hη_pos hη_le ha_lo ha_lt ha_hi_sq hε0 hε1
    exact ⟨hinit.1, fun t ht => (hinit.2.2.1 t ht).1,
      hinit.2.2.2.1, hinit.2.2.2.2.1, hinit.2.2.2.2.2⟩
  coupled_matrix_factorization_noether_and_svd := by
    intro d₁ r d₂ hr U V hU hV σ_star η ε st₀ hbal hσ hη hησ
      ha0_pos ha0_small hε A_flow B_flow hA_flow hB_flow
    have hcm := coupled_matrix_factor_balance_and_convergence hr U V hU hV σ_star st₀
      hbal hσ hη hησ ha0_pos ha0_small hε A_flow B_flow hA_flow hB_flow
    exact ⟨hcm.1, hcm.2.1, hcm.2.2.2⟩

/-! ## Section 4: Trained-Learner Stability `NearTransfer`, Pure DP, Calibration & Robustness -/

/-- Predictive certificate uniting Bousquet–Elisseeff stability (including `CoupledContext`),
maximal-coupling trained-learner `NearTransfer` `(B + n * β) * ε`, `n`-independent ridge
trained-learner `NearTransfer` `(B + C / wd) * ε`, pure-DP generalization & transfer, exact
Softmax CE → 0-1 calibration (`≤ CE / log 2`, tight on `ZMod 2`), and certified adversarial
robustness brackets `[1 / (50 √p), √2]` (Task 1) and `[1 / (50 (p / q + 1) √p), √2]` (Task 2). -/
structure StabilityTransferRobustnessCert (p q : ℕ) [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) : Prop where
  bousquet_elisseeff_stability :
    (∀ {Z Θ : Type} [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
      {n : ℕ}, 1 ≤ n → ∀ (P : Measure Z) [IsProbabilityMeasure P]
      (A : (Fin n → Z) → Θ) (loss : Θ → Z → ℝ) {β : ℝ},
      UniformLossStable A loss β →
      |∫ S, (StatLean.StatisticalLearning.risk P loss (A S) -
          StatLean.StatisticalLearning.empRisk loss S (A S))
          ∂(StatLean.StatisticalLearning.sampleLaw P n)| ≤ β) ∧
    (∀ {X Y O Θ U Ω : Type}
      [Fintype X] [Fintype Y] [Fintype Ω]
      [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace Ω]
      [MeasurableSingletonClass X] [MeasurableSingletonClass Y] [MeasurableSingletonClass Ω]
      {n : ℕ}, 1 ≤ n → ∀ (ctx : CoupledContext X Y O Θ U Ω n)
      [IsProbabilityMeasure ctx.setting.law] [IsProbabilityMeasure ctx.noiseLaw],
      Sampling.IID ctx.setting.law ctx.setting.sampling →
      ∀ {β : ℝ}, (∀ ω : Ω, UniformLossStable (ctx.train ω) ctx.setting.pointLoss β) →
      |∫ ω, (∫ S, (ctx.setting.risk (ctx.train ω S) - ctx.setting.empRisk S (ctx.train ω S))
          ∂ctx.setting.sampling) ∂ctx.noiseLaw| ≤ β)
  trained_learner_near_transfer :
    ∀ {n : ℕ} {Z Θ : Type} [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
      (ρ ρ' : Measure Z) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ']
      (A : (Fin n → Z) → Θ) (loss : Θ → Z → ℝ) {B β ε : ℝ},
      (∀ θ z, 0 ≤ loss θ z ∧ loss θ z ≤ B) →
      UniformLossStable A loss β →
      0 ≤ β →
      (Probability.tvDist ρ ρ').toReal ≤ ε →
      |∫ S', StatLean.StatisticalLearning.risk ρ' loss (A S')
          ∂(StatLean.StatisticalLearning.sampleLaw ρ' n) -
        ∫ S, StatLean.StatisticalLearning.risk ρ loss (A S)
          ∂(StatLean.StatisticalLearning.sampleLaw ρ n)| ≤
        (B + (n : ℝ) * β) * ε
  ridge_n_independent_near_transfer :
    ∀ {n : ℕ}, 1 ≤ n →
      ∀ {Z Θ : Type} [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
        (ρ ρ' : Measure Z) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ']
        (A : (Fin n → Z) → Θ) (loss : Θ → Z → ℝ) {B C wd ε : ℝ},
        0 ≤ C → 0 < wd →
        (∀ θ z, 0 ≤ loss θ z ∧ loss θ z ≤ B) →
        UniformLossStable A loss (C / ((n : ℝ) * wd)) →
        (Probability.tvDist ρ ρ').toReal ≤ ε →
        |∫ S', StatLean.StatisticalLearning.risk ρ' loss (A S')
            ∂(StatLean.StatisticalLearning.sampleLaw ρ' n) -
          ∫ S, StatLean.StatisticalLearning.risk ρ loss (A S)
            ∂(StatLean.StatisticalLearning.sampleLaw ρ n)| ≤
          (B + C / wd) * ε
  pure_dp_generalization_and_transfer :
    (∀ {Z Θ : Type} [Fintype Z] [Fintype Θ]
      [MeasurableSpace Z] [MeasurableSpace Θ]
      [MeasurableSingletonClass Z] [MeasurableSingletonClass Θ]
      {n : ℕ}, 1 ≤ n → ∀ (P : Measure Z) [IsProbabilityMeasure P]
      (A : (Fin n → Z) → Measure Θ) [∀ S, IsProbabilityMeasure (A S)]
      (loss : Θ → Z → ℝ) {B ε_dp : ℝ},
      0 ≤ ε_dp → ε_dp ≤ 1 →
      (∀ θ z, 0 ≤ loss θ z ∧ loss θ z ≤ B) →
      PureDP A ε_dp →
      |∫ S, (∫ θ, (StatLean.StatisticalLearning.risk P loss θ -
            StatLean.StatisticalLearning.empRisk loss S θ) ∂(A S))
          ∂(StatLean.StatisticalLearning.sampleLaw P n)| ≤ 2 * B * ε_dp) ∧
    (∀ {n : ℕ} {Z Θ : Type} [Fintype Z] [Fintype Θ]
      [MeasurableSpace Z] [MeasurableSpace Θ]
      [MeasurableSingletonClass Z] [MeasurableSingletonClass Θ]
      (ρ ρ' : Measure Z) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ']
      (A : (Fin n → Z) → Measure Θ) [∀ S, IsProbabilityMeasure (A S)]
      (loss : Θ → Z → ℝ) {B ε_dp ε : ℝ},
      0 ≤ ε_dp →
      (∀ θ z, 0 ≤ loss θ z ∧ loss θ z ≤ B) →
      PureDP A ε_dp →
      (Probability.tvDist ρ ρ').toReal ≤ ε →
      |∫ S', (∫ θ, StatLean.StatisticalLearning.risk ρ' loss θ ∂(A S'))
          ∂(StatLean.StatisticalLearning.sampleLaw ρ' n) -
        ∫ S, (∫ θ, StatLean.StatisticalLearning.risk ρ loss θ ∂(A S))
          ∂(StatLean.StatisticalLearning.sampleLaw ρ n)| ≤
        (B + (n : ℝ) * (B * (Real.exp ε_dp - 1))) * ε)
  softmax_ce_calibration :
    (∀ {Y : Type} [Fintype Y] (z : Y → ℝ) (y : Y),
      strictZeroOneLoss z y ≤ softmaxCELoss z y / Real.log 2) ∧
    (strictZeroOneLoss (fun _ : ZMod 2 => (0 : ℝ)) (0 : ZMod 2) =
      softmaxCELoss (fun _ : ZMod 2 => (0 : ℝ)) (0 : ZMod 2) / Real.log 2 ∧
     strictZeroOneLoss (fun _ : ZMod 2 => (0 : ℝ)) (0 : ZMod 2) = 1) ∧
    (∀ {X Y : Type} [Fintype X] [Fintype Y]
      [MeasurableSpace X] [MeasurableSpace Y]
      [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
      (P : Measure (X × Y)) [IsFiniteMeasure P] (f : X → Y → ℝ),
      StatLean.StatisticalLearning.risk P
          (fun g xy => (softmaxEvalMixin Y).evalMetric (g xy.1) xy.2) f ≤
        StatLean.StatisticalLearning.risk P
          (fun g xy => (softmaxEvalMixin Y).trainLoss (g xy.1) xy.2) f / Real.log 2)
  adversarial_robustness_bracket_task1 :
    ∀ a b : ZMod p,
      (∀ δ_a δ_b : ZMod p → ℝ,
        l2NormVec δ_a ≤ 1 / (50 * Real.sqrt (p : ℝ)) →
        l2NormVec δ_b ≤ 1 / (50 * Real.sqrt (p : ℝ)) →
        strictZeroOneLoss
          (quadLogitsVec (fourierQuadMLP π_in)
            (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i))
          (relabelTarget π_in (a, b)) = 0) ∧
      (∃ δ_a δ_b : ZMod p → ℝ,
        l2NormVec δ_a = Real.sqrt 2 ∧ l2NormVec δ_b = 0 ∧
        strictZeroOneLoss
          (quadLogitsVec (fourierQuadMLP π_in)
            (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i))
          (relabelTarget π_in (a, b)) = 1)
  adversarial_robustness_bracket_task2 :
    ∀ a b : ZMod p,
      (∀ δ_a δ_b : ZMod p → ℝ,
        l2NormVec δ_a ≤ 1 / (50 * ((p / q + 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ)) →
        l2NormVec δ_b ≤ 1 / (50 * ((p / q + 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ)) →
        strictZeroOneLoss
          (foldModHead p q π_in π_out
            (quadLogitsVec (fourierQuadMLP π_in)
              (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i)))
          (relabelFoldTarget p q π_in π_out (a, b)) = 0) ∧
      (∃ δ_a δ_b : ZMod p → ℝ,
        l2NormVec δ_a = Real.sqrt 2 ∧ l2NormVec δ_b = 0 ∧
        strictZeroOneLoss
          (foldModHead p q π_in π_out
            (quadLogitsVec (fourierQuadMLP π_in)
              (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i)))
          (relabelFoldTarget p q π_in π_out (a, b)) = 1)

/-- **Trained-Learner Stability `NearTransfer`, Pure DP, Calibration & Adversarial Robustness
Predictive Theorem (`stability_transfer_and_robustness_theorem`):** proves simultaneously
Bousquet–Elisseeff stability, maximal-coupling trained-learner `NearTransfer`, `n`-independent
ridge transfer, pure-DP generalization & transfer, tight Softmax CE → 0-1 calibration, and
certified adversarial robustness brackets on Task 1 and Task 2. -/
theorem stability_transfer_and_robustness_theorem {p q : ℕ} [NeZero p] [NeZero q]
    (hp2 : 2 ≤ p) (hq2 : 2 ≤ q) (hqp : q ≤ p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) :
    StabilityTransferRobustnessCert p q π_in π_out where
  bousquet_elisseeff_stability := by
    refine ⟨?_, ?_⟩
    · intro Z Θ _ _ _ n hn P _ A loss β hstab
      exact uniformStability_expected_genGap_le hn P A loss hstab
    · intro X Y O Θ U Ω _ _ _ _ _ _ _ _ _ _ n hn ctx _ _ hiid β hstab
      exact coupledContext_uniformStability_expected_genGap_le hn ctx hiid hstab
  trained_learner_near_transfer := by
    intro n Z Θ _ _ _ ρ ρ' _ _ A loss B β ε hbound hstab hβ htv
    exact trained_learner_stability_near_transfer ρ ρ' A loss hbound hstab hβ htv
  ridge_n_independent_near_transfer := by
    intro n hn Z Θ _ _ _ ρ ρ' _ _ A loss B C wd ε hC hwd hbound hstab htv
    exact ridge_trained_learner_n_independent_near_transfer hn ρ ρ' A loss hC hwd hbound hstab htv
  pure_dp_generalization_and_transfer := by
    refine ⟨?_, ?_⟩
    · intro Z Θ _ _ _ _ _ _ n hn P _ A _ loss B ε_dp hε0 hε1 hbound hdp
      exact pureDP_expected_genGap_le_linear hn P A loss hε0 hε1 hbound hdp
    · intro n Z Θ _ _ _ _ _ _ ρ ρ' _ _ A _ loss B ε_dp ε hε hbound hdp htv
      exact pureDP_trained_learner_near_transfer ρ ρ' A loss hε hbound hdp htv
  softmax_ce_calibration := by
    refine ⟨?_, zeroOne_le_softmaxCE_div_log2_tight, ?_⟩
    · intro Y _ z y
      exact zeroOne_le_softmaxCE_div_log2 z y
    · intro X Y _ _ _ _ _ _ P _ f
      exact popZeroOneRisk_le_popSoftmaxCE_div_log2_fintype P f
  adversarial_robustness_bracket_task1 a b :=
    fourier_circuit_robustness_bracket_task1 hp2 π_in a b
  adversarial_robustness_bracket_task2 a b :=
    fourier_circuit_robustness_bracket_task2 hq2 hqp π_in π_out a b

/-! ## Section 5: Expanded Assumptions Predictive Certificate -/

/-- Matrix-rank bound `(Matrix.of (foldModMatrix p q π_in π_out)).rank ≤ q` complementing
`ExpandedAssumptionsTheory.transfer_head_rank_le`. -/
theorem transfer_foldModMatrix_rank_le (p q : ℕ) [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) :
    (Matrix.of (foldModMatrix p q π_in π_out)).rank ≤ q := by
  have hle : (Matrix.of (foldModMatrix p q π_in π_out)).rank ≤ Fintype.card (ZMod q) :=
    Matrix.rank_le_card_height (Matrix.of (foldModMatrix p q π_in π_out))
  simpa [ZMod.card] using hle

/-- Predictive certificate uniting all five expanded assumption families:
1. General finite abelian groups (Orbit–Stabilizer + XOR hypercube + `ZMod p₁ × ZMod p₂`);
2. Adversarial online Halving `O(p log p)` upper bounds & `p - 3` minimax lower bound;
3. Block/`β`-mixing non-IID PAC bounds + explicit strict non-IID witness (`blockCorrelatedLaw`);
4. Asymptotic `Filter.Tendsto` scaling-law phase transition (`ScaleContext`);
5. Task 1 → Task 2 `AdaptContext` transfer (`q!` class, `Matrix.rank ≤ q`, `p`-independent
   `O(q² log (q / δ))` beating from-scratch by unbounded ratio). -/
structure ExpandedAssumptionsCert (p q : ℕ) [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) : Prop where
  general_abelian_groups :
    (∀ (G : Type) [AddCommGroup G] [Fintype G],
      Nat.card (groupHypothesisClass G) * Fintype.card (AddAut G) = (Fintype.card G).factorial) ∧
    (∀ (d : ℕ), 2 ≤ d →
      Fintype.card (Fin d → ZMod 2) = 2 ^ d ∧
      d.factorial ≤ Fintype.card (AddAut (Fin d → ZMod 2)) ∧
      ∃ π₁ π₂ : Equiv.Perm (Fin d → ZMod 2),
        π₁ ≠ π₂ ∧ relabelGroupTarget π₁ = relabelGroupTarget π₂) ∧
    (∀ (p₁ p₂ : ℕ) [NeZero p₁] [NeZero p₂],
      Fintype.card (ZMod p₁ × ZMod p₂) = p₁ * p₂ ∧
      Nat.totient p₁ * Nat.totient p₂ ≤ Fintype.card (AddAut (ZMod p₁ × ZMod p₂)) ∧
      Nat.card (groupHypothesisClass (ZMod p₁ × ZMod p₂)) *
        (Nat.totient p₁ * Nat.totient p₂) ≤ (p₁ * p₂).factorial)
  online_adversarial :
    (∀ {T : ℕ} (seq : Fin T → (ZMod p × ZMod p) × ZMod p),
      (∃ f ∈ hypothesisClass p, ∀ t : Fin T, f (seq t).1 = (seq t).2) →
      onlineMistakeCount
          (halvingLearner (task1HypothesisFinset p) (task1HypothesisFinset_nonempty p)) seq ≤
        p * (Nat.log 2 p + 1)) ∧
    (∀ {T : ℕ} (seq : Fin T → (ZMod p × ZMod p) × ZMod q),
      (∃ f ∈ foldedHypothesisClass p q, ∀ t : Fin T, f (seq t).1 = (seq t).2) →
      onlineMistakeCount
          (halvingLearner (foldedHypothesisFinset p q) (foldedHypothesisFinset_nonempty p q)) seq ≤
        p * (Nat.log 2 p + 1) + q * (Nat.log 2 q + 1)) ∧
    (∀ L : (t : ℕ) → (Fin t → (ZMod p × ZMod p) × ZMod p) → (ZMod p × ZMod p → ZMod p),
      ∃ seq : Fin (p - 3) → (ZMod p × ZMod p) × ZMod p,
        (∃ f ∈ hypothesisClass p, ∀ t : Fin (p - 3), f (seq t).1 = (seq t).2) ∧
        onlineMistakeCount L seq = p - 3) ∧
    (ENNReal.ofReal ((p - 3 : ℕ) : ℝ) ≤
      (realizableAdvOnlineContext (task1HypothesisFinset p)).minimaxRegret Set.univ (p - 3))
  block_and_beta_mixing :
    (∀ {n τ : ℕ} (hτ : 1 ≤ τ) {S : Measure (Fin n → (ZMod p × ZMod p) × ZMod p)},
      BlockSubsampledLaw (iidExampleLaw p π_in) τ hτ S →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
        8 * (p : ℝ) * Real.log (4 * (p : ℝ) / δ) ≤ ((n / τ : ℕ) : ℝ) →
        S {d | ∃ f ∈ hypothesisClass p, f ≠ relabelTarget π_in ∧
            ∀ i : Fin n, f (d i).1 = (d i).2} ≤ ENNReal.ofReal δ) ∧
    (∀ {n τ : ℕ} (hτ : 1 ≤ τ) {S : Measure (Fin n → (ZMod p × ZMod p) × ZMod q)},
      BlockSubsampledLaw (foldedIidExampleLaw p q π_in π_out) τ hτ S →
      ∀ ε : ℝ,
        S {d | ∃ f ∈ foldedHypothesisClass p q, (∀ i : Fin n, f (d i).1 = (d i).2) ∧
            ε < disagreeFrac f (relabelFoldedTarget π_in π_out)} ≤
          ENNReal.ofReal
            ((((p.factorial * q.factorial) / 2 : ℕ) : ℝ) * Real.exp (-((n / τ : ℕ) : ℝ) * ε))) ∧
    (∀ {X Y : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
      [MeasurableSpace Y] [MeasurableSingletonClass Y]
      {P_X : Measure X} [IsProbabilityMeasure P_X]
      {κ : Kernel X Y} [IsMarkovKernel κ] {fstar : X → Y},
      Task.Deterministic κ fstar →
      ∀ {n τ : ℕ} (hτ : 1 ≤ τ) {S : Measure (Fin n → X × Y)} [IsFiniteMeasure S] {β : ℝ≥0∞},
        Probability.tvDist (S.map (blockSubsample n τ hτ))
          (StatLean.StatisticalLearning.sampleLaw (dataLaw P_X κ) (n / τ)) ≤ β →
        ∀ (H : Finset (X → Y)) (ε : ℝ),
          S {d | ∃ h ∈ H, (∀ i : Fin n, h (d i).1 = (d i).2) ∧
              ε < (P_X {x | h x ≠ fstar x}).toReal} ≤
            ENNReal.ofReal ((H.card : ℝ) * Real.exp (-((n / τ : ℕ) : ℝ) * ε)) + β) ∧
    (∀ {n τ : ℕ}, 2 ≤ n → (hτ : 2 ≤ τ) →
      BlockSubsampledLaw (iidExampleLaw p π_in) τ (by omega)
        (blockCorrelatedLaw (iidExampleLaw p π_in) n τ (by omega)) ∧
      ¬ Sampling.IID (iidExampleLaw p π_in)
        (blockCorrelatedLaw (iidExampleLaw p π_in) n τ (by omega)))
  asymptotic_scaling_laws :
    ∀ (n_sup n_sub : ℕ → ℕ) (πs : ∀ k : ℕ, Equiv.Perm (ZMod (max k 1))),
      (∀ᶠ k : ℕ in Filter.atTop,
        8 * (k : ℝ) * Real.log (4 * (k : ℝ) * (k : ℝ)) ≤ (n_sup k : ℝ) ∧ n_sup k ≤ k * k) →
      (∀ᶠ k : ℕ in Filter.atTop,
        (n_sub k : ℝ) ≤ (k : ℝ) / 24 * Real.log ((k - 1 : ℕ) : ℝ)) →
      Filter.Tendsto (task1ScaleContext n_sup πs).classRiskCurve
          (task1ScaleContext n_sup πs).limitFilter (nhds 0) ∧
        Filter.Tendsto (fun k => task1WoRMinimaxErr k (n_sup k))
          (task1ScaleContext n_sup πs).limitFilter (nhds 0) ∧
        (∀ᶠ k : ℕ in (task1ScaleContext n_sub πs).limitFilter,
          ENNReal.ofReal (1 / 4) ≤ task1WoRMinimaxErr k (n_sub k)) ∧
        ¬ Filter.Tendsto (fun k => task1WoRMinimaxErr k (n_sub k))
          (task1ScaleContext n_sub πs).limitFilter (nhds 0)
  task1_to_task2_transfer :
    (Nat.card (transferHypothesisClass p q π_in) = q.factorial) ∧
    (Nat.card (foldedHypothesisClass p q) =
      (p.factorial / 2) * Nat.card (transferHypothesisClass p q π_in)) ∧
    ((Matrix.of (foldModMatrix p q π_in π_out)).rank ≤ q) ∧
    (Module.finrank ℝ
      (Submodule.span ℝ (Set.range (fun s : ZMod p => fun y : ZMod q =>
        foldModMatrix p q π_in π_out y s))) ≤ q) ∧
    (∀ n : ℕ,
      (transferAdaptContext p q π_in π_out n).adaptEnnRisk
        (foldModMatrix p q π_in π_out) = 0 ∧
      (transferAdaptContext p q π_in π_out n).adaptEnnRisk
        (transferAdaptContext p q π_in π_out n).zeroDelta = 1) ∧
    (∀ {n : ℕ} {δ : ℝ}, 0 < δ → δ ≤ 1 →
      (q : ℝ) * (q : ℝ) * Real.log ((q : ℝ) / δ) ≤ (n : ℝ) →
      (∀ S : Measure (Fin n → (ZMod p × ZMod p) × ZMod q),
        n ≤ p * p →
        Sampling.WithoutReplacement (relabelFoldedTask π_in π_out) S →
        S {d | ∃ f ∈ transferHypothesisClass p q π_in,
            f ≠ relabelFoldedTarget π_in π_out ∧ ∀ i, f (d i).1 = (d i).2} ≤
          ENNReal.ofReal δ) ∧
      foldedIidDatasetLaw p q π_in π_out n
          {d | ∃ f ∈ transferHypothesisClass p q π_in,
            f ≠ relabelFoldedTarget π_in π_out ∧ ∀ i, f (d i).1 = (d i).2} ≤
        ENNReal.ofReal δ) ∧
    (∀ {δ : ℝ}, 0 < δ → δ ≤ 1 → ∀ M : ℝ,
      ∀ᶠ p' : ℕ in Filter.atTop,
        M * ((q : ℝ) * (q : ℝ) * Real.log ((q : ℝ) / δ)) <
          (p' : ℝ) / 16 * Real.log (p' : ℝ))

/-- **Expanded Assumptions Predictive Theorem (`expanded_assumptions_predictive_theorem`):**
for any distinct primes `q < p` with `5 ≤ p` and permutations `(π_in, π_out)`, certifies all five
expanded assumption families simultaneously (general finite abelian groups, adversarial online
learning, block/`β`-mixing non-IID sampling, asymptotic `Filter.Tendsto` scaling laws, and
`AdaptContext` Task 1 → Task 2 transfer learning under the **gauge-fixed Stage-1 backbone
precondition** supplying exact `π_in`). -/
theorem expanded_assumptions_predictive_theorem {p q : ℕ} [NeZero p] [NeZero q]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hp5 : 5 ≤ p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) :
    ExpandedAssumptionsCert p q π_in π_out where
  general_abelian_groups :=
    ⟨fun G _ _ => card_groupHypothesisClass G,
     fun d hd => ⟨xorHypercube_card d, xorHypercube_aut_card_ge_factorial d,
       (xorHypercube_not_identifiable_perm hd).2⟩,
     fun p₁ p₂ _ _ => ⟨prodZMod_card p₁ p₂, prodZMod_aut_card_ge_totient p₁ p₂,
       card_prodZMod_hypothesisClass_mul_le p₁ p₂⟩⟩
  online_adversarial :=
    ⟨fun seq hreal => (task1_online_adversarial_mistake_bound p seq hreal).2.2,
     fun seq hreal => (task2_online_adversarial_mistake_bound hp hq hqp seq hreal).2.2,
     fun L => task1_adversarial_online_mistake_lower_bound p (by omega) L,
     task1_advOnline_minimaxRegret_ge p (by omega)⟩
  block_and_beta_mixing := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro n τ hτ S hS δ hδ0 hδ1 hsample
      exact task1_blockMixing_exact_recovery_bound (by omega) hτ π_in hS hδ0 hδ1 hsample
    · intro n τ hτ S hS ε
      exact task2_blockMixing_pac_bound hp hq hqp hτ π_in π_out hS ε
    · intro X Y _ _ _ _ _ P_X _ κ _ fstar hf n τ hτ S _ β hmix H ε
      exact betaMixing_finite_class_zero_empRisk_bound hf hτ hmix H ε
    · intro n τ hn hτ
      refine ⟨blockCorrelatedLaw_blockSubsampledLaw (iidExampleLaw p π_in) n τ (by omega), ?_⟩
      have hA_meas : MeasurableSet ({((0, 0), relabelTarget π_in (0, 0))} :
          Set ((ZMod p × ZMod p) × ZMod p)) := MeasurableSet.singleton _
      have hA_val : iidExampleLaw p π_in {((0, 0), relabelTarget π_in (0, 0))} =
          ((p * p : ℕ) : ℝ≥0∞)⁻¹ := by
        rw [iidExampleLaw_eq_map π_in, Measure.map_apply (measurable_of_countable _) hA_meas]
        have hpre : (fun x : ZMod p × ZMod p => (x, relabelTarget π_in x)) ⁻¹'
            {((0, 0), relabelTarget π_in (0, 0))} = {(0, 0)} := by
          ext x
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]
          exact ⟨fun h => h.1, fun h => ⟨h, congrArg _ h⟩⟩
        rw [hpre, uniformOn_univ, Measure.count_singleton' (measurableSet_singleton _),
          one_div, Fintype.card_prod, ZMod.card]
      have hA_pos : 0 < iidExampleLaw p π_in {((0, 0), relabelTarget π_in (0, 0))} := by
        rw [hA_val]
        refine ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
      have hA_lt : iidExampleLaw p π_in {((0, 0), relabelTarget π_in (0, 0))} < 1 := by
        rw [hA_val]
        have hgt : (1 : ℝ≥0∞) < ((p * p : ℕ) : ℝ≥0∞) := by
          exact_mod_cast (show 1 < p * p by nlinarith)
        exact ENNReal.inv_lt_one.mpr hgt
      exact blockCorrelatedLaw_not_iid hn hτ hA_meas hA_pos hA_lt
  asymptotic_scaling_laws n_sup n_sub πs hsup hsub :=
    task1_scaleContext_phase_transition n_sup n_sub πs hsup hsub
  task1_to_task2_transfer := by
    have hcard := transfer_task1_to_task2_hypothesis_card (le_of_lt hqp) π_in
    refine ⟨hcard.1, (hcard.2.2 hp hq hqp).1,
      transfer_foldModMatrix_rank_le p q π_in π_out,
      transfer_head_rank_le p q π_in π_out,
      fun n =>
        let h := transfer_adaptContext_zero_risk hq.two_le π_in π_out n
        ⟨h.2.2.1, h.2.2.2⟩,
      fun hδ0 hδ1 hsample =>
        transfer_task1_to_task2_sample_complexity_sq (le_of_lt hqp) π_in π_out hδ0 hδ1 hsample,
      fun hδ0 hδ1 M => transfer_beats_scratch_unbounded_ratio q hq.two_le hδ0 hδ1 M⟩

/-! ## Section 6: Unified Predictive Integration, Concrete Non-Vacuity Witnesses & Typed Open Frontier -/

/-- Complete expanded predictive certificate uniting `Specs.Generative.ModArithMaster` (both
`Task1PredictiveCert` and `Task2PredictiveCert` across all `arch : TractableArch`) with all five
Wave 1 breakthroughs (`SOTATwelveArchCert`, `Task2TightAndNoiseCert`, `CoupledDynamicsPhaseCert`,
`StabilityTransferRobustnessCert`, and `ExpandedAssumptionsCert`). -/
structure ExpandedModArithPredictiveCert (p q : ℕ) [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (δ η wd a_lo a_hi ε : ℝ) : Prop where
  task1_core : ∀ arch : TractableArch, Task1PredictiveCert arch p π_in δ η wd a_lo a_hi ε
  task2_core : ∀ arch : TractableArch, Task2PredictiveCert arch p q π_in π_out δ η wd a_lo a_hi ε
  sota_twelve_archs : SOTATwelveArchCert p q π_in π_out
  task2_tight_and_noise : Task2TightAndNoiseCert p q π_in π_out
  coupled_dynamics_and_phases : CoupledDynamicsPhaseCert p q π_in π_out η a_lo a_hi ε
  stability_transfer_robustness : StabilityTransferRobustnessCert p q π_in π_out
  expanded_assumptions : ExpandedAssumptionsCert p q π_in π_out

/-- **Expanded End-to-End Predictive Theorem (`expanded_modArith_predictive_theorem`):**
given distinct primes `q < p` with `17 ≤ p`, unknown permutations `(π_in, π_out)`, and valid
hyperparameters `(δ, η, wd, a_lo, a_hi, ε)`, certifies simultaneously the complete
`ModArithMaster` Task 1 & Task 2 predictive certificates across all tractable architectures PLUS
all five Wave 1 breakthroughs (12 SOTA architectures, sharp Task 2 bounds & symmetric label noise,
finite-sample coupled dynamics & 3-axis phase diagrams & matrix factorization, trained-learner
`NearTransfer` / pure DP / CE calibration / adversarial robustness, and all 5 expanded assumption
families) with zero `sorry` and strictly standard axioms. -/
theorem expanded_modArith_predictive_theorem {p q : ℕ} [NeZero p] [NeZero q]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hp17 : 17 ≤ p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    {δ η wd a_lo a_hi ε : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hη0 : 0 < η) (hη_half : η ≤ 1 / 2)
    (hwd0 : 0 < wd) (hηwd : η * (1 + wd) < 1)
    (ha_lo : 0 < a_lo) (ha_lt : a_lo < a_hi) (ha_hi_sq : a_hi ^ 2 < 1 / 2)
    (hε0 : 0 < ε) (hε_le : ε ≤ 1 / (6 * (p : ℝ))) :
    ExpandedModArithPredictiveCert p q π_in π_out δ η wd a_lo a_hi ε := by
  have hp_ge2 : 2 ≤ p := by omega
  have hp_ge5 : 5 ≤ p := by omega
  have hε_half : ε < 1 / 2 := by
    have hpR : (17 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp17
    have hinv : 1 / (6 * (p : ℝ)) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    exact lt_of_le_of_lt hε_le hinv
  exact
    { task1_core := fun arch =>
        task1_predictive_theorem hp hp17 π_in arch hδ0 hδ1 hη0 hη_half hwd0 hηwd
          ha_lo ha_lt ha_hi_sq hε0 hε_half
      task2_core := fun arch =>
        task2_predictive_theorem hp hq hqp hp17 π_in π_out arch hδ0 hδ1 hη0 hη_half hwd0 hηwd
          ha_lo ha_lt ha_hi_sq hε0 hε_le
      sota_twelve_archs := sota_twelve_arch_predictive_theorem hp_ge2 π_in π_out
      task2_tight_and_noise := task2_tight_bounds_and_noise_theorem hp hq hqp hp_ge5 π_in π_out
      coupled_dynamics_and_phases :=
        coupled_dynamics_and_phase_diagram_theorem hp_ge2 hq.two_le hqp π_in π_out
          hη0 hη_half ha_lo ha_lt ha_hi_sq hε0 hε_half
      stability_transfer_robustness :=
        stability_transfer_and_robustness_theorem hp_ge2 hq.two_le (le_of_lt hqp) π_in π_out
      expanded_assumptions :=
        expanded_assumptions_predictive_theorem hp hq hqp hp_ge5 π_in π_out }

/-- **Concrete Joint Non-Vacuity Witness on `(p = 17, q = 3)` (`expanded_predictive_p17_q3_witness`):**
instantiates the full `ExpandedModArithPredictiveCert` (all 12 SOTA architectures, sharp Task 2
bounds & symmetric label noise, finite-sample coupled dynamics & 3-axis phase diagrams, stability
`NearTransfer` / pure DP / CE calibration / adversarial robustness, all 5 expanded assumption
families, AND `ModArithMaster` Task 1 & Task 2 certificates) together with a jointly-measurable
`WellPosedSetting` witness on concrete `(p = 17, q = 3)`. -/
theorem expanded_predictive_p17_q3_witness :
    WellPosedSetting (foldedModAddSetting 17 3 1 1 1) ∧
    ExpandedModArithPredictiveCert 17 3
      (1 : Equiv.Perm (ZMod 17)) (1 : Equiv.Perm (ZMod 3))
      (1 / 10) (1 / 4) (1 / 2) (1 / 4) (1 / 2) (1 / 200) := by
  have hp17 : Nat.Prime 17 := by decide
  have hq3 : Nat.Prime 3 := by decide
  have hqp : 3 < 17 := by omega
  have hwp : WellPosedSetting (foldedModAddSetting 17 3 1 1 1) :=
    foldedModAddSetting_wellPosed 17 3 1 1 le_rfl (by omega)
  refine ⟨hwp, ?_⟩
  exact expanded_modArith_predictive_theorem hp17 hq3 hqp le_rfl
    (1 : Equiv.Perm (ZMod 17)) (1 : Equiv.Perm (ZMod 3))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- Structured certificate for the concrete `(p = 293, q = 2)` Huber contamination separation
witness firing `144 * 2 < 293` and `16 * 2 ≤ 293` unconditionally. -/
structure P293Q2ContaminationWitness : Prop where
  prime_293 : Nat.Prime 293
  prime_2 : Nat.Prime 2
  strict_sep_guard : 144 * 2 < 293
  task2_cert : Task2TightAndNoiseCert 293 2 (1 : Equiv.Perm (ZMod 293)) (1 : Equiv.Perm (ZMod 2))
  contamination_separation_at_140640 :
    ∃ ε ∈ Set.Ioo (0 : ℝ≥0∞) (ENNReal.ofReal (1 / (36 * (293 : ℝ)))),
      (∀ (Q : Measure ((ZMod 293 × ZMod 293) × ZMod 293))
        (S : Measure (Fin 140640 → (ZMod 293 × ZMod 293) × ZMod 293)),
        GuardedContaminated (iidExampleLaw 293 1) Q ε S →
        S {d | ∃ f ∈ hypothesisClass 293, f ≠ relabelTarget (p := 293) 1 ∧
          empErrRate d f ≤ empErrRate d (relabelTarget (p := 293) 1)} ≤
          ENNReal.ofReal (1 / 10)) ∧
      (∃ (Q₁ Q₂ : Measure ((ZMod 293 × ZMod 293) × ZMod 2))
        (S₁ S₂ : Measure (Fin 140640 → (ZMod 293 × ZMod 293) × ZMod 2)),
        GuardedContaminated (foldedIidExampleLaw 293 2 1 1) Q₁ ε S₁ ∧
        GuardedContaminated (foldedIidExampleLaw 293 2
          (Equiv.swap ((1 : Equiv.Perm (ZMod 293)) 0) ((1 : Equiv.Perm (ZMod 293)) (2 : ZMod 293)) * 1) 1)
          Q₂ ε S₂ ∧
        Probability.tvDist S₁ S₂ = 0 ∧
        (∀ A : (Fin 140640 → (ZMod 293 × ZMod 293) × ZMod 2) → (ZMod 293 × ZMod 293 → ZMod 2),
          ENNReal.ofReal (1 / 2) ≤
            max (S₁ {d | A d ≠ relabelFoldedTarget (p := 293) (q := 2) 1 1})
                (S₂ {d | A d ≠ relabelFoldedTarget (p := 293) (q := 2)
                  (Equiv.swap ((1 : Equiv.Perm (ZMod 293)) 0)
                    ((1 : Equiv.Perm (ZMod 293)) (2 : ZMod 293)) * 1) 1})) ∧
        (∀ A : (Fin 140640 → (ZMod 293 × ZMod 293) × ZMod 2) → (ZMod 293 × ZMod 293 → ZMod 2),
          ENNReal.ofReal ((2 : ℝ) / ((293 : ℝ) * (293 : ℝ))) ≤
            max (∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d)
                  (relabelFoldedTarget (p := 293) (q := 2) 1 1)) ∂S₁)
                (∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d)
                  (relabelFoldedTarget (p := 293) (q := 2)
                    (Equiv.swap ((1 : Equiv.Perm (ZMod 293)) 0)
                      ((1 : Equiv.Perm (ZMod 293)) (2 : ZMod 293)) * 1) 1)) ∂S₂)))
  hypercube_minimax_lower_at_293_2 :
    ∀ {n : ℕ},
      (n : ℝ) ≤ ((293 : ℝ) * (293 : ℝ)) / (16 * (2 : ℝ)) * Real.log ((293 : ℝ) / (8 * (2 : ℝ))) →
      ∀ A : (Fin n → (ZMod 293 × ZMod 293) × ZMod 2) → (ZMod 293 × ZMod 293 → ZMod 2),
        ENNReal.ofReal (1 / 4) ≤
          ⨆ σ : Equiv.Perm (ZMod 293),
            foldedIidDatasetLaw 293 2 σ 1 n {d | A d ≠ relabelFoldedTarget σ 1}

/-- **Concrete Huber Contamination Separation Witness on `(p = 293, q = 2)`
(`expanded_predictive_p293_q2_contamination_separation_witness`):**
instantiates `Nat.Prime 293 ∧ Nat.Prime 2 ∧ 144 * 2 < 293`, the full `Task2TightAndNoiseCert` on
`(293, 2)`, AND unconditionally fires the strict Task 1 vs. Task 2 Huber contamination separation
at concrete sample size `n = 140640` and failure tolerance `δ = 1 / 10` (exhibiting a concrete
contamination level `ε ∈ (0, 1 / (36 * 293))` where Task 1 recovers with error `≤ 1 / 10` while
Task 2 suffers total information-theoretic breakdown `tvDist = 0`, error `≥ 1 / 2`, and risk
`≥ 2 / 293²`), plus the `16 * 2 ≤ 293` hypercube minimax `Ω((293² / 2) log (293 / 16))` lower
bound. -/
theorem expanded_predictive_p293_q2_contamination_separation_witness :
    P293Q2ContaminationWitness := by
  have hp293 : Nat.Prime 293 := by norm_num
  have hq2 : Nat.Prime 2 := by norm_num
  have hsep : 144 * 2 < 293 := by omega
  have h16 : 16 * 2 ≤ 293 := by omega
  have hcert : Task2TightAndNoiseCert 293 2 (1 : Equiv.Perm (ZMod 293)) (1 : Equiv.Perm (ZMod 2)) :=
    task2_tight_bounds_and_noise_theorem hp293 hq2 (by omega) (by omega) 1 1
  have hsample : 48 * (293 : ℝ) * Real.log (6 * (293 : ℝ) / (1 / 10)) ≤ (140640 : ℝ) := by
    have he : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hexp10 : (6 * (293 : ℝ) / (1 / 10)) < Real.exp 10 := by
      calc (6 * (293 : ℝ) / (1 / 10)) = 17580 := by norm_num
        _ < (2.718 : ℝ) ^ 10 := by norm_num
        _ < (Real.exp 1) ^ 10 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
        _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
    have hlog10 : Real.log (6 * (293 : ℝ) / (1 / 10)) < 10 := by
      have h := Real.log_lt_log (by norm_num) hexp10
      rwa [Real.log_exp] at h
    linarith
  exact
    { prime_293 := hp293
      prime_2 := hq2
      strict_sep_guard := hsep
      task2_cert := hcert
      contamination_separation_at_140640 :=
        hcert.strict_contamination_separation_vs_task1 hsep (by norm_num) (by norm_num) hsample
      hypercube_minimax_lower_at_293_2 :=
        fun hn A => ((hcert.sharp_hypercube_log_minimax_lower_bound h16 hn).2 A).1 }

/-! ### New Formally Typed Open Frontier Conjectures (ZERO `sorry`, registered as `status = "open"`) -/

/-- Euclidean trainable weight coordinates `(E, (WQ, WK, WV), (W_gate, W_up, W_down, W_res), U)`
for a finite-temperature `SoftmaxTransformer p d d_ff` with fixed inverse temperature `β` and fixed
RoPE angles `ropeAngles`. Inherits Mathlib's canonical Borel `MeasurableSpace`. -/
abbrev SmtTrainableParams (p d d_ff : ℕ) : Type :=
  (ZMod p → Fin d → ℝ) ×
  ((Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ)) ×
  ((Fin d_ff → Fin d → ℝ) × (Fin d_ff → Fin d → ℝ) ×
   (Fin d → Fin d_ff → ℝ) × (Fin d → Fin d → ℝ)) ×
  (ZMod p → Fin d → ℝ)

/-- Assemble a `SoftmaxTransformer p d d_ff` from fixed `(β, ropeAngles)` and trainable weights. -/
def mkSoftmaxTransformer {p d d_ff : ℕ} [NeZero p]
    (β : ℝ) (ropeAngles : Fin p → ℝ) (w : SmtTrainableParams p d d_ff) :
    SoftmaxTransformer p d d_ff where
  E := w.1
  β := β
  ropeAngles := ropeAngles
  WQ := w.2.1.1
  WK := w.2.1.2.1
  WV := w.2.1.2.2
  W_gate := w.2.2.1.1
  W_up := w.2.2.1.2.1
  W_down := w.2.2.1.2.2.1
  W_res := w.2.2.1.2.2.2
  U := w.2.2.2

/-- Empirical softmax cross-entropy loss of `SoftmaxTransformer p d d_ff` on a Task-1 dataset. -/
def smtEmpCELoss {p d d_ff n : ℕ} [NeZero p]
    (data : Fin n → (ZMod p × ZMod p) × ZMod p)
    (θ : SoftmaxTransformer p d d_ff) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, softmaxCrossEntropyLoss (smtLogits θ (data i).1) (data i).2

/-- Single-coordinate setter for token embedding `E a t`. -/
def setSmtE {p d d_ff : ℕ} [NeZero p] (θ : SoftmaxTransformer p d d_ff)
    (a : ZMod p) (t : Fin d) (v : ℝ) : SoftmaxTransformer p d d_ff :=
  { θ with E := fun a' t' => if a' = a ∧ t' = t then v else θ.E a' t' }

/-- Single-coordinate setter for query projection `WQ r c`. -/
def setSmtWQ {p d d_ff : ℕ} [NeZero p] (θ : SoftmaxTransformer p d d_ff)
    (r c : Fin d) (v : ℝ) : SoftmaxTransformer p d d_ff :=
  { θ with WQ := fun r' c' => if r' = r ∧ c' = c then v else θ.WQ r' c' }

/-- Single-coordinate setter for key projection `WK r c`. -/
def setSmtWK {p d d_ff : ℕ} [NeZero p] (θ : SoftmaxTransformer p d d_ff)
    (r c : Fin d) (v : ℝ) : SoftmaxTransformer p d d_ff :=
  { θ with WK := fun r' c' => if r' = r ∧ c' = c then v else θ.WK r' c' }

/-- Single-coordinate setter for value projection `WV r c`. -/
def setSmtWV {p d d_ff : ℕ} [NeZero p] (θ : SoftmaxTransformer p d d_ff)
    (r c : Fin d) (v : ℝ) : SoftmaxTransformer p d d_ff :=
  { θ with WV := fun r' c' => if r' = r ∧ c' = c then v else θ.WV r' c' }

/-- Single-coordinate setter for FFN gate projection `W_gate j t`. -/
def setSmtWGate {p d d_ff : ℕ} [NeZero p] (θ : SoftmaxTransformer p d d_ff)
    (j : Fin d_ff) (t : Fin d) (v : ℝ) : SoftmaxTransformer p d d_ff :=
  { θ with W_gate := fun j' t' => if j' = j ∧ t' = t then v else θ.W_gate j' t' }

/-- Single-coordinate setter for FFN up projection `W_up j t`. -/
def setSmtWUp {p d d_ff : ℕ} [NeZero p] (θ : SoftmaxTransformer p d d_ff)
    (j : Fin d_ff) (t : Fin d) (v : ℝ) : SoftmaxTransformer p d d_ff :=
  { θ with W_up := fun j' t' => if j' = j ∧ t' = t then v else θ.W_up j' t' }

/-- Single-coordinate setter for FFN down projection `W_down t j`. -/
def setSmtWDown {p d d_ff : ℕ} [NeZero p] (θ : SoftmaxTransformer p d d_ff)
    (t : Fin d) (j : Fin d_ff) (v : ℝ) : SoftmaxTransformer p d d_ff :=
  { θ with W_down := fun t' j' => if t' = t ∧ j' = j then v else θ.W_down t' j' }

/-- Single-coordinate setter for residual projection `W_res r c`. -/
def setSmtWRes {p d d_ff : ℕ} [NeZero p] (θ : SoftmaxTransformer p d d_ff)
    (r c : Fin d) (v : ℝ) : SoftmaxTransformer p d d_ff :=
  { θ with W_res := fun r' c' => if r' = r ∧ c' = c then v else θ.W_res r' c' }

/-- Single-coordinate setter for unembedding `U c t`. -/
def setSmtU {p d d_ff : ℕ} [NeZero p] (θ : SoftmaxTransformer p d d_ff)
    (c : ZMod p) (t : Fin d) (v : ℝ) : SoftmaxTransformer p d d_ff :=
  { θ with U := fun c' t' => if c' = c ∧ t' = t then v else θ.U c' t' }

/-- **Full-Parameter Exact Calculus Gradient Predicate for `SoftmaxTransformer`
(`IsExactSmtJointGrad`):** constrains EVERY SINGLE trainable scalar coordinate across ALL 9 weight
matrices `(E, WQ, WK, WV, W_gate, W_up, W_down, W_res, U)` via genuine `HasDerivAt` — zero frozen
attention weights and zero unconstrained gradient coordinates. -/
structure IsExactSmtJointGrad {p d d_ff n : ℕ} [NeZero p]
    (data : Fin n → (ZMod p × ZMod p) × ZMod p)
    (θ : SoftmaxTransformer p d d_ff)
    (g : SmtTrainableParams p d d_ff) : Prop where
  deriv_E : ∀ a t,
    HasDerivAt (fun v => smtEmpCELoss data (setSmtE θ a t v)) (g.1 a t) (θ.E a t)
  deriv_WQ : ∀ r c,
    HasDerivAt (fun v => smtEmpCELoss data (setSmtWQ θ r c v)) (g.2.1.1 r c) (θ.WQ r c)
  deriv_WK : ∀ r c,
    HasDerivAt (fun v => smtEmpCELoss data (setSmtWK θ r c v)) (g.2.1.2.1 r c) (θ.WK r c)
  deriv_WV : ∀ r c,
    HasDerivAt (fun v => smtEmpCELoss data (setSmtWV θ r c v)) (g.2.1.2.2 r c) (θ.WV r c)
  deriv_WGate : ∀ j t,
    HasDerivAt (fun v => smtEmpCELoss data (setSmtWGate θ j t v)) (g.2.2.1.1 j t) (θ.W_gate j t)
  deriv_WUp : ∀ j t,
    HasDerivAt (fun v => smtEmpCELoss data (setSmtWUp θ j t v)) (g.2.2.1.2.1 j t) (θ.W_up j t)
  deriv_WDown : ∀ t j,
    HasDerivAt (fun v => smtEmpCELoss data (setSmtWDown θ t j v))
      (g.2.2.1.2.2.1 t j) (θ.W_down t j)
  deriv_WRes : ∀ r c,
    HasDerivAt (fun v => smtEmpCELoss data (setSmtWRes θ r c v))
      (g.2.2.1.2.2.2 r c) (θ.W_res r c)
  deriv_U : ∀ c t,
    HasDerivAt (fun v => smtEmpCELoss data (setSmtU θ c t v)) (g.2.2.2 c t) (θ.U c t)

private theorem differentiableAt_ropeApply {p d : ℕ} [NeZero p]
    (angles : Fin p → ℝ) (pos : Fin 2) (v_of : ℝ → Fin d → ℝ) (w₀ : ℝ)
    (hv : ∀ t : Fin d, DifferentiableAt ℝ (fun w => v_of w t) w₀) (t : Fin d) :
    DifferentiableAt ℝ (fun w => ropeApply angles pos (v_of w) t) w₀ := by
  unfold ropeApply
  split_ifs
  · exact ((hv _).const_mul _).sub ((hv _).const_mul _)
  · exact ((hv _).const_mul _).add ((hv _).const_mul _)
  · exact hv t

private theorem differentiableAt_smtEmpCELoss {p d d_ff n : ℕ} [NeZero p]
    (data : Fin n → (ZMod p × ZMod p) × ZMod p)
    (θ₀ : SoftmaxTransformer p d d_ff)
    (θ_of : ℝ → SoftmaxTransformer p d d_ff) (v₀ : ℝ)
    (hβ : ∀ v, (θ_of v).β = θ₀.β) (hrope : ∀ v, (θ_of v).ropeAngles = θ₀.ropeAngles)
    (hE : ∀ a t, DifferentiableAt ℝ (fun v => (θ_of v).E a t) v₀)
    (hWQ : ∀ r c, DifferentiableAt ℝ (fun v => (θ_of v).WQ r c) v₀)
    (hWK : ∀ r c, DifferentiableAt ℝ (fun v => (θ_of v).WK r c) v₀)
    (hWV : ∀ r c, DifferentiableAt ℝ (fun v => (θ_of v).WV r c) v₀)
    (hWG : ∀ j t, DifferentiableAt ℝ (fun v => (θ_of v).W_gate j t) v₀)
    (hWU : ∀ j t, DifferentiableAt ℝ (fun v => (θ_of v).W_up j t) v₀)
    (hWD : ∀ t j, DifferentiableAt ℝ (fun v => (θ_of v).W_down t j) v₀)
    (hWR : ∀ r c, DifferentiableAt ℝ (fun v => (θ_of v).W_res r c) v₀)
    (hU : ∀ c t, DifferentiableAt ℝ (fun v => (θ_of v).U c t) v₀) :
    DifferentiableAt ℝ (fun v => smtEmpCELoss data (θ_of v)) v₀ := by
  have hseq : ∀ (x : ZMod p × ZMod p) (pos : Fin 2) (t : Fin d),
      DifferentiableAt ℝ (fun v => smtSeq (θ_of v) x pos t) v₀ := by
    intro x pos t; unfold smtSeq; split_ifs
    · exact hE x.1 t
    · exact hE x.2 t
  have hQ : ∀ (x : ZMod p × ZMod p) (pos : Fin 2) (t : Fin d),
      DifferentiableAt ℝ (fun v => smtQuery (θ_of v) x pos t) v₀ := by
    intro x pos t
    have hfun : (fun v => smtQuery (θ_of v) x pos t) =
        fun v => ropeApply θ₀.ropeAngles pos
          (fun t' => ∑ s : Fin d, (θ_of v).WQ t' s * smtSeq (θ_of v) x pos s) t := by
      funext v; unfold smtQuery; rw [hrope v]
    rw [hfun]
    exact differentiableAt_ropeApply θ₀.ropeAngles pos _ v₀
      (fun t' => DifferentiableAt.fun_sum fun s _ => (hWQ t' s).mul (hseq x pos s)) t
  have hK : ∀ (x : ZMod p × ZMod p) (pos : Fin 2) (t : Fin d),
      DifferentiableAt ℝ (fun v => smtKey (θ_of v) x pos t) v₀ := by
    intro x pos t
    have hfun : (fun v => smtKey (θ_of v) x pos t) =
        fun v => ropeApply θ₀.ropeAngles pos
          (fun t' => ∑ s : Fin d, (θ_of v).WK t' s * smtSeq (θ_of v) x pos s) t := by
      funext v; unfold smtKey; rw [hrope v]
    rw [hfun]
    exact differentiableAt_ropeApply θ₀.ropeAngles pos _ v₀
      (fun t' => DifferentiableAt.fun_sum fun s _ => (hWK t' s).mul (hseq x pos s)) t
  have hV : ∀ (x : ZMod p × ZMod p) (pos : Fin 2) (t : Fin d),
      DifferentiableAt ℝ (fun v => smtValue (θ_of v) x pos t) v₀ := by
    intro x pos t; unfold smtValue
    exact DifferentiableAt.fun_sum fun s _ => (hWV t s).mul (hseq x pos s)
  have hsc : ∀ (x : ZMod p × ZMod p) (j : Fin 2),
      DifferentiableAt ℝ (fun v => smtAttnScore (θ_of v) x j) v₀ := by
    intro x j; unfold smtAttnScore
    exact DifferentiableAt.fun_sum fun t _ => (hQ x 0 t).mul (hK x j t)
  have hattn : ∀ (x : ZMod p × ZMod p) (t : Fin d),
      DifferentiableAt ℝ (fun v => smtAttnOut (θ_of v) x t) v₀ := by
    intro x t
    have hfun : (fun v => smtAttnOut (θ_of v) x t) =
        fun v => ∑ j : Fin 2, softmaxAttnWeight θ₀.β (smtAttnScore (θ_of v) x) j *
          smtValue (θ_of v) x j t := by
      funext v; unfold smtAttnOut; rw [hβ v]
    rw [hfun]
    refine DifferentiableAt.fun_sum fun j _ => ?_
    refine DifferentiableAt.mul ?_ (hV x j t)
    unfold softmaxAttnWeight
    have hnum : DifferentiableAt ℝ (fun v => Real.exp (θ₀.β * smtAttnScore (θ_of v) x j)) v₀ :=
      Real.differentiableAt_exp.comp v₀ ((hsc x j).const_mul θ₀.β)
    have hden : DifferentiableAt ℝ
        (fun v => Real.exp (θ₀.β * smtAttnScore (θ_of v) x 0) +
          Real.exp (θ₀.β * smtAttnScore (θ_of v) x 1)) v₀ :=
      (Real.differentiableAt_exp.comp v₀ ((hsc x 0).const_mul θ₀.β)).add
        (Real.differentiableAt_exp.comp v₀ ((hsc x 1).const_mul θ₀.β))
    have hden_ne : Real.exp (θ₀.β * smtAttnScore (θ_of v₀) x 0) +
        Real.exp (θ₀.β * smtAttnScore (θ_of v₀) x 1) ≠ 0 := by positivity
    exact hnum.div hden hden_ne
  have hffn : ∀ (x : ZMod p × ZMod p) (j : Fin d_ff),
      DifferentiableAt ℝ (fun v => smtFFNHidden (θ_of v) x j) v₀ := by
    intro x j; unfold smtFFNHidden
    exact (DifferentiableAt.fun_sum fun t _ => (hWG j t).mul (hattn x t)).mul
      (DifferentiableAt.fun_sum fun t _ => (hWU j t).mul (hattn x t))
  have hhid : ∀ (x : ZMod p × ZMod p) (t : Fin d),
      DifferentiableAt ℝ (fun v => smtHidden (θ_of v) x t) v₀ := by
    intro x t; unfold smtHidden
    exact (DifferentiableAt.fun_sum fun j _ => (hWD t j).mul (hffn x j)).add
      (DifferentiableAt.fun_sum fun s _ => (hWR t s).mul (hattn x s))
  have hlog : ∀ (x : ZMod p × ZMod p) (c : ZMod p),
      DifferentiableAt ℝ (fun v => smtLogits (θ_of v) x c) v₀ := by
    intro x c; unfold smtLogits
    exact DifferentiableAt.fun_sum fun t _ => (hU c t).mul (hhid x t)
  have hce : ∀ i : Fin n,
      DifferentiableAt ℝ
        (fun v => softmaxCrossEntropyLoss (smtLogits (θ_of v) (data i).1) (data i).2) v₀ := by
    intro i; unfold softmaxCrossEntropyLoss
    have hexp : DifferentiableAt ℝ
        (fun v => ∑ c : ZMod p, Real.exp (smtLogits (θ_of v) (data i).1 c)) v₀ :=
      DifferentiableAt.fun_sum fun c _ => Real.differentiableAt_exp.comp v₀ (hlog (data i).1 c)
    have hZpos : 0 < ∑ c : ZMod p, Real.exp (smtLogits (θ_of v₀) (data i).1 c) :=
      Finset.sum_pos (fun c _ => Real.exp_pos _) ⟨0, Finset.mem_univ 0⟩
    exact (hexp.log (ne_of_gt hZpos)).sub (hlog (data i).1 (data i).2)
  unfold smtEmpCELoss
  exact (DifferentiableAt.fun_sum fun i _ => hce i).const_mul (1 / (n : ℝ))

/-- **Kernel-Proved Non-Vacuity & Determinism of `IsExactSmtJointGrad`:**
for EVERY dataset `data` and EVERY finite-temperature `SoftmaxTransformer` parameter point `θ`,
there exists a **unique** exact full-parameter gradient `g : SmtTrainableParams p d d_ff`
satisfying `IsExactSmtJointGrad data θ g` across ALL 9 trainable weight matrices
`(E, WQ, WK, WV, W_gate, W_up, W_down, W_res, U)`. -/
theorem exists_unique_exactSmtJointGrad {p d d_ff n : ℕ} [NeZero p]
    (data : Fin n → (ZMod p × ZMod p) × ZMod p)
    (θ : SoftmaxTransformer p d d_ff) :
    ∃! g : SmtTrainableParams p d d_ff, IsExactSmtJointGrad data θ g := by
  let g0 : SmtTrainableParams p d d_ff :=
    (fun a t => deriv (fun v => smtEmpCELoss data (setSmtE θ a t v)) (θ.E a t),
     (fun r c => deriv (fun v => smtEmpCELoss data (setSmtWQ θ r c v)) (θ.WQ r c),
      fun r c => deriv (fun v => smtEmpCELoss data (setSmtWK θ r c v)) (θ.WK r c),
      fun r c => deriv (fun v => smtEmpCELoss data (setSmtWV θ r c v)) (θ.WV r c)),
     (fun j t => deriv (fun v => smtEmpCELoss data (setSmtWGate θ j t v)) (θ.W_gate j t),
      fun j t => deriv (fun v => smtEmpCELoss data (setSmtWUp θ j t v)) (θ.W_up j t),
      fun t j => deriv (fun v => smtEmpCELoss data (setSmtWDown θ t j v)) (θ.W_down t j),
      fun r c => deriv (fun v => smtEmpCELoss data (setSmtWRes θ r c v)) (θ.W_res r c)),
     fun c t => deriv (fun v => smtEmpCELoss data (setSmtU θ c t v)) (θ.U c t))
  have hite : ∀ {P : Prop} [Decidable P] (c w₀ : ℝ),
      DifferentiableAt ℝ (fun v : ℝ => if P then v else c) w₀ := by
    intro P _ c w₀
    by_cases hP : P
    · simp only [hP, ↓reduceIte]; exact differentiableAt_id
    · simp only [hP, ↓reduceIte]; exact differentiableAt_const c
  have hg0 : IsExactSmtJointGrad data θ g0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a t
      exact (differentiableAt_smtEmpCELoss data θ (setSmtE θ a t) (θ.E a t)
        (fun _ => rfl) (fun _ => rfl)
        (fun _ _ => hite _ _) (fun _ _ => differentiableAt_const _)
        (fun _ _ => differentiableAt_const _) (fun _ _ => differentiableAt_const _)
        (fun _ _ => differentiableAt_const _) (fun _ _ => differentiableAt_const _)
        (fun _ _ => differentiableAt_const _) (fun _ _ => differentiableAt_const _)
        (fun _ _ => differentiableAt_const _)).hasDerivAt
    · intro r c
      exact (differentiableAt_smtEmpCELoss data θ (setSmtWQ θ r c) (θ.WQ r c)
        (fun _ => rfl) (fun _ => rfl)
        (fun _ _ => differentiableAt_const _) (fun _ _ => hite _ _)
        (fun _ _ => differentiableAt_const _) (fun _ _ => differentiableAt_const _)
        (fun _ _ => differentiableAt_const _) (fun _ _ => differentiableAt_const _)
        (fun _ _ => differentiableAt_const _) (fun _ _ => differentiableAt_const _)
        (fun _ _ => differentiableAt_const _)).hasDerivAt
    · intro r c
      exact (differentiableAt_smtEmpCELoss data θ (setSmtWK θ r c) (θ.WK r c)
        (fun _ => rfl) (fun _ => rfl)
        (fun _ _ => differentiableAt_const _) (fun _ _ => differentiableAt_const _)
        (fun _ _ => hite _ _) (fun _ _ => differentiableAt_const _)
        (fun _ _ => differentiableAt_const _) (fun _ _ => differentiableAt_const _)
        (fun _ _ => differentiableAt_const _) (fun _ _ => differentiableAt_const _)
        (fun _ _ => differentiableAt_const _)).hasDerivAt
    · intro r c
      exact (differentiableAt_smtEmpCELoss data θ (setSmtWV θ r c) (θ.WV r c)
        (fun _ => rfl) (fun _ => rfl)
        (fun _ _ => differentiableAt_const _) (fun _ _ => differentiableAt_const _)
        (fun _ _ => differentiableAt_const _) (fun _ _ => hite _ _)
        (fun _ _ => differentiableAt_const _) (fun _ _ => differentiableAt_const _)
        (fun _ _ => differentiableAt_const _) (fun _ _ => differentiableAt_const _)
        (fun _ _ => differentiableAt_const _)).hasDerivAt
    · intro j t
      exact (differentiableAt_smtEmpCELoss data θ (setSmtWGate θ j t) (θ.W_gate j t)
        (fun _ => rfl) (fun _ => rfl)
        (fun _ _ => differentiableAt_const _) (fun _ _ => differentiableAt_const _)
        (fun _ _ => differentiableAt_const _) (fun _ _ => differentiableAt_const _)
        (fun _ _ => hite _ _) (fun _ _ => differentiableAt_const _)
        (fun _ _ => differentiableAt_const _) (fun _ _ => differentiableAt_const _)
        (fun _ _ => differentiableAt_const _)).hasDerivAt
    · intro j t
      exact (differentiableAt_smtEmpCELoss data θ (setSmtWUp θ j t) (θ.W_up j t)
        (fun _ => rfl) (fun _ => rfl)
        (fun _ _ => differentiableAt_const _) (fun _ _ => differentiableAt_const _)
        (fun _ _ => differentiableAt_const _) (fun _ _ => differentiableAt_const _)
        (fun _ _ => differentiableAt_const _) (fun _ _ => hite _ _)
        (fun _ _ => differentiableAt_const _) (fun _ _ => differentiableAt_const _)
        (fun _ _ => differentiableAt_const _)).hasDerivAt
    · intro t j
      exact (differentiableAt_smtEmpCELoss data θ (setSmtWDown θ t j) (θ.W_down t j)
        (fun _ => rfl) (fun _ => rfl)
        (fun _ _ => differentiableAt_const _) (fun _ _ => differentiableAt_const _)
        (fun _ _ => differentiableAt_const _) (fun _ _ => differentiableAt_const _)
        (fun _ _ => differentiableAt_const _) (fun _ _ => differentiableAt_const _)
        (fun _ _ => hite _ _) (fun _ _ => differentiableAt_const _)
        (fun _ _ => differentiableAt_const _)).hasDerivAt
    · intro r c
      exact (differentiableAt_smtEmpCELoss data θ (setSmtWRes θ r c) (θ.W_res r c)
        (fun _ => rfl) (fun _ => rfl)
        (fun _ _ => differentiableAt_const _) (fun _ _ => differentiableAt_const _)
        (fun _ _ => differentiableAt_const _) (fun _ _ => differentiableAt_const _)
        (fun _ _ => differentiableAt_const _) (fun _ _ => differentiableAt_const _)
        (fun _ _ => differentiableAt_const _) (fun _ _ => hite _ _)
        (fun _ _ => differentiableAt_const _)).hasDerivAt
    · intro c t
      exact (differentiableAt_smtEmpCELoss data θ (setSmtU θ c t) (θ.U c t)
        (fun _ => rfl) (fun _ => rfl)
        (fun _ _ => differentiableAt_const _) (fun _ _ => differentiableAt_const _)
        (fun _ _ => differentiableAt_const _) (fun _ _ => differentiableAt_const _)
        (fun _ _ => differentiableAt_const _) (fun _ _ => differentiableAt_const _)
        (fun _ _ => differentiableAt_const _) (fun _ _ => differentiableAt_const _)
        (fun _ _ => hite _ _)).hasDerivAt
  refine ⟨g0, hg0, fun g hg => ?_⟩
  rcases g with ⟨gE, ⟨gQ, gK, gV⟩, ⟨gG, gUp, gDn, gRes⟩, gU⟩
  rcases g0 with ⟨gE0, ⟨gQ0, gK0, gV0⟩, ⟨gG0, gUp0, gDn0, gRes0⟩, gU0⟩
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
    (Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) ?_))
  · funext a t; exact (hg.deriv_E a t).unique (hg0.deriv_E a t)
  · funext r c; exact (hg.deriv_WQ r c).unique (hg0.deriv_WQ r c)
  · funext r c; exact (hg.deriv_WK r c).unique (hg0.deriv_WK r c)
  · funext r c; exact (hg.deriv_WV r c).unique (hg0.deriv_WV r c)
  · funext j t; exact (hg.deriv_WGate j t).unique (hg0.deriv_WGate j t)
  · funext j t; exact (hg.deriv_WUp j t).unique (hg0.deriv_WUp j t)
  · funext t j; exact (hg.deriv_WDown t j).unique (hg0.deriv_WDown t j)
  · funext r c; exact (hg.deriv_WRes r c).unique (hg0.deriv_WRes r c)
  · funext c t; exact (hg.deriv_U c t).unique (hg0.deriv_U c t)

/-- One joint weight-decayed gradient-descent update across ALL 9 trainable weight matrices
`(E, WQ, WK, WV, W_gate, W_up, W_down, W_res, U)` of `SoftmaxTransformer` simultaneously
(keeping inverse temperature `β` and RoPE frequencies `ropeAngles` fixed). -/
def smtJointGDStep {p d d_ff : ℕ} [NeZero p] (η wd : ℝ)
    (g : SmtTrainableParams p d d_ff) (θ : SoftmaxTransformer p d d_ff) :
    SoftmaxTransformer p d d_ff where
  E a t := (1 - η * wd) * θ.E a t - η * g.1 a t
  β := θ.β
  ropeAngles := θ.ropeAngles
  WQ r c := (1 - η * wd) * θ.WQ r c - η * g.2.1.1 r c
  WK r c := (1 - η * wd) * θ.WK r c - η * g.2.1.2.1 r c
  WV r c := (1 - η * wd) * θ.WV r c - η * g.2.1.2.2 r c
  W_gate j t := (1 - η * wd) * θ.W_gate j t - η * g.2.2.1.1 j t
  W_up j t := (1 - η * wd) * θ.W_up j t - η * g.2.2.1.2.1 j t
  W_down t j := (1 - η * wd) * θ.W_down t j - η * g.2.2.1.2.2.1 t j
  W_res r c := (1 - η * wd) * θ.W_res r c - η * g.2.2.1.2.2.2 r c
  U c t := (1 - η * wd) * θ.U c t - η * g.2.2.2 c t

/-- Iterated `t`-step joint weight-decayed gradient descent trajectory on `SoftmaxTransformer`. -/
def smtJointGDTrajectory {p d d_ff : ℕ} [NeZero p]
    (β : ℝ) (ropeAngles : Fin p → ℝ) (η wd : ℝ)
    (grad : ℕ → SoftmaxTransformer p d d_ff → SmtTrainableParams p d d_ff)
    (w₀ : SmtTrainableParams p d d_ff) : ℕ → SoftmaxTransformer p d d_ff
  | 0 => mkSoftmaxTransformer β ropeAngles w₀
  | t + 1 =>
      let θ := smtJointGDTrajectory β ropeAngles η wd grad w₀ t
      smtJointGDStep η wd (grad t θ) θ

/-- Isotropic zero-mean finite-variance product probability measure on all 9 trainable weight
matrices `SmtTrainableParams p d d_ff` generated by a 1-D centered law `ν : Measure ℝ`. -/
def isotropicSmtInit {p d d_ff : ℕ} [NeZero p] (ν : Measure ℝ) :
    Measure (SmtTrainableParams p d d_ff) :=
  let μTok : Measure (ZMod p → Fin d → ℝ) :=
    Measure.pi fun _ : ZMod p => Measure.pi fun _ : Fin d => ν
  let μDD : Measure (Fin d → Fin d → ℝ) :=
    Measure.pi fun _ : Fin d => Measure.pi fun _ : Fin d => ν
  let μFD : Measure (Fin d_ff → Fin d → ℝ) :=
    Measure.pi fun _ : Fin d_ff => Measure.pi fun _ : Fin d => ν
  let μDF : Measure (Fin d → Fin d_ff → ℝ) :=
    Measure.pi fun _ : Fin d => Measure.pi fun _ : Fin d_ff => ν
  μTok.prod ((μDD.prod (μDD.prod μDD)).prod ((μFD.prod (μFD.prod (μDF.prod μDD))).prod μTok))

/-- **New Open Frontier Conjecture 1 (`OpenFrontier_SoftmaxTransformer_JointAttentionGD`):**
Joint nonlinear weight-decayed gradient descent on ALL 9 trainable weight matrices
`(E, W_Q, W_K, W_V, W_gate, W_up, W_down, W_res, U)` of a genuine finite-temperature (`0 < β`)
`SoftmaxTransformer` with **non-degenerate RoPE** (`∃ k : Fin p, ropeAngles k ≠ 0`, preventing
RoPE from degenerating to the identity `R(0) = I`) from small isotropic zero-mean random
initialization (`ν` with `0 < ∫ x², ≤ 1 / d`) on Task 1 (`relabelTarget π`) under
without-replacement sampling — WITHOUT freezing the attention backbone (directly contrasting with
the proved frozen-backbone spectral GD theorem
`ModArithSOTAArchs.softmaxTransformer_gd_convergence_task1`, whose constructive backbone
`fourierSoftmaxTransformer` uses constant `(1/2, 1/2)` DC-coordinate attention and `R(0) = I`).
Every gradient step is uniquely determined via `IsExactSmtJointGrad`
(`exists_unique_exactSmtJointGrad`).
(Formally typed, non-vacuous Lean `Prop` target; zero `sorry` proofs — registered as
`status = "open"`.) -/
def OpenFrontier_SoftmaxTransformer_JointAttentionGD (p d d_ff : ℕ) [NeZero p] : Prop :=
  Nat.Prime p → 5 ≤ p → 2 * p ≤ d → 2 * p ≤ d_ff →
  ∃ (α_c β η wd : ℝ) (ropeAngles : Fin p → ℝ) (ν : Measure ℝ) (T_conv : ℕ),
    0 < α_c ∧ α_c < 3 / 4 ∧
    (∃ n : ℕ, α_c * ((p * p : ℕ) : ℝ) ≤ (n : ℝ) ∧ n < p * p) ∧
    0 < β ∧ 0 < η ∧ 0 < wd ∧
    (∃ k : Fin p, ropeAngles k ≠ 0) ∧
    IsProbabilityMeasure ν ∧ (∫ x, x ∂ν = 0) ∧
    (0 < ∫ x, x ^ 2 ∂ν) ∧ (∫ x, x ^ 2 ∂ν ≤ 1 / (d : ℝ)) ∧
    ∀ (π : Equiv.Perm (ZMod p)) (n : ℕ)
      (S : Measure (Fin n → (ZMod p × ZMod p) × ZMod p)),
      GuardedWithoutReplacement (relabelTask π) S →
      α_c * ((p * p : ℕ) : ℝ) ≤ (n : ℝ) → n < p * p →
      ∀ (grad : (Fin n → (ZMod p × ZMod p) × ZMod p) → ℕ →
          SoftmaxTransformer p d d_ff → SmtTrainableParams p d d_ff),
        (∀ data t θ, IsExactSmtJointGrad data θ (grad data t θ)) →
        ENNReal.ofReal (1 - 1 / (p : ℝ)) ≤
          (S.prod (isotropicSmtInit (p := p) (d := d) (d_ff := d_ff) ν))
            {pair |
              popZeroOneErr
                (smtLogits
                  (smtJointGDTrajectory β ropeAngles η wd (grad pair.1) pair.2 T_conv))
                (relabelTarget π) = 0}

/-- **New Open Frontier Conjecture 2 (`OpenFrontier_Task2_TightWorExactRecoveryUpper`):**
Matching `O((p² / q) log (p / (q * δ)))` exact-recovery upper bound under `WithoutReplacement`
sampling for Task 2 (`relabelFoldedTarget π_in π_out` across distinct primes with `16 * q ≤ p` and
`q² ≤ p`, where `log (p / q) = Θ(log p)` and infinitely many pairs satisfy `n < p²`), closing the
gap to the proved `Ω((p² / q) log (p / q))` hypercube minimax lower bound
(`Task2TightAndNoise.folded_iid_multiSwap_minimax_log_lower_bound`) and `Ω(p² / q)` WoR lower
bound (`Task2TightAndNoise.folded_wor_twoPoint_sharp_swap0q_lower_bound`).
(Formally typed, non-vacuous Lean `Prop` target; zero `sorry` proofs — registered as
`status = "open"`.) -/
def OpenFrontier_Task2_TightWorExactRecoveryUpper : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (p q : ℕ) [NeZero p] [NeZero q],
      Nat.Prime p → Nat.Prime q → 16 * q ≤ p → q * q ≤ p →
      ∀ (δ : ℝ), 0 < δ → δ ≤ 1 →
      ∀ (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
        (n : ℕ) (S : Measure (Fin n → (ZMod p × ZMod p) × ZMod q)),
        n ≤ p * p →
        GuardedWithoutReplacement (relabelFoldedTask π_in π_out) S →
        C * (((p : ℝ) * (p : ℝ)) / (q : ℝ)) * Real.log ((p : ℝ) / ((q : ℝ) * δ)) ≤ (n : ℝ) →
        S {d | ∃ h ∈ foldedHypothesisClass p q, h ≠ relabelFoldedTarget π_in π_out ∧
            ∀ i, h (d i).1 = (d i).2} ≤ ENNReal.ofReal δ

end OpenTheory.Specs.Generative.ModArithExpandedMaster
