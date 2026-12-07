import Assumptions.Instances.RelabelledModularAddition
import Assumptions.Instances.FoldedModularAddition
import Theory.Instances.ModArith.RelabelledModAdd
import Theory.Instances.ModArith.RelabelledModAddSampling
import Theory.Instances.ModArith.RelabelledModAddNeural
import Theory.Instances.ModArith.ModArithArchitectures
import Theory.Instances.ModArith.FoldedModAdd
import Theory.Instances.ModArith.ModArithDynamics
import Theory.Instances.ModArith.ModArithWitnesses
import Bridge.Instances.ModArith.GroupLawTester
import Bridge.Instances.ModArith.FoldedModTester
import Bridge.Instances.ModArith.ModArithTransferAndEmpirical

/-! # Unified End-to-End Predictive Theorems & Typed Open Frontier for Modular Arithmetic

Top-layer `Specs` unification for OpenTheory's Milestone 3 research laboratory across both
**Task 1** (`RelabelledModularAddition.relabelTarget π`) and **Task 2**
(`FoldedModularAddition.relabelFoldedTarget π_in π_out` for distinct primes `q < p`):

1. **Plug-In Assumption Selectors & Exact Evaluators:**
   * Inductive selectors for tractable architectures (`TractableArch`), full architecture catalog
     (`FullArch`), all four guarded sampling regimes (`SamplingChoice`), and all four first-order
     optimizers (`OptimizerChoice`).
   * Exact plug-in parameter, FLOP, latency, `CostVector`, and sample-complexity evaluators
     (`task1PredictedParams`, `task2PredictedParams`, `task1PredictedFlops`, `task2PredictedFlops`,
     `task1RequiredSamples`, `task2RequiredSamples`) backed by proved alignment and cross-architecture
     ordering theorems (`selectiveSSM < quadMLP < oneLayerAttention`).
2. **Task 1 Unified End-to-End Predictive Theorem (`task1_predictive_theorem` &
   `task1_predict_for_arch`) on Restricted Tractable Slice `R_solved`:**
   * Unites Orbit–Stabilizer identifiability (`|H_p| = p! / φ(p)`), architecture expressivity /
     `CostVector` / rank lower bounds (`p ≤ m / d / d_s` for exact constant-off-target indicator
     logits, with bilinear attention in `OneLayerAttention`), all-4-optimizer `π`-gauge
     equivariance, min-`L₂` Fourier implicit bias vs. Pythagorean NTK/additive failure
     (`MSE ≥ (p - 1) / p`), frozen-backbone linear-head spectral GD / Momentum, AdamW-vs-Adam
     spurious-mode decay, decoupled balanced 2-layer cubic GD from **strictly non-uniform
     initialization** (`nonUniformBalancedInit`: `cosSim(t = 0) < 1` strictly before training,
     rising to `≥ 1 - ε` after `T₁ + T₂`), all-4-sampling sharp `[L_R, U_R]` brackets & minimax
     risk lower bounds, and `π`-invariant `GroupLawTester` Hoeffding localization + `NearTransfer`.
3. **Task 2 Unified End-to-End Predictive Theorem (`task2_predictive_theorem` &
   `task2_predict_for_arch`) on Restricted Tractable Slice `R_solved`:**
   * Unites compositional carry-seam symmetry collapse (`|Stab| = 2 < p - 1`, `|H_{p,q}| = p! q! / 2`),
     exact 2-stage `foldMod` modularity across all 6 neural architectures (`QuadMLP`, `DeepReLUMLP`
     via `Models.Grammar.Arch.seq` + `IsPiecewiseAffine`, `OneLayerAttention`, `DepthLTransformer`,
     `SelectiveSSM`, `LTISSM`), `foldModMatrix` exact `p`-sparsity & factor-`p` parameter savings,
     all-4-optimizer `(π_in, π_out)`-gauge equivariance, Fourier vs. lookup `L₂²` separation &
     NTK/additive failure, frozen-backbone linear-head spectral GD, decoupled 2-stage
     oracle-supervised emergence (`internal_twoStage_folded_rep_emergence_task2` from non-uniform
     Stage-1 init with post-hoc composition bound), all-4-sampling sharp brackets (using the
     genuinely non-vacuous sub-table `folded_withoutReplacement_pac_bound` for WoR) & minimax risk,
     and `FoldedModTester` vs. `GroupLawTester` separation + white-box/untestable Bridge boundaries.
4. **Concrete Joint Non-Vacuity & Typed Open Frontier Declarations (ZERO `sorry`):**
   * `task1_and_task2_nonvacuous_witness`: instantiates BOTH unified predictive theorems across all
     three tractable architectures on concrete prime pair `(p = 17, q = 3)`.
   * `task1_and_task2_nonvacuous_p67_witness` (+ `task1_p67_wor_nonvacuous`,
     `task2_p67_wor_pac_nonvacuous`): instantiates BOTH unified predictive theorems on
     `(p = 67, q = 3, δ = 1/10)` AND explicitly verifies sub-table non-vacuity of Task 1's
     `distance_stratified_recovery_bound` (`8 * 67 * log(4 * 67 * 10) ≤ 4300 < 67²`) and Task 2's
     `folded_withoutReplacement_pac_bound` (`10 * log((67! * 3! / 2) * 10) ≤ 3500 < 67²`).
   * Three genuine formally typed, mathematically sound `Prop` open frontier conjectures (smooth
     deep SiLU MLP with kernel-proved unique full-parameter `HasDerivAt` gradients across ALL
     layers, explicitly non-empty integer generalization & sub-threshold windows, and aligned
     `Nat.Prime p ∧ 5 ≤ p` guard), ready for registration in `CertifyGraph.lean` as `status = "open"`:
     - `OpenFrontier_Task1_DeepNonlinearAdamWGrokking`
     - `OpenFrontier_Task2_DeepNonlinearCompositionalGrokking`
     - `OpenFrontier_Task1_SharpConstGroupLawLocalToGlobal`
-/

noncomputable section

open MeasureTheory ProbabilityTheory Finset StatLean.StatisticalLearning
open scoped Classical ENNReal

namespace OpenTheory.Specs.Generative.ModArithMaster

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
open OpenTheory.Generative.EmpiricalRidgeAndSpectralGD
open OpenTheory.Generative.ModArithDynamics
open OpenTheory.Generative.ModArithWitnesses
open OpenTheory.Bridge
open OpenTheory.Bridge.Generative
open OpenTheory.Bridge.Generative.GroupLawTester
open OpenTheory.Bridge.Generative.FoldedModTester
open OpenTheory.Probability

/-! ## Section 1: Plug-In Assumption Selectors & Exact Cost / Sample-Complexity Evaluators -/

/-- Tractable neural architecture slice `R_solved` admitting exact closed-form spectral dynamics,
Fourier feature alignment, and capacity lower bounds across both modular arithmetic tasks. -/
inductive TractableArch
  | quadMLP
  | oneLayerAttention
  | selectiveSSM
  deriving DecidableEq, Repr

/-- Full neural architecture family covered by exact expressivity and `CostVector` theorems. -/
inductive FullArch
  | quadMLP
  | deepReLUMLP (depth width : ℕ)
  | oneLayerAttention
  | depthLTransformer (depth width : ℕ)
  | selectiveSSM
  | ltiSSM
  deriving DecidableEq, Repr

/-- Embedding of the tractable architecture slice into the full architecture catalog. -/
def TractableArch.toFull : TractableArch → FullArch
  | .quadMLP => .quadMLP
  | .oneLayerAttention => .oneLayerAttention
  | .selectiveSSM => .selectiveSSM

/-- Guarded sampling regime selector across all four formal sampling models. -/
inductive SamplingChoice
  | withoutReplacement
  | iid
  | contaminated (ε : ℝ)
  | selectionBiased (c : ℝ)

/-- First-order optimizer selector across all four gauge-equivariant optimizers. -/
inductive OptimizerChoice
  | sgd
  | momentum
  | adam
  | adamW
  deriving DecidableEq, Repr

/-- Exact parameter count predicted by the constructive Fourier architecture on Task 1 (`ZMod p`). -/
def task1PredictedParams (arch : TractableArch) (p : ℕ) : ℕ :=
  match arch with
  | .quadMLP => 12 * p * p
  | .oneLayerAttention => 28 * p * p + 4 * p
  | .selectiveSSM => 6 * p * p + 2 * p

/-- Exact parameter count predicted for Task 2 (`ZMod p → ZMod q`) via the shared backbone plus
the `p * q` Stage-2 folding head. -/
def task2PredictedParams (arch : TractableArch) (p q : ℕ) : ℕ :=
  task1PredictedParams arch p + p * q

/-- Exact forward FLOP count predicted by the constructive Fourier architecture on Task 1. -/
def task1PredictedFlops (arch : TractableArch) (p : ℕ) : ℕ :=
  match arch with
  | .quadMLP => 8 * p * (p + 1)
  | .oneLayerAttention => 60 * p * p + 40 * p
  | .selectiveSSM => 4 * p * p + 16 * p

/-- Exact forward FLOP count predicted for Task 2 via the shared backbone plus `p` sparse folding
FLOPs. -/
def task2PredictedFlops (arch : TractableArch) (p : ℕ) : ℕ :=
  task1PredictedFlops arch p + p

/-- Exact forward depth/latency predicted for each tractable architecture on Task 1. -/
def task1PredictedLatency (arch : TractableArch) : ℕ :=
  match arch with
  | .quadMLP => 2
  | .oneLayerAttention => 2
  | .selectiveSSM => 3

/-- Exact `CostVector` of the constructive Fourier architecture on Task 1. -/
def task1PredictedCost (arch : TractableArch) (p : ℕ) : CostVector :=
  match arch with
  | .quadMLP => quadMLPCost p (4 * p)
  | .oneLayerAttention => oneLayerAttnCost p (2 * p) (2 * p) 2 1
  | .selectiveSSM => selectiveSSMCost p (2 * p)

/-- Exact `CostVector` of the 2-stage composed architecture on Task 2. -/
def task2PredictedCost (arch : TractableArch) (p q : ℕ) : CostVector :=
  task1PredictedCost arch p + foldModHeadCost p q

/-- Plug-in sample-complexity upper threshold sufficient for `(1 - δ)` exact recovery on Task 1
across all four guarded sampling regimes. -/
def task1RequiredSamples (sampling : SamplingChoice) (p : ℕ) (δ : ℝ) : ℝ :=
  match sampling with
  | .withoutReplacement => 8 * (p : ℝ) * Real.log (4 * (p : ℝ) / δ)
  | .iid => 8 * (p : ℝ) * Real.log (4 * (p : ℝ) / δ)
  | .contaminated _ => 48 * (p : ℝ) * Real.log (6 * (p : ℝ) / δ)
  | .selectionBiased c => (8 * (p : ℝ) / c) * Real.log (4 * (p : ℝ) / δ)

/-- Plug-in sample-complexity upper threshold on Task 2 across all four guarded sampling regimes:
* for `.withoutReplacement`, `(1 / Δ) * log(((p! * q!) / 2) / δ)` is the non-vacuous sub-table
  `(Δ, δ)`-PAC sample threshold for tolerance `Δ ∈ (0, 1]` (`n ≤ p²`);
* for `.iid`, `.contaminated`, and `.selectionBiased`, sufficient for `(1 - δ)` recovery at
  separation `Δ > 0`. -/
def task2RequiredSamples (sampling : SamplingChoice) (p q : ℕ) (Δ δ : ℝ) : ℝ :=
  match sampling with
  | .withoutReplacement =>
      (1 / Δ) * Real.log ((((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ) / δ)
  | .iid =>
      (1 / Δ) * Real.log ((((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ) / δ)
  | .contaminated _ =>
      (18 / Δ) * Real.log (2 * (((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ) / δ)
  | .selectionBiased c =>
      (1 / (c * Δ)) * Real.log ((((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ) / δ)

/-- Architecture-dispatched internal `2 * p`-dimensional Fourier feature map for `R_solved`. -/
def tractableArchFeatures (arch : TractableArch) {p : ℕ} [NeZero p]
    (π : Equiv.Perm (ZMod p)) : ZMod p × ZMod p → Fin (2 * p) → ℝ :=
  match arch with
  | .quadMLP => quadFourierFeatures π
  | .oneLayerAttention => attnHidden (fourierOneLayerAttn π)
  | .selectiveSSM => selectiveSSMState (fourierSelectiveSSM π)

/-- Architecture-dispatched exact Task-1 logit predictor on `ZMod p × ZMod p → ZMod p → ℝ`. -/
def tractableArchTask1Logits (arch : TractableArch) {p : ℕ} [NeZero p]
    (π : Equiv.Perm (ZMod p)) : ZMod p × ZMod p → ZMod p → ℝ :=
  match arch with
  | .quadMLP => quadLogits (fourierQuadMLP π)
  | .oneLayerAttention => attnLogits (fourierOneLayerAttn π)
  | .selectiveSSM => selectiveSSMLogits (fourierSelectiveSSM π)

/-- Architecture-dispatched exact Task-2 composed logit predictor (`foldModHead` over Stage 1). -/
def tractableArchTask2Logits (arch : TractableArch) {p q : ℕ} [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (x : ZMod p × ZMod p) (y : ZMod q) : ℝ :=
  foldModHead p q π_in π_out (tractableArchTask1Logits arch π_in x) y

/-- Exact alignment between `task1PredictedCost` and the scalar evaluators
`task1PredictedParams`, `task1PredictedFlops`, and `task1PredictedLatency`. -/
theorem task1PredictedCost_exact (arch : TractableArch) (p : ℕ) :
    (task1PredictedCost arch p).params = (task1PredictedParams arch p : ℝ≥0∞) ∧
    (task1PredictedCost arch p).flops = (task1PredictedFlops arch p : ℝ≥0∞) ∧
    (task1PredictedCost arch p).latency = (task1PredictedLatency arch : ℝ≥0∞) := by
  cases arch
  · refine ⟨?_, ?_, rfl⟩
    · unfold task1PredictedCost task1PredictedParams quadMLPCost
      dsimp only
      congr 1
      ring
    · unfold task1PredictedCost task1PredictedFlops quadMLPCost
      dsimp only
      congr 1
      ring
  · refine ⟨?_, ?_, rfl⟩
    · unfold task1PredictedCost task1PredictedParams oneLayerAttnCost
      dsimp only
      congr 1
      ring
    · unfold task1PredictedCost task1PredictedFlops oneLayerAttnCost
      dsimp only
      congr 1
      ring
  · refine ⟨?_, ?_, rfl⟩
    · unfold task1PredictedCost task1PredictedParams selectiveSSMCost
      dsimp only
      congr 1
      ring
    · unfold task1PredictedCost task1PredictedFlops selectiveSSMCost
      dsimp only
      congr 1
      ring

/-- Exact alignment between `task2PredictedCost` and `task2PredictedParams` / `task2PredictedFlops`. -/
theorem task2PredictedCost_exact (arch : TractableArch) (p q : ℕ) :
    (task2PredictedCost arch p q).params = (task2PredictedParams arch p q : ℝ≥0∞) ∧
    (task2PredictedCost arch p q).flops = (task2PredictedFlops arch p : ℝ≥0∞) ∧
    (task2PredictedCost arch p q).latency = ((task1PredictedLatency arch + 1 : ℕ) : ℝ≥0∞) := by
  have h1 := task1PredictedCost_exact arch p
  refine ⟨?_, ?_, ?_⟩
  · change (task1PredictedCost arch p).params + (foldModHeadCost p q).params = _
    rw [h1.1]
    unfold task2PredictedParams foldModHeadCost
    dsimp only
    rw [Nat.cast_add]
  · change (task1PredictedCost arch p).flops + (foldModHeadCost p q).flops = _
    rw [h1.2.1]
    unfold task2PredictedFlops foldModHeadCost
    dsimp only
    rw [Nat.cast_add]
  · change (task1PredictedCost arch p).latency + (foldModHeadCost p q).latency = _
    rw [h1.2.2]
    unfold foldModHeadCost
    dsimp only
    rw [Nat.cast_add]

/-- Strict cross-architecture parameter ordering across `R_solved` for every `p ≥ 1`:
`SelectiveSSM (6 p² + 2 p) < QuadMLP (12 p²) < OneLayerAttention (28 p² + 4 p)` on both Task 1
and Task 2. -/
theorem tractableArch_param_ordering {p qMod : ℕ} (hp : 1 ≤ p) :
    task1PredictedParams .selectiveSSM p < task1PredictedParams .quadMLP p ∧
    task1PredictedParams .quadMLP p < task1PredictedParams .oneLayerAttention p ∧
    task2PredictedParams .selectiveSSM p qMod < task2PredictedParams .quadMLP p qMod ∧
    task2PredictedParams .quadMLP p qMod < task2PredictedParams .oneLayerAttention p qMod ∧
    (task1PredictedCost .selectiveSSM p).params < (task1PredictedCost .quadMLP p).params ∧
    (task1PredictedCost .quadMLP p).params < (task1PredictedCost .oneLayerAttention p).params := by
  have h1 : task1PredictedParams .selectiveSSM p < task1PredictedParams .quadMLP p := by
    unfold task1PredictedParams; nlinarith
  have h2 : task1PredictedParams .quadMLP p < task1PredictedParams .oneLayerAttention p := by
    unfold task1PredictedParams; nlinarith
  have h3 : task2PredictedParams .selectiveSSM p qMod < task2PredictedParams .quadMLP p qMod := by
    unfold task2PredictedParams; omega
  have h4 : task2PredictedParams .quadMLP p qMod < task2PredictedParams .oneLayerAttention p qMod := by
    unfold task2PredictedParams; omega
  refine ⟨h1, h2, h3, h4, ?_, ?_⟩
  · rw [(task1PredictedCost_exact .selectiveSSM p).1, (task1PredictedCost_exact .quadMLP p).1]
    exact Nat.cast_lt.mpr h1
  · rw [(task1PredictedCost_exact .quadMLP p).1, (task1PredictedCost_exact .oneLayerAttention p).1]
    exact Nat.cast_lt.mpr h2

/-- Every tractable architecture in `R_solved` computes the exact same internal `2 * p`-dimensional
discrete Fourier character feature map `fourierFeatureMap π`. -/
theorem tractableArchFeatures_eq_fourierFeatureMap (arch : TractableArch) {p : ℕ} [NeZero p]
    (π : Equiv.Perm (ZMod p)) :
    tractableArchFeatures arch π = fourierFeatureMap π := by
  cases arch
  · exact quadFourierFeatures_eq_fourierFeatureMap π
  · exact attnHidden_eq_fourierFeatureMap π
  · exact selectiveSSMState_eq_fourierFeatureMap π

/-! ## Section 2: Task 1 Unified End-to-End Predictive Structure & Theorems -/

/-- Architecture-specific capacity lower bound predicate for each `arch : TractableArch`:
any exact scaled indicator model in that architecture family must have width / model dimension /
head-value dimension / recurrent state dimension at least `p`. -/
def Task1ArchCapacityLowerBound (arch : TractableArch) (p : ℕ) [NeZero p]
    (π : Equiv.Perm (ZMod p)) : Prop :=
  match arch with
  | .quadMLP =>
      ∀ {m : ℕ} (θ : QuadMLP p m) (α : ℝ), α ≠ 0 →
        (∀ a b c : ZMod p, quadLogits θ (a, b) c = if c = relabelTarget π (a, b) then α else 0) →
        p ≤ m
  | .oneLayerAttention =>
      ∀ {d H d_k d_v : ℕ} (θ : OneLayerAttention p d H d_k d_v) (α : ℝ), α ≠ 0 →
        (∀ a b c : ZMod p, attnLogits θ (a, b) c = if c = relabelTarget π (a, b) then α else 0) →
        p ≤ d ∧ p ≤ H * d_v
  | .selectiveSSM =>
      ∀ {d_s : ℕ} (θ : SelectiveSSM p d_s) (α : ℝ), α ≠ 0 →
        (∀ a b c : ZMod p,
          selectiveSSMLogits θ (a, b) c = if c = relabelTarget π (a, b) then α else 0) →
        p ≤ d_s

/-- Pillar 1 of Task 1: Orbit–Stabilizer cardinality, non-identifiability of raw `π`, fixed-design
`(p - 1)`-entry generator-row identifiability, and distributional task identifiability. -/
structure Task1Identifiability (p : ℕ) [NeZero p] (π : Equiv.Perm (ZMod p)) : Prop where
  orbit_stabilizer_card : Nat.card (hypothesisClass p) = p.factorial / Nat.totient p
  prime_card : Nat.card (hypothesisClass p) = p * (p - 2).factorial
  perm_not_identifiable :
    ∃ π₁ π₂ : Equiv.Perm (ZMod p),
      π₁ ≠ π₂ ∧ relabelTarget π₁ = relabelTarget π₂ ∧ relabelTask π₁ = relabelTask π₂
  row_identifies_prime :
    ∀ (π₂ : Equiv.Perm (ZMod p)) (a : ZMod p), a ≠ π 0 →
      (∀ b : ZMod p, b ≠ π 0 → relabelTarget π (a, b) = relabelTarget π₂ (a, b)) →
      relabelTarget π = relabelTarget π₂
  distributional_identifiable :
    ∀ {n : ℕ}, 1 ≤ n → n ≤ p * p →
      IdentifiableUpTo
        (region p (ZMod p) (ZMod p × ZMod p → ZMod p) (ZMod p × ZMod p → ZMod p) n)
        (fun s => s.task) Eq

/-- Pillar 2 of Task 1: exact zero-error representation, exact `CostVector` (`params`, `flops`,
`latency`), internal Fourier alignment, and universal + architecture-specific capacity lower bounds. -/
structure Task1ArchProfile (arch : TractableArch) (p : ℕ) [NeZero p]
    (π : Equiv.Perm (ZMod p)) : Prop where
  exact_logits :
    ∀ a b c : ZMod p,
      tractableArchTask1Logits arch π (a, b) c =
        if c = relabelTarget π (a, b) then (p : ℝ) else 0
  exact_argmax :
    ∀ a b c : ZMod p, c ≠ relabelTarget π (a, b) →
      tractableArchTask1Logits arch π (a, b) c <
        tractableArchTask1Logits arch π (a, b) (relabelTarget π (a, b))
  cost_params : (task1PredictedCost arch p).params = (task1PredictedParams arch p : ℝ≥0∞)
  cost_flops : (task1PredictedCost arch p).flops = (task1PredictedFlops arch p : ℝ≥0∞)
  cost_latency : (task1PredictedCost arch p).latency = (task1PredictedLatency arch : ℝ≥0∞)
  internal_fourier_features : tractableArchFeatures arch π = fourierFeatureMap π
  universal_readout_lower_bound :
    ∀ {m : ℕ} (U : ZMod p → Fin m → ℝ) (h : ZMod p × ZMod p → Fin m → ℝ) (α : ℝ), α ≠ 0 →
      (∀ a b c : ZMod p,
        (∑ j : Fin m, U c j * h (a, b) j) = if c = relabelTarget π (a, b) then α else 0) →
      p ≤ m
  arch_capacity_lower_bound : Task1ArchCapacityLowerBound arch p π

/-- Pillar 3 of Task 1: all-4-optimizer `π`-gauge equivariance, strict `L₂²` Fourier implicit bias
superiority over lookup memorization across all scales, and exact Pythagorean NTK/additive failure. -/
structure Task1ImplicitBiasAndEquivariance (p : ℕ) [NeZero p]
    (π : Equiv.Perm (ZMod p)) : Prop where
  all_four_optimizers_equivariant :
    ∀ {m n : ℕ} (η β wd β₁ β₂ ε_a : ℝ) (σ σ' : ℝ → ℝ)
      {dℓ : (ZMod p → ℝ) → ZMod p → ZMod p → ℝ}, PermEquivariantLossGrad dℓ →
      ∀ (S : Fin n → (ZMod p × ZMod p) × ZMod p)
        (θ₀ : OneHotMLP p m) (mst₀ : MomentumMLPState p m)
        (ast₀ : RelabelledModAddNeural.AdamWState p m) (t : ℕ),
        gdTrajectory η wd σ σ' dℓ (relabelDataset π S) (gaugeAct π θ₀) t =
          gaugeAct π (gdTrajectory η wd σ σ' dℓ S θ₀ t) ∧
        momentumMLPTrajectory η β wd σ σ' dℓ (relabelDataset π S) (gaugeActMomentum π mst₀) t =
          gaugeActMomentum π (momentumMLPTrajectory η β wd σ σ' dℓ S mst₀ t) ∧
        adamMLPTrajectory η β₁ β₂ ε_a σ σ' dℓ (relabelDataset π S) (gaugeActAdamW π ast₀) t =
          gaugeActAdamW π (adamMLPTrajectory η β₁ β₂ ε_a σ σ' dℓ S ast₀ t) ∧
        adamWTrajectory η wd β₁ β₂ ε_a σ σ' dℓ (relabelDataset π S) (gaugeActAdamW π ast₀) t =
          gaugeActAdamW π (adamWTrajectory η wd β₁ β₂ ε_a σ σ' dℓ S ast₀ t)
  fourier_beats_lookup_l2 :
    quadL2NormSq (fourierQuadMLP π) < l2NormSq (lookupMemorizationMLP π) ∧
    quadL2NormSq (fourierQuadMLP π) < quadL2NormSq (lookupQuadMLP π (p : ℝ) 1)
  fourier_beats_lookup_all_scales :
    ∀ s : ℝ, s ≠ 0 →
      quadL2NormSq (unitMarginFourierQuadMLP π) < quadL2NormSq (lookupQuadMLP π 1 s)
  ntk_additive_mse_failure :
    ∀ u v : ZMod p → ZMod p → ℝ,
      ((p : ℝ) - 1) / (p : ℝ) ≤
        (1 / ((p : ℝ) ^ 2)) *
          ∑ a : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p,
            (u c a + v c b - oneHot (relabelTarget π (a, b)) c) ^ 2
  ntk_additive_misclass_failure :
    ∀ u v : ZMod p → ZMod p → ℝ,
      p - 1 ≤ (Finset.univ.filter fun x : ZMod p × ZMod p =>
        ¬ ∀ c : ZMod p, c ≠ relabelTarget π x →
          u c x.1 + v c x.2 < u (relabelTarget π x) x.1 + v (relabelTarget π x) x.2).card
  fourier_orthogonal_to_additive :
    ∀ (k : Fin p), k.val ≠ 0 → ∀ u v : ZMod p → ℝ,
      (∑ a : ZMod p, ∑ b : ZMod p,
        (u a + v b) * Real.cos (fourierAngle π k a + fourierAngle π k b)) = 0 ∧
      (∑ a : ZMod p, ∑ b : ZMod p,
        (u a + v b) * Real.sin (fourierAngle π k a + fourierAngle π k b)) = 0

/-- Pillar 4 of Task 1 (explicit restricted tractable slice `R_solved`):
* `spectral_gd_convergence` & `momentum_contraction`: linear readout head trained under
  full-population (`p²`-input) weight-decayed squared loss on the **frozen `π`-aligned Fourier
  feature backbone** of `arch` (`OneLayerAttention` uses bilinear unnormalized attention).
* `adamW_vs_adam_spurious_separation`: decoupled weight decay vs. zero-wd Adam on zero-gradient
  spurious modes.
* `initial_fourier_misalignment`, `saddle_plateau_delay`, & `fourier_rep_emergence`: `p` decoupled
  2-layer Fourier-mode amplitudes `(a_k, b_k)` trained under full-population cubic GD from
  **strictly non-uniform balanced initialization** `nonUniformBalancedInit p a_lo a_hi`
  (`0 < a_lo < a_hi`, `a_hi² < 1/2`), proving BOTH `cosSim(t = 0) < 1` strictly before training
  AND `cosSim(t ≥ T₁ + T₂) ≥ 1 - ε` with exact zero 0-1 classification error on all `p²` inputs. -/
structure Task1DynamicsAndEmergence (arch : TractableArch) (p : ℕ) [NeZero p]
    (π : Equiv.Perm (ZMod p)) (η wd a_lo a_hi ε : ℝ) : Prop where
  spectral_gd_convergence :
    ∀ t : ℕ,
      Real.log ((∑ c : ZMod p, ∑ j : Fin (2 * p),
          ((0 : ℝ) - (1 / (1 + wd)) * fourierTask1Readout π c j) ^ 2) / ε) /
        (2 * η * (1 + wd)) ≤ (t : ℝ) →
      Real.log 2 / (η * (1 + wd)) < (t : ℝ) →
      (∑ c : ZMod p, ∑ j : Fin (2 * p),
        (spectralGDTrajectory (tractableArchFeatures arch π)
          (fun x c => if c = relabelTarget π x then 1 else 0) η wd (fun _ _ => 0) t c j -
          (1 / (1 + wd)) * fourierTask1Readout π c j) ^ 2) ≤ ε ∧
      (∀ x : ZMod p × ZMod p, ∀ c : ZMod p, c ≠ relabelTarget π x →
        spectralPred (tractableArchFeatures arch π)
          (spectralGDTrajectory (tractableArchFeatures arch π)
            (fun x c => if c = relabelTarget π x then 1 else 0) η wd (fun _ _ => 0) t) x c <
        spectralPred (tractableArchFeatures arch π)
          (spectralGDTrajectory (tractableArchFeatures arch π)
            (fun x c => if c = relabelTarget π x then 1 else 0) η wd (fun _ _ => 0) t) x
          (relabelTarget π x))
  momentum_contraction :
    ∀ β : ℝ, 0 ≤ β → β < 1 → η * (1 + wd) < (1 - β) ^ 2 / 4 →
      ∃ C : ZMod p → Fin (2 * p) → ℝ, (∀ c j, 0 ≤ C c j) ∧
        ∀ (t : ℕ) (c : ZMod p) (j : Fin (2 * p)),
          |(spectralMomentumTrajectory (tractableArchFeatures arch π)
            (fun x c => if c = relabelTarget π x then 1 else 0)
            η β wd (fun _ _ => 0) (fun _ _ => 0) t).1 c j -
            (1 / (1 + wd)) * fourierTask1Readout π c j| ≤
          C c j * (1 - η * (1 + wd) / 2) ^ t
  adamW_vs_adam_spurious_separation :
    ∀ (β₁ β₂ ε_a : ℝ) (grad : ℕ → (Fin (2 * p) → ℝ) → (Fin (2 * p) → ℝ))
      (st₀ : VecAdamState (Fin (2 * p))) (j : Fin (2 * p)),
      (∀ t w, grad t w j = 0) → st₀.m1 j = 0 → st₀.v2 j = 0 →
      (∀ t : ℕ,
        (vecAdamWTrajectory η wd β₁ β₂ ε_a grad st₀ t).params j =
          (1 - η * wd) ^ t * st₀.params j ∧
        (vecAdamTrajectory η β₁ β₂ ε_a grad st₀ t).params j = st₀.params j) ∧
      (∀ (δ_s : ℝ) (t : ℕ), 0 < δ_s →
        Real.log (|st₀.params j| / δ_s) / (η * wd) ≤ (t : ℝ) →
        |(vecAdamWTrajectory η wd β₁ β₂ ε_a grad st₀ t).params j| ≤ δ_s)
  initial_fourier_misalignment :
    ∀ x : ZMod p × ZMod p,
      ((∑ i : Fin (2 * p),
          (balancedFourierHidden π (nonUniformBalancedInit p a_lo a_hi) x i) ^ 2) *
        (∑ i : Fin (2 * p), (fourierFeatureMap π x i) ^ 2) -
        (∑ i : Fin (2 * p),
          balancedFourierHidden π (nonUniformBalancedInit p a_lo a_hi) x i *
            fourierFeatureMap π x i) ^ 2 =
        ((p : ℝ) - 1) * (a_hi - a_lo) ^ 2) ∧
      ((∑ i : Fin (2 * p),
          balancedFourierHidden π (nonUniformBalancedInit p a_lo a_hi) x i *
            fourierFeatureMap π x i) /
        (Real.sqrt (∑ i : Fin (2 * p),
            (balancedFourierHidden π (nonUniformBalancedInit p a_lo a_hi) x i) ^ 2) *
          Real.sqrt (∑ i : Fin (2 * p), (fourierFeatureMap π x i) ^ 2)) <
        1 - ((p : ℝ) - 1) * (a_hi - a_lo) ^ 2 / (2 * ((p : ℝ) * a_hi) ^ 2)) ∧
      ((∑ i : Fin (2 * p),
          balancedFourierHidden π (nonUniformBalancedInit p a_lo a_hi) x i *
            fourierFeatureMap π x i) /
        (Real.sqrt (∑ i : Fin (2 * p),
            (balancedFourierHidden π (nonUniformBalancedInit p a_lo a_hi) x i) ^ 2) *
          Real.sqrt (∑ i : Fin (2 * p), (fourierFeatureMap π x i) ^ 2)) < 1)
  saddle_plateau_delay :
    ∀ t : ℕ, (t : ℝ) < Real.log (Real.sqrt (1 / 2) / a_hi) / η →
      ∀ k : Fin p,
        ((twoLayerFactorGDTrajectory η (fun _ => (1 : ℝ))
          (nonUniformBalancedInit p a_lo a_hi) t).a k) ^ 2 < 1 / 2
  fourier_rep_emergence :
    ∀ t : ℕ,
      Nat.ceil (Real.log (Real.sqrt (1 / 2) / a_lo) / Real.log (1 + η / 2)) + 1 +
        Nat.ceil (Real.log (1 / (2 * ε)) / η) ≤ t →
      (∀ x : ZMod p × ZMod p,
        ∑ i : Fin (2 * p),
          (balancedFourierHidden π
            (twoLayerFactorGDTrajectory η (fun _ => (1 : ℝ))
              (nonUniformBalancedInit p a_lo a_hi) t) x i -
            fourierFeatureMap π x i) ^ 2 ≤ (p : ℝ) * ε ^ 2) ∧
      (∀ x : ZMod p × ZMod p,
        1 - ε ≤
          (∑ i : Fin (2 * p),
            balancedFourierHidden π
              (twoLayerFactorGDTrajectory η (fun _ => (1 : ℝ))
                (nonUniformBalancedInit p a_lo a_hi) t) x i *
              fourierFeatureMap π x i) /
          (Real.sqrt (∑ i : Fin (2 * p),
              (balancedFourierHidden π
                (twoLayerFactorGDTrajectory η (fun _ => (1 : ℝ))
                  (nonUniformBalancedInit p a_lo a_hi) t)
                x i) ^ 2) *
            Real.sqrt (∑ i : Fin (2 * p), (fourierFeatureMap π x i) ^ 2))) ∧
      (∀ x : ZMod p × ZMod p, ∀ c : ZMod p, c ≠ relabelTarget π x →
        balancedFourierLogits π
          (twoLayerFactorGDTrajectory η (fun _ => (1 : ℝ))
            (nonUniformBalancedInit p a_lo a_hi) t) x c <
        balancedFourierLogits π
          (twoLayerFactorGDTrajectory η (fun _ => (1 : ℝ))
            (nonUniformBalancedInit p a_lo a_hi) t) x
          (relabelTarget π x))

/-- Pillar 5 of Task 1: complete all-4-sampling sharp `[L_R, U_R]` brackets and algorithm-independent
minimax risk lower bounds across `WithoutReplacement`, `IID`, `Contaminated`, and `SelectionBiased`. -/
structure Task1SamplingBrackets (p : ℕ) [NeZero p]
    (π : Equiv.Perm (ZMod p)) (δ : ℝ) : Prop where
  wor_recovery_upper :
    ∀ {n : ℕ}, n ≤ p * p →
      ∀ {S : Measure (Fin n → (ZMod p × ZMod p) × ZMod p)},
        Sampling.WithoutReplacement (relabelTask π) S →
        task1RequiredSamples .withoutReplacement p δ ≤ (n : ℝ) →
        S {d | ∃ f ∈ hypothesisClass p, f ≠ relabelTarget π ∧ ∀ i, f (d i).1 = (d i).2} ≤
          ENNReal.ofReal δ
  wor_minimax_lower :
    ∀ {n : ℕ}, (n : ℝ) ≤ (p : ℝ) / 24 * Real.log ((p - 1 : ℕ) : ℝ) →
      ∀ (S : Equiv.Perm (ZMod p) → Measure (Fin n → (ZMod p × ZMod p) × ZMod p)),
        (∀ σ : Equiv.Perm (ZMod p), Sampling.WithoutReplacement (relabelTask σ) (S σ)) →
        ∀ A : (Fin n → (ZMod p × ZMod p) × ZMod p) → (ZMod p × ZMod p → ZMod p),
          ENNReal.ofReal (1 / 4) ≤
            ⨆ σ : Equiv.Perm (ZMod p), S σ {d | A d ≠ relabelTarget σ} ∧
          ENNReal.ofReal (((p - 4 : ℕ) : ℝ) / (2 * ((p : ℝ) * (p : ℝ)))) ≤
            ⨆ σ : Equiv.Perm (ZMod p),
              ∫⁻ d, ENNReal.ofReal (disagreeFrac (A d) (relabelTarget σ)) ∂(S σ)
  iid_recovery_upper :
    ∀ {n : ℕ}, task1RequiredSamples .iid p δ ≤ (n : ℝ) →
      iidDatasetLaw p π n
        {d | ∃ f ∈ hypothesisClass p, f ≠ relabelTarget π ∧ ∀ i, f (d i).1 = (d i).2} ≤
        ENNReal.ofReal δ
  wor_strictly_dominates_iid :
    ∀ {n : ℕ}, 2 ≤ n → n ≤ p * p →
      ∀ {S : Measure (Fin n → (ZMod p × ZMod p) × ZMod p)},
        Sampling.WithoutReplacement (relabelTask π) S →
        ∀ f : ZMod p × ZMod p → ZMod p,
          1 ≤ disagreeCount f (relabelTarget π) → disagreeCount f (relabelTarget π) < p * p →
          S {d | ∀ i, f (d i).1 = (d i).2} < iidDatasetLaw p π n {d | ∀ i, f (d i).1 = (d i).2}
  iid_minimax_lower :
    ∀ {n : ℕ}, (n : ℝ) ≤ (p : ℝ) / 12 * Real.log ((p - 1 : ℕ) : ℝ) →
      ∀ A : (Fin n → (ZMod p × ZMod p) × ZMod p) → (ZMod p × ZMod p → ZMod p),
        ENNReal.ofReal (1 / 4) ≤
          ⨆ σ : Equiv.Perm (ZMod p), iidDatasetLaw p σ n {d | A d ≠ relabelTarget σ} ∧
        ENNReal.ofReal (((p - 4 : ℕ) : ℝ) / (2 * ((p : ℝ) * (p : ℝ)))) ≤
          ⨆ σ : Equiv.Perm (ZMod p),
            ∫⁻ d, ENNReal.ofReal (disagreeFrac (A d) (relabelTarget σ)) ∂iidDatasetLaw p σ n
  contaminated_robust_upper :
    ∀ {n : ℕ} {Q : Measure ((ZMod p × ZMod p) × ZMod p)} {ε_c : ℝ≥0∞}
      {S : Measure (Fin n → (ZMod p × ZMod p) × ZMod p)},
      GuardedContaminated (iidExampleLaw p π) Q ε_c S →
      ε_c ≤ ENNReal.ofReal (1 / (36 * (p : ℝ))) →
      task1RequiredSamples (.contaminated ε_c.toReal) p δ ≤ (n : ℝ) →
      S {d | ∃ f ∈ hypothesisClass p, f ≠ relabelTarget π ∧
          empErrRate d f ≤ empErrRate d (relabelTarget π)} ≤ ENNReal.ofReal δ
  contaminated_breakdown_lower :
    ∀ (n : ℕ) {ε_c : ℝ≥0∞}, ENNReal.ofReal (6 / (p : ℝ)) ≤ ε_c → ε_c ≤ 1 →
      ∃ (Q₁ Q₂ : Measure ((ZMod p × ZMod p) × ZMod p))
        (S₁ S₂ : Measure (Fin n → (ZMod p × ZMod p) × ZMod p)),
        GuardedContaminated (iidExampleLaw p π) Q₁ ε_c S₁ ∧
        GuardedContaminated (iidExampleLaw p (π * Equiv.swap 1 2)) Q₂ ε_c S₂ ∧
        Probability.tvDist S₁ S₂ = 0 ∧
        (∀ A : (Fin n → (ZMod p × ZMod p) × ZMod p) → (ZMod p × ZMod p → ZMod p),
          ENNReal.ofReal (1 / 2) ≤
            max (S₁ {d | A d ≠ relabelTarget π})
                (S₂ {d | A d ≠ relabelTarget (π * Equiv.swap 1 2)})) ∧
        (∀ A : (Fin n → (ZMod p × ZMod p) × ZMod p) → (ZMod p × ZMod p → ZMod p),
          ENNReal.ofReal (((p - 4 : ℕ) : ℝ) / ((p : ℝ) * (p : ℝ))) ≤
            max (∫⁻ d, ENNReal.ofReal (disagreeFrac (A d) (relabelTarget π)) ∂S₁)
                (∫⁻ d, ENNReal.ofReal
                  (disagreeFrac (A d) (relabelTarget (π * Equiv.swap 1 2))) ∂S₂))
  selectionBiased_recovery_upper :
    ∀ {n : ℕ} {sel : (ZMod p × ZMod p) × ZMod p → ℝ≥0∞}
      {S : Measure (Fin n → (ZMod p × ZMod p) × ZMod p)},
      GuardedSelectionBiased (iidExampleLaw p π) sel S →
      ∀ {c : ℝ}, 0 < c → c ≤ 1 →
      (∀ x : ZMod p × ZMod p,
        ENNReal.ofReal c ≤ sel (x, relabelTarget π x) / ∫⁻ z, sel z ∂iidExampleLaw p π) →
      task1RequiredSamples (.selectionBiased c) p δ ≤ (n : ℝ) →
      S {d | ∃ f ∈ hypothesisClass p, f ≠ relabelTarget π ∧ ∀ i, f (d i).1 = (d i).2} ≤
        ENNReal.ofReal δ
  selectionBiased_blindSpot_lower :
    ∀ {n : ℕ} {u v : ZMod p}, u ≠ v →
      ∀ {sel : (ZMod p × ZMod p) × ZMod p → ℝ≥0∞}
        {S₁ S₂ : Measure (Fin n → (ZMod p × ZMod p) × ZMod p)},
      (∀ x ∈ touchSet π u ∪ touchSet π v,
        sel (x, relabelTarget π x) = 0 ∧ sel (x, relabelTarget (Equiv.swap u v * π) x) = 0) →
      GuardedSelectionBiased (iidExampleLaw p π) sel S₁ →
      Sampling.SelectionBiased (iidExampleLaw p (Equiv.swap u v * π)) sel S₂ →
      Probability.tvDist S₁ S₂ = 0 ∧
      ∀ A : (Fin n → (ZMod p × ZMod p) × ZMod p) → (ZMod p × ZMod p → ZMod p),
        ENNReal.ofReal (1 / 2) ≤
          max (S₁ {d | A d ≠ relabelTarget π})
              (S₂ {d | A d ≠ relabelTarget (Equiv.swap u v * π)}) ∧
        ENNReal.ofReal (((p - 4 : ℕ) : ℝ) / ((p : ℝ) * (p : ℝ))) ≤
          max (∫⁻ d, ENNReal.ofReal (disagreeFrac (A d) (relabelTarget π)) ∂S₁)
              (∫⁻ d, ENNReal.ofReal (disagreeFrac (A d) (relabelTarget (Equiv.swap u v * π))) ∂S₂)

/-- Pillar 6 of Task 1: `π`-invariant `GroupLawTester` completeness, Hoeffding localization,
dimension-free constant-`1/2` commutativity `LocalToGlobal`, and fixed-parameter `NearTransfer`. -/
structure Task1BridgeGuarantees (p : ℕ) [NeZero p] (π : Equiv.Perm (ZMod p)) : Prop where
  completeness :
    (∀ q : ZMod p × ZMod p × ZMod p, relabelGroupCheck (relabelTarget π) q) ∧
    rej (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p)))
      relabelGroupCheck (relabelTarget π) = 0 ∧
    (∀ (τ : ℝ), 0 ≤ τ → ∀ m : ℕ,
      sampleLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p))) m
        {qs | ¬ Accepts relabelGroupCheck (relabelTarget π) τ qs} = 0)
  conjugation_invariance :
    ∀ f : ZMod p × ZMod p → ZMod p,
      rej (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p)))
          relabelGroupCheck (conjugateOp π f) =
        rej (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p))) relabelGroupCheck f
  hoeffding_localization :
    ∀ (f : ZMod p × ZMod p → ZMod p) (τ t : ℝ), 0 ≤ t → ∀ m : ℕ,
      sampleLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p))) m
          {qs | Accepts relabelGroupCheck f τ qs ∧
            ((p ^ 3 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (τ + t) <
              distToSet (uniformOn (Set.univ : Set (ZMod p × ZMod p))) f (hypothesisClass p)} ≤
        ENNReal.ofReal (Real.exp (-2 * m * t ^ 2))
  commutativity_localToGlobal_half :
    LocalToGlobal (uniformOn (Set.univ : Set (ZMod p × ZMod p)))
      (uniformOn (Set.univ : Set (ZMod p × ZMod p)))
      commCheck (symmetricClass p) (ENNReal.ofReal (1 / 2))
  near_risk_transfer :
    ∀ {O Θ U : Type} [MeasurableSpace U] {n : ℕ} {θ : Θ} {b B : ℝ}, 0 ≤ B →
      ∀ {ε_n : ℝ≥0∞}, ε_n ≠ ⊤ →
      ∀ {s : Setting (ZMod p × ZMod p) (ZMod p) O Θ U n},
        s ∈ Near ε_n (hypothesisClass p) →
        s ∈ RiskRegular B θ →
        s ∈ RetaskBound (hypothesisClass p) θ b →
        s.risk θ ≤ b + B * ε_n.toReal

/-- Unified end-to-end predictive certificate for Task 1 combining all six pillars on the
restricted tractable slice `R_solved`. Exact scope of the tractable assumptions:
* **Architecture & capacity lower bounds (`architecture`):** `OneLayerAttention` uses bilinear
  (unnormalized) attention; width/dimension lower bounds (`p ≤ m / d / H * d_v / d_s`) apply to
  exact constant-off-target scaled indicator logits.
* **Dynamics & emergence (`dynamics`):** spectral GD / Momentum train the linear readout head under
  full-population (`p²`-input) weight-decayed squared loss on the frozen `π`-aligned Fourier feature
  backbone; 2-layer representation emergence trains `p` decoupled balanced Fourier-mode amplitudes
  under full-population cubic GD from strictly non-uniform initialization `(a_lo, a_hi)` where
  `cosSim(t = 0) < 1` strictly before training and rises to `≥ 1 - ε` after `T₁ + T₂`.
  Unrestricted deep random-init AdamW grokking lies on the Open Frontier
  (`OpenFrontier_Task1_DeepNonlinearAdamWGrokking`). -/
structure Task1PredictiveCert (arch : TractableArch) (p : ℕ) [NeZero p]
    (π : Equiv.Perm (ZMod p)) (δ η wd a_lo a_hi ε : ℝ) : Prop where
  identifiability : Task1Identifiability p π
  architecture : Task1ArchProfile arch p π
  implicitBias : Task1ImplicitBiasAndEquivariance p π
  dynamics : Task1DynamicsAndEmergence arch p π η wd a_lo a_hi ε
  sampling : Task1SamplingBrackets p π δ
  bridge : Task1BridgeGuarantees p π

/-- Pillar 1 theorem for Task 1: Orbit–Stabilizer, non-identifiability of `π`, prime generator-row
identifiability, and distributional task identifiability. -/
theorem task1_identifiability_theorem {p : ℕ} [NeZero p]
    (hp : Nat.Prime p) (hp17 : 17 ≤ p) (π : Equiv.Perm (ZMod p)) :
    Task1Identifiability p π := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  refine ⟨card_hypothesisClass p, card_hypothesisClass_prime p,
    not_identifiable_perm p (by omega), ?_, ?_⟩
  · intro π₂ a ha hrow
    exact row_nonIdentity_identifies_relabelTarget_prime ha hrow
  · intro n hn1 hn2
    exact identifiable_task_region hn1 hn2

/-- Per-architecture Task-1 predictive dispatcher (`task1_predict_for_arch`): for any selected
`arch : TractableArch`, proves simultaneously its exact zero-error logits, exact `CostVector`
(`params`, `flops`, `latency`), internal Fourier alignment, universal & architecture-specific
capacity lower bounds (`p ≤ m / d / H * d_v / d_s`), AND closed-form spectral GD convergence +
exact zero 0-1 classification error on all `p²` inputs. -/
theorem task1_predict_for_arch (arch : TractableArch) {p : ℕ} [NeZero p]
    (π : Equiv.Perm (ZMod p)) {η wd ε : ℝ}
    (hwd : 0 ≤ wd) (hr0 : 0 < η * (1 + wd)) (hr1 : η * (1 + wd) < 1) (hε : 0 < ε) :
    Task1ArchProfile arch p π ∧
    (∀ t : ℕ,
      Real.log ((∑ c : ZMod p, ∑ j : Fin (2 * p),
          ((0 : ℝ) - (1 / (1 + wd)) * fourierTask1Readout π c j) ^ 2) / ε) /
        (2 * η * (1 + wd)) ≤ (t : ℝ) →
      Real.log 2 / (η * (1 + wd)) < (t : ℝ) →
      (∑ c : ZMod p, ∑ j : Fin (2 * p),
        (spectralGDTrajectory (tractableArchFeatures arch π)
          (fun x c => if c = relabelTarget π x then 1 else 0) η wd (fun _ _ => 0) t c j -
          (1 / (1 + wd)) * fourierTask1Readout π c j) ^ 2) ≤ ε ∧
      (∀ x : ZMod p × ZMod p, ∀ c : ZMod p, c ≠ relabelTarget π x →
        spectralPred (tractableArchFeatures arch π)
          (spectralGDTrajectory (tractableArchFeatures arch π)
            (fun x c => if c = relabelTarget π x then 1 else 0) η wd (fun _ _ => 0) t) x c <
        spectralPred (tractableArchFeatures arch π)
          (spectralGDTrajectory (tractableArchFeatures arch π)
            (fun x c => if c = relabelTarget π x then 1 else 0) η wd (fun _ _ => 0) t) x
          (relabelTarget π x))) := by
  have hcost := task1PredictedCost_exact arch p
  have hfeat := tractableArchFeatures_eq_fourierFeatureMap arch π
  constructor
  · cases arch
    · refine ⟨quadMLP_exact_logits π, fun a b c hc => (quadMLP_exact_relabelTarget π a b).2.2 c hc,
        hcost.1, hcost.2.1, hcost.2.2, hfeat,
        fun U h α hα hex => linear_readout_width_lower_bound_oneHot π U h α hα hex, ?_⟩
      intro m θ α hα hex
      exact quadMLP_width_lower_bound π θ α hα hex
    · refine ⟨transformer_exact_logits π,
        fun a b c hc => (transformer_exact_relabelTarget π a b).2.2 c hc,
        hcost.1, hcost.2.1, hcost.2.2, hfeat,
        fun U h α hα hex => linear_readout_width_lower_bound_oneHot π U h α hα hex, ?_⟩
      intro d H d_k d_v θ α hα hex
      exact transformer_dim_lower_bound π θ α 0 hα (by simpa using hα) hex
    · refine ⟨selectiveSSM_exact_logits π,
        fun a b c hc => (selectiveSSM_exact_relabelTarget π a b).2.2 c hc,
        hcost.1, hcost.2.1, hcost.2.2, hfeat,
        fun U h α hα hex => linear_readout_width_lower_bound_oneHot π U h α hα hex, ?_⟩
      intro d_s θ α hα hex
      exact ssm_state_dim_lower_bound π θ α 0 hα (by simpa using hα) hex
  · intro t ht_eps ht_cls
    cases arch
    · have hgd := quadMLP_gd_exact_convergence_task1 π hwd hr0 hr1 hε t ht_eps ht_cls
      exact ⟨hgd.1, hgd.2.2⟩
    · exact transformer_gd_exact_convergence_task1 π hwd hr0 hr1 hε t ht_eps ht_cls
    · exact selectiveSSM_gd_exact_convergence_task1 π hwd hr0 hr1 hε t ht_eps ht_cls

/-- Pillar 3 theorem for Task 1: all-4-optimizer `π`-gauge equivariance, min-`L₂` Fourier implicit
bias vs. lookup memorization across all scales, and exact Pythagorean NTK/additive failure
(`MSE ≥ (p - 1) / p` and `≥ p - 1` misclassified inputs). -/
theorem task1_implicit_bias_theorem {p : ℕ} [NeZero p]
    (hp2 : 2 ≤ p) (π : Equiv.Perm (ZMod p)) :
    Task1ImplicitBiasAndEquivariance p π := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨?_, fourier_l2NormSq_lt_lookup_l2NormSq hp2 π,
    fun s hs => fourier_unitMargin_l2NormSq_lt_lookup_allScales hp2 π s hs, ?_, ?_, ?_⟩
  · intro m n η β wd β₁ β₂ ε_a σ σ' dℓ hdℓ S θ₀ mst₀ ast₀ t
    exact all_four_optimizers_gauge_equivariant η β wd β₁ β₂ ε_a σ σ' hdℓ π S θ₀ mst₀ ast₀ t
  · intro u v
    have hntk := (ntk_additive_cannot_fit_modAdd hp2 π u v).1
    have hlhs : ((p : ℝ) - 1) / (p : ℝ) = (1 / ((p : ℝ) ^ 2)) * ((p : ℝ) * ((p : ℝ) - 1)) := by
      field_simp [hp_pos.ne']
    rw [hlhs]
    exact mul_le_mul_of_nonneg_left hntk (by positivity)
  · intro u v
    exact (ntk_additive_cannot_fit_modAdd hp2 π u v).2
  · intro k hk u v
    exact fourier_cross_char_orthogonal_to_additive π k hk u v

/-- Pillar 4 theorem for Task 1: exact multi-step frozen-backbone spectral head GD convergence for
`arch`, Momentum-SGD contraction, AdamW vs. Adam spurious-mode decay separation, and decoupled
balanced 2-layer saddle-escape plateau delay + genuine cosine-similarity emergence from strictly
non-uniform initialization `nonUniformBalancedInit p a_lo a_hi` (`cosSim(0) < 1` rising to
`≥ 1 - ε`). -/
theorem task1_dynamics_theorem (arch : TractableArch) {p : ℕ} [NeZero p]
    (hp2 : 2 ≤ p) (π : Equiv.Perm (ZMod p)) {η wd a_lo a_hi ε : ℝ}
    (hη0 : 0 < η) (hη_half : η ≤ 1 / 2)
    (hwd0 : 0 < wd) (hηwd : η * (1 + wd) < 1)
    (ha_lo : 0 < a_lo) (ha_lt : a_lo < a_hi) (ha_hi_sq : a_hi ^ 2 < 1 / 2)
    (hε0 : 0 < ε) (hε_half : ε < 1 / 2) :
    Task1DynamicsAndEmergence arch p π η wd a_lo a_hi ε := by
  have hwd_nn : 0 ≤ wd := le_of_lt hwd0
  have hr0 : 0 < η * (1 + wd) := mul_pos hη0 (by linarith)
  have hηwd0 : 0 < η * wd := mul_pos hη0 hwd0
  have hηwd1 : η * wd < 1 := by nlinarith
  have harch := (task1_predict_for_arch arch π hwd_nn hr0 hηwd hε0).2
  have hfeat := tractableArchFeatures_eq_fourierFeatureMap arch π
  have hG : SpectralProjGram (tractableArchFeatures arch π) (fourierSymProj (p := p)) 1 := by
    rw [hfeat]
    exact fourierFeatureMap_isSpectralProjGram π
  have hreal : ∀ x c, (if c = relabelTarget π x then (1 : ℝ) else 0) =
      spectralPred (tractableArchFeatures arch π) (fourierTask1Readout π) x c := by
    intro x c
    rw [hfeat]
    exact fourierTask1Readout_realizes π x c
  have hemerge := nonUniform_internal_fourier_rep_emergence_task1 hp2 π
    hη0 hη_half ha_lo ha_lt ha_hi_sq hε0 hε_half
  refine ⟨harch, ?_, ?_, hemerge.1, hemerge.2.1, ?_⟩
  · intro β hβ0 hβ1 hκ
    have hproj0 : ∀ c : ZMod p, fourierSymProj (fun _ : Fin (2 * p) => (0 : ℝ)) =
        fun _ : Fin (2 * p) => (0 : ℝ) := by
      intro _
      funext i
      unfold fourierSymProj
      dsimp only
      split_ifs <;> norm_num
    obtain ⟨C, hCnn, hC⟩ := spectral_momentum_multiStep_convergence hG
      (W_star := fourierTask1Readout π) (fourierTask1Readout_proj π) hreal
      hwd_nn hη0 hβ0 hβ1 hκ (fun _ _ => 0) (fun _ _ => 0) hproj0 hproj0
    exact ⟨C, hCnn, fun t c j => (hC t c j).1⟩
  · intro β₁ β₂ ε_a grad st₀ j hzero hm0 hv0
    have hdec := adamW_spurious_mode_decay η wd β₁ β₂ ε_a grad st₀ j hzero hm0 hv0 hηwd0 hηwd1
    refine ⟨fun t => ⟨(hdec.1 t).1,
      adam_spurious_mode_persistence η β₁ β₂ ε_a grad st₀ j hzero hm0 hv0 t⟩, hdec.2⟩
  · intro t ht
    exact ⟨hemerge.2.2.1 t ht, hemerge.2.2.2.1 t ht, hemerge.2.2.2.2 t ht⟩

/-- Pillar 5 theorem for Task 1: complete all-4-sampling sharp `[L_R, U_R]` brackets and
algorithm-independent minimax risk lower bounds. -/
theorem task1_sampling_theorem {p : ℕ} [NeZero p]
    (hp17 : 17 ≤ p) (π : Equiv.Perm (ZMod p)) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    Task1SamplingBrackets p π δ := by
  have hp2 : 2 ≤ p := by omega
  have hp4 : 4 ≤ p := by omega
  have hp5 : 5 ≤ p := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn S hS hsample
    exact distance_stratified_recovery_bound hp2 π hn hδ0 hδ1 hS hsample
  · intro n hn_small S hS A
    exact ⟨withoutReplacement_minimax_exact_recovery_lower_bound hp17 hn_small S hS A,
      withoutReplacement_minimax_risk_lower_bound hp17 hn_small S hS A⟩
  · intro n hsample
    exact iid_distance_stratified_recovery_bound hp2 π hδ0 hδ1 hsample
  · intro n hn2 hn S hS f hpos hlt
    exact withoutReplacement_lt_iid_zero_empErr π hn2 hn hS f hpos hlt
  · intro n hn_small A
    exact ⟨iid_minimax_exact_recovery_lower_bound hp17 hn_small A,
      iid_minimax_risk_lower_bound hp17 hn_small A⟩
  · intro n Q ε_c S hG hε hsample
    exact contaminated_minEmpErr_recovery_bound hp2 π hG hε hδ0 hδ1 hsample
  · intro n ε_c hε_lo hε_hi
    exact contaminated_breakdown_leCam_lower_bound hp4 π n hε_lo hε_hi
  · intro n sel S hG c hc0 hc1 hlow hsample
    exact selectionBiased_recovery_bound hp2 π hG hc0 hc1 hlow hδ0 hδ1 hsample
  · intro n u v huv sel S₁ S₂ hblind hG₁ hS₂
    exact ⟨(selectionBiased_blindSpot_eq π hblind hG₁ hS₂).2.2,
      fun A => selectionBiased_blindSpot_lower_bound hp5 π huv hblind hG₁ hS₂ A⟩

/-- Pillar 6 theorem for Task 1: `π`-invariant `GroupLawTester` completeness, conjugation
invariance, Hoeffding localization, dimension-free constant-`1/2` commutativity `LocalToGlobal`,
and fixed-parameter `NearTransfer`. -/
theorem task1_bridge_theorem {p : ℕ} [NeZero p]
    (hp : Nat.Prime p) (π : Equiv.Perm (ZMod p)) :
    Task1BridgeGuarantees p π := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hsound := relabelGroupCheck_sound_for_all_perm π
  refine ⟨⟨hsound.1, hsound.2.1, fun τ hτ m => groupLawTester_complete ⟨π, rfl⟩ hτ m⟩,
    fun f => rej_relabelGroupCheck_conjugateOp π f,
    fun f τ t ht m => locate_relabelGroup_prime f ht m,
    commCheck_localToGlobal_half, ?_⟩
  intro O Θ U _ n θ b B hB0 ε_n hε_n s hs hreg hret
  exact relabelGroup_near_risk_transfer hB0 hε_n hs hreg hret

/-- **Task 1 Unified End-to-End Predictive Theorem (`task1_predictive_theorem`):**
given prime `p ≥ 17`, unknown token permutation `π`, tractable architecture `arch ∈ R_solved`,
and valid hyperparameters `(δ, η, wd, a_lo, a_hi, ε)` with strictly non-uniform balanced init
`0 < a_lo < a_hi` (`a_hi² < 1/2`), proves all six quantitative pillars on the restricted tractable
slice `R_solved` simultaneously with zero `sorry` and strictly standard axioms. -/
theorem task1_predictive_theorem {p : ℕ} [NeZero p]
    (hp : Nat.Prime p) (hp17 : 17 ≤ p) (π : Equiv.Perm (ZMod p))
    (arch : TractableArch) {δ η wd a_lo a_hi ε : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hη0 : 0 < η) (hη_half : η ≤ 1 / 2)
    (hwd0 : 0 < wd) (hηwd : η * (1 + wd) < 1)
    (ha_lo : 0 < a_lo) (ha_lt : a_lo < a_hi) (ha_hi_sq : a_hi ^ 2 < 1 / 2)
    (hε0 : 0 < ε) (hε_half : ε < 1 / 2) :
    Task1PredictiveCert arch p π δ η wd a_lo a_hi ε where
  identifiability := task1_identifiability_theorem hp hp17 π
  architecture := (task1_predict_for_arch arch π (le_of_lt hwd0)
    (mul_pos hη0 (by linarith)) hηwd hε0).1
  implicitBias := task1_implicit_bias_theorem (by omega) π
  dynamics := task1_dynamics_theorem arch (by omega) π hη0 hη_half hwd0 hηwd
    ha_lo ha_lt ha_hi_sq hε0 hε_half
  sampling := task1_sampling_theorem hp17 π hδ0 hδ1
  bridge := task1_bridge_theorem hp π

/-! ## Section 3: Task 2 Unified End-to-End Predictive Structure & Theorems -/

/-- Pillar 1 of Task 2: compositional factorization, carry-seam non-homomorphism & cancellation
failure, exact unbalanced fiber histogram, aperiodicity, exact order-2 stabilizer collapse
(`2 < p - 1`), exact orbit size `|H_{p,q}| = (p! · q!) / 2`, and distributional identifiability up
to the order-2 seam reflection `foldedPermEquiv`. -/
structure Task2Identifiability (p q : ℕ) [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) : Prop where
  exact_comp :
    foldedModAdd p q =
      OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod p q ∘ addMod p
  factors_through_task1 :
    Task.FactorsThrough (relabelFoldedTarget π_in π_out) (relabelTarget π_in)
  non_homomorphism : ¬ Task.IsAddHom (foldedModAdd p q)
  left_cancel_fails :
    ∃ a b₁ b₂ : ZMod p, b₁ ≠ b₂ ∧ foldedModAdd p q (a, b₁) = foldedModAdd p q (a, b₂)
  exact_fiber_histogram :
    (∀ y : ZMod q,
      (Finset.univ.filter (fun s : ZMod p =>
        OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod p q s = y)).card =
        p / q + if y.val < p % q then 1 else 0) ∧
    (∃ y_heavy y_light : ZMod q,
      (Finset.univ.filter (fun s : ZMod p =>
        OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod p q s = y_heavy)).card =
        p / q + 1 ∧
      (Finset.univ.filter (fun s : ZMod p =>
        OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod p q s = y_light)).card =
        p / q)
  aperiodicity :
    ∀ d : ZMod p,
      (∀ s : ZMod p,
        OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod p q (s + d) =
          OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod p q s) ↔ d = 0
  stabilizer_collapse :
    Fintype.card (foldedTargetStabilizer p q) = 2 ∧
    Fintype.card (foldedTargetStabilizer p q) <
      Fintype.card (relabelTargetStabilizer p)
  exact_orbit_card :
    Nat.card (foldedHypothesisClass p q) = (Nat.factorial p * Nat.factorial q) / 2
  distributional_identifiable :
    ∀ {n : ℕ}
      (s s' : Setting (ZMod p × ZMod p) (ZMod q) (ZMod q)
        (ZMod p × ZMod p → ZMod q) (ZMod p × ZMod p → ZMod q) n),
      s ∈ foldedRegion p q _ _ _ n → s' ∈ foldedRegion p q _ _ _ n →
      ∀ (σ_in₁ σ_in₂ : Equiv.Perm (ZMod p)) (σ_out₁ σ_out₂ : Equiv.Perm (ZMod q)),
        s.task = relabelFoldedTask σ_in₁ σ_out₁ →
        s'.task = relabelFoldedTask σ_in₂ σ_out₂ →
        s.sampling = s'.sampling →
        foldedPermEquiv p q (σ_in₁, σ_out₁) (σ_in₂, σ_out₂)

/-- Pillar 2 of Task 2: exact 2-stage `foldMod` composed expressivity for the selected `arch` AND
across all 6 neural architectures (including `DeepReLUMLP` via `Models.Grammar.Arch.seq` +
`IsPiecewiseAffine`), exact `p`-sparsity of `foldModMatrix`, factor-`p` parameter savings over flat
`p² q` lookup, exact Task-2 `CostVector`, and Stage-1 `p`-rank backbone lower bound. -/
structure Task2ArchProfile (arch : TractableArch) (p q : ℕ) [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) : Prop where
  exact_composed_logits :
    ∀ a b : ZMod p, ∀ y : ZMod q,
      tractableArchTask2Logits arch π_in π_out (a, b) y =
        if y = relabelFoldedTarget π_in π_out (a, b) then (p : ℝ) else 0
  exact_composed_argmax :
    ∀ a b : ZMod p, ∀ y : ZMod q, y ≠ relabelFoldedTarget π_in π_out (a, b) →
      tractableArchTask2Logits arch π_in π_out (a, b) y <
        tractableArchTask2Logits arch π_in π_out (a, b) (relabelFoldedTarget π_in π_out (a, b))
  all_six_architectures_exact :
    (∀ a b : ZMod p, ∀ y : ZMod q,
      foldModHead p q π_in π_out (quadLogits (fourierQuadMLP π_in) (a, b)) y =
        if y = relabelFoldedTarget π_in π_out (a, b) then (p : ℝ) else 0) ∧
    (∀ a b : ZMod p, ∀ y : ZMod q,
      foldModHead p q π_in π_out (attnLogits (fourierOneLayerAttn π_in) (a, b)) y =
        if y = relabelFoldedTarget π_in π_out (a, b) then (p : ℝ) else 0) ∧
    (∀ {L d : ℕ}, 1 ≤ L → 2 * p ≤ d → ∀ a b : ZMod p, ∀ y : ZMod q,
      foldModHead p q π_in π_out
        (depthLTransformerLogits (fourierDepthLTransformer L d π_in) (a, b)) y =
        if y = relabelFoldedTarget π_in π_out (a, b) then (p : ℝ) else 0) ∧
    (∀ a b : ZMod p, ∀ y : ZMod q,
      foldModHead p q π_in π_out (selectiveSSMLogits (fourierSelectiveSSM π_in) (a, b)) y =
        if y = relabelFoldedTarget π_in π_out (a, b) then (p : ℝ) else 0) ∧
    (∀ a b : ZMod p, ∀ y : ZMod q,
      foldModHead p q π_in π_out (ltiSSMLogits (fourierLTISSM π_in) (a, b)) y =
        if y = relabelFoldedTarget π_in π_out (a, b) then (p : ℝ) else 0)
  deep_relu_grammar_composed :
    ∀ {L m : ℕ}, 2 ≤ L → 2 * p ≤ m →
      (∀ a b : ZMod p, ∀ y : ZMod q,
        TorchLean.Tensor.getScalar
          ((deepReluMlpFoldArch L m p q).apply (deepReluMlpFoldPack L m π_in π_out)
            (oneHotPairTensor m (a, b)))
          (zmodEquivFin q y) =
          if y = relabelFoldedTarget π_in π_out (a, b) then (1 : ℝ) else 0) ∧
      Continuous ((deepReluMlpFoldArch L m p q).apply (deepReluMlpFoldPack L m π_in π_out)) ∧
      OpenTheory.Grammar.Properties.IsPiecewiseAffine
        ((deepReluMlpFoldArch L m p q).apply (deepReluMlpFoldPack L m π_in π_out))
  foldModMatrix_sparsity :
    (Finset.univ.filter fun pair : ZMod q × ZMod p =>
      foldModMatrix p q π_in π_out pair.1 pair.2 ≠ 0).card = p
  shared_backbone_factor_p_savings :
    (foldModHeadCost p q).params * (p : ℝ≥0∞) = (flatLookupCost p q).params ∧
    (foldModHeadCost p q).params < (flatLookupCost p q).params
  cost_params : (task2PredictedCost arch p q).params = (task2PredictedParams arch p q : ℝ≥0∞)
  cost_flops : (task2PredictedCost arch p q).flops = (task2PredictedFlops arch p : ℝ≥0∞)
  stage1_rank_lower_bound :
    ∀ {m : ℕ} (U : ZMod p → Fin m → ℝ) (h : ZMod p × ZMod p → Fin m → ℝ) (α : ℝ), α ≠ 0 →
      (∀ a b s : ZMod p,
        (∑ j : Fin m, U s j * h (a, b) j) = if s = relabelTarget π_in (a, b) then α else 0) →
      p ≤ m

/-- Pillar 3 of Task 2: all-4-optimizer `(π_in, π_out)`-gauge equivariance, strict Task-2 Fourier
vs. lookup `L₂²` separation, and exact 4-point rectangle / NTK additive failure. -/
structure Task2ImplicitBiasAndEquivariance (p q : ℕ) [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) : Prop where
  all_four_optimizers_equivariant :
    ∀ {m n : ℕ} (η β wd β₁ β₂ ε_a : ℝ) (σ σ' : ℝ → ℝ)
      {dℓ : (ZMod q → ℝ) → ZMod q → ZMod q → ℝ}, PermEquivariantLossGrad dℓ →
      ∀ (S : Fin n → (ZMod p × ZMod p) × ZMod q)
        (θ₀ : FoldedOneHotMLP p q m) (mst₀ : FoldedMomentumState p q m)
        (ast₀ : FoldedAdamWState p q m) (t : ℕ),
        foldedGDTrajectory η wd σ σ' dℓ (relabelFoldedDataset π_in π_out S)
            (foldedGaugeAct π_in π_out θ₀) t =
          foldedGaugeAct π_in π_out (foldedGDTrajectory η wd σ σ' dℓ S θ₀ t) ∧
        foldedMomentumTrajectory η β wd σ σ' dℓ (relabelFoldedDataset π_in π_out S)
            (foldedGaugeActMomentum π_in π_out mst₀) t =
          foldedGaugeActMomentum π_in π_out (foldedMomentumTrajectory η β wd σ σ' dℓ S mst₀ t) ∧
        foldedAdamTrajectory η β₁ β₂ ε_a σ σ' dℓ (relabelFoldedDataset π_in π_out S)
            (foldedGaugeActAdamW π_in π_out ast₀) t =
          foldedGaugeActAdamW π_in π_out (foldedAdamTrajectory η β₁ β₂ ε_a σ σ' dℓ S ast₀ t) ∧
        foldedAdamWTrajectory η wd β₁ β₂ ε_a σ σ' dℓ (relabelFoldedDataset π_in π_out S)
            (foldedGaugeActAdamW π_in π_out ast₀) t =
          foldedGaugeActAdamW π_in π_out (foldedAdamWTrajectory η wd β₁ β₂ ε_a σ σ' dℓ S ast₀ t)
  fourier_beats_lookup_l2 :
    foldedQuadL2NormSq (foldedFourierQuadMLP π_in π_out) <
      foldedL2NormSq (foldedLookupMemorizationMLP π_in π_out)
  rect_nonadditive :
    (1 : ℝ) ≤
      oneHot (relabelFoldedTarget π_in π_out (π_in 0, π_in 0)) (π_out 0) -
      oneHot (relabelFoldedTarget π_in π_out (π_in 0, π_in (-1))) (π_out 0) -
      oneHot (relabelFoldedTarget π_in π_out (π_in 1, π_in 0)) (π_out 0) +
      oneHot (relabelFoldedTarget π_in π_out (π_in 1, π_in (-1))) (π_out 0)
  ntk_additive_mse_failure :
    ∀ u v : ZMod q → ZMod p → ℝ,
      1 / (4 * (p : ℝ) ^ 2) ≤
        (1 / ((p : ℝ) ^ 2)) *
          ∑ a : ZMod p, ∑ b : ZMod p, ∑ y : ZMod q,
            (u y a + v y b - oneHot (relabelFoldedTarget π_in π_out (a, b)) y) ^ 2 ∧
      ((p : ℝ) - 1) / (2 * (p : ℝ)) ≤
        (1 / ((p : ℝ) ^ 2)) *
          ∑ a : ZMod p, ∑ b : ZMod p, ∑ y : ZMod q,
            (u y a + v y b - oneHot (relabelFoldedTarget π_in π_out (a, b)) y) ^ 2
  ntk_additive_misclass_failure :
    ∀ u v : ZMod q → ZMod p → ℝ,
      1 ≤ (Finset.univ.filter fun x : ZMod p × ZMod p =>
        ¬ ∀ y : ZMod q, y ≠ relabelFoldedTarget π_in π_out x →
          u y x.1 + v y x.2 <
            u (relabelFoldedTarget π_in π_out x) x.1 +
            v (relabelFoldedTarget π_in π_out x) x.2).card ∧
      p - 1 ≤ (Finset.univ.filter fun x : ZMod p × ZMod p =>
        ¬ ∀ y : ZMod q, y ≠ relabelFoldedTarget π_in π_out x →
          u y x.1 + v y x.2 <
            u (relabelFoldedTarget π_in π_out x) x.1 +
            v (relabelFoldedTarget π_in π_out x) x.2).card

/-- Pillar 4 of Task 2 (explicit restricted tractable slice `R_solved`):
* `spectral_gd_convergence` & `momentum_contraction`: linear readout head trained under
  full-population (`p²`-input) weight-decayed squared loss on the **frozen `π_in`-aligned Fourier
  feature backbone** of `arch` (`OneLayerAttention` uses bilinear unnormalized attention).
* `adamW_vs_adam_spurious_separation`: decoupled weight decay vs. zero-wd Adam on zero-gradient
  spurious modes.
* `initial_stage1_misalignment` & `twoStage_modular_rep_emergence`: decoupled 2-stage
  oracle-supervised training (`internal_twoStage_folded_rep_emergence_task2`), where Stage 1 trains
  `p` decoupled balanced 2-layer Fourier-mode amplitudes on oracle `ZMod p` full-population loss
  from strictly non-uniform init `nonUniformBalancedInit p a_lo a_hi` (`cosSim(t₁ = 0) < 1`
  strictly before training), Stage 2 trains independently on oracle `oneHot → foldModMatrix`
  targets, and both stages combine via a post-hoc composition accuracy bound. -/
structure Task2DynamicsAndEmergence (arch : TractableArch) (p q : ℕ) [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (η wd a_lo a_hi ε : ℝ) : Prop where
  spectral_gd_convergence :
    ∀ t : ℕ,
      Real.log ((∑ y : ZMod q, ∑ j : Fin (2 * p),
          ((0 : ℝ) - (1 / (1 + wd)) * fourierTask2Readout π_in π_out y j) ^ 2) / ε) /
        (2 * η * (1 + wd)) ≤ (t : ℝ) →
      Real.log 2 / (η * (1 + wd)) < (t : ℝ) →
      (∑ y : ZMod q, ∑ j : Fin (2 * p),
        (spectralGDTrajectory (tractableArchFeatures arch π_in)
          (fun x y => if y = relabelFoldedTarget π_in π_out x then 1 else 0)
          η wd (fun _ _ => 0) t y j -
          (1 / (1 + wd)) * fourierTask2Readout π_in π_out y j) ^ 2) ≤ ε ∧
      (∀ x : ZMod p × ZMod p, ∀ y : ZMod q, y ≠ relabelFoldedTarget π_in π_out x →
        spectralPred (tractableArchFeatures arch π_in)
          (spectralGDTrajectory (tractableArchFeatures arch π_in)
            (fun x y => if y = relabelFoldedTarget π_in π_out x then 1 else 0)
            η wd (fun _ _ => 0) t) x y <
        spectralPred (tractableArchFeatures arch π_in)
          (spectralGDTrajectory (tractableArchFeatures arch π_in)
            (fun x y => if y = relabelFoldedTarget π_in π_out x then 1 else 0)
            η wd (fun _ _ => 0) t) x
          (relabelFoldedTarget π_in π_out x))
  momentum_contraction :
    ∀ β : ℝ, 0 ≤ β → β < 1 → η * (1 + wd) < (1 - β) ^ 2 / 4 →
      ∃ C : ZMod q → Fin (2 * p) → ℝ, (∀ y j, 0 ≤ C y j) ∧
        ∀ (t : ℕ) (y : ZMod q) (j : Fin (2 * p)),
          |(spectralMomentumTrajectory (tractableArchFeatures arch π_in)
            (fun x y => if y = relabelFoldedTarget π_in π_out x then 1 else 0)
            η β wd (fun _ _ => 0) (fun _ _ => 0) t).1 y j -
            (1 / (1 + wd)) * fourierTask2Readout π_in π_out y j| ≤
          C y j * (1 - η * (1 + wd) / 2) ^ t
  adamW_vs_adam_spurious_separation :
    ∀ (β₁ β₂ ε_a : ℝ) (grad : ℕ → (Fin (2 * p) → ℝ) → (Fin (2 * p) → ℝ))
      (st₀ : VecAdamState (Fin (2 * p))) (j : Fin (2 * p)),
      (∀ t w, grad t w j = 0) → st₀.m1 j = 0 → st₀.v2 j = 0 →
      (∀ t : ℕ,
        (vecAdamWTrajectory η wd β₁ β₂ ε_a grad st₀ t).params j =
          (1 - η * wd) ^ t * st₀.params j ∧
        (vecAdamTrajectory η β₁ β₂ ε_a grad st₀ t).params j = st₀.params j) ∧
      (∀ (δ_s : ℝ) (t : ℕ), 0 < δ_s →
        Real.log (|st₀.params j| / δ_s) / (η * wd) ≤ (t : ℝ) →
        |(vecAdamWTrajectory η wd β₁ β₂ ε_a grad st₀ t).params j| ≤ δ_s)
  initial_stage1_misalignment :
    ∀ x : ZMod p × ZMod p,
      ((∑ i : Fin (2 * p),
          (balancedFourierHidden π_in (nonUniformBalancedInit p a_lo a_hi) x i) ^ 2) *
        (∑ i : Fin (2 * p), (fourierFeatureMap π_in x i) ^ 2) -
        (∑ i : Fin (2 * p),
          balancedFourierHidden π_in (nonUniformBalancedInit p a_lo a_hi) x i *
            fourierFeatureMap π_in x i) ^ 2 =
        ((p : ℝ) - 1) * (a_hi - a_lo) ^ 2) ∧
      ((∑ i : Fin (2 * p),
          balancedFourierHidden π_in (nonUniformBalancedInit p a_lo a_hi) x i *
            fourierFeatureMap π_in x i) /
        (Real.sqrt (∑ i : Fin (2 * p),
            (balancedFourierHidden π_in (nonUniformBalancedInit p a_lo a_hi) x i) ^ 2) *
          Real.sqrt (∑ i : Fin (2 * p), (fourierFeatureMap π_in x i) ^ 2)) <
        1 - ((p : ℝ) - 1) * (a_hi - a_lo) ^ 2 / (2 * ((p : ℝ) * a_hi) ^ 2)) ∧
      ((∑ i : Fin (2 * p),
          balancedFourierHidden π_in (nonUniformBalancedInit p a_lo a_hi) x i *
            fourierFeatureMap π_in x i) /
        (Real.sqrt (∑ i : Fin (2 * p),
            (balancedFourierHidden π_in (nonUniformBalancedInit p a_lo a_hi) x i) ^ 2) *
          Real.sqrt (∑ i : Fin (2 * p), (fourierFeatureMap π_in x i) ^ 2)) < 1)
  twoStage_modular_rep_emergence :
    ∀ (M₀ : ZMod q → ZMod p → ℝ) {η₂ B₂ : ℝ},
      0 < η₂ / (p : ℝ) → η₂ / (p : ℝ) < 1 → 0 ≤ B₂ →
      (∀ y s, |M₀ y s - foldModMatrix p q π_in π_out y s| ≤ B₂) →
      ∀ t₁ t₂ : ℕ,
        Nat.ceil (Real.log (Real.sqrt (1 / 2) / a_lo) / Real.log (1 + η / 2)) + 1 +
          Nat.ceil (Real.log (1 / (2 * ε)) / η) ≤ t₁ →
        Real.log (B₂ / ε) / (η₂ / (p : ℝ)) ≤ (t₂ : ℝ) →
        (∀ x : ZMod p × ZMod p,
          ∑ i : Fin (2 * p),
            (balancedFourierHidden π_in
              (twoLayerFactorGDTrajectory η (fun _ => (1 : ℝ))
                (nonUniformBalancedInit p a_lo a_hi) t₁)
              x i - fourierFeatureMap π_in x i) ^ 2 ≤ (p : ℝ) * ε ^ 2) ∧
        (∀ x : ZMod p × ZMod p,
          1 - ε ≤
            (∑ i : Fin (2 * p),
              balancedFourierHidden π_in
                (twoLayerFactorGDTrajectory η (fun _ => (1 : ℝ))
                  (nonUniformBalancedInit p a_lo a_hi) t₁)
                x i * fourierFeatureMap π_in x i) /
            (Real.sqrt (∑ i : Fin (2 * p),
                (balancedFourierHidden π_in
                  (twoLayerFactorGDTrajectory η (fun _ => (1 : ℝ))
                    (nonUniformBalancedInit p a_lo a_hi) t₁)
                  x i) ^ 2) *
              Real.sqrt (∑ i : Fin (2 * p), (fourierFeatureMap π_in x i) ^ 2))) ∧
        (∀ x : ZMod p × ZMod p, ∀ s : ZMod p,
          |balancedFourierLogits π_in
            (twoLayerFactorGDTrajectory η (fun _ => (1 : ℝ))
              (nonUniformBalancedInit p a_lo a_hi) t₁) x s -
            oneHot (relabelTarget π_in x) s| ≤ ε) ∧
        (∀ y : ZMod q, ∀ s : ZMod p,
          |spectralGDTrajectory (oneHot (p := p))
            (fun s y => foldModMatrix p q π_in π_out y s) η₂ 0 M₀ t₂ y s -
            foldModMatrix p q π_in π_out y s| ≤ ε) ∧
        (∀ x : ZMod p × ZMod p, ∀ y : ZMod q, y ≠ relabelFoldedTarget π_in π_out x →
          twoStageFoldedLogits π_in
            (twoLayerFactorGDTrajectory η (fun _ => (1 : ℝ))
              (nonUniformBalancedInit p a_lo a_hi) t₁)
            (spectralGDTrajectory (oneHot (p := p))
              (fun s y => foldModMatrix p q π_in π_out y s) η₂ 0 M₀ t₂) x y <
          twoStageFoldedLogits π_in
            (twoLayerFactorGDTrajectory η (fun _ => (1 : ℝ))
              (nonUniformBalancedInit p a_lo a_hi) t₁)
            (spectralGDTrajectory (oneHot (p := p))
              (fun s y => foldModMatrix p q π_in π_out y s) η₂ 0 M₀ t₂) x
            (relabelFoldedTarget π_in π_out x))

/-- Pillar 5 of Task 2: complete all-4-sampling sharp `[L_R, U_R]` brackets and algorithm-independent
minimax risk lower bounds (`≥ q / (2 p²)`) across `WithoutReplacement` (using the genuinely
non-vacuous sub-table `ε`-PAC bound `folded_withoutReplacement_pac_bound`), `IID`, `Contaminated`,
and `SelectionBiased`. -/
structure Task2SamplingBrackets (p q : ℕ) [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) (δ : ℝ) : Prop where
  wor_pac_upper :
    ∀ {n : ℕ} {S : Measure (Fin n → (ZMod p × ZMod p) × ZMod q)},
      GuardedWithoutReplacement (relabelFoldedTask π_in π_out) S →
      ∀ {ε_pac : ℝ}, 0 < ε_pac → ε_pac ≤ 1 →
      task2RequiredSamples .withoutReplacement p q ε_pac δ ≤ (n : ℝ) →
      S {d | ∃ h ∈ foldedHypothesisClass p q, (∀ i, h (d i).1 = (d i).2) ∧
          ε_pac < foldedDisagreeFrac h (relabelFoldedTarget π_in π_out)} ≤ ENNReal.ofReal δ
  wor_minimax_lower :
    ∀ {n : ℕ}, (n : ℝ) ≤ (p : ℝ) / 16 * Real.log (p : ℝ) →
      ∀ (S : Equiv.Perm (ZMod p) → Measure (Fin n → (ZMod p × ZMod p) × ZMod q)),
        (∀ σ_in : Equiv.Perm (ZMod p),
          Sampling.WithoutReplacement (relabelFoldedTask σ_in π_out) (S σ_in)) →
        ∀ A : (Fin n → (ZMod p × ZMod p) × ZMod q) → (ZMod p × ZMod p → ZMod q),
          ENNReal.ofReal (1 / 4) ≤
            ⨆ σ_in : Equiv.Perm (ZMod p), S σ_in {d | A d ≠ relabelFoldedTarget σ_in π_out} ∧
          ENNReal.ofReal ((q : ℝ) / (2 * ((p : ℝ) * (p : ℝ)))) ≤
            ⨆ σ_in : Equiv.Perm (ZMod p),
              ∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d) (relabelFoldedTarget σ_in π_out))
                ∂(S σ_in)
  iid_recovery_upper :
    ∀ (n : ℕ) {Δ : ℝ}, 0 < Δ →
      (∀ h ∈ foldedHypothesisClass p q, h ≠ relabelFoldedTarget π_in π_out →
        Δ ≤ foldedDisagreeFrac h (relabelFoldedTarget π_in π_out)) →
      task2RequiredSamples .iid p q Δ δ ≤ (n : ℝ) →
      foldedIidDatasetLaw p q π_in π_out n
        {d | ∃ h ∈ foldedHypothesisClass p q, h ≠ relabelFoldedTarget π_in π_out ∧
          ∀ i, h (d i).1 = (d i).2} ≤ ENNReal.ofReal δ
  wor_strictly_dominates_iid :
    ∀ {n : ℕ}, 2 ≤ n → n ≤ p * p →
      ∀ {S : Measure (Fin n → (ZMod p × ZMod p) × ZMod q)},
        Sampling.WithoutReplacement (relabelFoldedTask π_in π_out) S →
        ∀ h : ZMod p × ZMod p → ZMod q,
          1 ≤ foldedDisagreeCount h (relabelFoldedTarget π_in π_out) →
          foldedDisagreeCount h (relabelFoldedTarget π_in π_out) < p * p →
          S {d | ∀ i, h (d i).1 = (d i).2} <
            foldedIidDatasetLaw p q π_in π_out n {d | ∀ i, h (d i).1 = (d i).2}
  iid_minimax_lower :
    ∀ {n : ℕ}, (n : ℝ) ≤ (p : ℝ) / 8 * Real.log (p : ℝ) →
      ∀ A : (Fin n → (ZMod p × ZMod p) × ZMod q) → (ZMod p × ZMod p → ZMod q),
        ENNReal.ofReal (1 / 4) ≤
          ⨆ σ_in : Equiv.Perm (ZMod p),
            foldedIidDatasetLaw p q σ_in π_out n {d | A d ≠ relabelFoldedTarget σ_in π_out} ∧
        ENNReal.ofReal ((q : ℝ) / (2 * ((p : ℝ) * (p : ℝ)))) ≤
          ⨆ σ_in : Equiv.Perm (ZMod p),
            ∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d) (relabelFoldedTarget σ_in π_out))
              ∂foldedIidDatasetLaw p q σ_in π_out n
  contaminated_robust_upper :
    ∀ {n : ℕ} {Q : Measure ((ZMod p × ZMod p) × ZMod q)} {ε_c : ℝ≥0∞}
      {S : Measure (Fin n → (ZMod p × ZMod p) × ZMod q)},
      GuardedContaminated (foldedIidExampleLaw p q π_in π_out) Q ε_c S →
      ∀ {Δ : ℝ}, 0 < Δ → ε_c ≤ ENNReal.ofReal (Δ / 6) →
      task2RequiredSamples (.contaminated ε_c.toReal) p q Δ δ ≤ (n : ℝ) →
      S {d | ∃ h ∈ foldedHypothesisClass p q,
          Δ ≤ foldedDisagreeFrac h (relabelFoldedTarget π_in π_out) ∧
          foldedEmpErrRate d h ≤ foldedEmpErrRate d (relabelFoldedTarget π_in π_out)} ≤
        ENNReal.ofReal δ
  contaminated_breakdown_lower :
    ∀ (n : ℕ) {ε_c : ℝ≥0∞}, ENNReal.ofReal (4 / (p : ℝ)) ≤ ε_c → ε_c ≤ 1 →
      ∃ (Q₁ Q₂ : Measure ((ZMod p × ZMod p) × ZMod q))
        (S₁ S₂ : Measure (Fin n → (ZMod p × ZMod p) × ZMod q)),
        GuardedContaminated (foldedIidExampleLaw p q π_in π_out) Q₁ ε_c S₁ ∧
        GuardedContaminated
          (foldedIidExampleLaw p q (Equiv.swap (0 : ZMod p) 1 * π_in) π_out) Q₂ ε_c S₂ ∧
        Probability.tvDist S₁ S₂ = 0 ∧
        (∀ A : (Fin n → (ZMod p × ZMod p) × ZMod q) → (ZMod p × ZMod p → ZMod q),
          ENNReal.ofReal (1 / 2) ≤
            max (S₁ {d | A d ≠ relabelFoldedTarget π_in π_out})
                (S₂ {d | A d ≠ relabelFoldedTarget (Equiv.swap (0 : ZMod p) 1 * π_in) π_out})) ∧
        (∀ A : (Fin n → (ZMod p × ZMod p) × ZMod q) → (ZMod p × ZMod p → ZMod q),
          ENNReal.ofReal ((q : ℝ) / ((p : ℝ) * (p : ℝ))) ≤
            max (∫⁻ d, ENNReal.ofReal
                  (foldedDisagreeFrac (A d) (relabelFoldedTarget π_in π_out)) ∂S₁)
                (∫⁻ d, ENNReal.ofReal
                  (foldedDisagreeFrac (A d)
                    (relabelFoldedTarget (Equiv.swap (0 : ZMod p) 1 * π_in) π_out)) ∂S₂))
  selectionBiased_recovery_upper :
    ∀ {n : ℕ} {sel : (ZMod p × ZMod p) × ZMod q → ℝ≥0∞}
      {S : Measure (Fin n → (ZMod p × ZMod p) × ZMod q)},
      GuardedSelectionBiased (foldedIidExampleLaw p q π_in π_out) sel S →
      ∀ {c : ℝ}, 0 < c → c ≤ 1 →
      (∀ x : ZMod p × ZMod p,
        ENNReal.ofReal c ≤
          sel (x, relabelFoldedTarget π_in π_out x) /
            ∫⁻ z, sel z ∂foldedIidExampleLaw p q π_in π_out) →
      ∀ {Δ : ℝ}, 0 < Δ →
      (∀ h ∈ foldedHypothesisClass p q, h ≠ relabelFoldedTarget π_in π_out →
        Δ ≤ foldedDisagreeFrac h (relabelFoldedTarget π_in π_out)) →
      task2RequiredSamples (.selectionBiased c) p q Δ δ ≤ (n : ℝ) →
      S {d | ∃ h ∈ foldedHypothesisClass p q, h ≠ relabelFoldedTarget π_in π_out ∧
          ∀ i, h (d i).1 = (d i).2} ≤ ENNReal.ofReal δ
  selectionBiased_blindSpot_lower :
    ∀ {n : ℕ} {u v : ZMod p}, u ≠ v →
      ∀ {sel : (ZMod p × ZMod p) × ZMod q → ℝ≥0∞}
        {S₁ S₂ : Measure (Fin n → (ZMod p × ZMod p) × ZMod q)},
      (∀ x ∈ inputTouchSet u ∪ inputTouchSet v,
        sel (x, relabelFoldedTarget π_in π_out x) = 0 ∧
        sel (x, relabelFoldedTarget (Equiv.swap u v * π_in) π_out x) = 0) →
      GuardedSelectionBiased (foldedIidExampleLaw p q π_in π_out) sel S₁ →
      Sampling.SelectionBiased
        (foldedIidExampleLaw p q (Equiv.swap u v * π_in) π_out) sel S₂ →
      Probability.tvDist S₁ S₂ = 0 ∧
      ∀ A : (Fin n → (ZMod p × ZMod p) × ZMod q) → (ZMod p × ZMod p → ZMod q),
        ENNReal.ofReal (1 / 2) ≤
          max (S₁ {d | A d ≠ relabelFoldedTarget π_in π_out})
              (S₂ {d | A d ≠ relabelFoldedTarget (Equiv.swap u v * π_in) π_out}) ∧
        ENNReal.ofReal ((q : ℝ) / ((p : ℝ) * (p : ℝ))) ≤
          max (∫⁻ d, ENNReal.ofReal
                (foldedDisagreeFrac (A d) (relabelFoldedTarget π_in π_out)) ∂S₁)
              (∫⁻ d, ENNReal.ofReal
                (foldedDisagreeFrac (A d)
                  (relabelFoldedTarget (Equiv.swap u v * π_in) π_out)) ∂S₂)

/-- Pillar 6 of Task 2: Task 1's `GroupLawTester` strictly rejects Task 2 (`rej ≥ 1 / p³`), while
Task 2's `(π_in, π_out)`-invariant `FoldedModTester` achieves exact characterization, completeness,
Hoeffding localization, `NearTransfer`, white-box composed-arch checkability, and sample-access
IID-vs-mixture untestability. -/
structure Task2BridgeGuarantees (p q : ℕ) [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) : Prop where
  task1_groupLawTester_rejects_task2 :
    ENNReal.ofReal (1 / ((p ^ 3 : ℕ) : ℝ)) ≤
      rej (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p)))
        foldedLeftCancelCheck (relabelFoldedTarget π_in π_out) ∧
    ENNReal.ofReal (1 / ((p ^ 3 : ℕ) : ℝ)) ≤
      rej (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p)))
        GroupLawTester.relabelGroupCheck (liftFoldedModAdd p q)
  exact_characterization :
    ∀ f : ZMod p × ZMod p → ZMod q,
      f ∈ foldedHypothesisClass p q ↔
        ∀ t : ZMod p × ZMod p × ZMod p, foldedStructuralCheck f t
  relabel_invariance_and_completeness :
    (∀ f : ZMod p × ZMod p → ZMod q,
      rej (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p)))
          foldedStructuralCheck (relabelFoldedOp π_in π_out f) =
        rej (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p))) foldedStructuralCheck f) ∧
    rej (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p)))
      foldedStructuralCheck (relabelFoldedTarget π_in π_out) = 0 ∧
    (∀ (τ : ℝ), 0 ≤ τ → ∀ m : ℕ,
      sampleLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p))) m
        {qs | ¬ Accepts foldedStructuralCheck (relabelFoldedTarget π_in π_out) τ qs} = 0)
  hoeffding_localization :
    ∀ (f : ZMod p × ZMod p → ZMod q) (τ t : ℝ), 0 ≤ t → ∀ m : ℕ,
      sampleLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p))) m
          {qs | Accepts foldedStructuralCheck f τ qs ∧
            ((p ^ 3 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (τ + t) <
              distToSet (uniformOn (Set.univ : Set (ZMod p × ZMod p))) f
                (foldedHypothesisClass p q)} ≤
        ENNReal.ofReal (Real.exp (-2 * m * t ^ 2))
  commutativity_localToGlobal_half :
    LocalToGlobal (uniformOn (Set.univ : Set (ZMod p × ZMod p)))
      (uniformOn (Set.univ : Set (ZMod p × ZMod p)))
      foldedCommCheck (foldedSymmetricClass p q) (ENNReal.ofReal (1 / 2))
  near_risk_transfer :
    ∀ {O Θ U : Type} [MeasurableSpace U] {n : ℕ} {θ : Θ} {b B : ℝ}, 0 ≤ B →
      ∀ {ε_n : ℝ≥0∞}, ε_n ≠ ⊤ →
      ∀ {s : Setting (ZMod p × ZMod p) (ZMod q) O Θ U n},
        s ∈ Near ε_n (foldedHypothesisClass p q) →
        s ∈ RiskRegular B θ →
        s ∈ RetaskBound (foldedHypothesisClass p q) θ b →
        s.risk θ ≤ b + B * ε_n.toReal
  whitebox_composed_arch_checkable :
    ∀ {n : ℕ} {Θ : Type} {ps₁ ps₂ : List TorchLean.Shape}
      {σ τ ρ s : TorchLean.Shape}
      (t₁ : OpenTheory.Grammar.Arch ps₁ [σ] [τ])
      (t₂ : OpenTheory.Grammar.Arch ps₂ [τ] [ρ])
      (model : Θ → TorchLean.Tensor ℝ σ → TorchLean.Tensor ℝ ρ),
      Architecture.ArchitectureIs (OpenTheory.Grammar.Arch.seq t₁ t₂) model →
      ∀ (k w B₁ B₂ : ℕ),
      (decide ((OpenTheory.Grammar.Arch.seq t₁ t₂).depth ≤ k) &&
       decide (t₁.width ≤ w) &&
       decide (t₂.width ≤ w) &&
       decide (OpenTheory.Grammar.Arch.numParams ps₁ ≤ B₁) &&
       decide (OpenTheory.Grammar.Arch.numParams ps₂ ≤ B₂)) = true →
      ∀ (state : Optim.SGD.State ℝ s)
        (parameters gradients : TorchLean.Tensor ℝ s),
      Architecture.DepthLE k (OpenTheory.Grammar.Arch.seq t₁ t₂) model ∧
      Architecture.WidthLE w (OpenTheory.Grammar.Arch.seq t₁ t₂) model ∧
      OpenTheory.Grammar.Arch.numParams (ps₁ ++ ps₂) ≤ B₁ + B₂ ∧
      (Optim.SGD.update state parameters gradients).parameters =
        Optim.GD.step state.learningRate (fun _ => gradients) parameters ∧
      Objective.Bounded01 (foldedModAddSetting p q π_in π_out n).loss
  sample_access_iid_vs_mixture_untestable :
    ∀ {n : ℕ} {M : Measure (Measure ((ZMod p × ZMod p) × ZMod q))} [IsProbabilityMeasure M]
      {S : Measure (Fin n → (ZMod p × ZMod p) × ZMod q)},
      (∀ᵐ ρ ∂M, ρ ∈ foldedSettingDataLaws p q n) →
      Sampling.MixtureOfIID M S →
      ∀ {φ : (Fin n → (ZMod p × ZMod p) × ZMod q) → ℝ≥0∞},
        Measurable φ → (∀ d, φ d ≤ 1) →
        ∀ {α : ℝ≥0∞},
        (∀ (σ_in : Equiv.Perm (ZMod p)) (σ_out : Equiv.Perm (ZMod q)),
          (∫⁻ d, φ d ∂sampleLaw (foldedModAddSetting p q σ_in σ_out n).law n) ≤ α) →
        (∫⁻ d, φ d ∂S) ≤ α

/-- Unified end-to-end predictive certificate for Task 2 combining all six pillars on the
restricted tractable slice `R_solved`. Exact scope of the tractable assumptions:
* **Architecture & capacity lower bounds (`architecture`):** `OneLayerAttention` uses bilinear
  (unnormalized) attention; Stage-1 width lower bound (`p ≤ m`) applies to exact constant-off-target
  scaled indicator logits.
* **Dynamics & emergence (`dynamics`):** spectral GD / Momentum train the linear readout head under
  full-population (`p²`-input) weight-decayed squared loss on the frozen `π_in`-aligned Fourier
  feature backbone; 2-stage emergence trains Stage 1 (`p` decoupled balanced Fourier modes from
  strictly non-uniform init `(a_lo, a_hi)` with `cosSim(0) < 1`) on oracle `ZMod p` full-population
  loss and Stage 2 independently on oracle `oneHot → foldModMatrix` targets, combining both via a
  post-hoc composition bound.
* **Sampling (`sampling`):** without-replacement upper bound is the non-vacuous sub-table `ε`-PAC
  bound `folded_withoutReplacement_pac_bound` (`n ≤ p²`). Unrestricted end-to-end compositional
  grokking lies on the Open Frontier (`OpenFrontier_Task2_DeepNonlinearCompositionalGrokking`). -/
structure Task2PredictiveCert (arch : TractableArch) (p q : ℕ) [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (δ η wd a_lo a_hi ε : ℝ) : Prop where
  identifiability : Task2Identifiability p q π_in π_out
  architecture : Task2ArchProfile arch p q π_in π_out
  implicitBias : Task2ImplicitBiasAndEquivariance p q π_in π_out
  dynamics : Task2DynamicsAndEmergence arch p q π_in π_out η wd a_lo a_hi ε
  sampling : Task2SamplingBrackets p q π_in π_out δ
  bridge : Task2BridgeGuarantees p q π_in π_out

/-- Pillar 1 theorem for Task 2: compositional factorization, carry-seam symmetry collapse
(`|Stab| = 2 < p - 1`), exact orbit size `(p! · q!) / 2`, and distributional identifiability up to
`foldedPermEquiv`. -/
theorem task2_identifiability_theorem {p q : ℕ} [NeZero p] [NeZero q]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hp5 : 5 ≤ p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) :
    Task2Identifiability p q π_in π_out := by
  have hndvd : ¬ (q ∣ p) := not_dvd_of_prime_lt p q hp hq hqp
  refine ⟨foldedModAdd_eq_comp p q,
    relabelFoldedTarget_factorsThrough_relabelTarget p q π_in π_out,
    foldedModAdd_not_isAddHom p q hp hq hqp,
    foldedModAdd_not_left_cancel p q hqp,
    ⟨card_foldMod_fiber p q, foldMod_heavy_light_fibers_exist p q hndvd⟩,
    foldMod_aperiodic p q hndvd,
    ⟨card_foldedTargetStabilizer_prime p q hp hq hqp,
      card_foldedTargetStabilizer_lt_relabelTargetStabilizer p q hp hq hqp hp5⟩,
    card_foldedHypothesisClass_prime p q hp hq hqp, ?_⟩
  intro n s s' hs hs' σ_in₁ σ_in₂ σ_out₁ σ_out₂ ht₁ ht₂ hEq
  exact identifiableUpTo_foldedPerm_region hp hq hqp hs hs' ht₁ ht₂ hEq

/-- Per-architecture Task-2 predictive dispatcher (`task2_predict_for_arch`): for any selected
`arch : TractableArch`, proves simultaneously its exact 2-stage composed representation, exact
expressivity across all 6 architectures (including `DeepReLUMLP` via `Models.Grammar.Arch.seq` +
`IsPiecewiseAffine`), `foldModMatrix` exact `p`-sparsity, factor-`p` parameter savings, Stage-1
rank lower bound, AND exact multi-step spectral GD convergence + zero 0-1 error on Task 2. -/
theorem task2_predict_for_arch (arch : TractableArch) {p q : ℕ} [NeZero p] [NeZero q]
    (hp2 : 2 ≤ p) (hq1 : 1 ≤ q)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    {η wd ε : ℝ} (hwd : 0 ≤ wd) (hr0 : 0 < η * (1 + wd)) (hr1 : η * (1 + wd) < 1) (hε : 0 < ε) :
    Task2ArchProfile arch p q π_in π_out ∧
    (∀ t : ℕ,
      Real.log ((∑ y : ZMod q, ∑ j : Fin (2 * p),
          ((0 : ℝ) - (1 / (1 + wd)) * fourierTask2Readout π_in π_out y j) ^ 2) / ε) /
        (2 * η * (1 + wd)) ≤ (t : ℝ) →
      Real.log 2 / (η * (1 + wd)) < (t : ℝ) →
      (∑ y : ZMod q, ∑ j : Fin (2 * p),
        (spectralGDTrajectory (tractableArchFeatures arch π_in)
          (fun x y => if y = relabelFoldedTarget π_in π_out x then 1 else 0)
          η wd (fun _ _ => 0) t y j -
          (1 / (1 + wd)) * fourierTask2Readout π_in π_out y j) ^ 2) ≤ ε ∧
      (∀ x : ZMod p × ZMod p, ∀ y : ZMod q, y ≠ relabelFoldedTarget π_in π_out x →
        spectralPred (tractableArchFeatures arch π_in)
          (spectralGDTrajectory (tractableArchFeatures arch π_in)
            (fun x y => if y = relabelFoldedTarget π_in π_out x then 1 else 0)
            η wd (fun _ _ => 0) t) x y <
        spectralPred (tractableArchFeatures arch π_in)
          (spectralGDTrajectory (tractableArchFeatures arch π_in)
            (fun x y => if y = relabelFoldedTarget π_in π_out x then 1 else 0)
            η wd (fun _ _ => 0) t) x
          (relabelFoldedTarget π_in π_out x))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcost2 := task2PredictedCost_exact arch p q
  have hcomp := compositional_vs_flat_param_bound (p := p) (q := q) hp2 hq1 π_in π_out
  have halign : ∀ a b : ZMod p,
      relabelFoldTarget p q π_in π_out (a, b) = relabelFoldedTarget π_in π_out (a, b) :=
    fun a b => ModArithDynamics.relabelFoldTarget_eq_relabelFoldedTarget π_in π_out (a, b)
  have hall6 :
      (∀ a b : ZMod p, ∀ y : ZMod q,
        foldModHead p q π_in π_out (quadLogits (fourierQuadMLP π_in) (a, b)) y =
          if y = relabelFoldedTarget π_in π_out (a, b) then (p : ℝ) else 0) ∧
      (∀ a b : ZMod p, ∀ y : ZMod q,
        foldModHead p q π_in π_out (attnLogits (fourierOneLayerAttn π_in) (a, b)) y =
          if y = relabelFoldedTarget π_in π_out (a, b) then (p : ℝ) else 0) ∧
      (∀ {L d : ℕ}, 1 ≤ L → 2 * p ≤ d → ∀ a b : ZMod p, ∀ y : ZMod q,
        foldModHead p q π_in π_out
          (depthLTransformerLogits (fourierDepthLTransformer L d π_in) (a, b)) y =
          if y = relabelFoldedTarget π_in π_out (a, b) then (p : ℝ) else 0) ∧
      (∀ a b : ZMod p, ∀ y : ZMod q,
        foldModHead p q π_in π_out (selectiveSSMLogits (fourierSelectiveSSM π_in) (a, b)) y =
          if y = relabelFoldedTarget π_in π_out (a, b) then (p : ℝ) else 0) ∧
      (∀ a b : ZMod p, ∀ y : ZMod q,
        foldModHead p q π_in π_out (ltiSSMLogits (fourierLTISSM π_in) (a, b)) y =
          if y = relabelFoldedTarget π_in π_out (a, b) then (p : ℝ) else 0) := by
    refine ⟨fun a b y => by rw [← halign]; exact quadMLP_foldMod_exact π_in π_out a b y,
      fun a b y => by rw [← halign]; exact oneLayerAttn_foldMod_exact π_in π_out a b y,
      fun hL hd a b y => by rw [← halign]; exact depthLTransformer_foldMod_exact hL hd π_in π_out a b y,
      fun a b y => by rw [← halign]; exact selectiveSSM_foldMod_exact π_in π_out a b y,
      fun a b y => by rw [← halign]; exact ltiSSM_foldMod_exact π_in π_out a b y⟩
  have hexact_arch : ∀ a b : ZMod p, ∀ y : ZMod q,
      tractableArchTask2Logits arch π_in π_out (a, b) y =
        if y = relabelFoldedTarget π_in π_out (a, b) then (p : ℝ) else 0 := by
    cases arch
    · exact hall6.1
    · exact hall6.2.1
    · exact hall6.2.2.2.1
  have hargmax_arch : ∀ a b : ZMod p, ∀ y : ZMod q, y ≠ relabelFoldedTarget π_in π_out (a, b) →
      tractableArchTask2Logits arch π_in π_out (a, b) y <
        tractableArchTask2Logits arch π_in π_out (a, b) (relabelFoldedTarget π_in π_out (a, b)) := by
    intro a b y hy
    rw [hexact_arch a b y, hexact_arch a b (relabelFoldedTarget π_in π_out (a, b))]
    simp [hy, hp_pos]
  constructor
  · refine ⟨hexact_arch, hargmax_arch, hall6, ?_, foldModMatrix_nnz p q π_in π_out,
      ⟨hcomp.1, hcomp.2.1⟩, hcost2.1, hcost2.2.1,
      fun U h α hα hex => linear_readout_width_lower_bound_oneHot π_in U h α hα hex⟩
    intro L m hL hm
    have hgr := deepReLUMLP_foldMod_grammar_exact (p := p) (q := q) hL hm π_in π_out
    refine ⟨fun a b y => by rw [← halign]; exact hgr.1 a b y, hgr.2.1, hgr.2.2⟩
  · intro t ht_eps ht_cls
    cases arch
    · have hgd := quadMLP_gd_exact_convergence_task2 π_in π_out hwd hr0 hr1 hε t ht_eps ht_cls
      exact ⟨hgd.1, hgd.2.2⟩
    · exact transformer_gd_exact_convergence_task2 π_in π_out hwd hr0 hr1 hε t ht_eps ht_cls
    · exact selectiveSSM_gd_exact_convergence_task2 π_in π_out hwd hr0 hr1 hε t ht_eps ht_cls

/-- Pillar 3 theorem for Task 2: all-4-optimizer `(π_in, π_out)`-gauge equivariance, strict Task-2
Fourier vs. lookup `L₂²` separation, and exact 4-point rectangle + NTK/additive failure. -/
theorem task2_implicit_bias_theorem {p q : ℕ} [NeZero p] [NeZero q]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) :
    Task2ImplicitBiasAndEquivariance p q π_in π_out := by
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  have hndvd : ¬ (q ∣ p) := not_dvd_of_prime_lt p q hp hq hqp
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_ge2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  refine ⟨?_, folded_fourier_l2NormSq_lt_lookup_l2NormSq hp2 π_in π_out,
    foldedModAdd_rect_nonadditive hq2 hqp π_in π_out, ?_, ?_⟩
  · intro m n η β wd β₁ β₂ ε_a σ σ' dℓ hdℓ S θ₀ mst₀ ast₀ t
    exact folded_all_four_optimizers_gauge_equivariant η β wd β₁ β₂ ε_a σ σ' hdℓ
      π_in π_out S θ₀ mst₀ ast₀ t
  · intro u v
    have hntk := (ntk_additive_cannot_fit_foldedModAdd hq2 hqp hndvd π_in π_out u v).1
    have hstrong : ((p : ℝ) - 1) / (2 * (p : ℝ)) ≤
        (1 / ((p : ℝ) ^ 2)) *
          ∑ a : ZMod p, ∑ b : ZMod p, ∑ y : ZMod q,
            (u y a + v y b - oneHot (relabelFoldedTarget π_in π_out (a, b)) y) ^ 2 := by
      have hlhs : ((p : ℝ) - 1) / (2 * (p : ℝ)) =
          (1 / ((p : ℝ) ^ 2)) * ((p : ℝ) * ((p : ℝ) - 1) / 2) := by
        field_simp [hp_pos.ne']
      rw [hlhs]
      exact mul_le_mul_of_nonneg_left hntk (by positivity)
    have hrect : 1 / (4 * (p : ℝ) ^ 2) ≤ ((p : ℝ) - 1) / (2 * (p : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact ⟨le_trans hrect hstrong, hstrong⟩
  · intro u v
    have hmis := (ntk_additive_cannot_fit_foldedModAdd hq2 hqp hndvd π_in π_out u v).2
    exact ⟨by omega, hmis⟩

/-- Pillar 4 theorem for Task 2: multi-step frozen-backbone linear-head spectral GD convergence on
Task 2 for `arch`, Momentum-SGD contraction, AdamW vs. Adam spurious-mode separation, and decoupled
2-stage oracle-supervised modular representation emergence from strictly non-uniform Stage-1 init
`nonUniformBalancedInit p a_lo a_hi` (`cosSim(t₁ = 0) < 1` rising to `≥ 1 - ε`). -/
theorem task2_dynamics_theorem (arch : TractableArch) {p q : ℕ} [NeZero p] [NeZero q]
    (hp2 : 2 ≤ p) (hq1 : 1 ≤ q)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    {η wd a_lo a_hi ε : ℝ}
    (hη0 : 0 < η) (hη_half : η ≤ 1 / 2)
    (hwd0 : 0 < wd) (hηwd : η * (1 + wd) < 1)
    (ha_lo : 0 < a_lo) (ha_lt : a_lo < a_hi) (ha_hi_sq : a_hi ^ 2 < 1 / 2)
    (hε0 : 0 < ε) (hε_le : ε ≤ 1 / (6 * (p : ℝ))) :
    Task2DynamicsAndEmergence arch p q π_in π_out η wd a_lo a_hi ε := by
  have hwd_nn : 0 ≤ wd := le_of_lt hwd0
  have hr0 : 0 < η * (1 + wd) := mul_pos hη0 (by linarith)
  have hηwd0 : 0 < η * wd := mul_pos hη0 hwd0
  have hηwd1 : η * wd < 1 := by nlinarith
  have harch := (task2_predict_for_arch arch hp2 hq1 π_in π_out hwd_nn hr0 hηwd hε0).2
  have hfeat := tractableArchFeatures_eq_fourierFeatureMap arch π_in
  have hG : SpectralProjGram (tractableArchFeatures arch π_in) (fourierSymProj (p := p)) 1 := by
    rw [hfeat]
    exact fourierFeatureMap_isSpectralProjGram π_in
  have hreal : ∀ x y, (if y = relabelFoldedTarget π_in π_out x then (1 : ℝ) else 0) =
      spectralPred (tractableArchFeatures arch π_in) (fourierTask2Readout π_in π_out) x y := by
    intro x y
    rw [hfeat]
    exact fourierTask2Readout_realizes π_in π_out x y
  have hmin : ∀ k : Fin p, a_lo ≤ (nonUniformBalancedInit p a_lo a_hi).a k := by
    intro k; dsimp only [nonUniformBalancedInit]; split_ifs
    · exact le_rfl
    · exact le_of_lt ha_lt
  have hmax : ∀ k : Fin p, (nonUniformBalancedInit p a_lo a_hi).a k ≤ a_hi := by
    intro k; dsimp only [nonUniformBalancedInit]; split_ifs
    · exact le_of_lt ha_lt
    · exact le_rfl
  refine ⟨harch, ?_, ?_, fun x => nonUniformBalancedInit_cosSim_lt_one hp2 π_in ha_lo ha_lt x, ?_⟩
  · intro β hβ0 hβ1 hκ
    have hproj0 : ∀ y : ZMod q, fourierSymProj (fun _ : Fin (2 * p) => (0 : ℝ)) =
        fun _ : Fin (2 * p) => (0 : ℝ) := by
      intro _
      funext i
      unfold fourierSymProj
      dsimp only
      split_ifs <;> norm_num
    obtain ⟨C, hCnn, hC⟩ := spectral_momentum_multiStep_convergence hG
      (W_star := fourierTask2Readout π_in π_out) (fourierTask2Readout_proj π_in π_out) hreal
      hwd_nn hη0 hβ0 hβ1 hκ (fun _ _ => 0) (fun _ _ => 0) hproj0 hproj0
    exact ⟨C, hCnn, fun t y j => (hC t y j).1⟩
  · intro β₁ β₂ ε_a grad st₀ j hzero hm0 hv0
    have hdec := adamW_spurious_mode_decay η wd β₁ β₂ ε_a grad st₀ j hzero hm0 hv0 hηwd0 hηwd1
    refine ⟨fun t => ⟨(hdec.1 t).1,
      adam_spurious_mode_persistence η β₁ β₂ ε_a grad st₀ j hzero hm0 hv0 t⟩, hdec.2⟩
  · intro M₀ η₂ B₂ hη₂_pos hη₂_lt hB₂_nn hM₀ t₁ t₂ ht₁ ht₂
    exact internal_twoStage_folded_rep_emergence_task2 π_in π_out
      (nonUniformBalancedInit p a_lo a_hi) M₀
      (a_min := a_lo) (a_max := a_hi) (ε₁ := ε) (ε₂ := ε)
      (fun _ => rfl) hη0 hη_half ha_lo hmin hmax ha_hi_sq
      hε0 hε_le hη₂_pos hη₂_lt hB₂_nn hM₀ hε0 hε_le t₁ t₂ ht₁ ht₂

/-- Pillar 5 theorem for Task 2: complete all-4-sampling sharp `[L_R, U_R]` brackets (using the
non-vacuous sub-table `folded_withoutReplacement_pac_bound` for WoR) and algorithm-independent
minimax risk lower bounds (`≥ q / (2 p²)`). -/
theorem task2_sampling_theorem {p q : ℕ} [NeZero p] [NeZero q]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hp17 : 17 ≤ p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    Task2SamplingBrackets p q π_in π_out δ := by
  have hp5 : 5 ≤ p := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n S hG ε_pac hε0 _ hsample
    exact folded_withoutReplacement_pac_bound hp hq hqp π_in π_out hG hε0 hδ0 hsample
  · intro n hn_small S hS A
    exact ⟨folded_withoutReplacement_minimax_exact_recovery_lower_bound
        hp hq hqp hp17 π_out hn_small S hS A,
      folded_withoutReplacement_minimax_risk_lower_bound
        hp hq hqp hp17 π_out hn_small S hS A⟩
  · intro n Δ hΔ hsep hsample
    exact folded_iid_exact_recovery_bound hp hq hqp π_in π_out n hΔ hδ0 hsep hsample
  · intro n hn2 hn S hS h hpos hlt
    exact folded_withoutReplacement_lt_iid_zero_empErr π_in π_out hn2 hn hS h hpos hlt
  · intro n hn_small A
    exact ⟨folded_iid_minimax_exact_recovery_lower_bound hp hq hqp hp17 π_out hn_small A,
      folded_iid_minimax_risk_lower_bound hp hq hqp hp17 π_out hn_small A⟩
  · intro n Q ε_c S hG Δ hΔ hε hsample
    exact folded_contaminated_minEmpErr_recovery_bound hp hq hqp π_in π_out hG hΔ hε hδ0 hδ1 hsample
  · intro n ε_c hε_lo hε_hi
    exact folded_contaminated_breakdown_leCam_lower_bound hp hq hqp hp5 π_in π_out n hε_lo hε_hi
  · intro n sel S hG c hc0 hc1 hlow Δ hΔ hsep hsample
    exact folded_selectionBiased_recovery_bound hp hq hqp π_in π_out hG hc0 hc1 hlow hΔ hδ0 hsep hsample
  · intro n u v huv sel S₁ S₂ hblind hG₁ hS₂
    exact ⟨(folded_selectionBiased_blindSpot_eq π_in π_out hblind hG₁ hS₂).2.2,
      fun A => folded_selectionBiased_blindSpot_lower_bound hp hq hqp hp5 π_in π_out huv hblind hG₁ hS₂ A⟩

/-- Pillar 6 theorem for Task 2: Task 1's `GroupLawTester` strictly rejects Task 2 (`rej ≥ 1 / p³`),
while `FoldedModTester` achieves exact characterization, `(π_in, π_out)`-invariance, completeness,
Hoeffding localization, `NearTransfer`, white-box composed-arch checkability, and sample-access
IID-vs-mixture untestability. -/
theorem task2_bridge_theorem {p q : ℕ} [NeZero p] [NeZero q]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) :
    Task2BridgeGuarantees p q π_in π_out := by
  have hrej_all := groupLawTester_rejects_all_foldedHypothesisClass hqp
    (show relabelFoldedTarget π_in π_out ∈ foldedHypothesisClass p q from ⟨(π_in, π_out), rfl⟩)
  have hrej_base := groupLawTester_rejects_foldedModAdd (p := p) (qMod := q) hqp
  have hsound := foldedStructuralCheck_sound_for_all_perm hp hq hqp π_in π_out
  refine ⟨⟨hrej_all.2, hrej_base.2.2⟩,
    fun f => mem_foldedHypothesisClass_iff_forall_foldedStructuralCheck hp hq hqp f,
    ⟨fun f => rej_foldedStructuralCheck_relabelFoldedOp π_in π_out f,
      hsound.2.1,
      fun τ hτ m => (foldedModTester_complete hp hq hqp ⟨(π_in, π_out), rfl⟩ hτ m).2⟩,
    fun f τ t ht m => locate_foldedMod_prime hp hq hqp f ht m,
    foldedCommCheck_localToGlobal_half, ?_, ?_, ?_⟩
  · intro O Θ U _ n θ b B hB0 ε_n hε_n s hs hreg hret
    exact foldedMod_risk_le_of_near hB0 hε_n hs hreg hret
  · intro n Θ ps₁ ps₂ σ τ ρ s t₁ t₂ model harch k w B₁ B₂ hchk state params grads
    exact foldedMod_composed_arch_whitebox_checkable π_in π_out t₁ t₂ model harch
      k w B₁ B₂ hchk state params grads
  · intro n M _ S hM hS φ hφ hφ1 α hLevel
    exact foldedMod_iid_vs_mixture_untestable hM hS hφ hφ1 hLevel

/-- **Task 2 Unified End-to-End Predictive Theorem (`task2_predictive_theorem`):**
given distinct primes `q < p` with `17 ≤ p`, unknown input/output permutations `(π_in, π_out)`,
tractable architecture `arch ∈ R_solved`, and valid hyperparameters `(δ, η, wd, a_lo, a_hi, ε)`
with strictly non-uniform Stage-1 init `0 < a_lo < a_hi` (`a_hi² < 1/2`), proves all six
quantitative pillars for composed modular arithmetic `((a + b) mod p) mod q` on the restricted
tractable slice `R_solved` simultaneously with zero `sorry` and strictly standard axioms. -/
theorem task2_predictive_theorem {p q : ℕ} [NeZero p] [NeZero q]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hp17 : 17 ≤ p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (arch : TractableArch) {δ η wd a_lo a_hi ε : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hη0 : 0 < η) (hη_half : η ≤ 1 / 2)
    (hwd0 : 0 < wd) (hηwd : η * (1 + wd) < 1)
    (ha_lo : 0 < a_lo) (ha_lt : a_lo < a_hi) (ha_hi_sq : a_hi ^ 2 < 1 / 2)
    (hε0 : 0 < ε) (hε_le : ε ≤ 1 / (6 * (p : ℝ))) :
    Task2PredictiveCert arch p q π_in π_out δ η wd a_lo a_hi ε where
  identifiability := task2_identifiability_theorem hp hq hqp (by omega) π_in π_out
  architecture := (task2_predict_for_arch arch (by omega) hq.one_le π_in π_out
    (le_of_lt hwd0) (mul_pos hη0 (by linarith)) hηwd hε0).1
  implicitBias := task2_implicit_bias_theorem hp hq hqp π_in π_out
  dynamics := task2_dynamics_theorem arch (by omega) hq.one_le π_in π_out
    hη0 hη_half hwd0 hηwd ha_lo ha_lt ha_hi_sq hε0 hε_le
  sampling := task2_sampling_theorem hp hq hqp hp17 π_in π_out hδ0 hδ1
  bridge := task2_bridge_theorem hp hq hqp π_in π_out

/-! ## Section 4: Concrete Joint Non-Vacuity Instantiations & Typed Open Frontier (`status = "open"`) -/

/-- **Concrete Joint Non-Vacuity Instantiation (`p = 17, q = 3`):**
simultaneously instantiates BOTH `task1_predictive_theorem` and `task2_predictive_theorem` across
ALL THREE tractable architectures (`quadMLP`, `oneLayerAttention`, `selectiveSSM`) with strictly
non-uniform initialization `(a_lo = 1/4, a_hi = 1/2)` (forcing `cosSim(t = 0) < 1` strictly before
training) together with a jointly-measurable `WellPosedSetting` witness on `(p = 17, q = 3)`. -/
theorem task1_and_task2_nonvacuous_witness :
    WellPosedSetting (foldedModAddSetting 17 3 1 1 1) ∧
    ∀ arch : TractableArch,
      Task1PredictiveCert arch 17 (1 : Equiv.Perm (ZMod 17))
        (1 / 10) (1 / 4) (1 / 2) (1 / 4) (1 / 2) (1 / 200) ∧
      Task2PredictiveCert arch 17 3
        (1 : Equiv.Perm (ZMod 17)) (1 : Equiv.Perm (ZMod 3))
        (1 / 10) (1 / 4) (1 / 2) (1 / 4) (1 / 2) (1 / 200) := by
  have hp17 : Nat.Prime 17 := by decide
  have hq3 : Nat.Prime 3 := by decide
  have hqp : 3 < 17 := by omega
  have hwp : WellPosedSetting (foldedModAddSetting 17 3 1 1 1) :=
    foldedModAddSetting_wellPosed 17 3 1 1 le_rfl (by omega)
  refine ⟨hwp, fun arch => ⟨?_, ?_⟩⟩
  · exact task1_predictive_theorem hp17 le_rfl (1 : Equiv.Perm (ZMod 17)) arch
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · exact task2_predictive_theorem hp17 hq3 hqp le_rfl
      (1 : Equiv.Perm (ZMod 17)) (1 : Equiv.Perm (ZMod 3)) arch
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)

private theorem factorial_le_pow_self_p67 (m : ℕ) : m.factorial ≤ m ^ m := by
  have haux : ∀ k : ℕ, k ≤ m → k.factorial ≤ m ^ k := by
    intro k hk
    induction k with
    | zero => simp
    | succ j ih =>
      rw [Nat.factorial_succ, pow_succ']
      exact Nat.mul_le_mul hk (ih (Nat.le_of_succ_le hk))
  exact haux m le_rfl

private theorem task1_p67_requiredSamples_le_4300 :
    task1RequiredSamples .withoutReplacement 67 (1 / 10) ≤ (4300 : ℝ) := by
  unfold task1RequiredSamples
  have he : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp8 : (4 * (67 : ℝ) / (1 / 10)) < Real.exp 8 := by
    calc (4 * (67 : ℝ) / (1 / 10)) = 2680 := by norm_num
      _ < (2.718 : ℝ) ^ 8 := by norm_num
      _ < (Real.exp 1) ^ 8 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
      _ = Real.exp 8 := by rw [← Real.exp_nat_mul]; norm_num
  have hlog8 : Real.log (4 * (67 : ℝ) / (1 / 10)) < 8 := by
    have h := Real.log_lt_log (by norm_num) hexp8
    rwa [Real.log_exp] at h
  linarith

private theorem task2_p67_requiredSamples_le_3500 :
    task2RequiredSamples .withoutReplacement 67 3 (1 / 10) (1 / 10) ≤ (3500 : ℝ) := by
  unfold task2RequiredSamples
  have he : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp4 : (30 : ℝ) < Real.exp 4 := by
    calc (30 : ℝ) < (2.718 : ℝ) ^ 4 := by norm_num
      _ < (Real.exp 1) ^ 4 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
      _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
  have hexp5 : (67 : ℝ) < Real.exp 5 := by
    calc (67 : ℝ) < (2.718 : ℝ) ^ 5 := by norm_num
      _ < (Real.exp 1) ^ 5 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
      _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
  have hlog30 : Real.log 30 < 4 := by
    have h := Real.log_lt_log (by norm_num) hexp4
    rwa [Real.log_exp] at h
  have hlog67 : Real.log 67 < 5 := by
    have h := Real.log_lt_log (by norm_num) hexp5
    rwa [Real.log_exp] at h
  have hcard_nat : (Nat.factorial 67 * Nat.factorial 3) / 2 ≤ 3 * 67 ^ 67 := by
    have hf3 : Nat.factorial 3 = 6 := by decide
    have hf67 : Nat.factorial 67 ≤ 67 ^ 67 := factorial_le_pow_self_p67 67
    rw [hf3]
    omega
  have hcard_pos : (0 : ℝ) < (((Nat.factorial 67 * Nat.factorial 3) / 2 : ℕ) : ℝ) := by
    have h1 : 1 ≤ Nat.factorial 67 := Nat.factorial_pos 67
    have hf3 : Nat.factorial 3 = 6 := by decide
    have hdiv : 1 ≤ (Nat.factorial 67 * Nat.factorial 3) / 2 := by rw [hf3]; omega
    exact_mod_cast (by omega : 0 < (Nat.factorial 67 * Nat.factorial 3) / 2)
  have harg_le :
      (((Nat.factorial 67 * Nat.factorial 3) / 2 : ℕ) : ℝ) / (1 / 10) ≤
        (30 : ℝ) * (67 : ℝ) ^ (67 : ℕ) := by
    have hcardR : (((Nat.factorial 67 * Nat.factorial 3) / 2 : ℕ) : ℝ) ≤
        (3 : ℝ) * (67 : ℝ) ^ (67 : ℕ) := by
      exact_mod_cast hcard_nat
    linarith
  have hlog_le :
      Real.log ((((Nat.factorial 67 * Nat.factorial 3) / 2 : ℕ) : ℝ) / (1 / 10)) ≤ 339 := by
    calc Real.log ((((Nat.factorial 67 * Nat.factorial 3) / 2 : ℕ) : ℝ) / (1 / 10))
        ≤ Real.log ((30 : ℝ) * (67 : ℝ) ^ (67 : ℕ)) :=
          Real.log_le_log (div_pos hcard_pos (by norm_num)) harg_le
      _ = Real.log 30 + (67 : ℕ) * Real.log 67 := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      _ ≤ 339 := by norm_num at hlog30 hlog67 ⊢; linarith
  linarith

/-- Concrete size-4300 without-replacement dataset law for Task 1 on `ZMod 67` (`4300 < 67²`). -/
def task1P67WoRLaw : Measure (Fin 4300 → (ZMod 67 × ZMod 67) × ZMod 67) :=
  (uniformOn {x : Fin 4300 → ZMod 67 × ZMod 67 | Function.Injective x}).bind
    (Sampling.labelled (relabelTask (p := 67) 1))

/-- **Concrete Sub-Table Non-Vacuity of Task 1 `distance_stratified_recovery_bound` at `p = 67`:**
at `n = 4300 < 67² = 4489` and `δ = 1 / 10`, the without-replacement sample requirement
`8 * 67 * log (4 * 67 * 10) ≤ 4300 < 67²` holds strictly below the full table size and yields
failure probability `≤ 1 / 10` on `task1P67WoRLaw`. -/
theorem task1_p67_wor_nonvacuous :
    task1RequiredSamples .withoutReplacement 67 (1 / 10) ≤ (4300 : ℝ) ∧
    4300 < 67 * 67 ∧
    task1P67WoRLaw {d | ∃ f ∈ hypothesisClass 67, f ≠ relabelTarget (p := 67) 1 ∧
        ∀ i, f (d i).1 = (d i).2} ≤ ENNReal.ofReal (1 / 10) := by
  have hreq := task1_p67_requiredSamples_le_4300
  have hlt : 4300 < 67 * 67 := by decide
  refine ⟨hreq, hlt, ?_⟩
  exact distance_stratified_recovery_bound (p := 67) (by omega) (1 : Equiv.Perm (ZMod 67))
    (n := 4300) (by omega) (by norm_num) (by norm_num) rfl hreq

/-- **Concrete Sub-Table Non-Vacuity of Task 2 `folded_withoutReplacement_pac_bound` at `p = 67, q = 3`:**
at `n = 3500 < 67² = 4489`, `ε = 1 / 10`, and `δ = 1 / 10`, the PAC sample requirement
`10 * log (((67! * 3!) / 2) * 10) ≤ 3500 < 67²` holds strictly below the full table size and yields
generalization failure probability `≤ 1 / 10` on `foldedWithoutReplacementLaw 67 3 1 1 3500`. -/
theorem task2_p67_wor_pac_nonvacuous :
    task2RequiredSamples .withoutReplacement 67 3 (1 / 10) (1 / 10) ≤ (3500 : ℝ) ∧
    3500 < 67 * 67 ∧
    GuardedWithoutReplacement (relabelFoldedTask (p := 67) (q := 3) 1 1)
      (foldedWithoutReplacementLaw 67 3 1 1 3500) ∧
    foldedWithoutReplacementLaw 67 3 1 1 3500
      {d | ∃ h ∈ foldedHypothesisClass 67 3, (∀ i, h (d i).1 = (d i).2) ∧
          (1 / 10 : ℝ) < foldedDisagreeFrac h (relabelFoldedTarget (p := 67) (q := 3) 1 1)} ≤
      ENNReal.ofReal (1 / 10) := by
  have hp67 : Nat.Prime 67 := by decide
  have hq3 : Nat.Prime 3 := by decide
  have hqp : 3 < 67 := by omega
  have hreq := task2_p67_requiredSamples_le_3500
  have hlt : 3500 < 67 * 67 := by decide
  have hG : GuardedWithoutReplacement (relabelFoldedTask (p := 67) (q := 3) 1 1)
      (foldedWithoutReplacementLaw 67 3 1 1 3500) :=
    foldedWithoutReplacementLaw_guarded 1 1 (by omega) (by omega)
  refine ⟨hreq, hlt, hG, ?_⟩
  exact folded_withoutReplacement_pac_bound hp67 hq3 hqp 1 1 hG (by norm_num) (by norm_num) hreq

/-- **Concrete Sub-Table Non-Vacuity Witness on `(p = 67, q = 3, δ = 1 / 10)` (`task1_and_task2_nonvacuous_p67_witness`):**
instantiates BOTH `task1_predictive_theorem` and `task2_predictive_theorem` across ALL THREE
tractable architectures on `(p = 67, q = 3)` with strictly non-uniform init `(a_lo = 1/4, a_hi = 1/2)`
AND explicitly certifies that BOTH Task 1's `distance_stratified_recovery_bound`
(`8 * 67 * log (4 * 67 * 10) ≤ 67²`) and Task 2's `folded_withoutReplacement_pac_bound`
(`10 * log (((67! * 3!) / 2) * 10) ≤ 67²`) hold strictly below the full table size `67² = 4489`. -/
theorem task1_and_task2_nonvacuous_p67_witness :
    WellPosedSetting (foldedModAddSetting 67 3 1 1 3500) ∧
    task1RequiredSamples .withoutReplacement 67 (1 / 10) ≤ ((67 * 67 : ℕ) : ℝ) ∧
    task2RequiredSamples .withoutReplacement 67 3 (1 / 10) (1 / 10) ≤ ((67 * 67 : ℕ) : ℝ) ∧
    ∀ arch : TractableArch,
      Task1PredictiveCert arch 67 (1 : Equiv.Perm (ZMod 67))
        (1 / 10) (1 / 4) (1 / 2) (1 / 4) (1 / 2) (1 / 600) ∧
      Task2PredictiveCert arch 67 3
        (1 : Equiv.Perm (ZMod 67)) (1 : Equiv.Perm (ZMod 3))
        (1 / 10) (1 / 4) (1 / 2) (1 / 4) (1 / 2) (1 / 600) := by
  have hp67 : Nat.Prime 67 := by decide
  have hq3 : Nat.Prime 3 := by decide
  have hqp : 3 < 67 := by omega
  have hp17 : 17 ≤ 67 := by omega
  have hwp : WellPosedSetting (foldedModAddSetting 67 3 1 1 3500) :=
    foldedModAddSetting_wellPosed 67 3 1 1 (by omega) (by omega)
  have ht1 : task1RequiredSamples .withoutReplacement 67 (1 / 10) ≤ ((67 * 67 : ℕ) : ℝ) := by
    have h := task1_p67_requiredSamples_le_4300
    have h4300 : (4300 : ℝ) ≤ ((67 * 67 : ℕ) : ℝ) := by norm_num
    linarith
  have ht2 : task2RequiredSamples .withoutReplacement 67 3 (1 / 10) (1 / 10) ≤ ((67 * 67 : ℕ) : ℝ) := by
    have h := task2_p67_requiredSamples_le_3500
    have h3500 : (3500 : ℝ) ≤ ((67 * 67 : ℕ) : ℝ) := by norm_num
    linarith
  refine ⟨hwp, ht1, ht2, fun arch => ⟨?_, ?_⟩⟩
  · exact task1_predictive_theorem hp67 hp17 (1 : Equiv.Perm (ZMod 67)) arch
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · exact task2_predictive_theorem hp67 hq3 hqp hp17
      (1 : Equiv.Perm (ZMod 67)) (1 : Equiv.Perm (ZMod 3)) arch
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)

/-! ### Formally Typed Open Frontier Conjectures (ZERO `sorry`, registered as `status = "open"`) -/

/-- Strict unique-argmax classification predicate on a finite logit vector `z : Y → ℝ`. -/
def isUniqueArgmax {Y : Type*} (z : Y → ℝ) (y : Y) : Prop :=
  ∀ c : Y, c ≠ y → z c < z y

/-- Exact population 0-1 classification error fraction of a logit predictor on `ZMod p × ZMod p`. -/
def popZeroOneErr {p q : ℕ} [NeZero p]
    (logitsFn : ZMod p × ZMod p → ZMod q → ℝ) (target : ZMod p × ZMod p → ZMod q) : ℝ :=
  ((Finset.univ.filter fun x : ZMod p × ZMod p => ¬ isUniqueArgmax (logitsFn x) (target x)).card : ℝ) /
    ((p * p : ℕ) : ℝ)

/-- Exact empirical 0-1 classification error fraction of a logit predictor on an `n`-sample dataset. -/
def trainZeroOneErr {p q n : ℕ}
    (logitsFn : ZMod p × ZMod p → ZMod q → ℝ)
    (d : Fin n → (ZMod p × ZMod p) × ZMod q) : ℝ :=
  ((Finset.univ.filter fun i : Fin n => ¬ isUniqueArgmax (logitsFn (d i).1) (d i).2).card : ℝ) /
    (n : ℝ)

/-- Globally smooth SiLU (Swish) activation `u ↦ u / (1 + exp (-u))`, ensuring every parameter
coordinate of `DeepSmoothMLPParams` has a unique exact `HasDerivAt` partial derivative everywhere. -/
def smoothSiLU (u : ℝ) : ℝ :=
  u / (1 + Real.exp (-u))

/-- Global real differentiability of `smoothSiLU`. -/
theorem smoothSiLU_differentiable : Differentiable ℝ smoothSiLU := by
  intro u
  have hden : 1 + Real.exp (-u) ≠ 0 := by positivity
  exact differentiableAt_id.div
    ((Real.differentiableAt_exp.comp u differentiableAt_id.neg).const_add 1) hden

/-- Euclidean parameter coordinates of an arbitrary-depth `L`-layer (`L ≥ 2`), width-`m` smooth
one-hot MLP with input pairs in `ZMod p × ZMod p` and `q` output classes:
* `θ.1 = (W_in1, W_in2, b_in)`: input token embeddings on `ZMod p` and input-layer bias,
* `θ.2.1 : Fin (L - 2) → (Fin m → Fin m → ℝ) × (Fin m → ℝ)`: hidden-to-hidden layer weights/biases,
* `θ.2.2 = (U, b_out)`: final linear readout weights and output biases on `ZMod q`.
Inherits Mathlib's canonical Borel `MeasurableSpace`. -/
abbrev DeepSmoothMLPParams (p q L m : ℕ) : Type :=
  ((Fin m → ZMod p → ℝ) × (Fin m → ZMod p → ℝ) × (Fin m → ℝ)) ×
  (Fin (L - 2) → (Fin m → Fin m → ℝ) × (Fin m → ℝ)) ×
  ((ZMod q → Fin m → ℝ) × (ZMod q → ℝ))

/-- Recursive forward application of `k` smooth hidden-to-hidden layers `h ↦ σ (W_ℓ h + b_ℓ)`. -/
def applySmoothHiddenLayers {m : ℕ} (σ : ℝ → ℝ) :
    {k : ℕ} → (Fin k → (Fin m → Fin m → ℝ) × (Fin m → ℝ)) → (Fin m → ℝ) → (Fin m → ℝ)
  | 0, _, h => h
  | k + 1, layers, h =>
      let hPrev := applySmoothHiddenLayers σ (fun i : Fin k => layers i.castSucc) h
      let last := layers (Fin.last k)
      fun j => σ ((∑ r : Fin m, last.1 j r * hPrev r) + last.2 j)

/-- Forward penultimate hidden representation `h_{L-1}(x) ∈ ℝ^m` of an `L`-layer smooth MLP. -/
def deepSmoothMLPPenultimate {p q L m : ℕ} (σ : ℝ → ℝ)
    (θ : DeepSmoothMLPParams p q L m) (x : ZMod p × ZMod p) : Fin m → ℝ :=
  let h0 : Fin m → ℝ := fun j => σ (θ.1.1 j x.1 + θ.1.2.1 j x.2 + θ.1.2.2 j)
  applySmoothHiddenLayers σ θ.2.1 h0

/-- Forward output logits `ZMod q → ℝ` of an `L`-layer smooth MLP with parameters `θ`. -/
def deepSmoothMLPLogits {p q L m : ℕ} (σ : ℝ → ℝ)
    (θ : DeepSmoothMLPParams p q L m) (x : ZMod p × ZMod p) (y : ZMod q) : ℝ :=
  let h := deepSmoothMLPPenultimate σ θ x
  (∑ j : Fin m, θ.2.2.1 y j * h j) + θ.2.2.2 y

/-- Empirical softmax cross-entropy loss of `DeepSmoothMLPParams p q L m` on a dataset `d`. -/
def deepSmoothMLPEmpCELoss {p q L m n : ℕ} [NeZero q] (σ : ℝ → ℝ)
    (d : Fin n → (ZMod p × ZMod p) × ZMod q) (θ : DeepSmoothMLPParams p q L m) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, softmaxCrossEntropyLoss (deepSmoothMLPLogits σ θ (d i).1) (d i).2

/-- Single-coordinate update helper for first input embedding `W_in1 j a`. -/
def setWIn1 {p q L m : ℕ} (θ : DeepSmoothMLPParams p q L m) (j : Fin m) (a : ZMod p) (w : ℝ) :
    DeepSmoothMLPParams p q L m :=
  ((fun j' a' => if j' = j ∧ a' = a then w else θ.1.1 j' a', θ.1.2.1, θ.1.2.2), θ.2.1, θ.2.2)

/-- Single-coordinate update helper for second input embedding `W_in2 j b`. -/
def setWIn2 {p q L m : ℕ} (θ : DeepSmoothMLPParams p q L m) (j : Fin m) (b : ZMod p) (w : ℝ) :
    DeepSmoothMLPParams p q L m :=
  ((θ.1.1, fun j' b' => if j' = j ∧ b' = b then w else θ.1.2.1 j' b', θ.1.2.2), θ.2.1, θ.2.2)

/-- Single-coordinate update helper for input bias `b_in j`. -/
def setBIn {p q L m : ℕ} (θ : DeepSmoothMLPParams p q L m) (j : Fin m) (w : ℝ) :
    DeepSmoothMLPParams p q L m :=
  ((θ.1.1, θ.1.2.1, fun j' => if j' = j then w else θ.1.2.2 j'), θ.2.1, θ.2.2)

/-- Single-coordinate update helper for hidden-layer weight `W_ℓ r c`. -/
def setWHid {p q L m : ℕ} (θ : DeepSmoothMLPParams p q L m)
    (ℓ : Fin (L - 2)) (r c : Fin m) (w : ℝ) : DeepSmoothMLPParams p q L m :=
  (θ.1, fun ℓ' => if ℓ' = ℓ then
      (fun r' c' => if r' = r ∧ c' = c then w else (θ.2.1 ℓ).1 r' c', (θ.2.1 ℓ).2)
    else θ.2.1 ℓ', θ.2.2)

/-- Single-coordinate update helper for hidden-layer bias `b_ℓ r`. -/
def setBHid {p q L m : ℕ} (θ : DeepSmoothMLPParams p q L m)
    (ℓ : Fin (L - 2)) (r : Fin m) (w : ℝ) : DeepSmoothMLPParams p q L m :=
  (θ.1, fun ℓ' => if ℓ' = ℓ then
      ((θ.2.1 ℓ).1, fun r' => if r' = r then w else (θ.2.1 ℓ).2 r')
    else θ.2.1 ℓ', θ.2.2)

/-- Single-coordinate update helper for output head weight `U y j`. -/
def setUOut {p q L m : ℕ} (θ : DeepSmoothMLPParams p q L m) (y : ZMod q) (j : Fin m) (w : ℝ) :
    DeepSmoothMLPParams p q L m :=
  (θ.1, θ.2.1, (fun y' j' => if y' = y ∧ j' = j then w else θ.2.2.1 y' j', θ.2.2.2))

/-- Single-coordinate update helper for output head bias `b_out y`. -/
def setBOut {p q L m : ℕ} (θ : DeepSmoothMLPParams p q L m) (y : ZMod q) (w : ℝ) :
    DeepSmoothMLPParams p q L m :=
  (θ.1, θ.2.1, (θ.2.2.1, fun y' => if y' = y then w else θ.2.2.2 y'))

/-- **Full-parameter exact calculus gradient predicate (`IsExactDeepSmoothGrad`):**
constrains EVERY SINGLE scalar parameter coordinate across ALL layers (`W_in1`, `W_in2`, `b_in`,
every hidden layer weight `W_ℓ` and bias `b_ℓ`, and output head `U`, `b_out`) via genuine
`HasDerivAt` — zero unconstrained gradient coordinates. -/
structure IsExactDeepSmoothGrad {p q L m n : ℕ} [NeZero q] (σ : ℝ → ℝ)
    (d : Fin n → (ZMod p × ZMod p) × ZMod q)
    (θ g : DeepSmoothMLPParams p q L m) : Prop where
  deriv_WIn1 : ∀ j a,
    HasDerivAt (fun w => deepSmoothMLPEmpCELoss σ d (setWIn1 θ j a w)) (g.1.1 j a) (θ.1.1 j a)
  deriv_WIn2 : ∀ j b,
    HasDerivAt (fun w => deepSmoothMLPEmpCELoss σ d (setWIn2 θ j b w)) (g.1.2.1 j b) (θ.1.2.1 j b)
  deriv_bIn : ∀ j,
    HasDerivAt (fun w => deepSmoothMLPEmpCELoss σ d (setBIn θ j w)) (g.1.2.2 j) (θ.1.2.2 j)
  deriv_WHid : ∀ ℓ r c,
    HasDerivAt (fun w => deepSmoothMLPEmpCELoss σ d (setWHid θ ℓ r c w))
      ((g.2.1 ℓ).1 r c) ((θ.2.1 ℓ).1 r c)
  deriv_bHid : ∀ ℓ r,
    HasDerivAt (fun w => deepSmoothMLPEmpCELoss σ d (setBHid θ ℓ r w))
      ((g.2.1 ℓ).2 r) ((θ.2.1 ℓ).2 r)
  deriv_UOut : ∀ y j,
    HasDerivAt (fun w => deepSmoothMLPEmpCELoss σ d (setUOut θ y j w))
      (g.2.2.1 y j) (θ.2.2.1 y j)
  deriv_bOut : ∀ y,
    HasDerivAt (fun w => deepSmoothMLPEmpCELoss σ d (setBOut θ y w))
      (g.2.2.2 y) (θ.2.2.2 y)

private theorem differentiableAt_applySmoothHiddenLayers {m : ℕ} {σ : ℝ → ℝ}
    (hσ : Differentiable ℝ σ) {k : ℕ}
    (layers_of : ℝ → Fin k → (Fin m → Fin m → ℝ) × (Fin m → ℝ))
    (h_of : ℝ → Fin m → ℝ) (w₀ : ℝ)
    (hL : ∀ ℓ r c, DifferentiableAt ℝ (fun w => (layers_of w ℓ).1 r c) w₀)
    (hb : ∀ ℓ r, DifferentiableAt ℝ (fun w => (layers_of w ℓ).2 r) w₀)
    (hh : ∀ j, DifferentiableAt ℝ (fun w => h_of w j) w₀) :
    ∀ j : Fin m, DifferentiableAt ℝ (fun w => applySmoothHiddenLayers σ (layers_of w) (h_of w) j) w₀ := by
  induction k with
  | zero => exact hh
  | succ k ih =>
    intro j
    have ih' := ih (fun w i => layers_of w i.castSucc)
      (fun ℓ r c => hL ℓ.castSucc r c) (fun ℓ r => hb ℓ.castSucc r)
    have hsum : DifferentiableAt ℝ
        (fun w => ∑ r : Fin m, (layers_of w (Fin.last k)).1 j r *
          applySmoothHiddenLayers σ (fun i => layers_of w i.castSucc) (h_of w) r) w₀ := by
      refine DifferentiableAt.fun_sum fun r _ => ?_
      exact (hL (Fin.last k) j r).mul (ih' r)
    exact (hσ _).comp w₀ (hsum.add (hb (Fin.last k) j))

private theorem differentiableAt_deepSmoothMLPEmpCELoss {p q L m n : ℕ} [NeZero q]
    {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    (d : Fin n → (ZMod p × ZMod p) × ZMod q)
    (θ_of : ℝ → DeepSmoothMLPParams p q L m) (w₀ : ℝ)
    (h1 : ∀ j a, DifferentiableAt ℝ (fun w => (θ_of w).1.1 j a) w₀)
    (h2 : ∀ j b, DifferentiableAt ℝ (fun w => (θ_of w).1.2.1 j b) w₀)
    (h3 : ∀ j, DifferentiableAt ℝ (fun w => (θ_of w).1.2.2 j) w₀)
    (h4 : ∀ ℓ r c, DifferentiableAt ℝ (fun w => ((θ_of w).2.1 ℓ).1 r c) w₀)
    (h5 : ∀ ℓ r, DifferentiableAt ℝ (fun w => ((θ_of w).2.1 ℓ).2 r) w₀)
    (h6 : ∀ y j, DifferentiableAt ℝ (fun w => (θ_of w).2.2.1 y j) w₀)
    (h7 : ∀ y, DifferentiableAt ℝ (fun w => (θ_of w).2.2.2 y) w₀) :
    DifferentiableAt ℝ (fun w => deepSmoothMLPEmpCELoss σ d (θ_of w)) w₀ := by
  have hpen : ∀ (x : ZMod p × ZMod p) (j : Fin m),
      DifferentiableAt ℝ (fun w => deepSmoothMLPPenultimate σ (θ_of w) x j) w₀ := by
    intro x j
    refine differentiableAt_applySmoothHiddenLayers hσ (fun w => (θ_of w).2.1)
      (fun w r => σ ((θ_of w).1.1 r x.1 + (θ_of w).1.2.1 r x.2 + (θ_of w).1.2.2 r)) w₀
      h4 h5 ?_ j
    intro r
    exact (hσ _).comp w₀ (((h1 r x.1).add (h2 r x.2)).add (h3 r))
  have hlog : ∀ (x : ZMod p × ZMod p) (y : ZMod q),
      DifferentiableAt ℝ (fun w => deepSmoothMLPLogits σ (θ_of w) x y) w₀ := by
    intro x y
    unfold deepSmoothMLPLogits
    refine (DifferentiableAt.fun_sum fun j _ => (h6 y j).mul (hpen x j)).add (h7 y)
  have hce : ∀ i : Fin n,
      DifferentiableAt ℝ (fun w => softmaxCrossEntropyLoss (deepSmoothMLPLogits σ (θ_of w) (d i).1) (d i).2) w₀ := by
    intro i
    unfold softmaxCrossEntropyLoss
    have hexp : DifferentiableAt ℝ
        (fun w => ∑ c : ZMod q, Real.exp (deepSmoothMLPLogits σ (θ_of w) (d i).1 c)) w₀ :=
      DifferentiableAt.fun_sum fun c _ => (Real.differentiableAt_exp).comp w₀ (hlog (d i).1 c)
    have hZpos : 0 < ∑ c : ZMod q, Real.exp (deepSmoothMLPLogits σ (θ_of w₀) (d i).1 c) :=
      Finset.sum_pos (fun c _ => Real.exp_pos _) ⟨0, Finset.mem_univ 0⟩
    exact (hexp.log (ne_of_gt hZpos)).sub (hlog (d i).1 (d i).2)
  unfold deepSmoothMLPEmpCELoss
  exact (DifferentiableAt.fun_sum fun i _ => hce i).const_mul (1 / (n : ℝ))

/-- **Kernel-Proved Non-Vacuity & Determinism of `IsExactDeepSmoothGrad`:**
for any globally differentiable activation `σ` (in particular `smoothSiLU`), EVERY dataset `d` and
EVERY parameter point `θ : DeepSmoothMLPParams p q L m` admits a **unique** exact full-parameter
gradient `g` satisfying `IsExactDeepSmoothGrad σ d θ g`, guaranteeing that the exact-gradient
quantifier in Open Frontier Conjectures 1 and 2 is 100% non-vacuous and fully determined across
every layer. -/
theorem exists_unique_exactDeepSmoothGrad {p q L m n : ℕ} [NeZero q]
    {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    (d : Fin n → (ZMod p × ZMod p) × ZMod q) (θ : DeepSmoothMLPParams p q L m) :
    ∃! g : DeepSmoothMLPParams p q L m, IsExactDeepSmoothGrad σ d θ g := by
  let g0 : DeepSmoothMLPParams p q L m :=
    ((fun j a => deriv (fun w => deepSmoothMLPEmpCELoss σ d (setWIn1 θ j a w)) (θ.1.1 j a),
      fun j b => deriv (fun w => deepSmoothMLPEmpCELoss σ d (setWIn2 θ j b w)) (θ.1.2.1 j b),
      fun j => deriv (fun w => deepSmoothMLPEmpCELoss σ d (setBIn θ j w)) (θ.1.2.2 j)),
     fun ℓ =>
       (fun r c => deriv (fun w => deepSmoothMLPEmpCELoss σ d (setWHid θ ℓ r c w)) ((θ.2.1 ℓ).1 r c),
        fun r => deriv (fun w => deepSmoothMLPEmpCELoss σ d (setBHid θ ℓ r w)) ((θ.2.1 ℓ).2 r)),
     (fun y j => deriv (fun w => deepSmoothMLPEmpCELoss σ d (setUOut θ y j w)) (θ.2.2.1 y j),
      fun y => deriv (fun w => deepSmoothMLPEmpCELoss σ d (setBOut θ y w)) (θ.2.2.2 y)))
  have hite : ∀ {P : Prop} [Decidable P] (c w₀ : ℝ),
      DifferentiableAt ℝ (fun w : ℝ => if P then w else c) w₀ := by
    intro P _ c w₀
    by_cases hP : P
    · simp only [hP, ↓reduceIte]; exact differentiableAt_id
    · simp only [hP, ↓reduceIte]; exact differentiableAt_const c
  have hg0 : IsExactDeepSmoothGrad σ d θ g0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j a
      exact (differentiableAt_deepSmoothMLPEmpCELoss hσ d (setWIn1 θ j a) (θ.1.1 j a)
        (fun j' a' => by dsimp only [setWIn1]; exact hite _ _)
        (fun _ _ => by dsimp only [setWIn1]; exact differentiableAt_const _)
        (fun _ => by dsimp only [setWIn1]; exact differentiableAt_const _)
        (fun _ _ _ => by dsimp only [setWIn1]; exact differentiableAt_const _)
        (fun _ _ => by dsimp only [setWIn1]; exact differentiableAt_const _)
        (fun _ _ => by dsimp only [setWIn1]; exact differentiableAt_const _)
        (fun _ => by dsimp only [setWIn1]; exact differentiableAt_const _)).hasDerivAt
    · intro j b
      exact (differentiableAt_deepSmoothMLPEmpCELoss hσ d (setWIn2 θ j b) (θ.1.2.1 j b)
        (fun _ _ => by dsimp only [setWIn2]; exact differentiableAt_const _)
        (fun j' b' => by dsimp only [setWIn2]; exact hite _ _)
        (fun _ => by dsimp only [setWIn2]; exact differentiableAt_const _)
        (fun _ _ _ => by dsimp only [setWIn2]; exact differentiableAt_const _)
        (fun _ _ => by dsimp only [setWIn2]; exact differentiableAt_const _)
        (fun _ _ => by dsimp only [setWIn2]; exact differentiableAt_const _)
        (fun _ => by dsimp only [setWIn2]; exact differentiableAt_const _)).hasDerivAt
    · intro j
      exact (differentiableAt_deepSmoothMLPEmpCELoss hσ d (setBIn θ j) (θ.1.2.2 j)
        (fun _ _ => by dsimp only [setBIn]; exact differentiableAt_const _)
        (fun _ _ => by dsimp only [setBIn]; exact differentiableAt_const _)
        (fun j' => by dsimp only [setBIn]; exact hite _ _)
        (fun _ _ _ => by dsimp only [setBIn]; exact differentiableAt_const _)
        (fun _ _ => by dsimp only [setBIn]; exact differentiableAt_const _)
        (fun _ _ => by dsimp only [setBIn]; exact differentiableAt_const _)
        (fun _ => by dsimp only [setBIn]; exact differentiableAt_const _)).hasDerivAt
    · intro ℓ r c
      refine (differentiableAt_deepSmoothMLPEmpCELoss hσ d (setWHid θ ℓ r c) ((θ.2.1 ℓ).1 r c)
        (fun _ _ => by dsimp only [setWHid]; exact differentiableAt_const _)
        (fun _ _ => by dsimp only [setWHid]; exact differentiableAt_const _)
        (fun _ => by dsimp only [setWHid]; exact differentiableAt_const _)
        ?_ ?_
        (fun _ _ => by dsimp only [setWHid]; exact differentiableAt_const _)
        (fun _ => by dsimp only [setWHid]; exact differentiableAt_const _)).hasDerivAt
      · intro ℓ' r' c'
        by_cases hℓ : ℓ' = ℓ
        · subst hℓ; simp only [setWHid, ↓reduceIte]; exact hite _ _
        · simp only [setWHid, hℓ, ↓reduceIte]; exact differentiableAt_const _
      · intro ℓ' r'
        by_cases hℓ : ℓ' = ℓ
        · subst hℓ; simp only [setWHid, ↓reduceIte]; exact differentiableAt_const _
        · simp only [setWHid, hℓ, ↓reduceIte]; exact differentiableAt_const _
    · intro ℓ r
      refine (differentiableAt_deepSmoothMLPEmpCELoss hσ d (setBHid θ ℓ r) ((θ.2.1 ℓ).2 r)
        (fun _ _ => by dsimp only [setBHid]; exact differentiableAt_const _)
        (fun _ _ => by dsimp only [setBHid]; exact differentiableAt_const _)
        (fun _ => by dsimp only [setBHid]; exact differentiableAt_const _)
        ?_ ?_
        (fun _ _ => by dsimp only [setBHid]; exact differentiableAt_const _)
        (fun _ => by dsimp only [setBHid]; exact differentiableAt_const _)).hasDerivAt
      · intro ℓ' r' c'
        by_cases hℓ : ℓ' = ℓ
        · subst hℓ; simp only [setBHid, ↓reduceIte]; exact differentiableAt_const _
        · simp only [setBHid, hℓ, ↓reduceIte]; exact differentiableAt_const _
      · intro ℓ' r'
        by_cases hℓ : ℓ' = ℓ
        · subst hℓ; simp only [setBHid, ↓reduceIte]; exact hite _ _
        · simp only [setBHid, hℓ, ↓reduceIte]; exact differentiableAt_const _
    · intro y j
      exact (differentiableAt_deepSmoothMLPEmpCELoss hσ d (setUOut θ y j) (θ.2.2.1 y j)
        (fun _ _ => by dsimp only [setUOut]; exact differentiableAt_const _)
        (fun _ _ => by dsimp only [setUOut]; exact differentiableAt_const _)
        (fun _ => by dsimp only [setUOut]; exact differentiableAt_const _)
        (fun _ _ _ => by dsimp only [setUOut]; exact differentiableAt_const _)
        (fun _ _ => by dsimp only [setUOut]; exact differentiableAt_const _)
        (fun y' j' => by dsimp only [setUOut]; exact hite _ _)
        (fun _ => by dsimp only [setUOut]; exact differentiableAt_const _)).hasDerivAt
    · intro y
      exact (differentiableAt_deepSmoothMLPEmpCELoss hσ d (setBOut θ y) (θ.2.2.2 y)
        (fun _ _ => by dsimp only [setBOut]; exact differentiableAt_const _)
        (fun _ _ => by dsimp only [setBOut]; exact differentiableAt_const _)
        (fun _ => by dsimp only [setBOut]; exact differentiableAt_const _)
        (fun _ _ _ => by dsimp only [setBOut]; exact differentiableAt_const _)
        (fun _ _ => by dsimp only [setBOut]; exact differentiableAt_const _)
        (fun _ _ => by dsimp only [setBOut]; exact differentiableAt_const _)
        (fun y' => by dsimp only [setBOut]; exact hite _ _)).hasDerivAt
  refine ⟨g0, hg0, fun g hg => ?_⟩
  rcases g with ⟨⟨w1, w2, bi⟩, hid, ⟨u, bo⟩⟩
  rcases g0 with ⟨⟨w10, w20, bi0⟩, hid0, ⟨u0, bo0⟩⟩
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext j a; exact (hg.deriv_WIn1 j a).unique (hg0.deriv_WIn1 j a)
  · funext j b; exact (hg.deriv_WIn2 j b).unique (hg0.deriv_WIn2 j b)
  · funext j; exact (hg.deriv_bIn j).unique (hg0.deriv_bIn j)
  · funext ℓ
    refine Prod.ext ?_ ?_
    · funext r c; exact (hg.deriv_WHid ℓ r c).unique (hg0.deriv_WHid ℓ r c)
    · funext r; exact (hg.deriv_bHid ℓ r).unique (hg0.deriv_bHid ℓ r)
  · funext y j; exact (hg.deriv_UOut y j).unique (hg0.deriv_UOut y j)
  · funext y; exact (hg.deriv_bOut y).unique (hg0.deriv_bOut y)

/-- Coordinatewise decoupled AdamW state on `DeepSmoothMLPParams p q L m`. -/
structure DeepSmoothMLPAdamWState (p q L m : ℕ) where
  params : DeepSmoothMLPParams p q L m
  m1 : DeepSmoothMLPParams p q L m
  v2 : DeepSmoothMLPParams p q L m
  step : ℕ

/-- One coordinatewise decoupled AdamW update on `DeepSmoothMLPAdamWState p q L m` driven by
exact gradient `g`. -/
def deepSmoothMLPAdamWStep {p q L m : ℕ} (η wd β₁ β₂ ε_a : ℝ)
    (g : DeepSmoothMLPParams p q L m) (st : DeepSmoothMLPAdamWState p q L m) :
    DeepSmoothMLPAdamWState p q L m :=
  let upd := adamWScalarUpdate η wd β₁ β₂ ε_a st.step
  { params :=
      ((fun j a => (upd (st.params.1.1 j a) (st.m1.1.1 j a) (st.v2.1.1 j a) (g.1.1 j a)).1,
        fun j b => (upd (st.params.1.2.1 j b) (st.m1.1.2.1 j b) (st.v2.1.2.1 j b) (g.1.2.1 j b)).1,
        fun j => (upd (st.params.1.2.2 j) (st.m1.1.2.2 j) (st.v2.1.2.2 j) (g.1.2.2 j)).1),
       fun i =>
         (fun r c => (upd ((st.params.2.1 i).1 r c) ((st.m1.2.1 i).1 r c) ((st.v2.2.1 i).1 r c) ((g.2.1 i).1 r c)).1,
          fun r => (upd ((st.params.2.1 i).2 r) ((st.m1.2.1 i).2 r) ((st.v2.2.1 i).2 r) ((g.2.1 i).2 r)).1),
       (fun y j => (upd (st.params.2.2.1 y j) (st.m1.2.2.1 y j) (st.v2.2.2.1 y j) (g.2.2.1 y j)).1,
        fun y => (upd (st.params.2.2.2 y) (st.m1.2.2.2 y) (st.v2.2.2.2 y) (g.2.2.2 y)).1))
    m1 :=
      ((fun j a => (upd (st.params.1.1 j a) (st.m1.1.1 j a) (st.v2.1.1 j a) (g.1.1 j a)).2.1,
        fun j b => (upd (st.params.1.2.1 j b) (st.m1.1.2.1 j b) (st.v2.1.2.1 j b) (g.1.2.1 j b)).2.1,
        fun j => (upd (st.params.1.2.2 j) (st.m1.1.2.2 j) (st.v2.1.2.2 j) (g.1.2.2 j)).2.1),
       fun i =>
         (fun r c => (upd ((st.params.2.1 i).1 r c) ((st.m1.2.1 i).1 r c) ((st.v2.2.1 i).1 r c) ((g.2.1 i).1 r c)).2.1,
          fun r => (upd ((st.params.2.1 i).2 r) ((st.m1.2.1 i).2 r) ((st.v2.2.1 i).2 r) ((g.2.1 i).2 r)).2.1),
       (fun y j => (upd (st.params.2.2.1 y j) (st.m1.2.2.1 y j) (st.v2.2.2.1 y j) (g.2.2.1 y j)).2.1,
        fun y => (upd (st.params.2.2.2 y) (st.m1.2.2.2 y) (st.v2.2.2.2 y) (g.2.2.2 y)).2.1))
    v2 :=
      ((fun j a => (upd (st.params.1.1 j a) (st.m1.1.1 j a) (st.v2.1.1 j a) (g.1.1 j a)).2.2,
        fun j b => (upd (st.params.1.2.1 j b) (st.m1.1.2.1 j b) (st.v2.1.2.1 j b) (g.1.2.1 j b)).2.2,
        fun j => (upd (st.params.1.2.2 j) (st.m1.1.2.2 j) (st.v2.1.2.2 j) (g.1.2.2 j)).2.2),
       fun i =>
         (fun r c => (upd ((st.params.2.1 i).1 r c) ((st.m1.2.1 i).1 r c) ((st.v2.2.1 i).1 r c) ((g.2.1 i).1 r c)).2.2,
          fun r => (upd ((st.params.2.1 i).2 r) ((st.m1.2.1 i).2 r) ((st.v2.2.1 i).2 r) ((g.2.1 i).2 r)).2.2),
       (fun y j => (upd (st.params.2.2.1 y j) (st.m1.2.2.1 y j) (st.v2.2.2.1 y j) (g.2.2.1 y j)).2.2,
        fun y => (upd (st.params.2.2.2 y) (st.m1.2.2.2 y) (st.v2.2.2.2 y) (g.2.2.2 y)).2.2))
    step := st.step + 1 }

/-- Zero-moment initialization of `DeepSmoothMLPAdamWState p q L m` from initial weights `θ₀`. -/
def deepSmoothMLPAdamWInit {p q L m : ℕ} (θ₀ : DeepSmoothMLPParams p q L m) :
    DeepSmoothMLPAdamWState p q L m where
  params := θ₀
  m1 := ((fun _ _ => 0, fun _ _ => 0, fun _ => 0), fun _ => (fun _ _ => 0, fun _ => 0),
    (fun _ _ => 0, fun _ => 0))
  v2 := ((fun _ _ => 0, fun _ _ => 0, fun _ => 0), fun _ => (fun _ _ => 0, fun _ => 0),
    (fun _ _ => 0, fun _ => 0))
  step := 0

/-- Iterated `t`-step decoupled AdamW trajectory on `DeepSmoothMLPParams p q L m` driven by a
full-parameter gradient oracle `grad`. -/
def deepSmoothMLPAdamWTrajectory {p q L m : ℕ} (η wd β₁ β₂ ε_a : ℝ)
    (grad : ℕ → DeepSmoothMLPParams p q L m → DeepSmoothMLPParams p q L m)
    (θ₀ : DeepSmoothMLPParams p q L m) : ℕ → DeepSmoothMLPAdamWState p q L m
  | 0 => deepSmoothMLPAdamWInit θ₀
  | t + 1 =>
      let st := deepSmoothMLPAdamWTrajectory η wd β₁ β₂ ε_a grad θ₀ t
      deepSmoothMLPAdamWStep η wd β₁ β₂ ε_a (grad t st.params) st

/-- Isotropic zero-mean finite-variance product probability measure on `DeepSmoothMLPParams p q L m`
generated by a 1-D centered law `ν : Measure ℝ`. -/
def isotropicDeepSmoothMLPInit {p q L m : ℕ} [NeZero p] [NeZero q] (ν : Measure ℝ) :
    Measure (DeepSmoothMLPParams p q L m) :=
  let μInW : Measure (Fin m → ZMod p → ℝ) :=
    Measure.pi fun _ : Fin m => Measure.pi fun _ : ZMod p => ν
  let μVec : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m => ν
  let μMat : Measure (Fin m → Fin m → ℝ) :=
    Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin m => ν
  let μHeadW : Measure (ZMod q → Fin m → ℝ) :=
    Measure.pi fun _ : ZMod q => Measure.pi fun _ : Fin m => ν
  let μHeadB : Measure (ZMod q → ℝ) := Measure.pi fun _ : ZMod q => ν
  (μInW.prod (μInW.prod μVec)).prod
    ((Measure.pi fun _ : Fin (L - 2) => μMat.prod μVec).prod (μHeadW.prod μHeadB))

/-- **Open Frontier Conjecture 1 (`OpenFrontier_Task1_DeepNonlinearAdamWGrokking`):**
Unrestricted two-phase memorization-to-generalization grokking transition and sharp critical
training fraction `α_c(p) ∈ (0, 3/4)` (with explicitly non-empty integer generalization AND
sub-threshold memorization sample-size windows) for arbitrary-depth (`L ≥ 2`), width-`m`
(`m ≥ 4 * p`) smooth SiLU MLPs (`DeepSmoothMLPParams p p L m`) trained with isotropic random
initialization and weight-decayed AdamW using the unique exact full-parameter `HasDerivAt`
gradient across ALL layers (`IsExactDeepSmoothGrad`) on relabelled modular addition
`relabelTarget π` (`Nat.Prime p`, `5 ≤ p`) under without-replacement sampling.
(Formally typed, mathematically sound Lean `Prop` target; zero `sorry` proofs — registered as
`status = "open"`.) -/
def OpenFrontier_Task1_DeepNonlinearAdamWGrokking (p L m : ℕ) [NeZero p] : Prop :=
  Nat.Prime p → 5 ≤ p → 2 ≤ L → 4 * p ≤ m →
  ∃ (α_c η wd β₁ β₂ ε_a : ℝ) (ν : Measure ℝ) (T_mem T_grok : ℕ),
    0 < α_c ∧ α_c < 3 / 4 ∧
    (∃ n : ℕ, α_c * ((p * p : ℕ) : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ (3 / 4 : ℝ) * ((p * p : ℕ) : ℝ)) ∧
    (∃ n : ℕ, 1 ≤ n ∧ (n : ℝ) ≤ (α_c / 2) * ((p * p : ℕ) : ℝ)) ∧
    0 < η ∧ 0 < wd ∧ 0 < β₁ ∧ β₁ < 1 ∧ 0 < β₂ ∧ β₂ < 1 ∧ 0 < ε_a ∧
    IsProbabilityMeasure ν ∧ (∫ x, x ∂ν = 0) ∧ (0 < ∫ x, x ^ 2 ∂ν) ∧
    T_mem < T_grok ∧
    ∀ (π : Equiv.Perm (ZMod p)) (n : ℕ)
      (S : Measure (Fin n → (ZMod p × ZMod p) × ZMod p)),
      GuardedWithoutReplacement (relabelTask π) S →
      ∀ (grad : (Fin n → (ZMod p × ZMod p) × ZMod p) → ℕ →
          DeepSmoothMLPParams p p L m → DeepSmoothMLPParams p p L m),
        (∀ d t θ, IsExactDeepSmoothGrad smoothSiLU d θ (grad d t θ)) →
        (α_c * ((p * p : ℕ) : ℝ) ≤ (n : ℝ) → n < p * p →
          ENNReal.ofReal (1 - 1 / (p : ℝ)) ≤
            (S.prod (isotropicDeepSmoothMLPInit (p := p) (q := p) (L := L) (m := m) ν))
              {pair |
                popZeroOneErr
                  (deepSmoothMLPLogits smoothSiLU
                    (deepSmoothMLPAdamWTrajectory η wd β₁ β₂ ε_a (grad pair.1) pair.2 T_grok).params)
                  (relabelTarget π) = 0}) ∧
        (α_c * ((p * p : ℕ) : ℝ) ≤ (n : ℝ) → (n : ℝ) ≤ (3 / 4 : ℝ) * ((p * p : ℕ) : ℝ) →
          ENNReal.ofReal (1 - 1 / (p : ℝ)) ≤
            (S.prod (isotropicDeepSmoothMLPInit (p := p) (q := p) (L := L) (m := m) ν))
              {pair |
                trainZeroOneErr
                  (deepSmoothMLPLogits smoothSiLU
                    (deepSmoothMLPAdamWTrajectory η wd β₁ β₂ ε_a (grad pair.1) pair.2 T_mem).params)
                  pair.1 = 0 ∧
                (1 / 16 : ℝ) ≤ popZeroOneErr
                  (deepSmoothMLPLogits smoothSiLU
                    (deepSmoothMLPAdamWTrajectory η wd β₁ β₂ ε_a (grad pair.1) pair.2 T_mem).params)
                  (relabelTarget π) ∧
                popZeroOneErr
                  (deepSmoothMLPLogits smoothSiLU
                    (deepSmoothMLPAdamWTrajectory η wd β₁ β₂ ε_a (grad pair.1) pair.2 T_grok).params)
                  (relabelTarget π) = 0}) ∧
        (1 ≤ n → (n : ℝ) ≤ (α_c / 2) * ((p * p : ℕ) : ℝ) →
          ENNReal.ofReal (1 / 2) ≤
            (S.prod (isotropicDeepSmoothMLPInit (p := p) (q := p) (L := L) (m := m) ν))
              {pair |
                trainZeroOneErr
                  (deepSmoothMLPLogits smoothSiLU
                    (deepSmoothMLPAdamWTrajectory η wd β₁ β₂ ε_a (grad pair.1) pair.2 T_grok).params)
                  pair.1 = 0 ∧
                0 < popZeroOneErr
                  (deepSmoothMLPLogits smoothSiLU
                    (deepSmoothMLPAdamWTrajectory η wd β₁ β₂ ε_a (grad pair.1) pair.2 T_grok).params)
                  (relabelTarget π)})

/-- **Open Frontier Conjecture 2 (`OpenFrontier_Task2_DeepNonlinearCompositionalGrokking`):**
Unrestricted deep nonlinear smooth SiLU MLP (`DeepSmoothMLPParams p q L m`) trained with isotropic
random initialization and weight-decayed AdamW using the unique exact full-parameter `HasDerivAt`
gradient across ALL layers (`IsExactDeepSmoothGrad`) on composed modular arithmetic
`relabelFoldedTarget π_in π_out` (distinct primes `q < p`, `5 ≤ p`) exhibits a sharp critical
sample-fraction phase transition `α_c(p, q) ∈ (0, 3/4)` (with explicitly non-empty integer upper
AND lower windows):
* above `α_c` (`α_c * p² ≤ n < p²`, with delayed Phase-1 memorization on `n ≤ (3/4) * p²`),
  AdamW transitions at `T_grok > T_mem` to zero population error AND discovers the factored
  2-stage `(addMod p → foldMod q)` circuit inside its penultimate hidden representation (linearly
  decodable latent `ZMod p` sum matching `relabelTarget π_in`);
* below `α_c / 2` (`1 ≤ n ≤ (α_c / 2) * p²`), AdamW memorizes the training set while failing to
  generalize (`0 < popZeroOneErr`).
(Formally typed, mathematically sound Lean `Prop` target; zero `sorry` proofs — registered as
`status = "open"`.) -/
def OpenFrontier_Task2_DeepNonlinearCompositionalGrokking (p q L m : ℕ)
    [NeZero p] [NeZero q] : Prop :=
  Nat.Prime p → Nat.Prime q → q < p → 5 ≤ p → 2 ≤ L → 4 * p ≤ m →
  ∃ (α_c η wd β₁ β₂ ε_a : ℝ) (ν : Measure ℝ) (T_mem T_grok : ℕ),
    0 < α_c ∧ α_c < 3 / 4 ∧
    (∃ n : ℕ, α_c * ((p * p : ℕ) : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ (3 / 4 : ℝ) * ((p * p : ℕ) : ℝ)) ∧
    (∃ n : ℕ, 1 ≤ n ∧ (n : ℝ) ≤ (α_c / 2) * ((p * p : ℕ) : ℝ)) ∧
    0 < η ∧ 0 < wd ∧ 0 < β₁ ∧ β₁ < 1 ∧ 0 < β₂ ∧ β₂ < 1 ∧ 0 < ε_a ∧
    IsProbabilityMeasure ν ∧ (∫ x, x ∂ν = 0) ∧ (0 < ∫ x, x ^ 2 ∂ν) ∧
    T_mem < T_grok ∧
    ∀ (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) (n : ℕ)
      (S : Measure (Fin n → (ZMod p × ZMod p) × ZMod q)),
      GuardedWithoutReplacement (relabelFoldedTask π_in π_out) S →
      ∀ (grad : (Fin n → (ZMod p × ZMod p) × ZMod q) → ℕ →
          DeepSmoothMLPParams p q L m → DeepSmoothMLPParams p q L m),
        (∀ d t θ, IsExactDeepSmoothGrad smoothSiLU d θ (grad d t θ)) →
        (α_c * ((p * p : ℕ) : ℝ) ≤ (n : ℝ) → n < p * p →
          ENNReal.ofReal (1 - 1 / (p : ℝ)) ≤
            (S.prod (isotropicDeepSmoothMLPInit (p := p) (q := q) (L := L) (m := m) ν))
              {pair |
                popZeroOneErr
                  (deepSmoothMLPLogits smoothSiLU
                    (deepSmoothMLPAdamWTrajectory η wd β₁ β₂ ε_a (grad pair.1) pair.2 T_grok).params)
                  (relabelFoldedTarget π_in π_out) = 0 ∧
                ∃ D : ZMod p → Fin m → ℝ,
                  popZeroOneErr
                    (fun x s => ∑ j : Fin m, D s j *
                      deepSmoothMLPPenultimate smoothSiLU
                        (deepSmoothMLPAdamWTrajectory η wd β₁ β₂ ε_a (grad pair.1) pair.2 T_grok).params x j)
                    (relabelTarget π_in) = 0}) ∧
        (α_c * ((p * p : ℕ) : ℝ) ≤ (n : ℝ) → (n : ℝ) ≤ (3 / 4 : ℝ) * ((p * p : ℕ) : ℝ) →
          ENNReal.ofReal (1 - 1 / (p : ℝ)) ≤
            (S.prod (isotropicDeepSmoothMLPInit (p := p) (q := q) (L := L) (m := m) ν))
              {pair |
                trainZeroOneErr
                  (deepSmoothMLPLogits smoothSiLU
                    (deepSmoothMLPAdamWTrajectory η wd β₁ β₂ ε_a (grad pair.1) pair.2 T_mem).params)
                  pair.1 = 0 ∧
                (1 / 16 : ℝ) ≤ popZeroOneErr
                  (deepSmoothMLPLogits smoothSiLU
                    (deepSmoothMLPAdamWTrajectory η wd β₁ β₂ ε_a (grad pair.1) pair.2 T_mem).params)
                  (relabelFoldedTarget π_in π_out) ∧
                popZeroOneErr
                  (deepSmoothMLPLogits smoothSiLU
                    (deepSmoothMLPAdamWTrajectory η wd β₁ β₂ ε_a (grad pair.1) pair.2 T_grok).params)
                  (relabelFoldedTarget π_in π_out) = 0 ∧
                ∃ D : ZMod p → Fin m → ℝ,
                  popZeroOneErr
                    (fun x s => ∑ j : Fin m, D s j *
                      deepSmoothMLPPenultimate smoothSiLU
                        (deepSmoothMLPAdamWTrajectory η wd β₁ β₂ ε_a (grad pair.1) pair.2 T_grok).params x j)
                    (relabelTarget π_in) = 0}) ∧
        (1 ≤ n → (n : ℝ) ≤ (α_c / 2) * ((p * p : ℕ) : ℝ) →
          ENNReal.ofReal (1 / 2) ≤
            (S.prod (isotropicDeepSmoothMLPInit (p := p) (q := q) (L := L) (m := m) ν))
              {pair |
                trainZeroOneErr
                  (deepSmoothMLPLogits smoothSiLU
                    (deepSmoothMLPAdamWTrajectory η wd β₁ β₂ ε_a (grad pair.1) pair.2 T_grok).params)
                  pair.1 = 0 ∧
                0 < popZeroOneErr
                  (deepSmoothMLPLogits smoothSiLU
                    (deepSmoothMLPAdamWTrajectory η wd β₁ β₂ ε_a (grad pair.1) pair.2 T_grok).params)
                  (relabelFoldedTarget π_in π_out)})

/-- **Open Frontier Conjecture 3 (`OpenFrontier_Task1_SharpConstGroupLawLocalToGlobal`):**
Dimension-independent `O(1)` (`c = 64`) `LocalToGlobal` stability constant for the full
`π`-invariant abelian group-law check `GroupLawTester.relabelGroupCheck` against `hypothesisClass p`,
strictly tightening the proved `p ^ 3` bound of `relabelGroupCheck_localToGlobal_prime` for all
primes `p ≥ 5` (`Nat.Prime p ∧ 5 ≤ p`).
(Formally typed, mathematically sound Lean `Prop` target; zero `sorry` proofs — registered as
`status = "open"`.) -/
def OpenFrontier_Task1_SharpConstGroupLawLocalToGlobal (p : ℕ) [NeZero p] : Prop :=
  Nat.Prime p ∧ 5 ≤ p →
    LocalToGlobal (uniformOn (Set.univ : Set (ZMod p × ZMod p)))
      (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p)))
      relabelGroupCheck (hypothesisClass p) (ENNReal.ofReal 64)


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


/-- **Rung-5A Perturbed Modular Addition (`p = 17`) Empirical Bridge Guarantee:**
absorbed cleanly into `Specs.Instances.ModArith.ModArithMaster` so PR 5 stays ModArith-free. -/
theorem rung5a_perturbed_mod17_empirical_bridge
    (π : Equiv.Perm (ZMod 17)) (f_emp : ZMod 17 × ZMod 17 → ZMod 17) :
    ((StatLean.StatisticalLearning.sampleLaw
        (ProbabilityTheory.uniformOn (Set.univ : Set (ZMod 17 × ZMod 17 × ZMod 17))) 400000000000).prod
      (OpenTheory.Bridge.Instances.ModArith.TransferAndEmpirical.perturbedModAdd17Setting π f_emp).sampling)
      {p | OpenTheory.Bridge.Accepts relabelGroupCheck f_emp 0 p.1 ∧
        (8008 / 10000 : ℝ) <
          (OpenTheory.Bridge.Instances.ModArith.TransferAndEmpirical.perturbedModAdd17Setting π f_emp).risk
            (OpenTheory.Bridge.Instances.ModArith.TransferAndEmpirical.ridgeLearner17 π p.2)} ≤
      ENNReal.ofReal (1 / 10) ∧
    ((8008 / 10000 : ℝ) < (16 / 17 : ℝ)) := by
  have h5 := OpenTheory.Bridge.Instances.ModArith.TransferAndEmpirical.perturbedModAdd17_end_to_end_cert π f_emp
  exact ⟨h5.1, h5.2.1⟩

end OpenTheory.Specs.Generative.ModArithMaster
