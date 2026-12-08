import Objects.Setup
import Objects.Architecture.Sequence
import Objects.Architecture.EuclideanPack
import Assumptions.Instances.ModArith
import Assumptions.World.Sampling
import Problems.Taxonomy
import Problems.Guarantees
import Problems.Dominance
import Problems.BridgeContract
import Theorems.Bridge.Basic
import Theorems.Generalization.SurrogateCalibration
import Theorems.Optimization.SpectralGDAndEmpiricalRidge
import Theorems.Instances.ModArith.RelabelledModAdd
import Theorems.Instances.ModArith.FoldedModAdd
import Theorems.Instances.ModArith.Architectures
import Theorems.Instances.ModArith.Dynamics
import Theorems.Instances.ModArith.Bridge.GroupLawTester
import Theorems.Instances.ModArith.Bridge.TransferAndEmpirical
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum.Prime

/-! # Unified Modular Arithmetic Selectors, `p = 67` Sub-Table Witnesses & Open Claims (`Master.lean`)

Layer 5 synthesis module for OpenTheory's Modular Arithmetic laboratory across Task 1
(`relabelTarget π`) and Task 2 (`relabelFoldedTarget π_in π_out`), grounded directly onto the
Stage 2/3 canonical spine (`Objects.Setup`, `Objects.Architecture.{CostVector,EuclideanPack}`,
`Assumptions.Instances.ModArith`, `Problems.{TheoremFamily,Dominates,OpenClaim}`) with zero
redundant mega-conjunction `Cert` wrappers and zero legacy imports:

1. **Plug-In Architecture Selectors & Exact `CostVector` Evaluators (§1):**
   `TractableArch` (`quadMLP`, `oneLayerAttention`, `selectiveSSM`), `FullArch`, `SamplingChoice`,
   `OptimizerChoice`, exact parameter / active-FLOP / latency alignment with
   `Objects.Architecture.CostVector`, strict cross-architecture ordering
   (`SelectiveSSM < QuadMLP < OneLayerAttention`), unified internal Fourier alignment, exact
   Task-1/Task-2 realization, and closed-form spectral GD convergence.
2. **Concrete Sub-Table Non-Vacuity & Perturbed Mod-17 Bridge (§2):**
   `task1_p67_wor_nonvacuous` (`4300 < 67²`), `task2_p67_wor_pac_nonvacuous` (`3500 < 67²`),
   `task1_and_task2_p67_subtable_nonvacuous_witness` (with Tier-A `WellPosedWitnessed`), and
   `rung5a_perturbed_mod17_empirical_bridge`.
3. **Full-Parameter Smooth Deep MLP Gradient Calculus on `Objects.Architecture.EuclideanPack` (§3):**
   canonical equivalence `deepSmoothMLPPackEquiv : DeepSmoothMLPParams p q L m ≃ TensorPack ℝ _`,
   `exists_unique_exactDeepSmoothGrad`, and `exists_unique_exactDeepSmoothGrad_pack` directly on
   the Euclidean/Borel `TensorPack ℝ` space.
4. **Three First-Class Zero-`sorry` `Problems.OpenClaim` Records (§4):**
   - `openClaim_task1_deepNonlinearAdamWGrokking` (Tier-A witnessed at `p = 5, L = 2, m = 20`)
   - `openClaim_task2_deepNonlinearCompositionalGrokking` (Tier-A witnessed at `p = 5, q = 2, L = 2, m = 20`)
   - `openClaim_task1_sharpConstGroupLawLocalToGlobal` (Tier-A witnessed at `p = 5`, with
     kernel-checked `Dominates` edge showing `c = 64 ⪰ p^3` over the proved `GroupLawTester` bound!)
5. **`Problems.TheoremFamily` & Kernel-Checked `Problems.Dominates` Exports (§5).** -/

noncomputable section

open MeasureTheory ProbabilityTheory Finset StatLean.StatisticalLearning
open Spec TorchLean
open scoped Classical ENNReal

namespace OpenTheory.Theorems.Instances.ModArith.Master

open OpenTheory.Objects
open OpenTheory.Objects.Derived
open OpenTheory.Objects.Architecture
open OpenTheory.Assumptions.Lattice
open OpenTheory.Assumptions.World
open OpenTheory.Assumptions.Instances.ModArith
open OpenTheory.Problems
open OpenTheory.Theorems.Bridge
open OpenTheory.Theorems.Generalization.SurrogateCalibration
open OpenTheory.Theorems.Optimization.SpectralGDAndEmpiricalRidge
open OpenTheory.Theorems.Instances.ModArith.RelabelledModAdd
open OpenTheory.Theorems.Instances.ModArith.FoldedModAdd
open OpenTheory.Theorems.Instances.ModArith.Architectures
open OpenTheory.Theorems.Instances.ModArith.Dynamics
open OpenTheory.Theorems.Instances.ModArith.Bridge.GroupLawTester
open OpenTheory.Theorems.Instances.ModArith.Bridge.TransferAndEmpirical

/-! ## Section 1: Plug-In Architecture Selectors & Exact `CostVector` Evaluators -/

/-- Tractable neural architecture slice `R_solved` admitting exact closed-form spectral dynamics,
Fourier feature alignment, and capacity lower bounds across both modular arithmetic tasks. -/
inductive TractableArch
  | quadMLP
  | oneLayerAttention
  | selectiveSSM
  deriving DecidableEq, Repr

/-- Full base neural architecture family covered by exact expressivity and `CostVector` theorems. -/
inductive FullArch
  | quadMLP
  | deepReLUMLP (depth width : ℕ)
  | oneLayerAttention
  | depthLTransformer (depth width : ℕ)
  | selectiveSSM
  | ltiSSM
  deriving DecidableEq, Repr

/-- Embedding of the tractable architecture slice into the full base architecture catalog. -/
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

/-- Exact active forward FLOP count predicted by the constructive Fourier architecture on Task 1. -/
def task1PredictedFlops (arch : TractableArch) (p : ℕ) : ℕ :=
  match arch with
  | .quadMLP => 8 * p * (p + 1)
  | .oneLayerAttention => 60 * p * p + 40 * p
  | .selectiveSSM => 4 * p * p + 16 * p

/-- Exact active forward FLOP count predicted for Task 2 via the shared backbone plus `p` sparse
folding FLOPs. -/
def task2PredictedFlops (arch : TractableArch) (p : ℕ) : ℕ :=
  task1PredictedFlops arch p + p

/-- Exact forward depth/latency predicted for each tractable architecture on Task 1. -/
def task1PredictedLatency (arch : TractableArch) : ℕ :=
  match arch with
  | .quadMLP => 2
  | .oneLayerAttention => 2
  | .selectiveSSM => 3

/-- Exact `Objects.Architecture.CostVector` of the constructive Fourier architecture on Task 1. -/
def task1PredictedCost (arch : TractableArch) (p : ℕ) : CostVector :=
  match arch with
  | .quadMLP => quadMLPCost p (4 * p)
  | .oneLayerAttention => oneLayerAttnCost p (2 * p) (2 * p) 2 1
  | .selectiveSSM => selectiveSSMCost p (2 * p)

/-- Exact `Objects.Architecture.CostVector` of the 2-stage composed architecture on Task 2. -/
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

/-- Plug-in sample-complexity upper threshold on Task 2 across all four guarded sampling regimes. -/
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

/-- Exact alignment between `task1PredictedCost` (`Objects.Architecture.CostVector`) and the
scalar evaluators `task1PredictedParams`, `task1PredictedFlops`, and `task1PredictedLatency`. -/
theorem task1PredictedCost_exact (arch : TractableArch) (p : ℕ) :
    (task1PredictedCost arch p).params = (task1PredictedParams arch p : ℝ≥0∞) ∧
    (task1PredictedCost arch p).activeFlops = (task1PredictedFlops arch p : ℝ≥0∞) ∧
    (task1PredictedCost arch p).latency = (task1PredictedLatency arch : ℝ≥0∞) := by
  cases arch
  · refine ⟨?_, ?_, rfl⟩
    · unfold task1PredictedCost task1PredictedParams quadMLPCost CostVector.dense
      dsimp only; congr 1; ring
    · unfold task1PredictedCost task1PredictedFlops quadMLPCost CostVector.dense
      dsimp only; congr 1; ring
  · refine ⟨?_, ?_, rfl⟩
    · unfold task1PredictedCost task1PredictedParams oneLayerAttnCost CostVector.dense
      dsimp only; congr 1; ring
    · unfold task1PredictedCost task1PredictedFlops oneLayerAttnCost CostVector.dense
      dsimp only; congr 1; ring
  · refine ⟨?_, ?_, rfl⟩
    · unfold task1PredictedCost task1PredictedParams selectiveSSMCost CostVector.dense
      dsimp only; congr 1; ring
    · unfold task1PredictedCost task1PredictedFlops selectiveSSMCost CostVector.dense
      dsimp only; congr 1; ring

/-- Exact alignment between `task2PredictedCost` and `task2PredictedParams` / `task2PredictedFlops`. -/
theorem task2PredictedCost_exact (arch : TractableArch) (p q : ℕ) :
    (task2PredictedCost arch p q).params = (task2PredictedParams arch p q : ℝ≥0∞) ∧
    (task2PredictedCost arch p q).activeFlops = (task2PredictedFlops arch p : ℝ≥0∞) ∧
    (task2PredictedCost arch p q).latency = ((task1PredictedLatency arch + 1 : ℕ) : ℝ≥0∞) := by
  have h1 := task1PredictedCost_exact arch p
  refine ⟨?_, ?_, ?_⟩
  · change (task1PredictedCost arch p).params + (foldModHeadCost p q).params = _
    rw [h1.1]
    unfold task2PredictedParams foldModHeadCost CostVector.dense
    dsimp only; rw [Nat.cast_add]
  · change (task1PredictedCost arch p).activeFlops + (foldModHeadCost p q).activeFlops = _
    rw [h1.2.1]
    unfold task2PredictedFlops foldModHeadCost CostVector.dense
    dsimp only; rw [Nat.cast_add]
  · change (task1PredictedCost arch p).latency + (foldModHeadCost p q).latency = _
    rw [h1.2.2]
    unfold foldModHeadCost CostVector.dense
    dsimp only; rw [Nat.cast_add]

/-- Strict cross-architecture parameter ordering across `R_solved` for every `p ≥ 1`:
`SelectiveSSM (6 p² + 2 p) < QuadMLP (12 p²) < OneLayerAttention (28 p² + 4 p)` on Task 1,
Task 2, and `Objects.Architecture.CostVector.params`. -/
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

/-- Strict `Objects.Architecture.CostVector` Pareto dominance of `QuadMLP` over
`OneLayerAttention` on all 7 coordinates (`params`, `activeParams`, `totalFlops`, `activeFlops`,
`memory`, `latency`, `queries`) for every `p ≥ 1`. -/
theorem quadMLP_strictly_pareto_dominates_oneLayerAttention {p : ℕ} (hp : 1 ≤ p) :
    task1PredictedCost .quadMLP p < task1PredictedCost .oneLayerAttention p := by
  rw [lt_iff_le_and_ne]
  refine ⟨?_, ?_⟩
  · unfold task1PredictedCost quadMLPCost oneLayerAttnCost CostVector.dense
    refine ⟨?_, ?_, ?_, ?_, ?_, le_rfl, le_rfl⟩
    · dsimp only; exact_mod_cast (show 3 * p * (4 * p) ≤ 2 * p * (2 * p) + 2 * (2 * p) +
        2 * p * (2 * 2 * (2 * p) + 2 * 1 * (2 * p)) by nlinarith)
    · dsimp only; exact_mod_cast (show 3 * p * (4 * p) ≤ 2 * p * (2 * p) + 2 * (2 * p) +
        2 * p * (2 * 2 * (2 * p) + 2 * 1 * (2 * p)) by nlinarith)
    · dsimp only; exact_mod_cast (show 2 * (4 * p) * (p + 1) ≤
        2 * (2 * p) * (2 * (2 + 1) * (2 * p) + 4 * 2 + 2 * 1 + 2 * p * 1) + 2 * p * (2 * p) by
        nlinarith)
    · dsimp only; exact_mod_cast (show 2 * (4 * p) * (p + 1) ≤
        2 * (2 * p) * (2 * (2 + 1) * (2 * p) + 4 * 2 + 2 * 1 + 2 * p * 1) + 2 * p * (2 * p) by
        nlinarith)
    · dsimp only; exact_mod_cast (show 3 * p * (4 * p) + 4 * p ≤
        2 * p * (2 * p) + 2 * (2 * p) + 2 * p * (2 * 2 * (2 * p) + 2 * 1 * (2 * p)) + 2 * (2 * p) by
        nlinarith)
  · intro heq
    have hpar := congrArg CostVector.params heq
    rw [(task1PredictedCost_exact .quadMLP p).1,
      (task1PredictedCost_exact .oneLayerAttention p).1] at hpar
    have hlt := (tractableArch_param_ordering (qMod := 1) hp).2.1
    have hnat : task1PredictedParams .quadMLP p = task1PredictedParams .oneLayerAttention p := by
      exact_mod_cast hpar
    omega

/-- Every tractable architecture in `R_solved` computes the exact same internal `2 * p`-dimensional
discrete Fourier character feature map `fourierFeatureMap π`. -/
theorem tractableArchFeatures_eq_fourierFeatureMap (arch : TractableArch) {p : ℕ} [NeZero p]
    (π : Equiv.Perm (ZMod p)) :
    tractableArchFeatures arch π = fourierFeatureMap π := by
  cases arch
  · exact quadFourierFeatures_eq_fourierFeatureMap π
  · exact attnHidden_eq_fourierFeatureMap π
  · exact selectiveSSMState_eq_fourierFeatureMap π

/-- Every tractable architecture in `R_solved` achieves exact Task-1 indicator logits `(p, 0)`. -/
theorem tractableArch_exact_task1 (arch : TractableArch) {p : ℕ} [NeZero p]
    (π : Equiv.Perm (ZMod p)) (a b c : ZMod p) :
    tractableArchTask1Logits arch π (a, b) c =
      if c = relabelTarget π (a, b) then (p : ℝ) else 0 := by
  cases arch
  · exact quadMLP_exact_logits π a b c
  · exact transformer_exact_logits π a b c
  · exact selectiveSSM_exact_logits π a b c

/-- Every tractable architecture in `R_solved` achieves exact Task-2 indicator logits `(p, 0)`. -/
theorem tractableArch_exact_task2 (arch : TractableArch) {p q : ℕ} [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) (a b : ZMod p) (y : ZMod q) :
    tractableArchTask2Logits arch π_in π_out (a, b) y =
      if y = relabelFoldedTarget π_in π_out (a, b) then (p : ℝ) else 0 := by
  unfold tractableArchTask2Logits
  rw [← relabelFoldTarget_eq_relabelFoldedTarget]
  cases arch
  · exact quadMLP_foldMod_exact π_in π_out a b y
  · exact oneLayerAttn_foldMod_exact π_in π_out a b y
  · exact selectiveSSM_foldMod_exact π_in π_out a b y

/-- Unified Task-1 spectral GD convergence dispatcher across all three `TractableArch` families. -/
theorem tractableArch_gd_convergence_task1 (arch : TractableArch) {p : ℕ} [NeZero p]
    (π : Equiv.Perm (ZMod p)) {η wd ε : ℝ}
    (hwd : 0 ≤ wd) (hr0 : 0 < η * (1 + wd)) (hr1 : η * (1 + wd) < 1) (hε : 0 < ε)
    (t : ℕ)
    (ht_eps : Real.log ((∑ c : ZMod p, ∑ j : Fin (2 * p),
        ((0 : ℝ) - (1 / (1 + wd)) * fourierTask1Readout π c j) ^ 2) / ε) /
        (2 * η * (1 + wd)) ≤ (t : ℝ))
    (ht_cls : Real.log 2 / (η * (1 + wd)) < (t : ℝ)) :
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
        (relabelTarget π x)) := by
  cases arch
  · have h := quadMLP_gd_exact_convergence_task1 π hwd hr0 hr1 hε t ht_eps ht_cls
    exact ⟨h.1, h.2.2⟩
  · exact transformer_gd_exact_convergence_task1 π hwd hr0 hr1 hε t ht_eps ht_cls
  · exact selectiveSSM_gd_exact_convergence_task1 π hwd hr0 hr1 hε t ht_eps ht_cls

/-- Unified Task-2 spectral GD convergence dispatcher across all three `TractableArch` families. -/
theorem tractableArch_gd_convergence_task2 (arch : TractableArch) {p q : ℕ} [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) {η wd ε : ℝ}
    (hwd : 0 ≤ wd) (hr0 : 0 < η * (1 + wd)) (hr1 : η * (1 + wd) < 1) (hε : 0 < ε)
    (t : ℕ)
    (ht_eps : Real.log ((∑ y : ZMod q, ∑ j : Fin (2 * p),
        ((0 : ℝ) - (1 / (1 + wd)) * fourierTask2Readout π_in π_out y j) ^ 2) / ε) /
        (2 * η * (1 + wd)) ≤ (t : ℝ))
    (ht_cls : Real.log 2 / (η * (1 + wd)) < (t : ℝ)) :
    (∑ y : ZMod q, ∑ j : Fin (2 * p),
      (spectralGDTrajectory (tractableArchFeatures arch π_in)
        (fun x y => if y = relabelFoldedTarget π_in π_out x then 1 else 0) η wd (fun _ _ => 0) t y j -
        (1 / (1 + wd)) * fourierTask2Readout π_in π_out y j) ^ 2) ≤ ε ∧
    (∀ x : ZMod p × ZMod p, ∀ y : ZMod q, y ≠ relabelFoldedTarget π_in π_out x →
      spectralPred (tractableArchFeatures arch π_in)
        (spectralGDTrajectory (tractableArchFeatures arch π_in)
          (fun x y => if y = relabelFoldedTarget π_in π_out x then 1 else 0) η wd (fun _ _ => 0) t) x y <
      spectralPred (tractableArchFeatures arch π_in)
        (spectralGDTrajectory (tractableArchFeatures arch π_in)
          (fun x y => if y = relabelFoldedTarget π_in π_out x then 1 else 0) η wd (fun _ _ => 0) t) x
        (relabelFoldedTarget π_in π_out x)) := by
  cases arch
  · have h := quadMLP_gd_exact_convergence_task2 π_in π_out hwd hr0 hr1 hε t ht_eps ht_cls
    exact ⟨h.1, h.2.2⟩
  · exact transformer_gd_exact_convergence_task2 π_in π_out hwd hr0 hr1 hε t ht_eps ht_cls
  · exact selectiveSSM_gd_exact_convergence_task2 π_in π_out hwd hr0 hr1 hε t ht_eps ht_cls

/-! ## Section 2: Concrete Sub-Table Non-Vacuity Witnesses (`p = 67, q = 3`) & Mod-17 Bridge -/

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
    task1P67WoRLaw {d | ∃ f ∈ relabelHypothesisClass 67, f ≠ relabelTarget (p := 67) 1 ∧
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
    Sampling.GuardedWithoutReplacement (relabelFoldedTask (p := 67) (qMod := 3) 1 1)
      (foldedWithoutReplacementLaw 67 3 1 1 3500) ∧
    foldedWithoutReplacementLaw 67 3 1 1 3500
      {d | ∃ h ∈ foldedHypothesisClass 67 3, (∀ i, h (d i).1 = (d i).2) ∧
          (1 / 10 : ℝ) < foldedDisagreeFrac h (relabelFoldedTarget (p := 67) (qMod := 3) 1 1)} ≤
      ENNReal.ofReal (1 / 10) := by
  have hp67 : Nat.Prime 67 := by decide
  have hq3 : Nat.Prime 3 := by decide
  have hqp : 3 < 67 := by omega
  have hreq := task2_p67_requiredSamples_le_3500
  have hlt : 3500 < 67 * 67 := by decide
  have hG : Sampling.GuardedWithoutReplacement (relabelFoldedTask (p := 67) (qMod := 3) 1 1)
      (foldedWithoutReplacementLaw 67 3 1 1 3500) :=
    foldedWithoutReplacementLaw_guarded 1 1 (by omega) (by omega)
  refine ⟨hreq, hlt, hG, ?_⟩
  exact folded_withoutReplacement_pac_bound hp67 hq3 hqp 1 1 hG (by norm_num) (by norm_num) hreq

/-- **Concrete Sub-Table Joint Non-Vacuity Witness (`p = 67, q = 3, δ = 1 / 10`):**
combines Tier-A `WellPosedWitnessed` for both `relabelRegion` (`n = 4300 < 67²`) and
`foldedRegion` (`n = 3500 < 67²`), sub-table sample thresholds strictly below `67²`, and exact
Task 1 & Task 2 realization across all `arch : TractableArch`. -/
theorem task1_and_task2_nonvacuous_p67_witness :
    WellPosedWitnessed (relabelRegion 67 (ZMod 67) (ZMod 67 × ZMod 67 → ZMod 67)
      (ZMod 67 × ZMod 67 → ZMod 67) 4300) ∧
    WellPosedWitnessed (foldedRegion 67 3 (ZMod 3) (ZMod 67 × ZMod 67 → ZMod 3)
      (ZMod 67 × ZMod 67 → ZMod 3) 3500) ∧
    task1RequiredSamples .withoutReplacement 67 (1 / 10) ≤ ((67 * 67 : ℕ) : ℝ) ∧
    task2RequiredSamples .withoutReplacement 67 3 (1 / 10) (1 / 10) ≤ ((67 * 67 : ℕ) : ℝ) ∧
    (∀ arch : TractableArch, ∀ a b : ZMod 67,
      (∀ c : ZMod 67, tractableArchTask1Logits arch (1 : Equiv.Perm (ZMod 67)) (a, b) c =
        if c = relabelTarget (p := 67) 1 (a, b) then (67 : ℝ) else 0) ∧
      (∀ y : ZMod 3, tractableArchTask2Logits arch (1 : Equiv.Perm (ZMod 67))
          (1 : Equiv.Perm (ZMod 3)) (a, b) y =
        if y = relabelFoldedTarget (p := 67) (qMod := 3) 1 1 (a, b) then (67 : ℝ) else 0)) := by
  have ht1 : task1RequiredSamples .withoutReplacement 67 (1 / 10) ≤ ((67 * 67 : ℕ) : ℝ) := by
    have h := task1_p67_requiredSamples_le_4300
    have h4300 : (4300 : ℝ) ≤ ((67 * 67 : ℕ) : ℝ) := by norm_num
    linarith
  have ht2 : task2RequiredSamples .withoutReplacement 67 3 (1 / 10) (1 / 10) ≤ ((67 * 67 : ℕ) : ℝ) := by
    have h := task2_p67_requiredSamples_le_3500
    have h3500 : (3500 : ℝ) ≤ ((67 * 67 : ℕ) : ℝ) := by norm_num
    linarith
  exact ⟨relabelRegion_wellPosedWitnessed 67 (by omega) (by omega),
    foldedRegion_wellPosedWitnessed 67 3 (by omega) (by omega),
    ht1, ht2, fun arch a b =>
      ⟨fun c => tractableArch_exact_task1 arch 1 a b c,
       fun y => tractableArch_exact_task2 arch 1 1 a b y⟩⟩

/-- **Rung-5A Perturbed Modular Addition (`p = 17`) Empirical Bridge Guarantee:**
grounded directly on `Theorems.Instances.ModArith.Bridge.TransferAndEmpirical`. -/
theorem rung5a_perturbed_mod17_empirical_bridge
    (π : Equiv.Perm (ZMod 17)) (f_emp : ZMod 17 × ZMod 17 → ZMod 17) :
    ((sampleLaw
        (uniformOn (Set.univ : Set (ZMod 17 × ZMod 17 × ZMod 17))) 400000000000).prod
      (perturbedModAdd17Setup π f_emp).sampling)
      {p | Accepts relabelGroupCheck f_emp 0 p.1 ∧
        (8008 / 10000 : ℝ) < realRisk (perturbedModAdd17Setup π f_emp) (ridgeLearner17 π p.2)} ≤
      ENNReal.ofReal (1 / 10) ∧
    ((8008 / 10000 : ℝ) < (16 / 17 : ℝ)) := by
  have h5 := perturbedModAdd17_end_to_end_cert π f_emp
  exact ⟨h5.1, h5.2.1⟩

/-! ## Section 3: Smooth Deep MLP Full-Parameter Gradient Calculus on `EuclideanPack` -/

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
coordinate has a unique exact `HasDerivAt` partial derivative everywhere. -/
def smoothSiLU (u : ℝ) : ℝ :=
  u / (1 + Real.exp (-u))

/-- Global real differentiability of `smoothSiLU`. -/
theorem smoothSiLU_differentiable : Differentiable ℝ smoothSiLU := by
  intro u
  have hden : 1 + Real.exp (-u) ≠ 0 := by positivity
  exact differentiableAt_id.div
    ((Real.differentiableAt_exp.comp u differentiableAt_id.neg).const_add 1) hden

/-- Euclidean parameter coordinates of an arbitrary-depth `L`-layer (`L ≥ 2`), width-`m` smooth
one-hot MLP with input pairs in `ZMod p × ZMod p` and `q` output classes. -/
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

/-- Empirical softmax cross-entropy loss of `DeepSmoothMLPParams p q L m` on a dataset `d`,
grounded on `Theorems.Generalization.SurrogateCalibration.softmaxCELoss`. -/
def deepSmoothMLPEmpCELoss {p q L m n : ℕ} [NeZero q] (σ : ℝ → ℝ)
    (d : Fin n → (ZMod p × ZMod p) × ZMod q) (θ : DeepSmoothMLPParams p q L m) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, softmaxCELoss (deepSmoothMLPLogits σ θ (d i).1) (d i).2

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
constrains EVERY SINGLE scalar parameter coordinate across ALL layers via genuine `HasDerivAt`. -/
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
      DifferentiableAt ℝ (fun w => softmaxCELoss (deepSmoothMLPLogits σ (θ_of w) (d i).1) (d i).2) w₀ := by
    intro i
    unfold softmaxCELoss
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
gradient `g` satisfying `IsExactDeepSmoothGrad σ d θ g`. -/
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
      exact (differentiableAt_deepSmoothMLPEmpCELoss hσ d (setWHid θ ℓ r c) ((θ.2.1 ℓ).1 r c)
        (fun _ _ => by dsimp only [setWHid]; exact differentiableAt_const _)
        (fun _ _ => by dsimp only [setWHid]; exact differentiableAt_const _)
        (fun _ => by dsimp only [setWHid]; exact differentiableAt_const _)
        (fun ℓ' r' c' => by
          dsimp only [setWHid]
          by_cases hℓ : ℓ' = ℓ
          · subst hℓ; simp only [↓reduceIte]; exact hite _ _
          · simp only [hℓ, ↓reduceIte]; exact differentiableAt_const _)
        (fun ℓ' r' => by
          dsimp only [setWHid]
          by_cases hℓ : ℓ' = ℓ
          · subst hℓ; simp only [↓reduceIte]; exact differentiableAt_const _
          · simp only [hℓ, ↓reduceIte]; exact differentiableAt_const _)
        (fun _ _ => by dsimp only [setWHid]; exact differentiableAt_const _)
        (fun _ => by dsimp only [setWHid]; exact differentiableAt_const _)).hasDerivAt
    · intro ℓ r
      exact (differentiableAt_deepSmoothMLPEmpCELoss hσ d (setBHid θ ℓ r) ((θ.2.1 ℓ).2 r)
        (fun _ _ => by dsimp only [setBHid]; exact differentiableAt_const _)
        (fun _ _ => by dsimp only [setBHid]; exact differentiableAt_const _)
        (fun _ => by dsimp only [setBHid]; exact differentiableAt_const _)
        (fun ℓ' r' c' => by
          dsimp only [setBHid]
          by_cases hℓ : ℓ' = ℓ
          · subst hℓ; simp only [↓reduceIte]; exact differentiableAt_const _
          · simp only [hℓ, ↓reduceIte]; exact differentiableAt_const _)
        (fun ℓ' r' => by
          dsimp only [setBHid]
          by_cases hℓ : ℓ' = ℓ
          · subst hℓ; simp only [↓reduceIte]; exact hite _ _
          · simp only [hℓ, ↓reduceIte]; exact differentiableAt_const _)
        (fun _ _ => by dsimp only [setBHid]; exact differentiableAt_const _)
        (fun _ => by dsimp only [setBHid]; exact differentiableAt_const _)).hasDerivAt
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

/-! ### Canonical `Objects.Architecture.EuclideanPack` Lifting of `DeepSmoothMLPParams` -/

/-- Recursive `List Shape` for `k` width-`m` hidden layers `[m, m], [m], ...`. -/
def deepSmoothHiddenShapes (m : ℕ) : ℕ → List Shape
  | 0 => []
  | k + 1 => [m, m] :: [m] :: deepSmoothHiddenShapes m k

/-- Canonical `List Shape` of all weight & bias tensors in `DeepSmoothMLPParams p q L m`. -/
abbrev deepSmoothMLPShapes (p q L m : ℕ) : List Shape :=
  ([m, p] :: [m, p] :: [m] :: [q, m] :: [q] :: deepSmoothHiddenShapes m (L - 2))

private def hiddenLayersToPack {m : ℕ} :
    {k : ℕ} → (Fin k → (Fin m → Fin m → ℝ) × (Fin m → ℝ)) →
      TensorPack ℝ (deepSmoothHiddenShapes m k)
  | 0, _ => .nil
  | _ + 1, layers =>
      .cons (TorchLean.Tensor.Internal.Rep.ofFn fun c => (layers 0).1 c.1 c.2.1)
        (.cons (TorchLean.Tensor.Internal.Rep.ofFn fun c => (layers 0).2 c.1)
          (hiddenLayersToPack (fun i => layers i.succ)))

private def hiddenLayersFromPack {m : ℕ} :
    {k : ℕ} → TensorPack ℝ (deepSmoothHiddenShapes m k) →
      (Fin k → (Fin m → Fin m → ℝ) × (Fin m → ℝ))
  | 0, .nil => Fin.elim0
  | _ + 1, .cons W (.cons b rest) =>
      Fin.cases
        (fun r c => W (r, c, PUnit.unit), fun r => b (r, PUnit.unit))
        (hiddenLayersFromPack rest)

private theorem hiddenLayersFromPack_toPack {m k : ℕ}
    (layers : Fin k → (Fin m → Fin m → ℝ) × (Fin m → ℝ)) :
    hiddenLayersFromPack (hiddenLayersToPack layers) = layers := by
  induction k with
  | zero => funext i; exact Fin.elim0 i
  | succ k ih =>
    funext i
    refine Fin.cases ?_ ?_ i
    · refine Prod.ext ?_ ?_
      · funext r c
        simp only [hiddenLayersToPack, hiddenLayersFromPack, Fin.cases_zero,
          TorchLean.Tensor.Internal.Rep.get_ofFn]
      · funext r
        simp only [hiddenLayersToPack, hiddenLayersFromPack, Fin.cases_zero,
          TorchLean.Tensor.Internal.Rep.get_ofFn]
    · intro j
      simp only [hiddenLayersToPack, hiddenLayersFromPack, Fin.cases_succ]
      exact congrFun (ih (fun i' => layers i'.succ)) j

private theorem hiddenLayersToPack_fromPack {m k : ℕ}
    (P : TensorPack ℝ (deepSmoothHiddenShapes m k)) :
    hiddenLayersToPack (hiddenLayersFromPack P) = P := by
  induction k with
  | zero => cases P; rfl
  | succ k ih =>
    cases P with
    | cons W rest1 =>
      cases rest1 with
      | cons b rest =>
        simp only [hiddenLayersToPack, hiddenLayersFromPack, Fin.cases_zero, Fin.cases_succ]
        congr 1
        · apply TorchLean.Tensor.Internal.Rep.ext
          rintro ⟨r, c, ⟨⟩⟩
          simp only [TorchLean.Tensor.Internal.Rep.get_ofFn]
        · congr 1
          · apply TorchLean.Tensor.Internal.Rep.ext
            rintro ⟨r, ⟨⟩⟩
            simp only [TorchLean.Tensor.Internal.Rep.get_ofFn]
          · exact ih rest

/-- Canonical coordinate-preserving equivalence between `DeepSmoothMLPParams p q L m` and the
Euclidean/Borel `TensorPack ℝ (deepSmoothMLPShapes p q L m)` from
`Objects.Architecture.EuclideanPack`. -/
def deepSmoothMLPPackEquiv (p q L m : ℕ) [NeZero p] [NeZero q] :
    DeepSmoothMLPParams p q L m ≃ TensorPack ℝ (deepSmoothMLPShapes p q L m) where
  toFun θ :=
    .cons (TorchLean.Tensor.Internal.Rep.ofFn fun c => θ.1.1 c.1 ((zmodEquivFin p).symm c.2.1))
      (.cons (TorchLean.Tensor.Internal.Rep.ofFn fun c => θ.1.2.1 c.1 ((zmodEquivFin p).symm c.2.1))
        (.cons (TorchLean.Tensor.Internal.Rep.ofFn fun c => θ.1.2.2 c.1)
          (.cons (TorchLean.Tensor.Internal.Rep.ofFn fun c => θ.2.2.1 ((zmodEquivFin q).symm c.1) c.2.1)
            (.cons (TorchLean.Tensor.Internal.Rep.ofFn fun c => θ.2.2.2 ((zmodEquivFin q).symm c.1))
              (hiddenLayersToPack θ.2.1)))))
  invFun P :=
    match P with
    | .cons W1 (.cons W2 (.cons bIn (.cons U (.cons bOut rest)))) =>
      ((fun j a => W1 (j, zmodEquivFin p a, PUnit.unit),
        fun j b => W2 (j, zmodEquivFin p b, PUnit.unit),
        fun j => bIn (j, PUnit.unit)),
       hiddenLayersFromPack rest,
       (fun y j => U (zmodEquivFin q y, j, PUnit.unit),
        fun y => bOut (zmodEquivFin q y, PUnit.unit)))
  left_inv θ := by
    rcases θ with ⟨⟨w1, w2, bi⟩, hid, ⟨u, bo⟩⟩
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ (Prod.ext ?_ ?_))
    · funext j a
      simp only [TorchLean.Tensor.Internal.Rep.get_ofFn, Equiv.symm_apply_apply]
    · funext j b
      simp only [TorchLean.Tensor.Internal.Rep.get_ofFn, Equiv.symm_apply_apply]
    · funext j
      simp only [TorchLean.Tensor.Internal.Rep.get_ofFn]
    · exact hiddenLayersFromPack_toPack hid
    · funext y j
      simp only [TorchLean.Tensor.Internal.Rep.get_ofFn, Equiv.symm_apply_apply]
    · funext y
      simp only [TorchLean.Tensor.Internal.Rep.get_ofFn, Equiv.symm_apply_apply]
  right_inv P := by
    cases P with
    | cons W1 r1 => cases r1 with
      | cons W2 r2 => cases r2 with
        | cons bIn r3 => cases r3 with
          | cons U r4 => cases r4 with
            | cons bOut rest =>
              dsimp only
              congr 1
              · apply TorchLean.Tensor.Internal.Rep.ext
                rintro ⟨j, a, ⟨⟩⟩
                simp only [TorchLean.Tensor.Internal.Rep.get_ofFn, Equiv.apply_symm_apply]
              · congr 1
                · apply TorchLean.Tensor.Internal.Rep.ext
                  rintro ⟨j, b, ⟨⟩⟩
                  simp only [TorchLean.Tensor.Internal.Rep.get_ofFn, Equiv.apply_symm_apply]
                · congr 1
                  · apply TorchLean.Tensor.Internal.Rep.ext
                    rintro ⟨j, ⟨⟩⟩
                    simp only [TorchLean.Tensor.Internal.Rep.get_ofFn]
                  · congr 1
                    · apply TorchLean.Tensor.Internal.Rep.ext
                      rintro ⟨y, j, ⟨⟩⟩
                      simp only [TorchLean.Tensor.Internal.Rep.get_ofFn, Equiv.apply_symm_apply]
                    · congr 1
                      · apply TorchLean.Tensor.Internal.Rep.ext
                        rintro ⟨y, ⟨⟩⟩
                        simp only [TorchLean.Tensor.Internal.Rep.get_ofFn, Equiv.apply_symm_apply]
                      · exact hiddenLayersToPack_fromPack rest

/-- Single flat-coordinate update on any Euclidean `TensorPack ℝ ps`. -/
def packUpdateCoord {ps : List Shape} (P : TensorPack ℝ ps) (c : PackCoord ps) (v : ℝ) :
    TensorPack ℝ ps :=
  packOfCoord (fun c' => if c' = c then v else packCoordGet P c')

/-- Empirical softmax cross-entropy loss lifted directly onto `TensorPack ℝ (deepSmoothMLPShapes p q L m)`. -/
def deepSmoothMLPPackEmpCELoss {p q L m n : ℕ} [NeZero p] [NeZero q] (σ : ℝ → ℝ)
    (d : Fin n → (ZMod p × ZMod p) × ZMod q)
    (P : TensorPack ℝ (deepSmoothMLPShapes p q L m)) : ℝ :=
  deepSmoothMLPEmpCELoss σ d ((deepSmoothMLPPackEquiv p q L m).symm P)

/-- Full-parameter exact `EuclideanPack` gradient predicate constraining every flat coordinate
`c : PackCoord (deepSmoothMLPShapes p q L m)` via `HasDerivAt`. -/
def IsExactDeepSmoothPackGrad {p q L m n : ℕ} [NeZero p] [NeZero q] (σ : ℝ → ℝ)
    (d : Fin n → (ZMod p × ZMod p) × ZMod q)
    (P G : TensorPack ℝ (deepSmoothMLPShapes p q L m)) : Prop :=
  ∀ c : PackCoord (deepSmoothMLPShapes p q L m),
    HasDerivAt (fun v => deepSmoothMLPPackEmpCELoss σ d (packUpdateCoord P c v))
      (packCoordGet G c) (packCoordGet P c)

private theorem differentiableAt_hiddenLayersFromPack_coord {m k : ℕ}
    (P_of : ℝ → TensorPack ℝ (deepSmoothHiddenShapes m k)) (v₀ : ℝ)
    (hcoord : ∀ c : PackCoord (deepSmoothHiddenShapes m k),
      DifferentiableAt ℝ (fun v => packCoordGet (P_of v) c) v₀) :
    (∀ ℓ r c, DifferentiableAt ℝ (fun v => (hiddenLayersFromPack (P_of v) ℓ).1 r c) v₀) ∧
    (∀ ℓ r, DifferentiableAt ℝ (fun v => (hiddenLayersFromPack (P_of v) ℓ).2 r) v₀) := by
  induction k with
  | zero => exact ⟨fun ℓ => Fin.elim0 ℓ, fun ℓ => Fin.elim0 ℓ⟩
  | succ k ih =>
    let headW : ℝ → Tensor ℝ [m, m] := fun v =>
      match P_of v with | .cons W _ => W
    let headB : ℝ → Tensor ℝ [m] := fun v =>
      match P_of v with | .cons _ (.cons b _) => b
    let tailP : ℝ → TensorPack ℝ (deepSmoothHiddenShapes m k) := fun v =>
      match P_of v with | .cons _ (.cons _ rest) => rest
    have hW : ∀ r c, DifferentiableAt ℝ (fun v => headW v (r, c, PUnit.unit)) v₀ := by
      intro r c
      have hc := hcoord (.inl (r, c, PUnit.unit))
      have heq : (fun v => headW v (r, c, PUnit.unit)) =
          fun v => packCoordGet (P_of v) (.inl (r, c, PUnit.unit)) := by
        funext v; dsimp only [headW]; cases P_of v with | cons W _ => rfl
      rwa [heq]
    have hb : ∀ r, DifferentiableAt ℝ (fun v => headB v (r, PUnit.unit)) v₀ := by
      intro r
      have hc := hcoord (.inr (.inl (r, PUnit.unit)))
      have heq : (fun v => headB v (r, PUnit.unit)) =
          fun v => packCoordGet (P_of v) (.inr (.inl (r, PUnit.unit))) := by
        funext v
        dsimp only [headB]
        cases P_of v with | cons W rest => cases rest with | cons b _ => rfl
      rwa [heq]
    have htail : ∀ c : PackCoord (deepSmoothHiddenShapes m k),
        DifferentiableAt ℝ (fun v => packCoordGet (tailP v) c) v₀ := by
      intro c
      have hc := hcoord (.inr (.inr c))
      have heq : (fun v => packCoordGet (tailP v) c) =
          fun v => packCoordGet (P_of v) (.inr (.inr c)) := by
        funext v
        dsimp only [tailP]
        cases P_of v with | cons W rest => cases rest with | cons b rest' => rfl
      rwa [heq]
    have iht := ih tailP htail
    refine ⟨fun ℓ r c => ?_, fun ℓ r => ?_⟩
    · refine Fin.cases ?_ ?_ ℓ
      · have heq : (fun v => (hiddenLayersFromPack (P_of v) 0).1 r c) =
            fun v => headW v (r, c, PUnit.unit) := by
          funext v
          dsimp only [headW]
          cases P_of v with | cons W rest => cases rest with | cons b rest' => rfl
        rw [heq]; exact hW r c
      · intro j
        have heq : (fun v => (hiddenLayersFromPack (P_of v) j.succ).1 r c) =
            fun v => (hiddenLayersFromPack (tailP v) j).1 r c := by
          funext v
          dsimp only [tailP]
          cases P_of v with | cons W rest => cases rest with | cons b rest' => rfl
        rw [heq]; exact iht.1 j r c
    · refine Fin.cases ?_ ?_ ℓ
      · have heq : (fun v => (hiddenLayersFromPack (P_of v) 0).2 r) =
            fun v => headB v (r, PUnit.unit) := by
          funext v
          dsimp only [headB]
          cases P_of v with | cons W rest => cases rest with | cons b rest' => rfl
        rw [heq]; exact hb r
      · intro j
        have heq : (fun v => (hiddenLayersFromPack (P_of v) j.succ).2 r) =
            fun v => (hiddenLayersFromPack (tailP v) j).2 r := by
          funext v
          dsimp only [tailP]
          cases P_of v with | cons W rest => cases rest with | cons b rest' => rfl
        rw [heq]; exact iht.2 j r

/-- **Kernel-Proved Unique Full-Parameter Gradient on `Objects.Architecture.EuclideanPack`:**
for any globally differentiable activation `σ` (in particular `smoothSiLU`), every dataset `d`, and
every Euclidean parameter pack `P : TensorPack ℝ (deepSmoothMLPShapes p q L m)`, there exists a
**unique** exact flat-coordinate gradient pack `G : TensorPack ℝ (deepSmoothMLPShapes p q L m)`
satisfying `IsExactDeepSmoothPackGrad σ d P G`. -/
theorem exists_unique_exactDeepSmoothGrad_pack {p q L m n : ℕ} [NeZero p] [NeZero q]
    {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    (d : Fin n → (ZMod p × ZMod p) × ZMod q)
    (P : TensorPack ℝ (deepSmoothMLPShapes p q L m)) :
    ∃! G : TensorPack ℝ (deepSmoothMLPShapes p q L m), IsExactDeepSmoothPackGrad σ d P G := by
  let G0 : TensorPack ℝ (deepSmoothMLPShapes p q L m) :=
    packOfCoord fun c =>
      deriv (fun v => deepSmoothMLPPackEmpCELoss σ d (packUpdateCoord P c v)) (packCoordGet P c)
  have hG0 : IsExactDeepSmoothPackGrad σ d P G0 := by
    intro c
    rw [packCoordGet_packOfCoord]
    have hcoord : ∀ c' : PackCoord (deepSmoothMLPShapes p q L m),
        DifferentiableAt ℝ (fun v => packCoordGet (packUpdateCoord P c v) c') (packCoordGet P c) := by
      intro c'
      simp only [packUpdateCoord, packCoordGet_packOfCoord]
      by_cases h : c' = c
      · simp only [h, ↓reduceIte]; exact differentiableAt_id
      · simp only [h, ↓reduceIte]; exact differentiableAt_const _
    let θ_of : ℝ → DeepSmoothMLPParams p q L m :=
      fun v => (deepSmoothMLPPackEquiv p q L m).symm (packUpdateCoord P c v)
    have hrest : ∀ c' : PackCoord (deepSmoothHiddenShapes m (L - 2)),
        DifferentiableAt ℝ
          (fun v => packCoordGet
            (match packUpdateCoord P c v with
              | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ rest)))) => rest) c')
          (packCoordGet P c) := by
      intro c'
      have hc' := hcoord (.inr (.inr (.inr (.inr (.inr c')))))
      have heq : (fun v => packCoordGet
          (match packUpdateCoord P c v with
            | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ rest)))) => rest) c') =
          fun v => packCoordGet (packUpdateCoord P c v) (.inr (.inr (.inr (.inr (.inr c'))))) := by
        funext v
        cases packUpdateCoord P c v with
        | cons _ r1 => cases r1 with
          | cons _ r2 => cases r2 with
            | cons _ r3 => cases r3 with
              | cons _ r4 => cases r4 with
                | cons _ rest => rfl
      rwa [heq]
    have hhid := differentiableAt_hiddenLayersFromPack_coord _ (packCoordGet P c) hrest
    have hdiff : DifferentiableAt ℝ
        (fun v => deepSmoothMLPPackEmpCELoss σ d (packUpdateCoord P c v)) (packCoordGet P c) := by
      refine differentiableAt_deepSmoothMLPEmpCELoss hσ d θ_of (packCoordGet P c)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro j a
        have heq : (fun v => (θ_of v).1.1 j a) =
            fun v => packCoordGet (packUpdateCoord P c v) (.inl (j, zmodEquivFin p a, PUnit.unit)) := by
          funext v
          dsimp only [θ_of, deepSmoothMLPPackEquiv]
          cases packUpdateCoord P c v with
          | cons _ r1 => cases r1 with | cons _ r2 => cases r2 with
            | cons _ r3 => cases r3 with | cons _ r4 => cases r4 with | cons _ _ => rfl
        rw [heq]; exact hcoord _
      · intro j b
        have heq : (fun v => (θ_of v).1.2.1 j b) =
            fun v => packCoordGet (packUpdateCoord P c v) (.inr (.inl (j, zmodEquivFin p b, PUnit.unit))) := by
          funext v
          dsimp only [θ_of, deepSmoothMLPPackEquiv]
          cases packUpdateCoord P c v with
          | cons _ r1 => cases r1 with | cons _ r2 => cases r2 with
            | cons _ r3 => cases r3 with | cons _ r4 => cases r4 with | cons _ _ => rfl
        rw [heq]; exact hcoord _
      · intro j
        have heq : (fun v => (θ_of v).1.2.2 j) =
            fun v => packCoordGet (packUpdateCoord P c v) (.inr (.inr (.inl (j, PUnit.unit)))) := by
          funext v
          dsimp only [θ_of, deepSmoothMLPPackEquiv]
          cases packUpdateCoord P c v with
          | cons _ r1 => cases r1 with | cons _ r2 => cases r2 with
            | cons _ r3 => cases r3 with | cons _ r4 => cases r4 with | cons _ _ => rfl
        rw [heq]; exact hcoord _
      · intro ℓ r c0
        have heq : (fun v => ((θ_of v).2.1 ℓ).1 r c0) =
            fun v => (hiddenLayersFromPack
              (match packUpdateCoord P c v with
                | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ rest)))) => rest) ℓ).1 r c0 := by
          funext v
          dsimp only [θ_of, deepSmoothMLPPackEquiv]
          cases packUpdateCoord P c v with
          | cons _ r1 => cases r1 with | cons _ r2 => cases r2 with
            | cons _ r3 => cases r3 with | cons _ r4 => cases r4 with | cons _ _ => rfl
        rw [heq]; exact hhid.1 ℓ r c0
      · intro ℓ r
        have heq : (fun v => ((θ_of v).2.1 ℓ).2 r) =
            fun v => (hiddenLayersFromPack
              (match packUpdateCoord P c v with
                | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ rest)))) => rest) ℓ).2 r := by
          funext v
          dsimp only [θ_of, deepSmoothMLPPackEquiv]
          cases packUpdateCoord P c v with
          | cons _ r1 => cases r1 with | cons _ r2 => cases r2 with
            | cons _ r3 => cases r3 with | cons _ r4 => cases r4 with | cons _ _ => rfl
        rw [heq]; exact hhid.2 ℓ r
      · intro y j
        have heq : (fun v => (θ_of v).2.2.1 y j) =
            fun v => packCoordGet (packUpdateCoord P c v)
              (.inr (.inr (.inr (.inl (zmodEquivFin q y, j, PUnit.unit))))) := by
          funext v
          dsimp only [θ_of, deepSmoothMLPPackEquiv]
          cases packUpdateCoord P c v with
          | cons _ r1 => cases r1 with | cons _ r2 => cases r2 with
            | cons _ r3 => cases r3 with | cons _ r4 => cases r4 with | cons _ _ => rfl
        rw [heq]; exact hcoord _
      · intro y
        have heq : (fun v => (θ_of v).2.2.2 y) =
            fun v => packCoordGet (packUpdateCoord P c v)
              (.inr (.inr (.inr (.inr (.inl (zmodEquivFin q y, PUnit.unit)))))) := by
          funext v
          dsimp only [θ_of, deepSmoothMLPPackEquiv]
          cases packUpdateCoord P c v with
          | cons _ r1 => cases r1 with | cons _ r2 => cases r2 with
            | cons _ r3 => cases r3 with | cons _ r4 => cases r4 with | cons _ _ => rfl
        rw [heq]; exact hcoord _
    exact hdiff.hasDerivAt
  refine ⟨G0, hG0, fun G hG => pack_ext fun c => (hG c).unique (hG0 c)⟩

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

/-- Iterated `t`-step decoupled AdamW trajectory on `DeepSmoothMLPParams p q L m`. -/
def deepSmoothMLPAdamWTrajectory {p q L m : ℕ} (η wd β₁ β₂ ε_a : ℝ)
    (grad : ℕ → DeepSmoothMLPParams p q L m → DeepSmoothMLPParams p q L m)
    (θ₀ : DeepSmoothMLPParams p q L m) : ℕ → DeepSmoothMLPAdamWState p q L m
  | 0 => deepSmoothMLPAdamWInit θ₀
  | t + 1 =>
      let st := deepSmoothMLPAdamWTrajectory η wd β₁ β₂ ε_a grad θ₀ t
      deepSmoothMLPAdamWStep η wd β₁ β₂ ε_a (grad t st.params) st

/-- Isotropic zero-mean product probability measure on `DeepSmoothMLPParams p q L m`. -/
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

/-! ## Section 4: Three First-Class Zero-`sorry` `Problems.OpenClaim` Records -/

/-- Parameter regime `(p, L, m)` for Task-1 unrestricted deep nonlinear AdamW grokking. -/
structure Task1GrokkingRegime where
  p : ℕ
  L : ℕ
  m : ℕ

/-- Admissible regime `{r | Nat.Prime r.p ∧ 5 ≤ r.p ∧ 2 ≤ r.L ∧ 4 * r.p ≤ r.m}`. -/
def task1GrokkingRegimeRegion : Set Task1GrokkingRegime :=
  {r | Nat.Prime r.p ∧ 5 ≤ r.p ∧ 2 ≤ r.L ∧ 4 * r.p ≤ r.m}

/-- Tier-A non-vacuity witness for `task1GrokkingRegimeRegion` at `(p = 5, L = 2, m = 20)`,
jointly backed by `Assumptions.Instances.ModArith.relabelRegion_wellPosedWitnessed`. -/
theorem task1GrokkingRegime_witnessed : Witnessed task1GrokkingRegimeRegion := by
  refine ⟨⟨5, 2, 20⟩, ?_⟩
  show Nat.Prime 5 ∧ 5 ≤ 5 ∧ 2 ≤ 2 ∧ 4 * 5 ≤ 20
  exact ⟨by decide, by omega, by omega, by omega⟩

/-- Every regime in `task1GrokkingRegimeRegion` admits a Tier-A `WellPosedWitnessed` Task-1 setup. -/
theorem task1GrokkingRegime_wellPosed {r : Task1GrokkingRegime} [NeZero r.p]
    (hr : r ∈ task1GrokkingRegimeRegion) :
    WellPosedWitnessed
      (relabelRegion r.p (ZMod r.p) (ZMod r.p × ZMod r.p → ZMod r.p)
        (ZMod r.p × ZMod r.p → ZMod r.p) 1) := by
  have h1 : 1 ≤ r.p * r.p := by have := hr.2.1; nlinarith
  exact relabelRegion_wellPosedWitnessed r.p le_rfl h1

/-- Per-regime conclusion for Task-1 unrestricted deep nonlinear AdamW grokking. -/
def task1GrokkingConclusion (p L m : ℕ) [NeZero p] : Prop :=
  ∃ (α_c η wd β₁ β₂ ε_a : ℝ) (ν : Measure ℝ) (T_mem T_grok : ℕ),
    0 < α_c ∧ α_c < 3 / 4 ∧
    (∃ n : ℕ, α_c * ((p * p : ℕ) : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ (3 / 4 : ℝ) * ((p * p : ℕ) : ℝ)) ∧
    (∃ n : ℕ, 1 ≤ n ∧ (n : ℝ) ≤ (α_c / 2) * ((p * p : ℕ) : ℝ)) ∧
    0 < η ∧ 0 < wd ∧ 0 < β₁ ∧ β₁ < 1 ∧ 0 < β₂ ∧ β₂ < 1 ∧ 0 < ε_a ∧
    IsProbabilityMeasure ν ∧ (∫ x, x ∂ν = 0) ∧ (0 < ∫ x, x ^ 2 ∂ν) ∧
    T_mem < T_grok ∧
    ∀ (π : Equiv.Perm (ZMod p)) (n : ℕ)
      (S : Measure (Fin n → (ZMod p × ZMod p) × ZMod p)),
      Sampling.GuardedWithoutReplacement (relabelTask π) S →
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

/-- **First-Class Zero-`sorry` `Problems.OpenClaim` 1 (`OpenFrontier_Task1_DeepNonlinearAdamWGrokking`):**
unrestricted two-phase memorization-to-generalization grokking transition for arbitrary-depth
(`L ≥ 2`), width-`m` (`m ≥ 4 * p`) smooth SiLU MLPs trained with isotropic random init and
exact full-parameter AdamW (`IsExactDeepSmoothGrad`) on Task 1 (`Nat.Prime p, 5 ≤ p`). -/
def openClaim_task1_deepNonlinearAdamWGrokking : OpenClaim Task1GrokkingRegime where
  region := task1GrokkingRegimeRegion
  conclusion := fun r =>
    if h : r.p ≠ 0 then
      haveI : NeZero r.p := ⟨h⟩
      task1GrokkingConclusion r.p r.L r.m
    else True
  family := .optimization
  signature := ⟨.populationRisk, .limitEndpoint, .highProb, .exact⟩
  id := "OpenFrontier.ModArith.Task1.DeepNonlinearAdamWGrokking"
  nonvacuous := task1GrokkingRegime_witnessed
  description :=
    "Two-phase memorization-to-generalization grokking transition and sharp critical sample " ++
    "fraction α_c(p) ∈ (0, 3/4) for unrestricted depth-L (L ≥ 2), width-m (m ≥ 4p) smooth SiLU " ++
    "MLPs trained with isotropic random init and exact full-parameter AdamW on relabelled mod-p addition."

/-- Exact Prop formulation of Open Frontier Conjecture 1. -/
def OpenFrontier_Task1_DeepNonlinearAdamWGrokking (p L m : ℕ) [NeZero p] : Prop :=
  Nat.Prime p → 5 ≤ p → 2 ≤ L → 4 * p ≤ m → task1GrokkingConclusion p L m

/-- Exact equivalence linking `OpenFrontier_Task1_DeepNonlinearAdamWGrokking` to resolving
`openClaim_task1_deepNonlinearAdamWGrokking`. -/
theorem openFrontier_task1_grokking_iff_holds :
    (∀ (p L m : ℕ) [NeZero p], OpenFrontier_Task1_DeepNonlinearAdamWGrokking p L m) ↔
      Holds openClaim_task1_deepNonlinearAdamWGrokking.region
        openClaim_task1_deepNonlinearAdamWGrokking.conclusion := by
  constructor
  · intro h r hr
    have hne : r.p ≠ 0 := hr.1.ne_zero
    have : NeZero r.p := ⟨hne⟩
    dsimp only [openClaim_task1_deepNonlinearAdamWGrokking]
    rw [dite_eq_left hne]
    exact h r.p r.L r.m hr.1 hr.2.1 hr.2.2.1 hr.2.2.2
  · intro h p L m _ hp hp5 hL hm
    have hres := h ⟨p, L, m⟩ ⟨hp, hp5, hL, hm⟩
    have hne : p ≠ 0 := hp.ne_zero
    dsimp only [openClaim_task1_deepNonlinearAdamWGrokking] at hres
    rwa [dite_eq_left hne] at hres

/-- Parameter regime `(p, q, L, m)` for Task-2 unrestricted compositional AdamW grokking. -/
structure Task2GrokkingRegime where
  p : ℕ
  q : ℕ
  L : ℕ
  m : ℕ

/-- Admissible regime `{r | Nat.Prime r.p ∧ Nat.Prime r.q ∧ r.q < r.p ∧ 5 ≤ r.p ∧ 2 ≤ r.L ∧ 4 * r.p ≤ r.m}`. -/
def task2GrokkingRegimeRegion : Set Task2GrokkingRegime :=
  {r | Nat.Prime r.p ∧ Nat.Prime r.q ∧ r.q < r.p ∧ 5 ≤ r.p ∧ 2 ≤ r.L ∧ 4 * r.p ≤ r.m}

/-- Tier-A non-vacuity witness for `task2GrokkingRegimeRegion` at `(p = 5, q = 2, L = 2, m = 20)`. -/
theorem task2GrokkingRegime_witnessed : Witnessed task2GrokkingRegimeRegion := by
  refine ⟨⟨5, 2, 2, 20⟩, ?_⟩
  show Nat.Prime 5 ∧ Nat.Prime 2 ∧ 2 < 5 ∧ 5 ≤ 5 ∧ 2 ≤ 2 ∧ 4 * 5 ≤ 20
  exact ⟨by decide, by decide, by omega, by omega, by omega, by omega⟩

/-- Every regime in `task2GrokkingRegimeRegion` admits a Tier-A `WellPosedWitnessed` Task-2 setup. -/
theorem task2GrokkingRegime_wellPosed {r : Task2GrokkingRegime} [NeZero r.p] [NeZero r.q]
    (hr : r ∈ task2GrokkingRegimeRegion) :
    WellPosedWitnessed
      (foldedRegion r.p r.q (ZMod r.q) (ZMod r.p × ZMod r.p → ZMod r.q)
        (ZMod r.p × ZMod r.p → ZMod r.q) 1) := by
  have h1 : 1 ≤ r.p * r.p := by have := hr.2.2.2.1; nlinarith
  exact foldedRegion_wellPosedWitnessed r.p r.q le_rfl h1

/-- Per-regime conclusion for Task-2 unrestricted deep nonlinear compositional AdamW grokking. -/
def task2GrokkingConclusion (p q L m : ℕ) [NeZero p] [NeZero q] : Prop :=
  ∃ (α_c η wd β₁ β₂ ε_a : ℝ) (ν : Measure ℝ) (T_mem T_grok : ℕ),
    0 < α_c ∧ α_c < 3 / 4 ∧
    (∃ n : ℕ, α_c * ((p * p : ℕ) : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ (3 / 4 : ℝ) * ((p * p : ℕ) : ℝ)) ∧
    (∃ n : ℕ, 1 ≤ n ∧ (n : ℝ) ≤ (α_c / 2) * ((p * p : ℕ) : ℝ)) ∧
    0 < η ∧ 0 < wd ∧ 0 < β₁ ∧ β₁ < 1 ∧ 0 < β₂ ∧ β₂ < 1 ∧ 0 < ε_a ∧
    IsProbabilityMeasure ν ∧ (∫ x, x ∂ν = 0) ∧ (0 < ∫ x, x ^ 2 ∂ν) ∧
    T_mem < T_grok ∧
    ∀ (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) (n : ℕ)
      (S : Measure (Fin n → (ZMod p × ZMod p) × ZMod q)),
      Sampling.GuardedWithoutReplacement (relabelFoldedTask π_in π_out) S →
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

/-- **First-Class Zero-`sorry` `Problems.OpenClaim` 2 (`OpenFrontier_Task2_DeepNonlinearCompositionalGrokking`):**
unrestricted deep nonlinear smooth SiLU MLP trained with exact full-parameter AdamW on Task 2
(`relabelFoldedTarget π_in π_out`) discovers the factored 2-stage `(addTarget p → foldMod q)`
circuit above `α_c(p, q)` while memorizing without generalizing below `α_c / 2`. -/
def openClaim_task2_deepNonlinearCompositionalGrokking : OpenClaim Task2GrokkingRegime where
  region := task2GrokkingRegimeRegion
  conclusion := fun r =>
    if h : r.p ≠ 0 ∧ r.q ≠ 0 then
      haveI : NeZero r.p := ⟨h.1⟩
      haveI : NeZero r.q := ⟨h.2⟩
      task2GrokkingConclusion r.p r.q r.L r.m
    else True
  family := .representation
  signature := ⟨.circuitStructure, .limitEndpoint, .highProb, .exact⟩
  id := "OpenFrontier.ModArith.Task2.DeepNonlinearCompositionalGrokking"
  nonvacuous := task2GrokkingRegime_witnessed
  description :=
    "Compositional grokking and emergent linearly-decodable latent ZMod-p sum representation " ++
    "for unrestricted depth-L smooth SiLU MLPs trained with exact full-parameter AdamW on " ++
    "folded modular addition ((a + b) mod p) mod q."

/-- Exact Prop formulation of Open Frontier Conjecture 2. -/
def OpenFrontier_Task2_DeepNonlinearCompositionalGrokking (p q L m : ℕ)
    [NeZero p] [NeZero q] : Prop :=
  Nat.Prime p → Nat.Prime q → q < p → 5 ≤ p → 2 ≤ L → 4 * p ≤ m →
    task2GrokkingConclusion p q L m

/-- Exact equivalence linking `OpenFrontier_Task2_DeepNonlinearCompositionalGrokking` to resolving
`openClaim_task2_deepNonlinearCompositionalGrokking`. -/
theorem openFrontier_task2_grokking_iff_holds :
    (∀ (p q L m : ℕ) [NeZero p] [NeZero q],
      OpenFrontier_Task2_DeepNonlinearCompositionalGrokking p q L m) ↔
      Holds openClaim_task2_deepNonlinearCompositionalGrokking.region
        openClaim_task2_deepNonlinearCompositionalGrokking.conclusion := by
  constructor
  · intro h r hr
    have hne : r.p ≠ 0 ∧ r.q ≠ 0 := ⟨hr.1.ne_zero, hr.2.1.ne_zero⟩
    have : NeZero r.p := ⟨hne.1⟩
    have : NeZero r.q := ⟨hne.2⟩
    dsimp only [openClaim_task2_deepNonlinearCompositionalGrokking]
    rw [dite_eq_left hne]
    exact h r.p r.q r.L r.m hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2.1 hr.2.2.2.2.2
  · intro h p q L m _ _ hp hq hqp hp5 hL hm
    have hres := h ⟨p, q, L, m⟩ ⟨hp, hq, hqp, hp5, hL, hm⟩
    have hne : p ≠ 0 ∧ q ≠ 0 := ⟨hp.ne_zero, hq.ne_zero⟩
    dsimp only [openClaim_task2_deepNonlinearCompositionalGrokking] at hres
    rwa [dite_eq_left hne] at hres

/-- Admissible prime regime `{p : ℕ | Nat.Prime p ∧ 5 ≤ p}` for sharp group-law `LocalToGlobal`. -/
def primeGe5Region : Set ℕ :=
  {p | Nat.Prime p ∧ 5 ≤ p}

/-- Tier-A non-vacuity witness for `primeGe5Region` at `p = 5`. -/
theorem primeGe5Region_witnessed : Witnessed primeGe5Region :=
  ⟨5, by decide, by omega⟩

/-- **First-Class Zero-`sorry` `Problems.OpenClaim` 3 (`OpenFrontier_Task1_SharpConstGroupLawLocalToGlobal`):**
dimension-independent `O(1)` (`c = 64`) `LocalToGlobal` stability constant for `relabelGroupCheck`
against `relabelHypothesisClass p` across all primes `p ≥ 5`. -/
def openClaim_task1_sharpConstGroupLawLocalToGlobal : OpenClaim ℕ where
  region := primeGe5Region
  conclusion := fun p =>
    if h : p ≠ 0 then
      haveI : NeZero p := ⟨h⟩
      LocalToGlobal (uniformOn (Set.univ : Set (ZMod p × ZMod p)))
        (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p)))
        relabelGroupCheck (relabelHypothesisClass p) (ENNReal.ofReal 64)
    else True
  family := .bridge
  signature := ⟨.bridgeTestability, .valueBound, .deterministic, .upper⟩
  id := "OpenFrontier.ModArith.Task1.SharpConstGroupLawLocalToGlobal"
  nonvacuous := primeGe5Region_witnessed
  description :=
    "Dimension-independent O(1) (c = 64) LocalToGlobal stability constant for the π-invariant " ++
    "abelian group-law tester relabelGroupCheck against relabelHypothesisClass p for primes p ≥ 5, " ++
    "strictly sharpening the proved p^3 stability bound."

/-- Exact Prop formulation of Open Frontier Conjecture 3. -/
def OpenFrontier_Task1_SharpConstGroupLawLocalToGlobal (p : ℕ) [NeZero p] : Prop :=
  Nat.Prime p ∧ 5 ≤ p →
    LocalToGlobal (uniformOn (Set.univ : Set (ZMod p × ZMod p)))
      (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p)))
      relabelGroupCheck (relabelHypothesisClass p) (ENNReal.ofReal 64)

/-- Exact equivalence linking `OpenFrontier_Task1_SharpConstGroupLawLocalToGlobal` to resolving
`openClaim_task1_sharpConstGroupLawLocalToGlobal`. -/
theorem openFrontier_sharpConstGroupLaw_iff_holds :
    (∀ (p : ℕ) [NeZero p], OpenFrontier_Task1_SharpConstGroupLawLocalToGlobal p) ↔
      Holds openClaim_task1_sharpConstGroupLawLocalToGlobal.region
        openClaim_task1_sharpConstGroupLawLocalToGlobal.conclusion := by
  constructor
  · intro h p hp
    have hne : p ≠ 0 := hp.1.ne_zero
    have : NeZero p := ⟨hne⟩
    dsimp only [openClaim_task1_sharpConstGroupLawLocalToGlobal]
    rw [dite_eq_left hne]
    exact h p hp
  · intro h p _ hp
    have hres := h p hp
    have hne : p ≠ 0 := hp.1.ne_zero
    dsimp only [openClaim_task1_sharpConstGroupLawLocalToGlobal] at hres
    rwa [dite_eq_left hne] at hres

/-! ## Section 5: `Problems.TheoremFamily` & Kernel-Checked `Problems.Dominates` Exports -/

/-- **Theorem Family (Proved `p³` `GroupLawTester` `LocalToGlobal` over `primeGe5Region`)**:
the proved polynomial stability counterpart of `openClaim_task1_sharpConstGroupLawLocalToGlobal`. -/
def provedGroupLawPolyLocalToGlobalFamily : TheoremFamily ℕ where
  region := primeGe5Region
  conclusion := fun p =>
    if h : p ≠ 0 then
      haveI : NeZero p := ⟨h⟩
      LocalToGlobal (uniformOn (Set.univ : Set (ZMod p × ZMod p)))
        (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p)))
        relabelGroupCheck (relabelHypothesisClass p) ((p ^ 3 : ℕ) : ℝ≥0∞)
    else True
  family := .bridge
  signature := ⟨.bridgeTestability, .valueBound, .deterministic, .upper⟩
  proved := by
    intro p hp
    have hne : p ≠ 0 := hp.1.ne_zero
    have : NeZero p := ⟨hne⟩
    have : Fact (Nat.Prime p) := ⟨hp.1⟩
    rw [dite_eq_left hne]
    exact relabelGroupCheck_localToGlobal_prime (p := p)

/-- **Kernel-Checked Open-Frontier Dominance (`c = 64 ⪰ p³` for `p ≥ 5`)**:
resolving `openClaim_task1_sharpConstGroupLawLocalToGlobal` directly dominates the proved `p³`
`GroupLawTester` `LocalToGlobal` theorem family (since `64 ≤ 5³ = 125 ≤ p³` for all `p ≥ 5`). -/
theorem openClaim_sharpConstGroupLaw_dominates_provedPoly :
    Dominates
      openClaim_task1_sharpConstGroupLawLocalToGlobal.toClaimSpec
      provedGroupLawPolyLocalToGlobalFamily.toClaimSpec := by
  refine ⟨fun _ hp => hp, fun p hp h64 => ?_⟩
  have hne : p ≠ 0 := hp.1.ne_zero
  have : NeZero p := ⟨hne⟩
  dsimp only [openClaim_task1_sharpConstGroupLawLocalToGlobal,
    provedGroupLawPolyLocalToGlobalFamily] at h64 ⊢
  rw [dite_eq_left hne] at h64 ⊢
  intro f
  have hc : ENNReal.ofReal 64 ≤ ((p ^ 3 : ℕ) : ℝ≥0∞) := by
    have h64_nat : ENNReal.ofReal 64 = ((64 : ℕ) : ℝ≥0∞) := by
      rw [show (64 : ℝ) = ((64 : ℕ) : ℝ) by norm_num, ENNReal.ofReal_natCast]
    rw [h64_nat]
    have hp5 : 5 ≤ p := hp.2
    have hle : 64 ≤ p ^ 3 := le_trans (by decide : 64 ≤ 5 ^ 3) (Nat.pow_le_pow_left hp5 3)
    exact_mod_cast hle
  exact le_trans (h64 f) (mul_le_mul_left hc _)

/-- **Theorem Family (Tractable Architecture Exact Task-1 over `relabelRegion`)**. -/
def tractableArchTask1Family (arch : TractableArch) {p : ℕ} [NeZero p]
    (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod p) O Θ U n) where
  region := relabelRegion p O Θ U n
  conclusion := fun s =>
    ∃ π : Equiv.Perm (ZMod p),
      s.world.task = relabelTask π ∧
      ∀ a b c : ZMod p,
        tractableArchTask1Logits arch π (a, b) c =
          if c = relabelTarget π (a, b) then (p : ℝ) else 0
  family := .approximation
  signature := ⟨.approximation, .valueBound, .existential, .exact⟩
  proved := by
    intro s hs
    obtain ⟨π, htask, _⟩ := hs.2
    exact ⟨π, htask, tractableArch_exact_task1 arch π⟩

/-- **Theorem Family (Tractable Architecture Exact Task-1 Specialized to `exactRegion`)**. -/
def tractableArchTask1ExactAddFamily (arch : TractableArch) {p : ℕ} [NeZero p]
    (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod p) O Θ U n) where
  region := exactRegion p O Θ U n
  conclusion := fun s =>
    ∃ π : Equiv.Perm (ZMod p),
      s.world.task = relabelTask π ∧
      ∀ a b c : ZMod p,
        tractableArchTask1Logits arch π (a, b) c =
          if c = relabelTarget π (a, b) then (p : ℝ) else 0
  family := .approximation
  signature := ⟨.approximation, .valueBound, .existential, .exact⟩
  proved := fun s hs =>
    (tractableArchTask1Family arch (p := p) O Θ U n).proved s
      (exactRegion_subset_relabelRegion p O Θ U n hs)

/-- **Kernel-checked Dominance**: `tractableArchTask1Family` over `relabelRegion` dominates its
specialization to `exactRegion`. -/
theorem tractableArchTask1_dominates_exactAdd (arch : TractableArch) {p : ℕ} [NeZero p]
    (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    Dominates
      (tractableArchTask1Family arch (p := p) O Θ U n).toClaimSpec
      (tractableArchTask1ExactAddFamily arch (p := p) O Θ U n).toClaimSpec :=
  ⟨exactRegion_subset_relabelRegion p O Θ U n, fun _ _ h => h⟩

/-- **Theorem Family (Tractable Architecture Exact Task-2 over `foldedRegion`)**. -/
def tractableArchTask2Family (arch : TractableArch) {p q : ℕ} [NeZero p] [NeZero q]
    (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod q) O Θ U n) where
  region := foldedRegion p q O Θ U n
  conclusion := fun s =>
    ∃ (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)),
      s.world.task = relabelFoldedTask π_in π_out ∧
      ∀ a b : ZMod p, ∀ y : ZMod q,
        tractableArchTask2Logits arch π_in π_out (a, b) y =
          if y = relabelFoldedTarget π_in π_out (a, b) then (p : ℝ) else 0
  family := .approximation
  signature := ⟨.approximation, .valueBound, .existential, .exact⟩
  proved := by
    intro s hs
    obtain ⟨π_in, π_out, htask, _⟩ := hs.2
    exact ⟨π_in, π_out, htask, tractableArch_exact_task2 arch π_in π_out⟩

/-- **Theorem Family (Tractable Parameter-Budget Realization over `relabelRegion`)**:
existence of an exact Task-1 tractable architecture with parameter count `≤ budget`. -/
def tractableParamBudgetFamily {p : ℕ} [NeZero p] (budget : ℝ≥0∞)
    (h_ach : (task1PredictedCost .selectiveSSM p).params ≤ budget)
    (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod p) O Θ U n) where
  region := relabelRegion p O Θ U n
  conclusion := fun s =>
    ∃ (π : Equiv.Perm (ZMod p)) (arch : TractableArch),
      s.world.task = relabelTask π ∧
      (task1PredictedCost arch p).params ≤ budget ∧
      ∀ a b c : ZMod p,
        tractableArchTask1Logits arch π (a, b) c =
          if c = relabelTarget π (a, b) then (p : ℝ) else 0
  family := .approximation
  signature := ⟨.resourceTradeoff, .valueBound, .existential, .upper⟩
  proved := by
    intro s hs
    obtain ⟨π, htask, _⟩ := hs.2
    exact ⟨π, .selectiveSSM, htask, h_ach, tractableArch_exact_task1 .selectiveSSM π⟩

/-- **Theorem Family (`SelectiveSSM` Parameter Budget over `relabelRegion`)**. -/
def selectiveSSMParamBudgetFamily {p : ℕ} [NeZero p]
    (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod p) O Θ U n) :=
  tractableParamBudgetFamily (p := p) (task1PredictedCost .selectiveSSM p).params le_rfl O Θ U n

/-- **Theorem Family (`QuadMLP` Parameter Budget over `relabelRegion`)**. -/
def quadMlpParamBudgetFamily {p : ℕ} [NeZero p]
    (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod p) O Θ U n) :=
  tractableParamBudgetFamily (p := p) (task1PredictedCost .quadMLP p).params
    (le_of_lt (tractableArch_param_ordering (qMod := 1) (Nat.pos_of_ne_zero (NeZero.ne p))).2.2.2.2.1)
    O Θ U n

/-- **Theorem Family (`OneLayerAttention` Parameter Budget over `relabelRegion`)**. -/
def oneLayerAttnParamBudgetFamily {p : ℕ} [NeZero p]
    (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod p) O Θ U n) :=
  tractableParamBudgetFamily (p := p) (task1PredictedCost .oneLayerAttention p).params
    (le_trans
      (le_of_lt (tractableArch_param_ordering (qMod := 1) (Nat.pos_of_ne_zero (NeZero.ne p))).2.2.2.2.1)
      (le_of_lt (tractableArch_param_ordering (qMod := 1) (Nat.pos_of_ne_zero (NeZero.ne p))).2.2.2.2.2))
    O Θ U n

/-- **Kernel-checked Dominance**: `SelectiveSSM` parameter budget dominates `QuadMLP` parameter budget. -/
theorem selectiveSSMParamBudget_dominates_quadMlp {p : ℕ} [NeZero p]
    (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    Dominates
      (selectiveSSMParamBudgetFamily (p := p) O Θ U n).toClaimSpec
      (quadMlpParamBudgetFamily (p := p) O Θ U n).toClaimSpec :=
  ⟨fun _ hs => hs, fun _ _ ⟨π, arch, htask, hc, hex⟩ =>
    ⟨π, arch, htask,
      le_trans hc (le_of_lt (tractableArch_param_ordering (qMod := 1)
        (Nat.pos_of_ne_zero (NeZero.ne p))).2.2.2.2.1),
      hex⟩⟩

/-- **Kernel-checked Dominance**: `QuadMLP` parameter budget dominates `OneLayerAttention` parameter budget. -/
theorem quadMlpParamBudget_dominates_oneLayerAttn {p : ℕ} [NeZero p]
    (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    Dominates
      (quadMlpParamBudgetFamily (p := p) O Θ U n).toClaimSpec
      (oneLayerAttnParamBudgetFamily (p := p) O Θ U n).toClaimSpec :=
  ⟨fun _ hs => hs, fun _ _ ⟨π, arch, htask, hc, hex⟩ =>
    ⟨π, arch, htask,
      le_trans hc (le_of_lt (tractableArch_param_ordering (qMod := 1)
        (Nat.pos_of_ne_zero (NeZero.ne p))).2.2.2.2.2),
      hex⟩⟩

/-- **Theorem Family (`EuclideanPack` Exact Deep Smooth MLP Gradient Existence & Uniqueness)**. -/
def deepSmoothPackGradExistsUniqueFamily {p q L m n : ℕ} [NeZero p] [NeZero q]
    (d : Fin n → (ZMod p × ZMod p) × ZMod q) :
    TheoremFamily (TensorPack ℝ (deepSmoothMLPShapes p q L m)) where
  region := Set.univ
  conclusion := fun P =>
    ∃! G : TensorPack ℝ (deepSmoothMLPShapes p q L m), IsExactDeepSmoothPackGrad smoothSiLU d P G
  family := .optimization
  signature := ⟨.optimization, .valueBound, .deterministic, .exact⟩
  proved := fun P _ => exists_unique_exactDeepSmoothGrad_pack smoothSiLU_differentiable d P

end OpenTheory.Theorems.Instances.ModArith.Master
