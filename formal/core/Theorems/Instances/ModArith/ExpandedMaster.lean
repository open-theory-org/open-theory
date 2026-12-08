import Objects.Setup
import Objects.Derived
import Objects.Metrics
import Objects.Architecture.Sequence
import Assumptions.Instances.ModArith
import Assumptions.World.Sampling
import Problems.Taxonomy
import Problems.Guarantees
import Problems.Dominance
import Theorems.Generalization.SurrogateCalibration
import Theorems.Instances.ModArith.RelabelledModAdd
import Theorems.Instances.ModArith.RelabelledModAddSampling
import Theorems.Instances.ModArith.FoldedModAdd
import Theorems.Instances.ModArith.Task2TightAndNoise
import Theorems.Instances.ModArith.Architectures
import Theorems.Instances.ModArith.Dynamics
import Theorems.Instances.ModArith.SOTAArchs
import Theorems.Instances.ModArith.Master
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.NormNum.Prime

/-! # Expanded 12-Architecture Selector, `(p = 293, q = 2)` Separation & Open Claims (`ExpandedMaster.lean`)

Layer 5 synthesis module for OpenTheory's expanded Modular Arithmetic laboratory across all 12
SOTA architecture families, grounded directly onto the Stage 2/3 canonical spine
(`Objects.Setup`, `Objects.Architecture.CostVector`, `Assumptions.Instances.ModArith`,
`Problems.{TheoremFamily,Dominates,OpenClaim}`) with zero redundant mega-conjunction `Cert`
wrappers and zero legacy imports:

1. **12-Family SOTA Architecture Selector & Exact `CostVector` Hierarchy (§1):**
   `SOTAArch`, `SOTAArch.ofTractable`, `sotaTask1Cost`, `sotaTask2Cost`, `sotaTask1Params`,
   `sotaTask2Params`, `sotaActiveFlops`, exact alignment with `Objects.Architecture.CostVector`
   (`.params` and `.activeFlops`), alignment with `Master.TractableArch`, and the proved
   12-architecture hierarchy `sotaArch_param_hierarchy` separating known-group (`π = 1` only)
   `CircularConvNet` from permutation-agnostic architectures and `SparseMoE`'s `2 p³ + p²`
   parameter / `2 p² + p` active-FLOP crossover.
2. **Transfer Head Matrix Rank Bound (§2):**
   `transfer_foldModMatrix_rank_le` (`(Matrix.of (foldModMatrix p q π_in π_out)).rank ≤ q`).
3. **Concrete `(p = 293, q = 2)` Contamination-Separation & Minimax Witness (§3):**
   `P293Q2ContaminationWitness` and `expanded_predictive_p293_q2_contamination_separation_witness`,
   unconditionally firing `144 * 2 < 293` at `n = 140640, δ = 1/10` (Task 1 recovers w.p.
   `≥ 9/10` while Task 2 suffers `tvDist = 0`, error `≥ 1/2`, risk `≥ 2/293²`), plus the
   `16 * 2 ≤ 293` hypercube minimax `Ω((293² / 2) log (293 / 16))` lower bound and Tier-A
   `WellPosedWitnessed` setup.
4. **Full-Parameter `SoftmaxTransformer` Exact Gradient Calculus (§4):**
   `SmtTrainableParams`, `mkSoftmaxTransformer`, `smtEmpCELoss` (via `SurrogateCalibration.softmaxCELoss`),
   all 9 single-coordinate setters, `IsExactSmtJointGrad`, `exists_unique_exactSmtJointGrad`,
   `smtJointGDStep`, `smtJointGDTrajectory`, and `isotropicSmtInit`.
5. **Two First-Class Zero-`sorry` `Problems.OpenClaim` Records (§5):**
   - `openClaim_softmaxTransformer_jointAttentionGD` (Tier-A witnessed at `p = 5, d = 10, d_ff = 10`)
   - `openClaim_task2_tightWorExactRecoveryUpper` (Tier-A witnessed at `p = 37, q = 2, δ = 1/10`,
     with kernel-checked `Dominates` monotonicity `C₁ ≤ C₂ → openClaim(C₁) ⪰ openClaim(C₂)`)
6. **`Problems.TheoremFamily` & Kernel-Checked `Problems.Dominates` Exports (§6).** -/

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped Classical ENNReal

namespace OpenTheory.Theorems.Instances.ModArith.ExpandedMaster

open OpenTheory.Objects
open OpenTheory.Objects.Derived
open OpenTheory.Objects.Metrics
open OpenTheory.Objects.Architecture
open OpenTheory.Assumptions.Lattice
open OpenTheory.Assumptions.World
open OpenTheory.Assumptions.Instances.ModArith
open OpenTheory.Probability
open OpenTheory.Problems
open OpenTheory.Theorems.Generalization.SurrogateCalibration
open OpenTheory.Theorems.Instances.ModArith.RelabelledModAdd
open OpenTheory.Theorems.Instances.ModArith.RelabelledModAddSampling
open OpenTheory.Theorems.Instances.ModArith.FoldedModAdd
open OpenTheory.Theorems.Instances.ModArith.Task2TightAndNoise
open OpenTheory.Theorems.Instances.ModArith.Architectures
open OpenTheory.Theorems.Instances.ModArith.Dynamics
open OpenTheory.Theorems.Instances.ModArith.SOTAArchs
open OpenTheory.Theorems.Instances.ModArith.Master

/-! ## Section 1: 12-Family SOTA Architecture Selector & Exact `CostVector` Hierarchy -/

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

/-- Canonical embedding of `Master.TractableArch` into `SOTAArch`. -/
def SOTAArch.ofTractable : TractableArch → SOTAArch
  | .quadMLP => .quadMLP
  | .oneLayerAttention => .oneLayerAttention
  | .selectiveSSM => .selectiveSSM

/-- Exact Task-1 `Objects.Architecture.CostVector` for every `a : SOTAArch`, matched directly to
`Architectures` and `SOTAArchs`:
* `.swiGLUNet` uses `swiGLUNetCost p (4 * p)` (`12 * p² + 1` params, `8 * p * (p + 2)` active FLOPs);
* `.sparseMoE` uses `sparseMoECost p p p 1` (`2 * p³ + p²` params, `2 * p² + p` active FLOPs);
* `.scaledResNet depth` uses `scaledResNetCost p depth (4 * p) (2 * p)`;
* `.circularConvNet` uses `circConvNetCost p` (`p` params, `p²` FLOPs; **canonical known-group
  `π = 1` ONLY** — provably impossible on arbitrary unknown `π` by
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

/-- Exact alignment between `sotaTask1Cost` (`Objects.Architecture.CostVector`) and both scalar
evaluators `sotaTask1Params` and `sotaActiveFlops` for every `a : SOTAArch` and `p : ℕ`. -/
theorem sotaTask1Cost_exact (a : SOTAArch) (p : ℕ) :
    (sotaTask1Cost a p).params = (sotaTask1Params a p : ℝ≥0∞) ∧
    (sotaTask1Cost a p).activeFlops = (sotaActiveFlops a p : ℝ≥0∞) := by
  cases a with
  | quadMLP =>
    constructor
    · simp only [sotaTask1Cost, sotaTask1Params, quadMLPCost, CostVector.dense]; congr 1; ring
    · simp only [sotaTask1Cost, sotaActiveFlops, quadMLPCost, CostVector.dense]; congr 1; ring
  | deepReLUMLP depth width =>
    constructor
    · simp only [sotaTask1Cost, sotaTask1Params, deepReLUMLPCost, CostVector.dense]
    · simp only [sotaTask1Cost, sotaActiveFlops, deepReLUMLPCost, CostVector.dense]
  | oneLayerAttention =>
    constructor
    · simp only [sotaTask1Cost, sotaTask1Params, oneLayerAttnCost, CostVector.dense]; congr 1; ring
    · simp only [sotaTask1Cost, sotaActiveFlops, oneLayerAttnCost, CostVector.dense]; congr 1; ring
  | depthLTransformer depth width =>
    constructor
    · simp only [sotaTask1Cost, sotaTask1Params, depthLTransformerCost, CostVector.dense]
      congr 1; ring
    · simp only [sotaTask1Cost, sotaActiveFlops, depthLTransformerCost, CostVector.dense]
      congr 1; ring
  | selectiveSSM =>
    constructor
    · simp only [sotaTask1Cost, sotaTask1Params, selectiveSSMCost, CostVector.dense]; congr 1; ring
    · simp only [sotaTask1Cost, sotaActiveFlops, selectiveSSMCost, CostVector.dense]; congr 1; ring
  | ltiSSM =>
    constructor
    · simp only [sotaTask1Cost, sotaTask1Params, ltiSSMCost, CostVector.dense]; congr 1; ring
    · simp only [sotaTask1Cost, sotaActiveFlops, ltiSSMCost, CostVector.dense]; congr 1; ring
  | softmaxTransformer =>
    constructor
    · simp only [sotaTask1Cost, sotaTask1Params, softmaxTransformerCost, CostVector.dense]
      congr 1; ring
    · simp only [sotaTask1Cost, sotaActiveFlops, softmaxTransformerCost, CostVector.dense]
      congr 1; ring
  | gluNet =>
    constructor
    · simp only [sotaTask1Cost, sotaTask1Params, gluNetCost, CostVector.dense]; congr 1; ring
    · simp only [sotaTask1Cost, sotaActiveFlops, gluNetCost, CostVector.dense]; congr 1; ring
  | swiGLUNet =>
    constructor
    · simp only [sotaTask1Cost, sotaTask1Params, swiGLUNetCost, CostVector.dense]; congr 1; ring
    · simp only [sotaTask1Cost, sotaActiveFlops, swiGLUNetCost, CostVector.dense]; congr 1; ring
  | sparseMoE =>
    constructor
    · simp only [sotaTask1Cost, sotaTask1Params, sparseMoECost, CostVector.sparseMoE]; congr 1; ring
    · simp only [sotaTask1Cost, sotaActiveFlops, sparseMoECost, CostVector.sparseMoE]; congr 1; ring
  | scaledResNet depth =>
    constructor
    · simp only [sotaTask1Cost, sotaTask1Params, scaledResNetCost, CostVector.dense]; congr 1; ring
    · simp only [sotaTask1Cost, sotaActiveFlops, scaledResNetCost, CostVector.dense]; congr 1; ring
  | circularConvNet =>
    constructor
    · simp only [sotaTask1Cost, sotaTask1Params, circConvNetCost, CostVector.dense]
    · simp only [sotaTask1Cost, sotaActiveFlops, circConvNetCost, CostVector.dense]
  | cayleyGNN =>
    constructor
    · simp only [sotaTask1Cost, sotaTask1Params, cayleyGNNCost, CostVector.dense]; congr 1; ring
    · simp only [sotaTask1Cost, sotaActiveFlops, cayleyGNNCost, CostVector.dense]; congr 1; ring

/-- Exact alignment between `sotaTask2Cost` and `sotaTask2Params` / `sotaActiveFlops a p + p` for
every `a : SOTAArch` and `p q : ℕ`. -/
theorem sotaTask2Cost_exact (a : SOTAArch) (p q : ℕ) :
    (sotaTask2Cost a p q).params = (sotaTask2Params a p q : ℝ≥0∞) ∧
    (sotaTask2Cost a p q).activeFlops = ((sotaActiveFlops a p + p : ℕ) : ℝ≥0∞) := by
  have h1 := sotaTask1Cost_exact a p
  refine ⟨?_, ?_⟩
  · change (sotaTask1Cost a p).params + (foldModHeadCost p q).params = _
    rw [h1.1]
    unfold sotaTask2Params foldModHeadCost CostVector.dense
    dsimp only
    rw [Nat.cast_add]
  · change (sotaTask1Cost a p).activeFlops + (foldModHeadCost p q).activeFlops = _
    rw [h1.2]
    unfold foldModHeadCost CostVector.dense
    dsimp only
    rw [Nat.cast_add]

/-- Exact alignment between `SOTAArch.ofTractable` and `Master`'s tractable evaluators. -/
theorem sotaArch_tractable_alignment (arch : TractableArch) (p q : ℕ) :
    sotaTask1Cost (SOTAArch.ofTractable arch) p = task1PredictedCost arch p ∧
    sotaTask2Cost (SOTAArch.ofTractable arch) p q = task2PredictedCost arch p q ∧
    sotaTask1Params (SOTAArch.ofTractable arch) p = task1PredictedParams arch p ∧
    sotaTask2Params (SOTAArch.ofTractable arch) p q = task2PredictedParams arch p q ∧
    sotaActiveFlops (SOTAArch.ofTractable arch) p = task1PredictedFlops arch p := by
  cases arch <;> refine ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Exact Task-1 & Task-2 strict parameter and active-FLOP hierarchy across all 12 SOTA
architecture families for every `p ≥ 2`, separating known-group (`π = 1` ONLY) `CircularConvNet`
(`p` params, `p²` FLOPs) from the permutation-agnostic relabelled architectures
(`GLUNet < SelectiveSSM < QuadMLP = CayleyGNN < SwiGLUNet < LTISSM < ScaledResNet[L=1] <
OneLayerAttention < SoftmaxTransformer`, plus `SoftmaxTransformer < SparseMoE = 2 p³ + p²` for
all `p ≥ 16`) and active FLOPs (`CircularConvNet [π=1] < SparseMoE < GLUNet < QuadMLP`). -/
structure SOTAArchHierarchy (p q : ℕ) : Prop where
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
  softmaxTransformer_lt_sparseMoE_of_ge16 :
    16 ≤ p → sotaTask1Params .softmaxTransformer p < sotaTask1Params .sparseMoE p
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
    ((circConvNetCost p).activeFlops < (sparseMoECost p p p 1).activeFlops) ∧
    ((sparseMoECost p p p 1).activeFlops < (gluNetCost p (2 * p)).activeFlops) ∧
    ((gluNetCost p (2 * p)).activeFlops < (quadMLPCost p (4 * p)).activeFlops)

/-- Proved 12-architecture parameter & active-FLOP hierarchy linking `sotaTask1Params`,
`sotaTask2Params`, `sotaActiveFlops`, and `Objects.Architecture.CostVector` for every `p ≥ 2` and
`q_out : ℕ`. -/
theorem sotaArch_param_hierarchy {p q_out : ℕ} (hp : 2 ≤ p) :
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

/-! ## Section 2: Low-Rank Transfer Folding Head Bound -/

/-- Matrix-rank bound `(Matrix.of (foldModMatrix p q π_in π_out)).rank ≤ q` complementing
`ExpandedAssumptions.transfer_head_rank_le`. -/
theorem transfer_foldModMatrix_rank_le (p q : ℕ) [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) :
    (Matrix.of (foldModMatrix p q π_in π_out)).rank ≤ q := by
  have hle : (Matrix.of (foldModMatrix p q π_in π_out)).rank ≤ Fintype.card (ZMod q) :=
    Matrix.rank_le_card_height (Matrix.of (foldModMatrix p q π_in π_out))
  simpa [ZMod.card] using hle

/-! ## Section 3: Concrete `(p = 293, q = 2)` Contamination Separation & Minimax Witness -/

/-- Structured concrete witness on `(p = 293, q = 2)` firing `144 * 2 < 293` at `n = 140640`
and `δ = 1 / 10` for the Task 1 vs. Task 2 Huber contamination separation, together with the
`16 * 2 ≤ 293` hypercube minimax `Ω((293² / 2) log (293 / 16))` lower bound and a Tier-A
`WellPosedWitnessed` Task-2 setup. -/
structure P293Q2ContaminationWitness : Prop where
  prime_293 : Nat.Prime 293
  prime_2 : Nat.Prime 2
  strict_sep_guard : 144 * 2 < 293
  wellPosed_folded_293_2 :
    WellPosedWitnessed
      (foldedRegion 293 2 (ZMod 2) (ZMod 293 × ZMod 293 → ZMod 2)
        (ZMod 293 × ZMod 293 → ZMod 2) 1)
  contamination_separation_at_140640 :
    ∃ ε ∈ Set.Ioo (0 : ℝ≥0∞) (ENNReal.ofReal (1 / (36 * (293 : ℝ)))),
      (∀ (Q : Measure ((ZMod 293 × ZMod 293) × ZMod 293))
        (S : Measure (Fin 140640 → (ZMod 293 × ZMod 293) × ZMod 293)),
        Sampling.GuardedContaminated (iidExampleLaw 293 1) Q ε S →
        S {d | ∃ f ∈ relabelHypothesisClass 293, f ≠ relabelTarget (p := 293) 1 ∧
          empErrRate d f ≤ empErrRate d (relabelTarget (p := 293) 1)} ≤
          ENNReal.ofReal (1 / 10)) ∧
      (∃ (Q₁ Q₂ : Measure ((ZMod 293 × ZMod 293) × ZMod 2))
        (S₁ S₂ : Measure (Fin 140640 → (ZMod 293 × ZMod 293) × ZMod 2)),
        Sampling.GuardedContaminated (foldedIidExampleLaw 293 2 1 1) Q₁ ε S₁ ∧
        Sampling.GuardedContaminated (foldedIidExampleLaw 293 2
          (Equiv.swap ((1 : Equiv.Perm (ZMod 293)) 0) ((1 : Equiv.Perm (ZMod 293)) (2 : ZMod 293)) * 1) 1)
          Q₂ ε S₂ ∧
        Probability.tvDist S₁ S₂ = 0 ∧
        (∀ A : (Fin 140640 → (ZMod 293 × ZMod 293) × ZMod 2) → (ZMod 293 × ZMod 293 → ZMod 2),
          ENNReal.ofReal (1 / 2) ≤
            max (S₁ {d | A d ≠ relabelFoldedTarget (1 : Equiv.Perm (ZMod 293)) (1 : Equiv.Perm (ZMod 2))})
                (S₂ {d | A d ≠ relabelFoldedTarget
                  (Equiv.swap ((1 : Equiv.Perm (ZMod 293)) 0)
                    ((1 : Equiv.Perm (ZMod 293)) (2 : ZMod 293)) * (1 : Equiv.Perm (ZMod 293)))
                  (1 : Equiv.Perm (ZMod 2))})) ∧
        (∀ A : (Fin 140640 → (ZMod 293 × ZMod 293) × ZMod 2) → (ZMod 293 × ZMod 293 → ZMod 2),
          ENNReal.ofReal ((2 : ℝ) / ((293 : ℝ) * (293 : ℝ))) ≤
            max (∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d)
                  (relabelFoldedTarget (1 : Equiv.Perm (ZMod 293)) (1 : Equiv.Perm (ZMod 2)))) ∂S₁)
                (∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d)
                  (relabelFoldedTarget
                    (Equiv.swap ((1 : Equiv.Perm (ZMod 293)) 0)
                      ((1 : Equiv.Perm (ZMod 293)) (2 : ZMod 293)) * (1 : Equiv.Perm (ZMod 293)))
                    (1 : Equiv.Perm (ZMod 2)))) ∂S₂)))
  hypercube_minimax_lower_at_293_2 :
    ∀ {n : ℕ},
      (n : ℝ) ≤ ((293 : ℝ) * (293 : ℝ)) / (16 * (2 : ℝ)) * Real.log ((293 : ℝ) / (8 * (2 : ℝ))) →
      ∀ A : (Fin n → (ZMod 293 × ZMod 293) × ZMod 2) → (ZMod 293 × ZMod 293 → ZMod 2),
        ENNReal.ofReal (1 / 4) ≤
          ⨆ σ : Equiv.Perm (ZMod 293),
            foldedIidDatasetLaw 293 2 σ 1 n {d | A d ≠ relabelFoldedTarget σ (1 : Equiv.Perm (ZMod 2))}

/-- **Concrete Huber Contamination Separation & Minimax Witness on `(p = 293, q = 2)`:**
unconditionally fires the strict Task 1 vs. Task 2 Huber contamination separation at
`n = 140640, δ = 1 / 10` (`144 * 2 < 293`), the `16 * 2 ≤ 293` hypercube minimax
`Ω((293² / 2) log (293 / 16))` lower bound, and Tier-A `WellPosedWitnessed` for Task 2. -/
theorem expanded_predictive_p293_q2_contamination_separation_witness :
    P293Q2ContaminationWitness := by
  have hp293 : Nat.Prime 293 := by norm_num
  have hq2 : Nat.Prime 2 := by norm_num
  have hsep : 144 * 2 < 293 := by omega
  have h16 : 16 * 2 ≤ 293 := by omega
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
      wellPosed_folded_293_2 := foldedRegion_wellPosedWitnessed 293 2 le_rfl (by omega)
      contamination_separation_at_140640 :=
        folded_contaminated_separation_vs_task1 hp293 hq2 hsep
          (1 : Equiv.Perm (ZMod 293)) (1 : Equiv.Perm (ZMod 2))
          (by norm_num) (by norm_num) hsample
      hypercube_minimax_lower_at_293_2 :=
        fun hn A => (folded_iid_multiSwap_minimax_log_lower_bound hp293 hq2 h16 1 hn A).1 }

/-! ## Section 4: Full-Parameter `SoftmaxTransformer` Exact Gradient Calculus -/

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

/-- Empirical softmax cross-entropy loss of `SoftmaxTransformer p d d_ff` on a Task-1 dataset,
using `SurrogateCalibration.softmaxCELoss`. -/
def smtEmpCELoss {p d d_ff n : ℕ} [NeZero p]
    (data : Fin n → (ZMod p × ZMod p) × ZMod p)
    (θ : SoftmaxTransformer p d d_ff) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, softmaxCELoss (smtLogits θ (data i).1) (data i).2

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
(`IsExactSmtJointGrad`):** constrains EVERY trainable scalar coordinate across ALL 9 weight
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
        (fun v => softmaxCELoss (smtLogits (θ_of v) (data i).1) (data i).2) v₀ := by
    intro i; unfold softmaxCELoss
    have hexp : DifferentiableAt ℝ
        (fun v => ∑ c : ZMod p, Real.exp (smtLogits (θ_of v) (data i).1 c)) v₀ :=
      DifferentiableAt.fun_sum fun c _ => Real.differentiableAt_exp.comp v₀ (hlog (data i).1 c)
    have hZpos : 0 < ∑ c : ZMod p, Real.exp (smtLogits (θ_of v₀) (data i).1 c) :=
      Finset.sum_pos (fun c _ => Real.exp_pos _) ⟨0, Finset.mem_univ 0⟩
    exact (hexp.log (ne_of_gt hZpos)).sub (hlog (data i).1 (data i).2)
  unfold smtEmpCELoss
  exact (DifferentiableAt.fun_sum fun i _ => hce i).const_mul (1 / (n : ℝ))

/-- **Kernel-Proved Non-Vacuity & Determinism of `IsExactSmtJointGrad`:**
for every dataset `data` and every finite-temperature `SoftmaxTransformer` parameter point `θ`,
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

/-! ## Section 5: Two First-Class Zero-`sorry` `Problems.OpenClaim` Records -/

/-- Parameter regime `(p, d, d_ff)` for joint attention+FFN `SoftmaxTransformer` GD on Task 1. -/
structure SmtJointGDRegime where
  p : ℕ
  d : ℕ
  d_ff : ℕ

/-- Admissible regime `{r | Nat.Prime r.p ∧ 5 ≤ r.p ∧ 2 * r.p ≤ r.d ∧ 2 * r.p ≤ r.d_ff}`. -/
def smtJointGDRegimeRegion : Set SmtJointGDRegime :=
  {r | Nat.Prime r.p ∧ 5 ≤ r.p ∧ 2 * r.p ≤ r.d ∧ 2 * r.p ≤ r.d_ff}

/-- Tier-A non-vacuity witness for `smtJointGDRegimeRegion` at `(p = 5, d = 10, d_ff = 10)`. -/
theorem smtJointGDRegime_witnessed : Witnessed smtJointGDRegimeRegion := by
  refine ⟨⟨5, 10, 10⟩, ?_⟩
  show Nat.Prime 5 ∧ 5 ≤ 5 ∧ 2 * 5 ≤ 10 ∧ 2 * 5 ≤ 10
  exact ⟨by decide, by omega, by omega, by omega⟩

/-- Every regime in `smtJointGDRegimeRegion` admits a Tier-A `WellPosedWitnessed` Task-1 setup. -/
theorem smtJointGDRegime_wellPosed {r : SmtJointGDRegime} [NeZero r.p]
    (hr : r ∈ smtJointGDRegimeRegion) :
    WellPosedWitnessed
      (relabelRegion r.p (ZMod r.p) (ZMod r.p × ZMod r.p → ZMod r.p)
        (ZMod r.p × ZMod r.p → ZMod r.p) 1) := by
  have h1 : 1 ≤ r.p * r.p := by have := hr.2.1; nlinarith
  exact relabelRegion_wellPosedWitnessed r.p le_rfl h1

/-- Per-regime conclusion for joint 9-matrix `SoftmaxTransformer` GD with non-degenerate RoPE. -/
def smtJointGDConclusion (p d d_ff : ℕ) [NeZero p] : Prop :=
  ∃ (α_c β η wd : ℝ) (ropeAngles : Fin p → ℝ) (ν : Measure ℝ) (T_conv : ℕ),
    0 < α_c ∧ α_c < 3 / 4 ∧
    (∃ n : ℕ, α_c * ((p * p : ℕ) : ℝ) ≤ (n : ℝ) ∧ n < p * p) ∧
    0 < β ∧ 0 < η ∧ 0 < wd ∧
    (∃ k : Fin p, ropeAngles k ≠ 0) ∧
    IsProbabilityMeasure ν ∧ (∫ x, x ∂ν = 0) ∧
    (0 < ∫ x, x ^ 2 ∂ν) ∧ (∫ x, x ^ 2 ∂ν ≤ 1 / (d : ℝ)) ∧
    ∀ (π : Equiv.Perm (ZMod p)) (n : ℕ)
      (S : Measure (Fin n → (ZMod p × ZMod p) × ZMod p)),
      Sampling.GuardedWithoutReplacement (relabelTask π) S →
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

/-- **First-Class Zero-`sorry` `Problems.OpenClaim` 4 (`OpenFrontier_SoftmaxTransformer_JointAttentionGD`):**
joint nonlinear weight-decayed gradient descent on ALL 9 trainable weight matrices
`(E, W_Q, W_K, W_V, W_gate, W_up, W_down, W_res, U)` of a genuine finite-temperature (`0 < β`)
`SoftmaxTransformer` with non-degenerate RoPE (`∃ k, ropeAngles k ≠ 0`) from small isotropic
zero-mean random initialization on Task 1 without freezing attention weights. -/
def openClaim_softmaxTransformer_jointAttentionGD : OpenClaim SmtJointGDRegime where
  region := smtJointGDRegimeRegion
  conclusion := fun r =>
    if h : r.p ≠ 0 then
      haveI : NeZero r.p := ⟨h⟩
      smtJointGDConclusion r.p r.d r.d_ff
    else True
  family := .optimization
  signature := ⟨.populationRisk, .limitEndpoint, .highProb, .exact⟩
  id := "OpenFrontier.ModArith.SoftmaxTransformer.JointAttentionGD"
  nonvacuous := smtJointGDRegime_witnessed
  description :=
    "Joint weight-decayed gradient descent across all 9 trainable weight matrices of a " ++
    "finite-temperature SoftmaxTransformer with non-degenerate RoPE from small isotropic " ++
    "zero-mean initialization on relabelled mod-p addition without freezing attention."

/-- Exact Prop formulation of Open Frontier Conjecture 4. -/
def OpenFrontier_SoftmaxTransformer_JointAttentionGD (p d d_ff : ℕ) [NeZero p] : Prop :=
  Nat.Prime p → 5 ≤ p → 2 * p ≤ d → 2 * p ≤ d_ff → smtJointGDConclusion p d d_ff

/-- Exact equivalence linking `OpenFrontier_SoftmaxTransformer_JointAttentionGD` to resolving
`openClaim_softmaxTransformer_jointAttentionGD`. -/
theorem openFrontier_smtJointGD_iff_holds :
    (∀ (p d d_ff : ℕ) [NeZero p], OpenFrontier_SoftmaxTransformer_JointAttentionGD p d d_ff) ↔
      Holds openClaim_softmaxTransformer_jointAttentionGD.region
        openClaim_softmaxTransformer_jointAttentionGD.conclusion := by
  constructor
  · intro h r hr
    have hne : r.p ≠ 0 := hr.1.ne_zero
    have : NeZero r.p := ⟨hne⟩
    dsimp only [openClaim_softmaxTransformer_jointAttentionGD]
    rw [dite_eq_left hne]
    exact h r.p r.d r.d_ff hr.1 hr.2.1 hr.2.2.1 hr.2.2.2
  · intro h p d d_ff _ hp hp5 hd hdff
    have hres := h ⟨p, d, d_ff⟩ ⟨hp, hp5, hd, hdff⟩
    have hne : p ≠ 0 := hp.ne_zero
    dsimp only [openClaim_softmaxTransformer_jointAttentionGD] at hres
    rwa [dite_eq_left hne] at hres

/-- Parameter regime `(p, q, δ)` for tight Task-2 `WithoutReplacement` exact recovery. -/
structure Task2TightWorRegime where
  p : ℕ
  q : ℕ
  δ : ℝ

/-- Admissible regime `{r | Nat.Prime r.p ∧ Nat.Prime r.q ∧ 16 * r.q ≤ r.p ∧ r.q * r.q ≤ r.p ∧ 0 < r.δ ∧ r.δ ≤ 1}`. -/
def task2TightWorRegimeRegion : Set Task2TightWorRegime :=
  {r | Nat.Prime r.p ∧ Nat.Prime r.q ∧ 16 * r.q ≤ r.p ∧ r.q * r.q ≤ r.p ∧ 0 < r.δ ∧ r.δ ≤ 1}

/-- Tier-A non-vacuity witness for `task2TightWorRegimeRegion` at `(p = 37, q = 2, δ = 1 / 10)`. -/
theorem task2TightWorRegime_witnessed : Witnessed task2TightWorRegimeRegion := by
  refine ⟨⟨37, 2, 1 / 10⟩, ?_⟩
  show Nat.Prime 37 ∧ Nat.Prime 2 ∧ 16 * 2 ≤ 37 ∧ 2 * 2 ≤ 37 ∧ (0 : ℝ) < 1 / 10 ∧ (1 / 10 : ℝ) ≤ 1
  exact ⟨by decide, by decide, by omega, by omega, by norm_num, by norm_num⟩

/-- Every regime in `task2TightWorRegimeRegion` admits a Tier-A `WellPosedWitnessed` Task-2 setup. -/
theorem task2TightWorRegime_wellPosed {r : Task2TightWorRegime} [NeZero r.p] [NeZero r.q]
    (hr : r ∈ task2TightWorRegimeRegion) :
    WellPosedWitnessed
      (foldedRegion r.p r.q (ZMod r.q) (ZMod r.p × ZMod r.p → ZMod r.q)
        (ZMod r.p × ZMod r.p → ZMod r.q) 1) := by
  have h1 : 1 ≤ r.p * r.p := by
    have hp := hr.1.two_le
    nlinarith
  exact foldedRegion_wellPosedWitnessed r.p r.q le_rfl h1

/-- Per-regime `O((p² / q) log (p / (q * δ)))` Task-2 `WithoutReplacement` exact-recovery
conclusion with explicit leading constant `C > 0`. -/
def task2TightWorConclusion (C : ℝ) (p q : ℕ) [NeZero p] [NeZero q] (δ : ℝ) : Prop :=
  ∀ (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (n : ℕ) (S : Measure (Fin n → (ZMod p × ZMod p) × ZMod q)),
    n ≤ p * p →
    Sampling.GuardedWithoutReplacement (relabelFoldedTask π_in π_out) S →
    C * (((p : ℝ) * (p : ℝ)) / (q : ℝ)) * Real.log ((p : ℝ) / ((q : ℝ) * δ)) ≤ (n : ℝ) →
    S {d | ∃ h ∈ foldedHypothesisClass p q, h ≠ relabelFoldedTarget π_in π_out ∧
        ∀ i, h (d i).1 = (d i).2} ≤ ENNReal.ofReal δ

/-- **First-Class Zero-`sorry` `Problems.OpenClaim` 5 (`OpenFrontier_Task2_TightWorExactRecoveryUpper`):**
matching `C * (p² / q) * log (p / (q * δ))` exact-recovery upper bound under `WithoutReplacement`
sampling for Task 2 across distinct primes `16 * q ≤ p, q² ≤ p`, closing the gap to the proved
`Ω((p² / q) log (p / q))` hypercube minimax lower bound
(`Task2TightAndNoise.folded_iid_multiSwap_minimax_log_lower_bound`) and `Ω(p² / q)` WoR lower
bound (`Task2TightAndNoise.folded_wor_twoPoint_sharp_swap0q_lower_bound`). -/
def openClaim_task2_tightWorExactRecoveryUpper (C : ℝ) : OpenClaim Task2TightWorRegime where
  region := task2TightWorRegimeRegion
  conclusion := fun r =>
    if h : r.p ≠ 0 ∧ r.q ≠ 0 then
      haveI : NeZero r.p := ⟨h.1⟩
      haveI : NeZero r.q := ⟨h.2⟩
      task2TightWorConclusion C r.p r.q r.δ
    else True
  family := .generalization
  signature := ⟨.sampleOrQueryComplexity, .valueBound, .highProb, .upper⟩
  id := "OpenFrontier.ModArith.Task2.TightWorExactRecoveryUpper"
  nonvacuous := task2TightWorRegime_witnessed
  description :=
    "Matching O((p² / q) log (p / (q δ))) exact-recovery upper bound under WithoutReplacement " ++
    "sampling for folded modular addition across distinct primes 16 q ≤ p, q² ≤ p, closing the " ++
    "gap to the proved Ω((p² / q) log (p / q)) hypercube minimax lower bound."

/-- Exact Prop formulation of Open Frontier Conjecture 5. -/
def OpenFrontier_Task2_TightWorExactRecoveryUpper : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (p q : ℕ) [NeZero p] [NeZero q],
      Nat.Prime p → Nat.Prime q → 16 * q ≤ p → q * q ≤ p →
      ∀ (δ : ℝ), 0 < δ → δ ≤ 1 →
      task2TightWorConclusion C p q δ

/-- Exact equivalence linking `OpenFrontier_Task2_TightWorExactRecoveryUpper` to existence of a
positive constant `C > 0` for which `openClaim_task2_tightWorExactRecoveryUpper C` holds. -/
theorem openFrontier_task2_tightWor_iff_exists_C_holds :
    OpenFrontier_Task2_TightWorExactRecoveryUpper ↔
      ∃ C : ℝ, 0 < C ∧
        Holds (openClaim_task2_tightWorExactRecoveryUpper C).region
          (openClaim_task2_tightWorExactRecoveryUpper C).conclusion := by
  constructor
  · rintro ⟨C, hC, h⟩
    refine ⟨C, hC, fun r hr => ?_⟩
    have hne : r.p ≠ 0 ∧ r.q ≠ 0 := ⟨hr.1.ne_zero, hr.2.1.ne_zero⟩
    have : NeZero r.p := ⟨hne.1⟩
    have : NeZero r.q := ⟨hne.2⟩
    dsimp only [openClaim_task2_tightWorExactRecoveryUpper]
    rw [dite_eq_left hne]
    exact h r.p r.q hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1 r.δ hr.2.2.2.2.1 hr.2.2.2.2.2
  · rintro ⟨C, hC, h⟩
    refine ⟨C, hC, fun p q _ _ hp hq h16 hq2 δ hδ0 hδ1 => ?_⟩
    have hres := h ⟨p, q, δ⟩ ⟨hp, hq, h16, hq2, hδ0, hδ1⟩
    have hne : p ≠ 0 ∧ q ≠ 0 := ⟨hp.ne_zero, hq.ne_zero⟩
    dsimp only [openClaim_task2_tightWorExactRecoveryUpper] at hres
    rwa [dite_eq_left hne] at hres

/-- **Kernel-Checked Open-Claim Monotonicity (`C₁ ≤ C₂ → openClaim(C₁) ⪰ openClaim(C₂)`):**
a tighter leading constant `C₁ ≤ C₂` on `openClaim_task2_tightWorExactRecoveryUpper` yields a
strictly more demanding (stronger) claim across the entire `task2TightWorRegimeRegion`. -/
theorem openClaim_task2_tightWor_monotone_C {C₁ C₂ : ℝ} (hC : C₁ ≤ C₂) :
    Dominates
      (openClaim_task2_tightWorExactRecoveryUpper C₁).toClaimSpec
      (openClaim_task2_tightWorExactRecoveryUpper C₂).toClaimSpec := by
  refine ⟨fun _ hr => hr, fun r hr h1 => ?_⟩
  have hne : r.p ≠ 0 ∧ r.q ≠ 0 := ⟨hr.1.ne_zero, hr.2.1.ne_zero⟩
  have : NeZero r.p := ⟨hne.1⟩
  have : NeZero r.q := ⟨hne.2⟩
  dsimp only [openClaim_task2_tightWorExactRecoveryUpper] at h1 ⊢
  rw [dite_eq_left hne] at h1 ⊢
  intro π_in π_out n S hn hG hsample2
  have hp_pos : (0 : ℝ) < (r.p : ℝ) := Nat.cast_pos.mpr hr.1.pos
  have hq_pos : (0 : ℝ) < (r.q : ℝ) := Nat.cast_pos.mpr hr.2.1.pos
  have hδ0 : 0 < r.δ := hr.2.2.2.2.1
  have hδ1 : r.δ ≤ 1 := hr.2.2.2.2.2
  have h16R : 16 * (r.q : ℝ) ≤ (r.p : ℝ) := by exact_mod_cast hr.2.2.1
  have hratio_ge1 : (1 : ℝ) ≤ (r.p : ℝ) / ((r.q : ℝ) * r.δ) := by
    rw [one_le_div (mul_pos hq_pos hδ0)]
    have : (r.q : ℝ) * r.δ ≤ (r.q : ℝ) * 1 := mul_le_mul_of_nonneg_left hδ1 hq_pos.le
    linarith
  have hlog_nonneg : 0 ≤ Real.log ((r.p : ℝ) / ((r.q : ℝ) * r.δ)) :=
    Real.log_nonneg hratio_ge1
  have hfac_nonneg : 0 ≤ (((r.p : ℝ) * (r.p : ℝ)) / (r.q : ℝ)) *
      Real.log ((r.p : ℝ) / ((r.q : ℝ) * r.δ)) := by positivity
  have hle : C₁ * (((r.p : ℝ) * (r.p : ℝ)) / (r.q : ℝ)) * Real.log ((r.p : ℝ) / ((r.q : ℝ) * r.δ)) ≤
      C₂ * (((r.p : ℝ) * (r.p : ℝ)) / (r.q : ℝ)) * Real.log ((r.p : ℝ) / ((r.q : ℝ) * r.δ)) := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hC hfac_nonneg
  exact h1 π_in π_out n S hn hG (hle.trans hsample2)

/-! ## Section 6: `Problems.TheoremFamily` & Kernel-Checked `Problems.Dominates` Exports -/

/-- **Theorem Family (12-Architecture SOTA Parameter & Active-FLOP Hierarchy over `{p | 2 ≤ p}`)**. -/
def sotaArchHierarchyFamily (q_out : ℕ) : TheoremFamily ℕ where
  region := {p | 2 ≤ p}
  conclusion := fun p => SOTAArchHierarchy p q_out
  family := .approximation
  signature := ⟨.resourceTradeoff, .valueBound, .deterministic, .exact⟩
  proved := fun _ hp => sotaArch_param_hierarchy hp

/-- **Theorem Family (Tractable 3-Architecture Parameter Ordering over `{p | 2 ≤ p}`)**. -/
def tractableParamOrderingGe2Family (q_out : ℕ) : TheoremFamily ℕ where
  region := {p | 2 ≤ p}
  conclusion := fun p =>
    task1PredictedParams .selectiveSSM p < task1PredictedParams .quadMLP p ∧
    task1PredictedParams .quadMLP p < task1PredictedParams .oneLayerAttention p ∧
    task2PredictedParams .selectiveSSM p q_out < task2PredictedParams .quadMLP p q_out ∧
    task2PredictedParams .quadMLP p q_out < task2PredictedParams .oneLayerAttention p q_out ∧
    (task1PredictedCost .selectiveSSM p).params < (task1PredictedCost .quadMLP p).params ∧
    (task1PredictedCost .quadMLP p).params < (task1PredictedCost .oneLayerAttention p).params
  family := .approximation
  signature := ⟨.resourceTradeoff, .valueBound, .deterministic, .exact⟩
  proved := fun _ hp => tractableArch_param_ordering (Nat.lt_of_lt_of_le (by decide) hp)

/-- **Kernel-Checked Dominance**: the 12-architecture `sotaArchHierarchyFamily` dominates the
3-architecture `tractableParamOrderingGe2Family` across all `p ≥ 2`. -/
theorem sotaArchHierarchy_dominates_tractableParamOrdering (q_out : ℕ) :
    Dominates
      (sotaArchHierarchyFamily q_out).toClaimSpec
      (tractableParamOrderingGe2Family q_out).toClaimSpec := by
  refine ⟨fun _ hp => hp, fun p _ h => ?_⟩
  have h1 : sotaTask1Params .quadMLP p < sotaTask1Params .oneLayerAttention p :=
    lt_trans h.quadMLP_lt_swiGLUNet
      (lt_trans h.swiGLUNet_lt_ltiSSM
        (lt_trans h.ltiSSM_lt_scaledResNet1 h.scaledResNet1_lt_oneLayerAttn))
  have h2 : sotaTask2Params .quadMLP p q_out < sotaTask2Params .oneLayerAttention p q_out :=
    lt_trans h.task2_strict_chain.2.2.2.1
      (lt_trans h.task2_strict_chain.2.2.2.2.1
        (lt_trans h.task2_strict_chain.2.2.2.2.2.1 h.task2_strict_chain.2.2.2.2.2.2.1))
  have hc : (quadMLPCost p (4 * p)).params < (oneLayerAttnCost p (2 * p) (2 * p) 2 1).params :=
    lt_trans h.costVector_chain.2.2.2.2.1
      (lt_trans h.costVector_chain.2.2.2.2.2.1
        (lt_trans h.costVector_chain.2.2.2.2.2.2.1 h.costVector_chain.2.2.2.2.2.2.2.1))
  exact ⟨h.selectiveSSM_lt_quadMLP, h1, h.task2_strict_chain.2.2.1, h2,
    h.costVector_chain.2.2.1, hc⟩

/-- **Theorem Family (Low-Rank Transfer Folding Head over `foldedRegion`)**:
the Stage-2 folding matrix `foldModMatrix` has `Matrix.rank ≤ q`. -/
def transferFoldModMatrixRankFamily {p q : ℕ} [NeZero p] [NeZero q]
    (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod q) O Θ U n) where
  region := foldedRegion p q O Θ U n
  conclusion := fun s =>
    ∃ (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)),
      s.world.task = relabelFoldedTask π_in π_out ∧
      (Matrix.of (foldModMatrix p q π_in π_out)).rank ≤ q
  family := .representation
  signature := ⟨.adaptationForgetting, .valueBound, .existential, .upper⟩
  proved := by
    intro s hs
    obtain ⟨π_in, π_out, htask, _⟩ := hs.2
    exact ⟨π_in, π_out, htask, transfer_foldModMatrix_rank_le p q π_in π_out⟩

/-- **Theorem Family (Concrete `(p = 293, q = 2)` Contamination Separation over `foldedRegion`)**. -/
def p293Q2ContaminationSepFamily (O Θ U : Type*) [MeasurableSpace U] :
    TheoremFamily (BatchSetup (ZMod 293 × ZMod 293) (ZMod 2) O Θ U 140640) where
  region := foldedRegion 293 2 O Θ U 140640
  conclusion := fun _ => P293Q2ContaminationWitness
  family := .robustness
  signature := ⟨.sampleOrQueryComplexity, .pairedSeparation, .minimax, .separation⟩
  proved := fun _ _ => expanded_predictive_p293_q2_contamination_separation_witness

/-- **Theorem Family (Unique Full-Parameter `SoftmaxTransformer` Gradient across all 9 Matrices)**. -/
def smtJointGradExistsUniqueFamily {p d d_ff n : ℕ} [NeZero p]
    (data : Fin n → (ZMod p × ZMod p) × ZMod p) :
    TheoremFamily (SoftmaxTransformer p d d_ff) where
  region := Set.univ
  conclusion := fun θ => ∃! g : SmtTrainableParams p d d_ff, IsExactSmtJointGrad data θ g
  family := .optimization
  signature := ⟨.optimization, .valueBound, .deterministic, .exact⟩
  proved := fun θ _ => exists_unique_exactSmtJointGrad data θ

/-- **Theorem Family (SOTA Architecture Parameter-Budget Realization over `relabelRegion`)**:
existence of an exact permutation-agnostic Task-1 SOTA architecture (`GLUNet` at `6 p²` params)
with parameter count `≤ budget`. -/
def sotaParamBudgetFamily {p : ℕ} [NeZero p] (budget : ℝ≥0∞)
    (h_ach : (sotaTask1Cost .gluNet p).params ≤ budget)
    (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod p) O Θ U n) where
  region := relabelRegion p O Θ U n
  conclusion := fun s =>
    ∃ (π : Equiv.Perm (ZMod p)) (a : SOTAArch),
      s.world.task = relabelTask π ∧
      (sotaTask1Cost a p).params ≤ budget ∧
      ∀ a' b' c' : ZMod p,
        gluLogits (fourierGLUNet π) (a', b') c' =
          if c' = relabelTarget π (a', b') then (p : ℝ) else 0
  family := .approximation
  signature := ⟨.resourceTradeoff, .valueBound, .existential, .upper⟩
  proved := by
    intro s hs
    obtain ⟨π, htask, _⟩ := hs.2
    exact ⟨π, .gluNet, htask, h_ach, fun a' b' c' => gluNet_exact_task1 π a' b' c'⟩

/-- **Theorem Family (`GLUNet` `6 p²` Parameter Budget over `relabelRegion`)**. -/
def gluNetSotaParamBudgetFamily {p : ℕ} [NeZero p]
    (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod p) O Θ U n) :=
  sotaParamBudgetFamily (p := p) (sotaTask1Cost .gluNet p).params le_rfl O Θ U n

/-- **Theorem Family (`SelectiveSSM` `6 p² + 2 p` Parameter Budget over `relabelRegion`)**. -/
def selectiveSSMSotaParamBudgetFamily {p : ℕ} [NeZero p] (hp : 2 ≤ p)
    (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod p) O Θ U n) :=
  sotaParamBudgetFamily (p := p) (sotaTask1Cost .selectiveSSM p).params
    (le_of_lt (sotaArch_param_hierarchy (q_out := 1) hp).costVector_chain.2.1)
    O Θ U n

/-- **Theorem Family (`QuadMLP` `12 p²` Parameter Budget over `relabelRegion`)**. -/
def quadMlpSotaParamBudgetFamily {p : ℕ} [NeZero p] (hp : 2 ≤ p)
    (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod p) O Θ U n) :=
  sotaParamBudgetFamily (p := p) (sotaTask1Cost .quadMLP p).params
    (le_trans
      (le_of_lt (sotaArch_param_hierarchy (q_out := 1) hp).costVector_chain.2.1)
      (le_of_lt (sotaArch_param_hierarchy (q_out := 1) hp).costVector_chain.2.2.1))
    O Θ U n

/-- **Theorem Family (`SoftmaxTransformer` `32 p² + p + 1` Parameter Budget over `relabelRegion`)**. -/
def softmaxTransformerSotaParamBudgetFamily {p : ℕ} [NeZero p] (hp : 2 ≤ p)
    (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod p) O Θ U n) :=
  sotaParamBudgetFamily (p := p) (sotaTask1Cost .softmaxTransformer p).params
    (by
      have h := (sotaArch_param_hierarchy (q_out := 1) hp).costVector_chain
      exact le_of_lt (lt_trans h.2.1 (lt_trans h.2.2.1
        (lt_trans h.2.2.2.2.1 (lt_trans h.2.2.2.2.2.1
          (lt_trans h.2.2.2.2.2.2.1 (lt_trans h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1)))))))
    O Θ U n

/-- **Kernel-Checked Dominance**: `GLUNet` (`6 p²`) parameter budget dominates `SelectiveSSM`
(`6 p² + 2 p`). -/
theorem gluNetSotaParamBudget_dominates_selectiveSSM {p : ℕ} [NeZero p] (hp : 2 ≤ p)
    (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    Dominates
      (gluNetSotaParamBudgetFamily (p := p) O Θ U n).toClaimSpec
      (selectiveSSMSotaParamBudgetFamily (p := p) hp O Θ U n).toClaimSpec :=
  ⟨fun _ hs => hs, fun _ _ ⟨π, a, htask, hc, hex⟩ =>
    ⟨π, a, htask,
      le_trans hc (le_of_lt (sotaArch_param_hierarchy (q_out := 1) hp).costVector_chain.2.1),
      hex⟩⟩

/-- **Kernel-Checked Dominance**: `SelectiveSSM` (`6 p² + 2 p`) parameter budget dominates `QuadMLP`
(`12 p²`). -/
theorem selectiveSSMSotaParamBudget_dominates_quadMlp {p : ℕ} [NeZero p] (hp : 2 ≤ p)
    (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    Dominates
      (selectiveSSMSotaParamBudgetFamily (p := p) hp O Θ U n).toClaimSpec
      (quadMlpSotaParamBudgetFamily (p := p) hp O Θ U n).toClaimSpec :=
  ⟨fun _ hs => hs, fun _ _ ⟨π, a, htask, hc, hex⟩ =>
    ⟨π, a, htask,
      le_trans hc (le_of_lt (sotaArch_param_hierarchy (q_out := 1) hp).costVector_chain.2.2.1),
      hex⟩⟩

/-- **Kernel-Checked Dominance**: `QuadMLP` (`12 p²`) parameter budget dominates `SoftmaxTransformer`
(`32 p² + p + 1`). -/
theorem quadMlpSotaParamBudget_dominates_softmaxTransformer {p : ℕ} [NeZero p] (hp : 2 ≤ p)
    (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    Dominates
      (quadMlpSotaParamBudgetFamily (p := p) hp O Θ U n).toClaimSpec
      (softmaxTransformerSotaParamBudgetFamily (p := p) hp O Θ U n).toClaimSpec := by
  refine ⟨fun _ hs => hs, fun _ _ ⟨π, a, htask, hc, hex⟩ => ?_⟩
  have h := (sotaArch_param_hierarchy (q_out := 1) hp).costVector_chain
  have hlt : (sotaTask1Cost .quadMLP p).params < (sotaTask1Cost .softmaxTransformer p).params :=
    lt_trans h.2.2.2.2.1 (lt_trans h.2.2.2.2.2.1
      (lt_trans h.2.2.2.2.2.2.1 (lt_trans h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1)))
  exact ⟨π, a, htask, le_trans hc (le_of_lt hlt), hex⟩

end OpenTheory.Theorems.Instances.ModArith.ExpandedMaster
