import Objects.Architecture.Syntax
import Objects.Architecture.EuclideanPack
import Objects.Architecture.Cut
import Objects.Architecture.Sequence
import Objects.Architecture.Feedforward
import Objects.Architecture.Transformer
import Objects.Architecture.Recurrent
import Objects.Architecture.Graph
import Objects.Architecture.StateSpace
import Objects.Architecture.Zoo2
import Objects.Architecture.Features
import Objects.Architecture.Components
import Objects.Architecture.Properties
import Objects.Setup
import Assumptions.Lattice
import Assumptions.World.Task
import StatsMLlib.LearningTheory.Rademacher.PointwiseSeparable
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Probability.ConditionalProbability

/-! # Learner Architecture Axis (`Assumptions/Learner/Architecture.lean`)

Layer 3 (`Assumptions.Learner.Architecture`) formalization of structural, analytic,
representational, computational, and probabilistic assumptions on the model parameterization
`model : Θ → X → O` and grammar terms `Objects.Architecture.Arch`:

* **Core model-family & regularity predicates**: `Realizes`, `FiniteClass`, `CountableClass`,
  `EquivariantModel`, `ModelIsHom`, `ModelRespects`, `InputLipschitz`, `UniformInputLipschitz`,
  `LipschitzInParams`, `ContinuousInParams`, `SmoothInParams`, `AnalyticInParams`,
  `ParamHomogeneous`, `PositivelyHomogeneous`, `PiecewiseAffine`;
* **Depth-scaled residual connections (`S2-GAP-3`)**: `DepthScaledResidual` (`1/L`-Lipschitz
  branches) and `SqrtDepthScaledResidual` (`1/√L`-Lipschitz branches), with proved scaling
  monotone inclusion and uniform depth-independent exponential rollout Lipschitz bound
  `DepthScaledResidual.rollout_lipschitz_exp`;
* **Pointwise separability (`S2-GAP-11`)**: `PointwiseSeparableFamily`, `PointwiseSeparableClass`,
  and `SetupPointwiseSeparable` wrapping `StatsMLlib` `PointwiseSeparable`, with proved entry
  theorems for countable classes (`of_countable`), continuous separable Fréchet–Urysohn parameter
  spaces (`of_separable_continuous` via `StatsMLlib` `PointwiseSeparable.of_continuous`), and
  automatic specialization `of_tensorPack_continuous` for every continuous `TensorPack ℝ ps`
  neural architecture;
* **Grammar realization, cuts, factorizations, sequence causality & compute budgets**:
  `ArchitectureIs`, `ArchitectureExactly`, `ArchitectureIsPack`, `ArchitectureExactlyPack`,
  `SmoothParamBijection`, `HasCut` (`ArchCut`), `HasRepFactorization` (`RepFactorization`),
  `SeqArchitectureIs`, `SeqArchitectureStrictlyCausal` (`SeqArch`), `HasCostBudget` /
  `HasArchCostBudget` (`CostVector`);
* **White-box term features, components, computable checkers & full neural zoo**:
  `DepthLE`, `WidthLE`, `NumParamsLE`, `HasResidual`, `UsesAttention`, `UsesRoPE`,
  `UsesCircularConv`, `UsesMoE`, `UsesMPNN`, `WeightTied`, `Recurrent`, `HeadsLE`, `HeadsEq`,
  `SingleHead`, `CausalAttention`, `UsesActivation`, `ActivationsAre`, `ActivationsIn` (single-wire
  and `*Pack`), computable white-box checks with proved soundness, full zoo (`GrammarMLP`,
  `ResidualMLP`, `DeepMLP`, `GatedMLP`, `SwiGLU`, `GLU`, `Autoencoder`, `CNN`,
  `TransformerEncoder`, `GCN`, `MPNN2`, `RoPESelfAttention`, `CircularConvBlock`,
  `ResidualTopKMoE`, `RNN`, `GRU`, `LSTM`, `S4`, `Mamba`, `TransformerEncoderDecoder`, `Seq2Seq`,
  `MlpVAE`, `SelectiveMamba`), ReLU breakpoint piece-count corollaries, and token decoding
  (`DecodedBy`, `Temperature`, `Greedy`, `TopK`, `TopP`, `MinP`, `EpsilonSampling`,
  `Autoregressive`, `BeamSearch`).

Uses `namespace OpenTheory.Assumptions.Learner.Architecture` for zero collision with legacy
`OpenTheory.Assumptions.Architecture`. -/

noncomputable section

namespace OpenTheory.Assumptions.Learner.Architecture

open TorchLean Spec Objects.Architecture
open scoped NNReal ENNReal Topology

variable {X O Θ : Type*}

/-! ## Core Model-Family & Regularity Predicates -/

/-- The architecture can represent target `f` exactly. -/
def Realizes (model : Θ → X → O) (f : X → O) : Prop :=
  ∃ θ, model θ = f

/-- Finitely many parameters: a finite hypothesis class indexed by `Θ`. -/
def FiniteClass (_model : Θ → X → O) : Prop :=
  Finite Θ

/-- Countably many parameters: a countable hypothesis class indexed by `Θ`. -/
def CountableClass (_model : Θ → X → O) : Prop :=
  Countable Θ

/-- A finite class is countable. -/
theorem FiniteClass.countableClass {model : Θ → X → O} (h : FiniteClass model) :
    CountableClass model :=
  @Finite.to_countable Θ h

/-- Every network of the architecture is equivariant under the given actions. -/
def EquivariantModel {G : Type*} (act : G → X → X) (actO : G → O → O)
    (model : Θ → X → O) : Prop :=
  ∀ θ, Assumptions.World.Task.Equivariant act actO (model θ)

/-- Every network is a morphism of the Mathlib `FunLike` map type `F`. -/
def ModelIsHom (F : Type*) [FunLike F X O] (model : Θ → X → O) : Prop :=
  ∀ θ, Assumptions.World.Task.IsHom F (model θ)

/-- Every network is invariant across equivalence classes of `s`. -/
def ModelRespects (s : Setoid X) (model : Θ → X → O) : Prop :=
  ∀ θ, Assumptions.World.Task.Respects s (model θ)

/-- An equivariant architecture is a morphism family for Mathlib's equivariant maps. -/
theorem equivariantModel_iff_modelIsHom {M : Type*} [SMul M X] [SMul M O] (model : Θ → X → O) :
    EquivariantModel (fun (g : M) (x : X) => g • x) (fun (g : M) (y : O) => g • y) model ↔
      ModelIsHom (X →[M] O) model := by
  simp only [EquivariantModel, ModelIsHom]
  exact forall_congr' fun θ => Assumptions.World.Task.equivariant_iff_isEquivariantHom (model θ)

/-- Invariance under a group action is respecting its orbit relation, network by network. -/
theorem modelRespects_orbitRel {G : Type*} [Group G] [MulAction G X] (model : Θ → X → O) :
    ModelRespects (MulAction.orbitRel G X) model ↔
      ∀ θ, Assumptions.World.Task.Invariant (fun (g : G) x => g • x) (model θ) :=
  forall_congr' fun θ => (Assumptions.World.Task.invariant_iff_respects (model θ)).symm

/-- Each network `f_θ` is Lipschitz in its input (with a parameter-dependent constant). -/
def InputLipschitz [PseudoEMetricSpace X] [PseudoEMetricSpace O] (model : Θ → X → O) : Prop :=
  ∀ θ, ∃ L : ℝ≥0, LipschitzWith L (model θ)

/-- Every network `f_θ` is uniformly `L`-Lipschitz in its input. -/
def UniformInputLipschitz [PseudoEMetricSpace X] [PseudoEMetricSpace O] (L : ℝ≥0)
    (model : Θ → X → O) : Prop :=
  ∀ θ, LipschitzWith L (model θ)

theorem UniformInputLipschitz.inputLipschitz [PseudoEMetricSpace X] [PseudoEMetricSpace O]
    {L : ℝ≥0} {model : Θ → X → O} (h : UniformInputLipschitz L model) :
    InputLipschitz model :=
  fun θ => ⟨L, h θ⟩

/-- Each output `θ ↦ f_θ(x)` is `L`-Lipschitz in the parameters. -/
def LipschitzInParams [PseudoEMetricSpace Θ] [PseudoEMetricSpace O] (L : ℝ≥0)
    (model : Θ → X → O) : Prop :=
  ∀ x, LipschitzWith L (fun θ => model θ x)

/-- Each output `θ ↦ f_θ(x)` is continuous in the parameters. -/
def ContinuousInParams [TopologicalSpace Θ] [TopologicalSpace O] (model : Θ → X → O) : Prop :=
  ∀ x, Continuous (fun θ => model θ x)

theorem LipschitzInParams.continuousInParams [PseudoEMetricSpace Θ] [PseudoEMetricSpace O]
    {L : ℝ≥0} {model : Θ → X → O} (h : LipschitzInParams L model) :
    ContinuousInParams model :=
  fun x => (h x).continuous

/-- Each output `θ ↦ f_θ(x)` is `C^k` smooth in the parameters. -/
def SmoothInParams [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [NormedAddCommGroup O] [NormedSpace ℝ O] (k : WithTop ℕ∞) (model : Θ → X → O) : Prop :=
  ∀ x, ContDiff ℝ k (fun θ => model θ x)

theorem SmoothInParams.of_le [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [NormedAddCommGroup O] [NormedSpace ℝ O] {k m : WithTop ℕ∞} {model : Θ → X → O}
    (h : SmoothInParams k model) (hmk : m ≤ k) : SmoothInParams m model :=
  fun x => (h x).of_le hmk

theorem SmoothInParams.continuousInParams [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [NormedAddCommGroup O] [NormedSpace ℝ O] {k : WithTop ℕ∞} {model : Θ → X → O}
    (h : SmoothInParams k model) : ContinuousInParams model :=
  fun x => (h x).continuous

/-- Each output `θ ↦ f_θ(x)` is real-analytic everywhere on parameter space `Θ`. -/
def AnalyticInParams [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [NormedAddCommGroup O] [NormedSpace ℝ O] (model : Θ → X → O) : Prop :=
  ∀ x, AnalyticOnNhd ℝ (fun θ => model θ x) Set.univ

theorem AnalyticInParams.smoothInParams [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [NormedAddCommGroup O] [NormedSpace ℝ O] {model : Θ → X → O}
    (h : AnalyticInParams model) (k : WithTop ℕ∞) : SmoothInParams k model :=
  fun x => (contDiffOn_univ.mp ((h x).contDiffOn uniqueDiffOn_univ)).of_le le_top

theorem AnalyticInParams.continuousInParams [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [NormedAddCommGroup O] [NormedSpace ℝ O] {model : Θ → X → O}
    (h : AnalyticInParams model) : ContinuousInParams model :=
  (h.smoothInParams 0).continuousInParams

/-- Parameter positive homogeneity of degree `deg`: scaling parameters by `c > 0` scales the
network output by `c ^ deg` (e.g., `deg = L` for bias-free `L`-layer ReLU networks). -/
def ParamHomogeneous [SMul ℝ Θ] [SMul ℝ O] (deg : ℕ) (model : Θ → X → O) : Prop :=
  ∀ (c : ℝ) (θ : Θ) (x : X), 0 < c → model (c • θ) x = (c ^ deg) • model θ x

/-- Every network is positively homogeneous of degree one in its input:
`f_θ(c • x) = c • f_θ(x)` for `c > 0`. -/
def PositivelyHomogeneous [SMul ℝ X] [SMul ℝ O] (model : Θ → X → O) : Prop :=
  ∀ θ, Properties.IsPositivelyHomogeneous (model θ)

/-- A linear architecture (every `f_θ` is `ℝ`-linear) is positively homogeneous in its input. -/
theorem ModelIsHom.positivelyHomogeneous [AddCommMonoid X] [Module ℝ X]
    [AddCommMonoid O] [Module ℝ O] {model : Θ → X → O} (h : ModelIsHom (X →ₗ[ℝ] O) model) :
    PositivelyHomogeneous model := by
  intro θ c x _
  obtain ⟨φ, hφ⟩ := h θ
  rw [← hφ, φ.map_smul]

/-- Every network is continuous and piecewise affine with finitely many affine pieces. -/
def PiecewiseAffine [TopologicalSpace X] [TopologicalSpace O]
    [AddCommGroup X] [Module ℝ X] [AddCommGroup O] [Module ℝ O]
    (model : Θ → X → O) : Prop :=
  ∀ θ, Continuous (model θ) ∧ Properties.IsPiecewiseAffine (model θ)

theorem PiecewiseAffine.continuous [TopologicalSpace X] [TopologicalSpace O]
    [AddCommGroup X] [Module ℝ X] [AddCommGroup O] [Module ℝ O]
    {model : Θ → X → O} (h : PiecewiseAffine model) (θ : Θ) :
    Continuous (model θ) :=
  (h θ).1

theorem PiecewiseAffine.isPiecewiseAffine [TopologicalSpace X] [TopologicalSpace O]
    [AddCommGroup X] [Module ℝ X] [AddCommGroup O] [Module ℝ O]
    {model : Θ → X → O} (h : PiecewiseAffine model) (θ : Θ) :
    Properties.IsPiecewiseAffine (model θ) :=
  (h θ).2

/-! ## Depth-Scaled Residual Connections (`S2-GAP-3`) -/

section DepthScaledResidual

/-- `1/L`-depth-scaled residual branches: every residual layer branch `branch t` is
`(c₀ / L)`-Lipschitz (grounding depth-independent stability in `DeepResidualScaling` and
`TransformerGeneralization`). -/
def DepthScaledResidual {E : Type*} [PseudoEMetricSpace E] (L : ℕ) (c₀ : ℝ≥0)
    (branch : Fin L → E → E) : Prop :=
  ∀ t : Fin L, LipschitzWith (c₀ / (L : ℝ≥0)) (branch t)

/-- `1/√L`-depth-scaled residual branches: every residual layer branch `branch t` is
`(c₀ / √L)`-Lipschitz (variance-preserving residual scaling). -/
def SqrtDepthScaledResidual {E : Type*} [PseudoEMetricSpace E] (L : ℕ) (c₀ : ℝ≥0)
    (branch : Fin L → E → E) : Prop :=
  ∀ t : Fin L, LipschitzWith (c₀ / ⟨Real.sqrt (L : ℝ), Real.sqrt_nonneg _⟩) (branch t)

/-- For `L ≥ 1`, `1/L` depth scaling is stronger than `1/√L` depth scaling because `√L ≤ L`. -/
theorem DepthScaledResidual.toSqrtDepthScaledResidual {E : Type*} [PseudoEMetricSpace E]
    {L : ℕ} (hL : 1 ≤ L) {c₀ : ℝ≥0} {branch : Fin L → E → E}
    (h : DepthScaledResidual L c₀ branch) :
    SqrtDepthScaledResidual L c₀ branch := by
  intro t
  refine (h t).weaken ?_
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hL)
  have hLge1 : (1 : ℝ) ≤ (L : ℝ) := Nat.one_le_cast.mpr hL
  have hsqrt_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr hLpos
  have hsqrt_le : Real.sqrt (L : ℝ) ≤ (L : ℝ) := by
    have hsq : (Real.sqrt (L : ℝ)) ^ 2 ≤ (L : ℝ) ^ 2 := by
      rw [Real.sq_sqrt hLpos.le]
      nlinarith
    nlinarith [Real.sqrt_nonneg (L : ℝ)]
  change (c₀ : ℝ) / (L : ℝ) ≤ (c₀ : ℝ) / Real.sqrt (L : ℝ)
  exact div_le_div_of_nonneg_left c₀.coe_nonneg hsqrt_pos hsqrt_le

/-- Sequential residual rollout `x_{t+1} = x_t + branch t x_t` over `L` layers. -/
def residualRollout {E : Type*} [Add E] {L : ℕ} (branch : Fin L → E → E) (x₀ : E) : E :=
  Fin.foldl L (fun x t => x + branch t x) x₀

private theorem foldl_residual_lipschitz {E : Type*} [SeminormedAddCommGroup E] (K : ℝ≥0) :
    ∀ (k : ℕ) (branch : Fin k → E → E),
      (∀ t : Fin k, LipschitzWith K (branch t)) →
      LipschitzWith ((1 + K) ^ k) (residualRollout branch)
  | 0, branch, _ => by
      have heq : residualRollout branch = id := by
        funext x
        rfl
      rw [pow_zero, heq]
      exact LipschitzWith.id
  | k + 1, branch, h => by
      have hhead : LipschitzWith (1 + K) (fun x : E => x + branch 0 x) :=
        LipschitzWith.id.add (h 0)
      have htail : LipschitzWith ((1 + K) ^ k)
          (residualRollout (fun i : Fin k => branch i.succ)) :=
        foldl_residual_lipschitz K k (fun i => branch i.succ) (fun i => h i.succ)
      have hcomp : residualRollout branch =
          residualRollout (fun i : Fin k => branch i.succ) ∘ (fun x : E => x + branch 0 x) := by
        funext x
        simp [residualRollout, Fin.foldl_succ]
      rw [hcomp, pow_succ]
      exact htail.comp hhead

/-- Each single residual block `x ↦ x + branch t x` under `DepthScaledResidual L c₀` is
`(1 + c₀ / L)`-Lipschitz. -/
theorem DepthScaledResidual.step_lipschitz {E : Type*} [SeminormedAddCommGroup E]
    {L : ℕ} {c₀ : ℝ≥0} {branch : Fin L → E → E}
    (h : DepthScaledResidual L c₀ branch) (t : Fin L) :
    LipschitzWith (1 + c₀ / (L : ℝ≥0)) (fun x => x + branch t x) :=
  LipschitzWith.id.add (h t)

/-- **Uniform Depth-Independent Lipschitz Stability (`S2-GAP-3`)**:
An `L`-layer residual network with `1/L`-depth-scaled branches (`DepthScaledResidual L c₀`) is
`exp(c₀)`-Lipschitz uniformly for ALL depths `L : ℕ`. -/
theorem DepthScaledResidual.rollout_lipschitz_exp {E : Type*} [SeminormedAddCommGroup E]
    {L : ℕ} {c₀ : ℝ≥0} {branch : Fin L → E → E}
    (h : DepthScaledResidual L c₀ branch) :
    LipschitzWith ⟨Real.exp (c₀ : ℝ), (Real.exp_pos _).le⟩ (residualRollout branch) := by
  refine (foldl_residual_lipschitz (c₀ / (L : ℝ≥0)) L branch h).weaken ?_
  change ((1 : ℝ) + (c₀ : ℝ) / (L : ℝ)) ^ L ≤ Real.exp (c₀ : ℝ)
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp [Real.one_le_exp c₀.coe_nonneg]
  · have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
    have hstep : 1 + (c₀ : ℝ) / (L : ℝ) ≤ Real.exp ((c₀ : ℝ) / (L : ℝ)) := by
      linarith [Real.add_one_le_exp ((c₀ : ℝ) / (L : ℝ))]
    have hnn : 0 ≤ 1 + (c₀ : ℝ) / (L : ℝ) := by positivity
    calc (1 + (c₀ : ℝ) / (L : ℝ)) ^ L
        ≤ (Real.exp ((c₀ : ℝ) / (L : ℝ))) ^ L := pow_le_pow_left₀ hnn hstep L
      _ = Real.exp ((L : ℝ) * ((c₀ : ℝ) / (L : ℝ))) := (Real.exp_nat_mul _ L).symm
      _ = Real.exp (c₀ : ℝ) := by rw [mul_div_cancel₀ _ hLne]

end DepthScaledResidual

/-! ## Pointwise Separability (`S2-GAP-11`) via `StatsMLlib` -/

section PointwiseSeparable

/-- General pointwise-separable real function family indexed by `Θ` (`StatsMLlib`). -/
def PointwiseSeparableFamily {Z : Type*} (F : Θ → Z → ℝ) : Prop :=
  _root_.PointwiseSeparable F

/-- Pointwise separability of the real-valued supervised loss family
`(θ, (x, y)) ↦ (loss (model θ x) y).toReal` (`S2-GAP-11`, subsuming `CountableClass` and
covering every continuous `TensorPack ℝ ps` neural architecture via `StatsMLlib`). -/
def PointwiseSeparableClass {Y : Type*} (model : Θ → X → O) (loss : O → Y → EReal) : Prop :=
  _root_.PointwiseSeparable (fun (θ : Θ) (z : X × Y) => (loss (model θ z.1) z.2).toReal)

/-- Setup-level specialization of `PointwiseSeparableClass`. -/
def SetupPointwiseSeparable {Y U T D : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]
    (s : Objects.Setup X Y O Θ U T D) : Prop :=
  PointwiseSeparableClass s.model s.loss

/-- **Entry Theorem 1 (Countable classes)**: any family indexed by a nonempty countable space `Θ`
is pointwise separable. -/
theorem PointwiseSeparableFamily.of_countable {Z : Type*} [Countable Θ] [Nonempty Θ]
    (F : Θ → Z → ℝ) : PointwiseSeparableFamily F := by
  obtain ⟨g, hg⟩ := exists_surjective_nat Θ
  refine ⟨g, fun θ => ?_⟩
  obtain ⟨n, rfl⟩ := hg θ
  exact ⟨fun _ => n, fun z => tendsto_const_nhds⟩

/-- **Entry Theorem 1 for supervised loss classes**: any nonempty `CountableClass` is pointwise
separable for every loss `loss : O → Y → EReal`. -/
theorem PointwiseSeparableClass.of_countable {Y : Type*} [Countable Θ] [Nonempty Θ]
    (model : Θ → X → O) (loss : O → Y → EReal) :
    PointwiseSeparableClass model loss :=
  PointwiseSeparableFamily.of_countable (fun θ (z : X × Y) => (loss (model θ z.1) z.2).toReal)

theorem CountableClass.pointwiseSeparableClass {Y : Type*} [Nonempty Θ]
    {model : Θ → X → O} (h : CountableClass model) (loss : O → Y → EReal) :
    PointwiseSeparableClass model loss := by
  have : Countable Θ := h
  exact PointwiseSeparableClass.of_countable model loss

/-- **Entry Theorem 2 (Separable Fréchet–Urysohn continuous families, `StatsMLlib`)**:
delegates directly to verified `StatsMLlib` `PointwiseSeparable.of_continuous`. -/
theorem PointwiseSeparableFamily.of_separable_continuous {Z : Type*}
    [TopologicalSpace Θ] [TopologicalSpace.SeparableSpace Θ] [FrechetUrysohnSpace Θ] [Nonempty Θ]
    {F : Θ → Z → ℝ} (hF : ∀ z, Continuous fun θ => F θ z) :
    PointwiseSeparableFamily F :=
  _root_.PointwiseSeparable.of_continuous hF

/-- **Entry Theorem 2 for supervised loss classes**: a model continuous in a nonempty separable
Fréchet–Urysohn parameter space composed with a loss continuous in prediction is pointwise
separable. -/
theorem PointwiseSeparableClass.of_separable_continuous {Y : Type*}
    [TopologicalSpace Θ] [TopologicalSpace.SeparableSpace Θ] [FrechetUrysohnSpace Θ] [Nonempty Θ]
    [TopologicalSpace O] {model : Θ → X → O} {loss : O → Y → EReal}
    (hmodel : ContinuousInParams model)
    (hloss : ∀ y, Continuous (fun o => (loss o y).toReal)) :
    PointwiseSeparableClass model loss :=
  PointwiseSeparableFamily.of_separable_continuous fun z =>
    (hloss z.2).comp (hmodel z.1)

/-- **Automatic Neural-Network Specialization (`TensorPack ℝ ps`)**:
every neural architecture parameterized by `TensorPack ℝ ps` whose forward evaluation is
continuous in parameters, paired with a continuous loss, is automatically `PointwiseSeparableClass`
(since `TensorPack ℝ ps` is a nonempty finite-dimensional Euclidean space via `EuclideanPack`). -/
theorem PointwiseSeparableClass.of_tensorPack_continuous {Y : Type*} {ps : List Shape}
    [TopologicalSpace O] {model : TensorPack ℝ ps → X → O} {loss : O → Y → EReal}
    (hmodel : ContinuousInParams model)
    (hloss : ∀ y, Continuous (fun o => (loss o y).toReal)) :
    PointwiseSeparableClass model loss := by
  have : Nonempty (TensorPack ℝ ps) := ⟨0⟩
  exact PointwiseSeparableClass.of_separable_continuous hmodel hloss

end PointwiseSeparable

/-! ## TorchLean MLP and Grammar-Term Architectures (`Objects.Architecture.Arch`) -/

/-- Every network of the architecture is a two-layer TorchLean ReLU MLP, read from `Θ` by
`decode`. -/
def TorchMLP {d m o : ℕ} (model : Θ → Tensor ℝ [d] → Tensor ℝ [o]) : Prop :=
  ∃ decode : Θ → Torch.MLP d m o, ∀ θ, model θ = (decode θ).forward

/-- A TorchLean MLP architecture is Lipschitz in its input, for each parameter. -/
theorem TorchMLP.inputLipschitz {d m o : ℕ} {model : Θ → Tensor ℝ [d] → Tensor ℝ [o]}
    (h : TorchMLP (m := m) model) : InputLipschitz model := by
  obtain ⟨decode, hd⟩ := h
  exact fun θ => ⟨_, hd θ ▸ (decode θ).lipschitz⟩

section Grammar

/-- Every network of the architecture is the grammar term `t` evaluated at `decode θ` (inclusion
into the family of `t`). -/
def ArchitectureIs {ps : List Shape} {σ τ : Shape} (t : Arch ps [σ] [τ])
    (model : Θ → Tensor ℝ σ → Tensor ℝ τ) : Prop :=
  ∃ decode : Θ → TensorPack ℝ ps, ∀ θ, model θ = t.apply (decode θ)

/-- The architecture is exactly the family of the grammar term `t`: every parameter pack of `t`
is realized by some `θ ∈ Θ`. -/
def ArchitectureExactly {ps : List Shape} {σ τ : Shape} (t : Arch ps [σ] [τ])
    (model : Θ → Tensor ℝ σ → Tensor ℝ τ) : Prop :=
  ∃ decode : Θ → TensorPack ℝ ps, Function.Surjective decode ∧ ∀ θ, model θ = t.apply (decode θ)

/-- Multi-wire inclusion into the grammar term `t`. -/
def ArchitectureIsPack {ps ins outs : List Shape} (t : Arch ps ins outs)
    (model : Θ → TensorPack ℝ ins → TensorPack ℝ outs) : Prop :=
  ∃ decode : Θ → TensorPack ℝ ps, ∀ θ, model θ = t.eval (decode θ)

/-- Multi-wire exact realization of the grammar term `t`. -/
def ArchitectureExactlyPack {ps ins outs : List Shape} (t : Arch ps ins outs)
    (model : Θ → TensorPack ℝ ins → TensorPack ℝ outs) : Prop :=
  ∃ decode : Θ → TensorPack ℝ ps, Function.Surjective decode ∧ ∀ θ, model θ = t.eval (decode θ)

/-- `C¹`-diffeomorphic parameter bijection onto `TensorPack ℝ ps`, licensing parameter-space
gradient/flow transfers that `ArchitectureExactly` alone does not preserve. -/
def SmoothParamBijection [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {ps : List Shape} {σ τ : Shape} (t : Arch ps [σ] [τ])
    (model : Θ → Tensor ℝ σ → Tensor ℝ τ) : Prop :=
  ∃ e : Θ ≃ TensorPack ℝ ps,
    ContDiff ℝ 1 e ∧ ContDiff ℝ 1 e.symm ∧ ∀ θ, model θ = t.apply (e θ)

variable {ps : List Shape} {σ τ : Shape}

theorem ArchitectureExactly.architectureIs {t : Arch ps [σ] [τ]}
    {model : Θ → Tensor ℝ σ → Tensor ℝ τ} (h : ArchitectureExactly t model) :
    ArchitectureIs t model :=
  let ⟨decode, _, hd⟩ := h; ⟨decode, hd⟩

theorem ArchitectureExactlyPack.architectureIsPack {ins outs : List Shape} {t : Arch ps ins outs}
    {model : Θ → TensorPack ℝ ins → TensorPack ℝ outs} (h : ArchitectureExactlyPack t model) :
    ArchitectureIsPack t model :=
  let ⟨decode, _, hd⟩ := h; ⟨decode, hd⟩

theorem SmoothParamBijection.architectureExactly [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {t : Arch ps [σ] [τ]} {model : Θ → Tensor ℝ σ → Tensor ℝ τ}
    (h : SmoothParamBijection t model) : ArchitectureExactly t model :=
  let ⟨e, _, _, hd⟩ := h; ⟨e, e.surjective, hd⟩

theorem architectureExactly_self (t : Arch ps [σ] [τ]) :
    ArchitectureExactly t (fun p : TensorPack ℝ ps => t.apply p) :=
  ⟨fun p => p, Function.surjective_id, fun _ => rfl⟩

theorem architectureExactlyPack_self {ins outs : List Shape} (t : Arch ps ins outs) :
    ArchitectureExactlyPack t (fun p : TensorPack ℝ ps => t.eval p) :=
  ⟨fun p => p, Function.surjective_id, fun _ => rfl⟩

/-- An `ArchitectureIs` model whose `decode` is continuous on a separable Fréchet–Urysohn space
and whose term `t.apply` is continuous in `p` is automatically `PointwiseSeparableClass`. -/
theorem ArchitectureIs.pointwiseSeparableClass {Y : Type*}
    [TopologicalSpace Θ] [TopologicalSpace.SeparableSpace Θ] [FrechetUrysohnSpace Θ] [Nonempty Θ]
    {t : Arch ps [σ] [τ]} {model : Θ → Tensor ℝ σ → Tensor ℝ τ} {loss : Tensor ℝ τ → Y → EReal}
    (decode : Θ → TensorPack ℝ ps) (hdecode : Continuous decode)
    (hmodel : ∀ θ, model θ = t.apply (decode θ))
    (ht : ∀ x, Continuous (fun p : TensorPack ℝ ps => t.apply p x))
    (hloss : ∀ y, Continuous (fun o => (loss o y).toReal)) :
    PointwiseSeparableClass model loss := by
  refine PointwiseSeparableClass.of_separable_continuous (fun x => ?_) hloss
  have heq : (fun θ => model θ x) = fun θ => t.apply (decode θ) x := by
    funext θ; rw [hmodel θ]
  rw [heq]
  exact (ht x).comp hdecode

/-! ### Cuts, Representation Factorizations, Sequence Causality & Cost Budgets -/

/-- The multi-wire architecture is `t` and admits an intermediate wire cut `ArchCut t`. -/
def HasCut {ins outs : List Shape} (t : Arch ps ins outs)
    (model : Θ → TensorPack ℝ ins → TensorPack ℝ outs) : Prop :=
  ArchitectureIsPack t model ∧ Nonempty (ArchCut t)

/-- The model admits an internal representation factorization `RepFactorization Θ X H O model`
through intermediate space `H` (covers both syntactic `ArchCut`s and algebraic group-rep
factorizations). -/
def HasRepFactorization (H : Type*) (model : Θ → X → O) : Prop :=
  Nonempty (RepFactorization Θ X H O model)

/-- Every `ArchCut c` on `t` induces a canonical `RepFactorization` for any `ArchitectureIsPack`
model realizing `t`. -/
theorem hasRepFactorization_of_archCut {ins outs : List Shape} {t : Arch ps ins outs}
    {model : Θ → TensorPack ℝ ins → TensorPack ℝ outs}
    (h : ArchitectureIsPack t model) (c : ArchCut t) :
    HasRepFactorization (TensorPack ℝ c.mid) model := by
  obtain ⟨decode, hd⟩ := h
  exact ⟨{
    featureMap := fun θ x => c.activation (decode θ) x
    head := fun θ hmid => c.head (decode θ) hmid
    factor_eq := fun θ x => by
      rw [hd θ]
      exact (c.sound (decode θ) x).symm }⟩

/-- Length-polymorphic sequence architecture realization (`SeqArch`). -/
def SeqArchitectureIs {vIn vOut : Shape} (m : SeqArch ps vIn vOut)
    (model : Θ → (L : ℕ) → Tensor ℝ (Shape.dim L vIn) → Tensor ℝ (Shape.dim L vOut)) : Prop :=
  ∃ decode : Θ → TensorPack ℝ ps, ∀ θ L x, model θ L x = m.evalSeq (decode θ) L x

/-- The sequence architecture is strictly causal (`SeqArch.IsStrictlyCausal`). -/
def SeqArchitectureStrictlyCausal {vIn vOut : Shape} (m : SeqArch ps vIn vOut)
    (model : Θ → (L : ℕ) → Tensor ℝ (Shape.dim L vIn) → Tensor ℝ (Shape.dim L vOut)) : Prop :=
  SeqArchitectureIs m model ∧ m.IsStrictlyCausal

/-- Any recurrent cell lifted via `SeqArch.ofCell` yields a strictly causal sequence
architecture. -/
theorem seqArchitectureStrictlyCausal_ofCell {S : List Shape} {vIn vOut : Shape}
    (cell : Arch ps (S ++ [vIn]) (S ++ [vOut]))
    (initState : TensorPack ℝ ps → TensorPack ℝ S)
    {model : Θ → (L : ℕ) → Tensor ℝ (Shape.dim L vIn) → Tensor ℝ (Shape.dim L vOut)}
    (h : SeqArchitectureIs (SeqArch.ofCell cell initState) model) :
    SeqArchitectureStrictlyCausal (SeqArch.ofCell cell initState) model :=
  ⟨h, SeqArch.ofCell_isStrictlyCausal cell initState⟩

/-- Multi-resource cost budget on a model: realized cost vector `c` stays componentwise within
`budget` and satisfies active-vs-total soundness `c.ActiveLeTotal`. -/
def HasCostBudget (c budget : CostVector) (_model : Θ → X → O) : Prop :=
  c ≤ budget ∧ c.ActiveLeTotal

/-- Architecture-attached cost budget linking `Arch.numParams ps` directly into `CostVector.ofArch`. -/
def HasArchCostBudget {ins outs : List Shape} (t : Arch ps ins outs)
    (activeParams totalFlops activeFlops memory latency queries : ℝ≥0∞)
    (budget : CostVector)
    (model : Θ → TensorPack ℝ ins → TensorPack ℝ outs) : Prop :=
  ArchitectureIsPack t model ∧
    HasCostBudget
      (CostVector.ofArch t activeParams totalFlops activeFlops memory latency queries)
      budget model

theorem HasCostBudget.mono {c budget₁ budget₂ : CostVector} {model : Θ → X → O}
    (h : HasCostBudget c budget₁ model) (hle : budget₁ ≤ budget₂) :
    HasCostBudget c budget₂ model :=
  ⟨h.1.trans hle, h.2⟩

/-! ### Syntactic Features of the Given Grammar Term (Single-Wire and Multi-Wire) -/

/-- The architecture is `t`, whose per-wire depth `t.depth` is at most `k`. -/
def DepthLE (k : ℕ) (t : Arch ps [σ] [τ]) (model : Θ → Tensor ℝ σ → Tensor ℝ τ) : Prop :=
  ArchitectureIs t model ∧ t.depth ≤ k

/-- The architecture is `t`, whose wire width `t.width` is at most `w`. -/
def WidthLE (w : ℕ) (t : Arch ps [σ] [τ]) (model : Θ → Tensor ℝ σ → Tensor ℝ τ) : Prop :=
  ArchitectureIs t model ∧ t.width ≤ w

/-- The architecture is `t`, whose scalar parameter count `Arch.numParams ps` is at most `P`. -/
def NumParamsLE (P : ℕ) (t : Arch ps [σ] [τ]) (model : Θ → Tensor ℝ σ → Tensor ℝ τ) : Prop :=
  ArchitectureIs t model ∧ Arch.numParams ps ≤ P

/-- The architecture is `t`, which has a live residual connection. -/
def HasResidual (t : Arch ps [σ] [τ]) (model : Θ → Tensor ℝ σ → Tensor ℝ τ) : Prop :=
  ArchitectureIs t model ∧ t.HasResidual

/-- The architecture is `t`, which has a live self- or cross-attention atom. -/
def UsesAttention (t : Arch ps [σ] [τ]) (model : Θ → Tensor ℝ σ → Tensor ℝ τ) : Prop :=
  ArchitectureIs t model ∧ t.UsesAttention

/-- The architecture is `t`, which has a live rotary positional encoding (RoPE) atom. -/
def UsesRoPE (t : Arch ps [σ] [τ]) (model : Θ → Tensor ℝ σ → Tensor ℝ τ) : Prop :=
  ArchitectureIs t model ∧ t.UsesRoPE

/-- The architecture is `t`, which has a live circular 1D convolution atom. -/
def UsesCircularConv (t : Arch ps [σ] [τ]) (model : Θ → Tensor ℝ σ → Tensor ℝ τ) : Prop :=
  ArchitectureIs t model ∧ t.UsesCircularConv

/-- The architecture is `t`, which has a live sparse top-`k` Mixture-of-Experts atom. -/
def UsesMoE (t : Arch ps [σ] [τ]) (model : Θ → Tensor ℝ σ → Tensor ℝ τ) : Prop :=
  ArchitectureIs t model ∧ t.UsesMoE

/-- The architecture is `t`, which has a live message-passing GNN atom. -/
def UsesMPNN (t : Arch ps [σ] [τ]) (model : Θ → Tensor ℝ σ → Tensor ℝ τ) : Prop :=
  ArchitectureIs t model ∧ t.UsesMPNN

/-- The architecture is `t`, which reads one parameter tensor in two live slots. -/
def WeightTied (t : Arch ps [σ] [τ]) (model : Θ → Tensor ℝ σ → Tensor ℝ τ) : Prop :=
  ArchitectureIs t model ∧ t.WeightTied

section PackFeatures

variable {ins outs : List Shape}

def DepthLEPack (k : ℕ) (t : Arch ps ins outs)
    (model : Θ → TensorPack ℝ ins → TensorPack ℝ outs) : Prop :=
  ArchitectureIsPack t model ∧ t.depth ≤ k

def WidthLEPack (w : ℕ) (t : Arch ps ins outs)
    (model : Θ → TensorPack ℝ ins → TensorPack ℝ outs) : Prop :=
  ArchitectureIsPack t model ∧ t.width ≤ w

def NumParamsLEPack (P : ℕ) (t : Arch ps ins outs)
    (model : Θ → TensorPack ℝ ins → TensorPack ℝ outs) : Prop :=
  ArchitectureIsPack t model ∧ Arch.numParams ps ≤ P

def HasResidualPack (t : Arch ps ins outs)
    (model : Θ → TensorPack ℝ ins → TensorPack ℝ outs) : Prop :=
  ArchitectureIsPack t model ∧ t.HasResidual

def UsesAttentionPack (t : Arch ps ins outs)
    (model : Θ → TensorPack ℝ ins → TensorPack ℝ outs) : Prop :=
  ArchitectureIsPack t model ∧ t.UsesAttention

def UsesRoPEPack (t : Arch ps ins outs)
    (model : Θ → TensorPack ℝ ins → TensorPack ℝ outs) : Prop :=
  ArchitectureIsPack t model ∧ t.UsesRoPE

def UsesCircularConvPack (t : Arch ps ins outs)
    (model : Θ → TensorPack ℝ ins → TensorPack ℝ outs) : Prop :=
  ArchitectureIsPack t model ∧ t.UsesCircularConv

def UsesMoEPack (t : Arch ps ins outs)
    (model : Θ → TensorPack ℝ ins → TensorPack ℝ outs) : Prop :=
  ArchitectureIsPack t model ∧ t.UsesMoE

def UsesMPNNPack (t : Arch ps ins outs)
    (model : Θ → TensorPack ℝ ins → TensorPack ℝ outs) : Prop :=
  ArchitectureIsPack t model ∧ t.UsesMPNN

def WeightTiedPack (t : Arch ps ins outs)
    (model : Θ → TensorPack ℝ ins → TensorPack ℝ outs) : Prop :=
  ArchitectureIsPack t model ∧ t.WeightTied

/-- The multi-wire architecture `t` has a live recurrence (nonempty state, `T > 0` steps). -/
def Recurrent (t : Arch ps ins outs)
    (model : Θ → TensorPack ℝ ins → TensorPack ℝ outs) : Prop :=
  ArchitectureIsPack t model ∧ t.IsRecurrent

end PackFeatures

/-! ### Computable White-Box Structural Checkers & Soundness -/

/-- Decidable white-box checker for `t.depth ≤ k`. -/
def checkDepthLE {ins outs : List Shape} (k : ℕ) (t : Arch ps ins outs) : Bool :=
  decide (t.depth ≤ k)

/-- Decidable white-box checker for `t.width ≤ w`. -/
def checkWidthLE {ins outs : List Shape} (w : ℕ) (t : Arch ps ins outs) : Bool :=
  decide (t.width ≤ w)

/-- Decidable white-box checker for `Arch.numParams ps ≤ P`. -/
def checkNumParamsLE {ins outs : List Shape} (P : ℕ) (_t : Arch ps ins outs) : Bool :=
  decide (Arch.numParams ps ≤ P)

theorem DepthLE.of_check {k : ℕ} {t : Arch ps [σ] [τ]}
    {model : Θ → Tensor ℝ σ → Tensor ℝ τ}
    (harch : ArchitectureIs t model) (hchk : checkDepthLE k t = true) :
    DepthLE k t model :=
  ⟨harch, of_decide_eq_true hchk⟩

theorem WidthLE.of_check {w : ℕ} {t : Arch ps [σ] [τ]}
    {model : Θ → Tensor ℝ σ → Tensor ℝ τ}
    (harch : ArchitectureIs t model) (hchk : checkWidthLE w t = true) :
    WidthLE w t model :=
  ⟨harch, of_decide_eq_true hchk⟩

theorem NumParamsLE.of_check {P : ℕ} {t : Arch ps [σ] [τ]}
    {model : Θ → Tensor ℝ σ → Tensor ℝ τ}
    (harch : ArchitectureIs t model) (hchk : checkNumParamsLE P t = true) :
    NumParamsLE P t model :=
  ⟨harch, of_decide_eq_true hchk⟩

theorem DepthLE.mono {k₁ k₂ : ℕ} {t : Arch ps [σ] [τ]}
    {model : Θ → Tensor ℝ σ → Tensor ℝ τ}
    (h : DepthLE k₁ t model) (hle : k₁ ≤ k₂) : DepthLE k₂ t model :=
  ⟨h.1, h.2.trans hle⟩

theorem WidthLE.mono {w₁ w₂ : ℕ} {t : Arch ps [σ] [τ]}
    {model : Θ → Tensor ℝ σ → Tensor ℝ τ}
    (h : WidthLE w₁ t model) (hle : w₁ ≤ w₂) : WidthLE w₂ t model :=
  ⟨h.1, h.2.trans hle⟩

theorem NumParamsLE.mono {P₁ P₂ : ℕ} {t : Arch ps [σ] [τ]}
    {model : Θ → Tensor ℝ σ → Tensor ℝ τ}
    (h : NumParamsLE P₁ t model) (hle : P₁ ≤ P₂) : NumParamsLE P₂ t model :=
  ⟨h.1, h.2.trans hle⟩

/-! ### Component Properties (Attention Heads, Causal Masking, Activations) -/

def HeadsLE (H : ℕ) (t : Arch ps [σ] [τ]) (model : Θ → Tensor ℝ σ → Tensor ℝ τ) : Prop :=
  ArchitectureIs t model ∧ t.HeadsLE H

def HeadsEq (H : ℕ) (t : Arch ps [σ] [τ]) (model : Θ → Tensor ℝ σ → Tensor ℝ τ) : Prop :=
  ArchitectureIs t model ∧ t.HeadsEq H

def SingleHead (t : Arch ps [σ] [τ]) (model : Θ → Tensor ℝ σ → Tensor ℝ τ) : Prop :=
  HeadsEq 1 t model

def CausalAttention (t : Arch ps [σ] [τ]) (model : Θ → Tensor ℝ σ → Tensor ℝ τ) : Prop :=
  ArchitectureIs t model ∧ t.CausalAttention

def UsesActivation (k : Activation.Kind) (t : Arch ps [σ] [τ])
    (model : Θ → Tensor ℝ σ → Tensor ℝ τ) : Prop :=
  ArchitectureIs t model ∧ t.UsesActivation k

def ActivationsAre (k : Activation.Kind) (t : Arch ps [σ] [τ])
    (model : Θ → Tensor ℝ σ → Tensor ℝ τ) : Prop :=
  ArchitectureIs t model ∧ t.ActivationsAre k

def ActivationsIn (ks : List Activation.Kind) (t : Arch ps [σ] [τ])
    (model : Θ → Tensor ℝ σ → Tensor ℝ τ) : Prop :=
  ArchitectureIs t model ∧ t.ActivationsIn ks

theorem HeadsEq.headsLE {H : ℕ} {t : Arch ps [σ] [τ]} {model : Θ → Tensor ℝ σ → Tensor ℝ τ}
    (h : HeadsEq H t model) : HeadsLE H t model :=
  ⟨h.1, h.2.headsLE⟩

theorem HeadsEq.usesAttention {H : ℕ} {t : Arch ps [σ] [τ]}
    {model : Θ → Tensor ℝ σ → Tensor ℝ τ} (h : HeadsEq H t model) : UsesAttention t model :=
  ⟨h.1, h.2.usesAttention⟩

theorem SingleHead.headsEq {t : Arch ps [σ] [τ]} {model : Θ → Tensor ℝ σ → Tensor ℝ τ}
    (h : SingleHead t model) : HeadsEq 1 t model := h

theorem CausalAttention.usesAttention {t : Arch ps [σ] [τ]}
    {model : Θ → Tensor ℝ σ → Tensor ℝ τ} (h : CausalAttention t model) :
    UsesAttention t model :=
  ⟨h.1, h.2.usesAttention⟩

theorem ActivationsAre.usesActivation {k : Activation.Kind} {t : Arch ps [σ] [τ]}
    {model : Θ → Tensor ℝ σ → Tensor ℝ τ} (h : ActivationsAre k t model) :
    UsesActivation k t model :=
  ⟨h.1, h.2.usesActivation⟩

theorem ActivationsAre.activationsIn {k : Activation.Kind} {t : Arch ps [σ] [τ]}
    {model : Θ → Tensor ℝ σ → Tensor ℝ τ} (h : ActivationsAre k t model) :
    ActivationsIn [k] t model :=
  ⟨h.1, h.2.activationsIn⟩

section ComponentsPack

variable {ins outs : List Shape}

def HeadsLEPack (H : ℕ) (t : Arch ps ins outs)
    (model : Θ → TensorPack ℝ ins → TensorPack ℝ outs) : Prop :=
  ArchitectureIsPack t model ∧ t.HeadsLE H

def HeadsEqPack (H : ℕ) (t : Arch ps ins outs)
    (model : Θ → TensorPack ℝ ins → TensorPack ℝ outs) : Prop :=
  ArchitectureIsPack t model ∧ t.HeadsEq H

def SingleHeadPack (t : Arch ps ins outs)
    (model : Θ → TensorPack ℝ ins → TensorPack ℝ outs) : Prop :=
  HeadsEqPack 1 t model

def CausalAttentionPack (t : Arch ps ins outs)
    (model : Θ → TensorPack ℝ ins → TensorPack ℝ outs) : Prop :=
  ArchitectureIsPack t model ∧ t.CausalAttention

def UsesActivationPack (k : Activation.Kind) (t : Arch ps ins outs)
    (model : Θ → TensorPack ℝ ins → TensorPack ℝ outs) : Prop :=
  ArchitectureIsPack t model ∧ t.UsesActivation k

def ActivationsArePack (k : Activation.Kind) (t : Arch ps ins outs)
    (model : Θ → TensorPack ℝ ins → TensorPack ℝ outs) : Prop :=
  ArchitectureIsPack t model ∧ t.ActivationsAre k

def ActivationsInPack (ks : List Activation.Kind) (t : Arch ps ins outs)
    (model : Θ → TensorPack ℝ ins → TensorPack ℝ outs) : Prop :=
  ArchitectureIsPack t model ∧ t.ActivationsIn ks

variable {t : Arch ps ins outs} {model : Θ → TensorPack ℝ ins → TensorPack ℝ outs}

theorem HeadsEqPack.headsLEPack {H : ℕ} (h : HeadsEqPack H t model) : HeadsLEPack H t model :=
  ⟨h.1, h.2.headsLE⟩

theorem HeadsEqPack.usesAttentionPack {H : ℕ} (h : HeadsEqPack H t model) :
    UsesAttentionPack t model :=
  ⟨h.1, h.2.usesAttention⟩

theorem SingleHeadPack.headsEqPack (h : SingleHeadPack t model) : HeadsEqPack 1 t model := h

theorem CausalAttentionPack.usesAttentionPack (h : CausalAttentionPack t model) :
    UsesAttentionPack t model :=
  ⟨h.1, h.2.usesAttention⟩

theorem ActivationsArePack.usesActivationPack {k : Activation.Kind}
    (h : ActivationsArePack k t model) : UsesActivationPack k t model :=
  ⟨h.1, h.2.usesActivation⟩

theorem ActivationsArePack.activationsInPack {k : Activation.Kind}
    (h : ActivationsArePack k t model) : ActivationsInPack [k] t model :=
  ⟨h.1, h.2.activationsIn⟩

end ComponentsPack

/-! ### Named Architecture Families of the Neural Zoo -/

/-- Two-layer ReLU MLP (`Zoo.mlp`). -/
def GrammarMLP (d m o : ℕ) (model : Θ → Tensor ℝ [d] → Tensor ℝ [o]) : Prop :=
  ArchitectureExactly (Zoo.mlp d m o) model

/-- Residual MLP block `x ↦ x + MLP(x)` (`Zoo.residualMlp`). -/
def ResidualMLP (d m : ℕ) (model : Θ → Tensor ℝ [d] → Tensor ℝ [d]) : Prop :=
  ArchitectureExactly (Zoo.residualMlp d m) model

/-- Arbitrary-depth MLP with hidden widths `hs` and activation `k` (`Zoo.deepMlp`). -/
def DeepMLP (k : Activation.Kind) (d : ℕ) (hs : List ℕ) (o : ℕ)
    (model : Θ → Tensor ℝ [d] → Tensor ℝ [o]) : Prop :=
  ArchitectureExactly (Zoo.deepMlp k d hs o) model

/-- Gated feed-forward block `x ↦ W₂ (k(W₁ x + b₁) ⊙ (V x + c)) + b₂` (`Zoo.gatedMlp`). -/
def GatedMLP (k : Activation.Kind) (d h o : ℕ) (model : Θ → Tensor ℝ [d] → Tensor ℝ [o]) :
    Prop :=
  ArchitectureExactly (Zoo.gatedMlp k d h o) model

/-- SwiGLU feed-forward block (`Zoo.swiglu`). -/
def SwiGLU (d h o : ℕ) (model : Θ → Tensor ℝ [d] → Tensor ℝ [o]) : Prop :=
  ArchitectureExactly (Zoo.swiglu d h o) model

/-- GLU feed-forward block (`Zoo.glu`). -/
def GLU (d h o : ℕ) (model : Θ → Tensor ℝ [d] → Tensor ℝ [o]) : Prop :=
  ArchitectureExactly (Zoo.glu d h o) model

/-- One-hidden-layer autoencoder with activation `k` (`Zoo.autoencoder`). -/
def Autoencoder (d h : ℕ) (k : Activation.Kind) (model : Θ → Tensor ℝ [d] → Tensor ℝ [d]) :
    Prop :=
  ArchitectureExactly (Zoo.autoencoder d h k) model

/-- TorchLean's two-block convolutional network (`Zoo.cnn`). -/
def CNN {d : ℕ} (config : Models.TwoBlockCnn.Config d) (inC : ℕ) (spatial : Tensor Nat [d])
    (hCfg : config.WF)
    (model : Θ → Tensor ℝ (Shape.ofList (inC :: Tensor.to spatial (List Nat))) →
      Tensor ℝ [config.outputSize]) : Prop :=
  ArchitectureExactly (Zoo.cnn config inC spatial hCfg) model

/-- Stack of `L` post-norm Transformer encoder layers (`Zoo.encoder`). -/
def TransformerEncoder (L n H d f : ℕ) (h₁ : n > 0) (h₂ : d > 0)
    (mask : Option (Tensor Bool [n, n])) (ε : ScalarConst)
    (model : Θ → Tensor ℝ [n, d] → Tensor ℝ [n, d]) : Prop :=
  ArchitectureExactly (Zoo.encoder L n H d f h₁ h₂ mask ε) model

/-- Self-attention preceded by rotary positional embeddings (`Zoo.ropeSelfAttention`). -/
def RoPESelfAttention (n : ℕ) (hn : n ≠ 0) (H d hd : ℕ)
    (mask : Option (Tensor Bool [n, n])) (startPos : ℕ := 0)
    (model : Θ → Tensor ℝ [n, d] → Tensor ℝ [n, d]) : Prop :=
  ArchitectureExactly (Zoo.ropeSelfAttention n hn H d hd mask startPos) model

/-- Circular 1D convolution block with activation `k` (`Zoo.circularConvBlock`). -/
def CircularConvBlock (k : Activation.Kind) (inC outC len kernelSize : ℕ) (hlen : 0 < len)
    (model : Θ → Tensor ℝ [inC, len] → Tensor ℝ [outC, len]) : Prop :=
  ArchitectureExactly (Zoo.circularConvBlock k inC outC len kernelSize hlen) model

/-- Residual sparse top-`kActive` Mixture-of-Experts block (`Zoo.residualTopKMoE`). -/
def ResidualTopKMoE (E kActive d dHidden : ℕ) (model : Θ → Tensor ℝ [d] → Tensor ℝ [d]) : Prop :=
  ArchitectureExactly (Zoo.residualTopKMoE E kActive d dHidden) model

/-- Two-layer graph convolutional network with mean readout (`Zoo.gcn2`). -/
def GCN (n i hd o : ℕ) (hn : n > 0) (model : Θ → Tensor ℝ [n, i] → Tensor ℝ [o]) : Prop :=
  ArchitectureExactly (Zoo.gcn2 n i hd o hn) model

/-- Two-layer message-passing GNN with mean readout (`Zoo.mpnn2`). -/
def MPNN2 (n i hd o : ℕ) (hn : n > 0) (model : Θ → Tensor ℝ [n, i] → Tensor ℝ [o]) : Prop :=
  ArchitectureExactly (Zoo.mpnn2 n i hd o hn) model

/-- Elman RNN unrolled over `T` steps (`Zoo.rnn`). -/
def RNN (T d h : ℕ) (model : Θ → TensorPack ℝ [[h], [T, d]] → TensorPack ℝ [[T, h]]) : Prop :=
  ArchitectureExactlyPack (Zoo.rnn T d h) model

/-- GRU unrolled over `T` steps (`Zoo.gru`). -/
def GRU (T d h : ℕ) (model : Θ → TensorPack ℝ [[h], [T, d]] → TensorPack ℝ [[T, h]]) : Prop :=
  ArchitectureExactlyPack (Zoo.gru T d h) model

/-- LSTM unrolled over `T` steps (`Zoo.lstm`). -/
def LSTM (T d h : ℕ)
    (model : Θ → TensorPack ℝ [[h], [h], [T, d]] → TensorPack ℝ [[h], [h], [T, h]]) : Prop :=
  ArchitectureExactlyPack (Zoo.lstm T d h) model

/-- Diagonal S4 state-space layer over `T` steps (`Zoo.s4`). -/
def S4 (T i s o : ℕ) (model : Θ → TensorPack ℝ [[s], [T, i]] → TensorPack ℝ [[s], [T, o]]) :
    Prop :=
  ArchitectureExactlyPack (Zoo.s4 T i s o) model

/-- TorchLean gated Mamba block over `T` steps (`Zoo.mamba`). -/
def Mamba (T i s o : ℕ) (model : Θ → TensorPack ℝ [[s], [T, i]] → TensorPack ℝ [[s], [T, o]]) :
    Prop :=
  ArchitectureExactlyPack (Zoo.mamba T i s o) model

/-- `L`-layer encoder–decoder Transformer (`Zoo.transformer`). -/
def TransformerEncoderDecoder (L n H d f : ℕ) (h₁ : n > 0) (h₂ : d > 0)
    (targetMask memoryMask : Option (Tensor Bool [n, n])) (ε : ScalarConst)
    (model : Θ → TensorPack ℝ [[n, d], [n, d]] → TensorPack ℝ [[n, d]]) : Prop :=
  ArchitectureExactlyPack (Zoo.transformer L n H d f h₁ h₂ targetMask memoryMask ε) model

/-- RNN encoder–decoder (`Zoo.seq2seq`). -/
def Seq2Seq (srcLen tgtLen srcV tgtV d h : ℕ) (hTgt : tgtLen ≠ 0) (attnHeads : Option ℕ)
    (model : Θ → TensorPack ℝ [[srcLen, srcV], [tgtLen, tgtV]] → TensorPack ℝ [[tgtLen, tgtV]]) :
    Prop :=
  ArchitectureExactlyPack (Zoo.seq2seq srcLen tgtLen srcV tgtV d h hTgt attnHeads) model

/-- Two-layer MLP variational autoencoder (`Zoo.mlpVae`). -/
def MlpVAE (d m z : ℕ) (model : Θ → TensorPack ℝ [[d], [z]] → TensorPack ℝ [[d]]) : Prop :=
  ArchitectureExactlyPack (Zoo.mlpVae d m z) model

/-- Selective Mamba block over `T` steps (`Zoo.selectiveMamba`). -/
def SelectiveMamba (T i d s o w : ℕ)
    (model : Θ → TensorPack ℝ [[d, s], [T, i]] → TensorPack ℝ [[d, s], [T, o]]) : Prop :=
  ArchitectureExactlyPack (Zoo.selectiveMamba T i d s o w) model

/-! ### Zoo Soundness & Structural Implication Theorems -/

/-- Read a `Torch.MLP` from the grammar MLP's parameter pack. -/
def mlpOfPack {d m o : ℕ} : TensorPack ℝ (NN.GraphSpec.Models.mlpParams d m o) → Torch.MLP d m o
  | .cons w₁ (.cons b₁ (.cons w₂ (.cons b₂ .nil))) => ⟨⟨w₁, b₁⟩, ⟨w₂, b₂⟩⟩

theorem torchMlpParams_mlpOfPack {d m o : ℕ}
    (p : TensorPack ℝ (NN.GraphSpec.Models.mlpParams d m o)) :
    Zoo.torchMlpParams (mlpOfPack p) = p := by
  match p with
  | .cons w₁ (.cons b₁ (.cons w₂ (.cons b₂ .nil))) => rfl

/-- `TorchMLP` is equivalent to `ArchitectureIs (Zoo.mlp d m o)`. -/
theorem torchMLP_iff_architectureIs_mlp {d m o : ℕ} (model : Θ → Tensor ℝ [d] → Tensor ℝ [o]) :
    TorchMLP (m := m) model ↔ ArchitectureIs (Zoo.mlp d m o) model := by
  constructor
  · rintro ⟨decode, hd⟩
    refine ⟨fun θ => Zoo.torchMlpParams (decode θ), fun θ => ?_⟩
    funext x
    rw [hd θ]
    exact (Zoo.mlp_torch_eq (decode θ) x).symm
  · rintro ⟨decode, hd⟩
    refine ⟨fun θ => mlpOfPack (decode θ), fun θ => ?_⟩
    funext x
    rw [hd θ, ← Zoo.mlp_torch_eq, torchMlpParams_mlpOfPack]

theorem GrammarMLP.torchMLP {d m o : ℕ} {model : Θ → Tensor ℝ [d] → Tensor ℝ [o]}
    (h : GrammarMLP d m o model) : TorchMLP (m := m) model :=
  (torchMLP_iff_architectureIs_mlp model).2 h.architectureIs

theorem GrammarMLP.inputLipschitz {d m o : ℕ} {model : Θ → Tensor ℝ [d] → Tensor ℝ [o]}
    (h : GrammarMLP d m o model) : InputLipschitz model :=
  h.torchMLP.inputLipschitz

theorem GrammarMLP.piecewiseAffine {d m o : ℕ} {model : Θ → Tensor ℝ [d] → Tensor ℝ [o]}
    (h : GrammarMLP d m o model) : PiecewiseAffine model := by
  obtain ⟨decode, _, hd⟩ := h
  intro θ
  rw [hd θ]
  exact ⟨Properties.mlp_continuous (decode θ), Properties.mlp_isPiecewiseAffine (decode θ)⟩

theorem ResidualMLP.piecewiseAffine {d m : ℕ} {model : Θ → Tensor ℝ [d] → Tensor ℝ [d]}
    (h : ResidualMLP d m model) : PiecewiseAffine model := by
  obtain ⟨decode, _, hd⟩ := h
  intro θ
  rw [hd θ]
  exact ⟨Properties.residualMlp_continuous (decode θ),
    Properties.residualMlp_isPiecewiseAffine (decode θ)⟩

theorem ResidualMLP.hasResidual {d m : ℕ} {model : Θ → Tensor ℝ [d] → Tensor ℝ [d]}
    (h : ResidualMLP d m model) : HasResidual (Zoo.residualMlp d m) model :=
  ⟨h.architectureIs, Zoo.residualMlp_hasResidual d m⟩

theorem usesAttention_encoderLayer {n H d f : ℕ} (h₁ : n > 0) (h₂ : d > 0)
    (mask : Option (Tensor Bool [n, n])) (ε : ScalarConst)
    {model : Θ → Tensor ℝ [n, d] → Tensor ℝ [n, d]}
    (h : ArchitectureIs (Zoo.encoderLayer n H d f h₁ h₂ mask ε) model) :
    UsesAttention (Zoo.encoderLayer n H d f h₁ h₂ mask ε) model :=
  ⟨h, Zoo.encoderLayer_usesAttention n H d f h₁ h₂ mask ε⟩

theorem GrammarMLP.not_usesAttention {d m o : ℕ} {model : Θ → Tensor ℝ [d] → Tensor ℝ [o]} :
    ¬ UsesAttention (Zoo.mlp d m o) model :=
  fun h => Zoo.mlp_not_usesAttention d m o h.2

theorem GrammarMLP.depthLE {d m o : ℕ} {model : Θ → Tensor ℝ [d] → Tensor ℝ [o]}
    (h : GrammarMLP d m o model) : DepthLE 2 (Zoo.mlp d m o) model :=
  ⟨h.architectureIs, (Zoo.mlp_depth d m o).le⟩

theorem GrammarMLP.widthLE {d m o : ℕ} {model : Θ → Tensor ℝ [d] → Tensor ℝ [o]}
    (h : GrammarMLP d m o model) : WidthLE (max d (max m o)) (Zoo.mlp d m o) model :=
  ⟨h.architectureIs, (Zoo.mlp_width d m o).le⟩

theorem GrammarMLP.deepMLP {d m o : ℕ} {model : Θ → Tensor ℝ [d] → Tensor ℝ [o]}
    (h : GrammarMLP d m o model) : DeepMLP .relu d [m] o model := by
  rw [DeepMLP, Zoo.deepMlp_relu_single]
  exact h

theorem GrammarMLP.activationsAre {d m o : ℕ} {model : Θ → Tensor ℝ [d] → Tensor ℝ [o]}
    (h : GrammarMLP d m o model) : ActivationsAre .relu (Zoo.mlp d m o) model :=
  ⟨h.architectureIs, Zoo.mlp_activationsAre_relu d m o⟩

theorem DeepMLP.activationsAre {k : Activation.Kind} {d o : ℕ} {hs : List ℕ}
    {model : Θ → Tensor ℝ [d] → Tensor ℝ [o]} (hne : hs ≠ []) (h : DeepMLP k d hs o model) :
    ActivationsAre k (Zoo.deepMlp k d hs o) model :=
  ⟨h.architectureIs, Zoo.deepMlp_activationsAre k d hne o⟩

theorem GatedMLP.activationsAre {k : Activation.Kind} {d h o : ℕ}
    {model : Θ → Tensor ℝ [d] → Tensor ℝ [o]} (hg : GatedMLP k d h o model) :
    ActivationsAre k (Zoo.gatedMlp k d h o) model :=
  ⟨hg.architectureIs, Zoo.gatedMlp_activationsAre k d h o⟩

theorem SwiGLU.activationsAre {d h o : ℕ} {model : Θ → Tensor ℝ [d] → Tensor ℝ [o]}
    (hg : SwiGLU d h o model) : ActivationsAre .silu (Zoo.swiglu d h o) model :=
  ⟨hg.architectureIs, Zoo.swiglu_activationsAre_silu d h o⟩

theorem GLU.activationsAre {d h o : ℕ} {model : Θ → Tensor ℝ [d] → Tensor ℝ [o]}
    (hg : GLU d h o model) : ActivationsAre .sigmoid (Zoo.glu d h o) model :=
  ⟨hg.architectureIs, Zoo.glu_activationsAre_sigmoid d h o⟩

theorem RoPESelfAttention.usesRoPE {n : ℕ} {hn : n ≠ 0} {H d hd : ℕ}
    {mask : Option (Tensor Bool [n, n])} {startPos : ℕ}
    {model : Θ → Tensor ℝ [n, d] → Tensor ℝ [n, d]}
    (h : RoPESelfAttention n hn H d hd mask startPos model) :
    UsesRoPE (Zoo.ropeSelfAttention n hn H d hd mask startPos) model :=
  ⟨h.architectureIs, (Zoo.ropeSelfAttention_usesRoPE_and_attention n hn H d hd mask startPos).1⟩

theorem RoPESelfAttention.usesAttention {n : ℕ} {hn : n ≠ 0} {H d hd : ℕ}
    {mask : Option (Tensor Bool [n, n])} {startPos : ℕ}
    {model : Θ → Tensor ℝ [n, d] → Tensor ℝ [n, d]}
    (h : RoPESelfAttention n hn H d hd mask startPos model) :
    UsesAttention (Zoo.ropeSelfAttention n hn H d hd mask startPos) model :=
  ⟨h.architectureIs, (Zoo.ropeSelfAttention_usesRoPE_and_attention n hn H d hd mask startPos).2⟩

theorem ResidualTopKMoE.hasResidual {E kActive d dHidden : ℕ}
    {model : Θ → Tensor ℝ [d] → Tensor ℝ [d]}
    (h : ResidualTopKMoE E kActive d dHidden model) :
    HasResidual (Zoo.residualTopKMoE E kActive d dHidden) model :=
  ⟨h.architectureIs, (Zoo.residualTopKMoE_hasResidual_and_usesMoE E kActive d dHidden).1⟩

theorem ResidualTopKMoE.usesMoE {E kActive d dHidden : ℕ}
    {model : Θ → Tensor ℝ [d] → Tensor ℝ [d]}
    (h : ResidualTopKMoE E kActive d dHidden model) :
    UsesMoE (Zoo.residualTopKMoE E kActive d dHidden) model :=
  ⟨h.architectureIs, (Zoo.residualTopKMoE_hasResidual_and_usesMoE E kActive d dHidden).2⟩

theorem TransformerEncoder.headsEq {L n H d f : ℕ} {h₁ : n > 0} {h₂ : d > 0}
    {mask : Option (Tensor Bool [n, n])} {ε : ScalarConst}
    {model : Θ → Tensor ℝ [n, d] → Tensor ℝ [n, d]} (hL : 0 < L)
    (h : TransformerEncoder L n H d f h₁ h₂ mask ε model) :
    HeadsEq H (Zoo.encoder L n H d f h₁ h₂ mask ε) model :=
  ⟨h.architectureIs, Zoo.encoder_headsEq h₁ h₂ ε hL mask⟩

theorem TransformerEncoder.activationsAre {L n H d f : ℕ} {h₁ : n > 0} {h₂ : d > 0}
    {mask : Option (Tensor Bool [n, n])} {ε : ScalarConst}
    {model : Θ → Tensor ℝ [n, d] → Tensor ℝ [n, d]} (hL : 0 < L)
    (h : TransformerEncoder L n H d f h₁ h₂ mask ε model) :
    ActivationsAre .relu (Zoo.encoder L n H d f h₁ h₂ mask ε) model :=
  ⟨h.architectureIs, Zoo.encoder_activationsAre_relu h₁ h₂ ε hL mask⟩

theorem TransformerEncoder.causalAttention {L n H d f : ℕ} {h₁ : n > 0} {h₂ : d > 0}
    {ε : ScalarConst} {model : Θ → Tensor ℝ [n, d] → Tensor ℝ [n, d]} (hL : 0 < L)
    (h : TransformerEncoder L n H d f h₁ h₂ (some (causalMask n)) ε model) :
    CausalAttention (Zoo.encoder L n H d f h₁ h₂ (some (causalMask n)) ε) model :=
  ⟨h.architectureIs, Zoo.encoder_causalAttention h₁ h₂ ε hL⟩

theorem TransformerEncoderDecoder.headsEqPack {L n H d f : ℕ} {h₁ : n > 0} {h₂ : d > 0}
    {tm mm : Option (Tensor Bool [n, n])} {ε : ScalarConst}
    {model : Θ → TensorPack ℝ [[n, d], [n, d]] → TensorPack ℝ [[n, d]]} (hL : 0 < L)
    (h : TransformerEncoderDecoder L n H d f h₁ h₂ tm mm ε model) :
    HeadsEqPack H (Zoo.transformer L n H d f h₁ h₂ tm mm ε) model :=
  ⟨h.architectureIsPack, Zoo.transformer_headsEq h₁ h₂ ε hL tm mm⟩

theorem RNN.recurrent {T d h : ℕ} (hT : 0 < T) (hh : 0 < h)
    {model : Θ → TensorPack ℝ [[h], [T, d]] → TensorPack ℝ [[T, h]]} (hm : RNN T d h model) :
    Recurrent (Zoo.rnn T d h) model :=
  ⟨hm.architectureIsPack, Zoo.rnn_isRecurrent hT hh⟩

theorem RNN.activationsArePack {T d h : ℕ}
    {model : Θ → TensorPack ℝ [[h], [T, d]] → TensorPack ℝ [[T, h]]} (hT : 0 < T)
    (hr : RNN T d h model) : ActivationsArePack .tanh (Zoo.rnn T d h) model :=
  ⟨hr.architectureIsPack, Zoo.rnn_activationsAre_tanh hT d h⟩

theorem GRU.activationsInPack {T d h : ℕ}
    {model : Θ → TensorPack ℝ [[h], [T, d]] → TensorPack ℝ [[T, h]]} (hg : GRU T d h model) :
    ActivationsInPack [.sigmoid, .tanh] (Zoo.gru T d h) model :=
  ⟨hg.architectureIsPack, Zoo.gru_activationsIn T d h⟩

theorem LSTM.activationsInPack {T d h : ℕ}
    {model : Θ → TensorPack ℝ [[h], [h], [T, d]] → TensorPack ℝ [[h], [h], [T, h]]}
    (hl : LSTM T d h model) : ActivationsInPack [.sigmoid, .tanh] (Zoo.lstm T d h) model :=
  ⟨hl.architectureIsPack, Zoo.lstm_activationsIn T d h⟩

/-- Structural ReLU piece-count bound lifted onto `ArchitectureIs` for 1D-to-1D ReLU architectures
(`Properties.reluArch_hasBreakpoints_card_le`). -/
theorem ArchitectureIs.relu_breakpoints_card_le {W L : ℕ} (hW : 1 ≤ W)
    {t : Arch ps [[1]] [[1]]} {model : Θ → Tensor ℝ [1] → Tensor ℝ [1]}
    (harch : ArchitectureIs t model) (hrelu : Properties.IsReLUArch W t)
    (hL : Properties.reluStageCount t ≤ L) (θ : Θ) :
    ∃ S : Finset ℝ, S.card + 1 ≤ (2 * W) ^ L ∧
      Properties.HasBreakpoints
        (fun r => Tensor.getScalar (model θ (Torch.vector fun _ : Fin 1 => r)) 0) S := by
  obtain ⟨decode, hd⟩ := harch
  obtain ⟨S, hcard, hbp⟩ := Properties.reluArch_hasBreakpoints_card_le hW t hrelu hL (decode θ)
  refine ⟨S, hcard, ?_⟩
  have heq : (fun r => Tensor.getScalar (model θ (Torch.vector fun _ : Fin 1 => r)) 0) =
      Properties.evalArch1D t (decode θ) := by
    funext r
    rw [hd θ]
    rfl
  rw [heq]
  exact hbp

end Grammar

/-! ## Decoding: From Logits to Sampled Output Distributions -/

section Decoding

open MeasureTheory ProbabilityTheory

variable {V : Type*} [MeasurableSpace V]

/-- Token law drawn from `softmax (ℓ / T)` via Mathlib `Measure.tilted`. -/
noncomputable def softmaxLaw (T : ℝ) (ℓ : V → ℝ) : Measure V :=
  Measure.count.tilted fun v => ℓ v / T

/-- Every token outside `s` has a logit at most that of every token in `s`. -/
def IsTopSet (ℓ : V → ℝ) (s : Set V) : Prop :=
  ∀ v ∈ s, ∀ w ∉ s, ℓ w ≤ ℓ v

/-- The model's output law is decoder `dec` applied to its logits. -/
def DecodedBy (dec : (V → ℝ) → Measure V) (logits : Θ → X → V → ℝ)
    (model : Θ → X → Measure V) : Prop :=
  ∀ θ x, model θ x = dec (logits θ x)

/-- Temperature sampling: `dec ℓ = softmax (ℓ / T)`. -/
def Temperature (T : ℝ) (dec : (V → ℝ) → Measure V) : Prop :=
  ∀ ℓ, dec ℓ = softmaxLaw T ℓ

/-- Greedy decoding: emit a Dirac mass at a maximizer of the logits. -/
def Greedy (dec : (V → ℝ) → Measure V) : Prop :=
  ∀ ℓ, ∃ v, (∀ w, ℓ w ≤ ℓ v) ∧ dec ℓ = Measure.dirac v

/-- Top-`k` sampling: `softmax (ℓ / T)` conditioned on a top-`k` set of tokens. -/
def TopK [Fintype V] (k : ℕ) (T : ℝ) (dec : (V → ℝ) → Measure V) : Prop :=
  ∀ ℓ, ∃ s : Finset V, s.card = min k (Fintype.card V) ∧ IsTopSet ℓ s ∧
    dec ℓ = (softmaxLaw T ℓ)[|(s : Set V)]

/-- Nucleus (top-`p`) sampling: `softmax (ℓ / T)` conditioned on a smallest top set of mass `≥ p`. -/
def TopP [Fintype V] (p : ℝ≥0∞) (T : ℝ) (dec : (V → ℝ) → Measure V) : Prop :=
  ∀ ℓ, ∃ s : Finset V, IsTopSet ℓ s ∧ p ≤ softmaxLaw T ℓ s ∧
    (∀ s' : Finset V, IsTopSet ℓ s' → p ≤ softmaxLaw T ℓ s' → s.card ≤ s'.card) ∧
    dec ℓ = (softmaxLaw T ℓ)[|(s : Set V)]

/-- Min-`p` sampling: tokens of probability at least `p` times the maximum token probability. -/
def MinP (p : ℝ≥0∞) (T : ℝ) (dec : (V → ℝ) → Measure V) : Prop :=
  ∀ ℓ, dec ℓ =
    (softmaxLaw T ℓ)[|{v | ∀ w, p * softmaxLaw T ℓ {w} ≤ softmaxLaw T ℓ {v}}]

/-- `ε`-sampling: tokens of probability at least `ε`. -/
def EpsilonSampling (ε : ℝ≥0∞) (T : ℝ) (dec : (V → ℝ) → Measure V) : Prop :=
  ∀ ℓ, dec ℓ = (softmaxLaw T ℓ)[|{v | ε ≤ softmaxLaw T ℓ {v}}]

/-- Autoregressive token rollout of length `L`. -/
noncomputable def rollout (next : (k : ℕ) → (Fin k → V) → Measure V) :
    (L : ℕ) → Measure (Fin L → V)
  | 0 => Measure.dirac (fun i => i.elim0)
  | L + 1 => (rollout next L).bind fun pre => (next L pre).map (Fin.snoc (α := fun _ => V) pre)

/-- Autoregressive generation of `L` tokens using decoder `dec`. -/
def Autoregressive (dec : (V → ℝ) → Measure V) (L : ℕ)
    (logits : Θ → X → (k : ℕ) → (Fin k → V) → V → ℝ)
    (model : Θ → X → Measure (Fin L → V)) : Prop :=
  ∀ θ x, model θ x = rollout (fun k pre => dec (logits θ x k pre)) L

/-- `s` holds `min B |c|` highest-scoring elements of `c`. -/
def IsBest {α : Type*} (B : ℕ) (score : α → ℝ) (c s : Finset α) : Prop :=
  s ⊆ c ∧ s.card = min B c.card ∧ ∀ a ∈ s, ∀ b ∈ c, b ∉ s → score b ≤ score a

/-- All one-token extensions of prefixes in `s`. -/
def extendAll [Fintype V] [DecidableEq V] (s : Finset (List V)) : Finset (List V) :=
  s.biUnion fun y => Finset.univ.image fun v => y ++ [v]

/-- `y` is a top sequence produced by a width-`B`, length-`L` beam search run. -/
def BeamOutput [Fintype V] [DecidableEq V] (B L : ℕ) (score : List V → ℝ) (y : List V) : Prop :=
  ∃ beams : ℕ → Finset (List V), beams 0 = {[]} ∧
    (∀ t < L, IsBest B score (extendAll (beams t)) (beams (t + 1))) ∧
    y ∈ beams L ∧ ∀ y' ∈ beams L, score y' ≤ score y

/-- Width-`B`, length-`L` beam-search sequence decoder. -/
def BeamSearch [Fintype V] [DecidableEq V] (B L : ℕ) (dec : (List V → ℝ) → List V) : Prop :=
  ∀ score, BeamOutput B L score (dec score)

section DecodingFacts

variable [MeasurableSingletonClass V] [Fintype V] [Nonempty V]

theorem isProbabilityMeasure_softmaxLaw (T : ℝ) (ℓ : V → ℝ) :
    IsProbabilityMeasure (softmaxLaw T ℓ) :=
  isProbabilityMeasure_tilted Integrable.of_finite

theorem softmaxLaw_singleton_ne_zero (T : ℝ) (ℓ : V → ℝ) (v : V) : softmaxLaw T ℓ {v} ≠ 0 := by
  have hZ : 0 < ∫ x, Real.exp (ℓ x / T) ∂(Measure.count : Measure V) :=
    integral_exp_pos Integrable.of_finite
  rw [softmaxLaw, tilted_apply' _ _ (measurableSet_singleton v), lintegral_singleton,
    Measure.count_singleton, mul_one]
  exact (ENNReal.ofReal_pos.2 (div_pos (Real.exp_pos _) hZ)).ne'

theorem softmaxLaw_cond_singleton (T : ℝ) (ℓ : V → ℝ) (v : V) :
    (softmaxLaw T ℓ)[|{v}] = Measure.dirac v := by
  have := isProbabilityMeasure_softmaxLaw T ℓ
  rw [ProbabilityTheory.cond, Measure.restrict_singleton, smul_smul,
    ENNReal.inv_mul_cancel (softmaxLaw_singleton_ne_zero T ℓ v) (measure_ne_top _ _), one_smul]

variable {T : ℝ} {dec : (V → ℝ) → Measure V}

theorem Temperature.topK (h : Temperature T dec) : TopK (Fintype.card V) T dec := fun ℓ => by
  have := isProbabilityMeasure_softmaxLaw T ℓ
  refine ⟨Finset.univ, by simp, fun v _ w hw => absurd (Finset.mem_coe.2 (Finset.mem_univ w)) hw,
    ?_⟩
  rw [h ℓ, Finset.coe_univ, cond_univ]

theorem Temperature.minP (h : Temperature T dec) : MinP 0 T dec := fun ℓ => by
  have := isProbabilityMeasure_softmaxLaw T ℓ
  rw [h ℓ, show {v | ∀ w, (0 : ℝ≥0∞) * softmaxLaw T ℓ {w} ≤ softmaxLaw T ℓ {v}} = Set.univ by
    ext; simp, cond_univ]

theorem Temperature.epsilonSampling (h : Temperature T dec) : EpsilonSampling 0 T dec := fun ℓ => by
  have := isProbabilityMeasure_softmaxLaw T ℓ
  rw [h ℓ, show {v | (0 : ℝ≥0∞) ≤ softmaxLaw T ℓ {v}} = Set.univ by ext; simp, cond_univ]

theorem Greedy.topK (h : Greedy dec) (T : ℝ) : TopK 1 T dec := fun ℓ => by
  obtain ⟨v, hv, hd⟩ := h ℓ
  refine ⟨{v}, by simp [Nat.one_le_iff_ne_zero, Fintype.card_ne_zero], fun a ha w _ => ?_, ?_⟩
  · simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha
    exact ha ▸ hv w
  · rw [hd, Finset.coe_singleton, softmaxLaw_cond_singleton]

end DecodingFacts

end Decoding

/-! ## Lattice Region Inclusion Helpers -/

section LatticeBridges

open Assumptions.Lattice

variable {Y U T D : Type*} [Zero T]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]

theorem region_architectureExactly_subset_architectureIs {ps : List Shape} {σ τ : Shape}
    [MeasurableSpace (Tensor ℝ σ)] (t : Arch ps [σ] [τ]) :
    (Region.ofModel (ArchitectureExactly t) :
        Region (Tensor ℝ σ) Y (Tensor ℝ τ) Θ U T D) ⊆
      Region.ofModel (ArchitectureIs t) :=
  fun _ hs => hs.architectureIs

theorem region_finiteClass_subset_countableClass :
    (Region.ofModel (FiniteClass : (Θ → X → O) → Prop) : Region X Y O Θ U T D) ⊆
      Region.ofModel CountableClass :=
  fun s hs => FiniteClass.countableClass (model := s.model) hs

theorem region_depthLE_subset_architectureIs {ps : List Shape} {σ τ : Shape}
    [MeasurableSpace (Tensor ℝ σ)] (k : ℕ) (t : Arch ps [σ] [τ]) :
    (Region.ofModel (DepthLE k t) : Region (Tensor ℝ σ) Y (Tensor ℝ τ) Θ U T D) ⊆
      Region.ofModel (ArchitectureIs t) :=
  fun _ hs => hs.1

end LatticeBridges

end OpenTheory.Assumptions.Learner.Architecture
