import Objects.Optimizer.Algorithm
import Objects.Optimizer.Spec
import Objects.Setup
import Objects.Derived
import Assumptions.Lattice
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Probability.UniformOn
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi

/-! # Learner Optimizer Axis (`Assumptions/Learner/Optimizer.lean`)

Layer 3 (`Assumptions.Learner.Optimizer`) formalization of semantic training-algorithm predicates,
group-equivariance and algebraic initialization invariants (`S2-GAP-9`), operational stopping-rule
and `abc`-parameterization predicates (`S2-GAP-2`), white-box `OptimizerSpec` grammar-realization
soundness, and `Assumptions.Lattice.Region.ofAlgorithm` bridges:

* **Initialization & dynamics predicates** on `Algorithm`, `DiscreteAlgorithm`, and `FlowAlgorithm`:
  `InitLaw`, `DeterministicInit`, `GaussianInit`, `PackGaussianInit`, `InitFromSpec`,
  `Deterministic`, `GradientDescent`, `SGD`, `SignGD`, `DiagPrecondGD`, `IsContinuousTime`,
  `GradientFlow`, `ClarkeGradientFlow` (with proved `GradientFlow.toClarkeGradientFlow` via
  `Objects.Derived.mem_clarkeSubdiff_of_hasParamGrad` and `GradientFlow.dissipates`),
  `HasStoppingRule` / `HasHitTimeStopping` / `HasScaledHitTimeStopping`, and `IsERM` / `IsApproxERM`;
* **Grammar realization & semantic feature predicates**:
  `OptimizerIsDiscrete`, `OptimizerIs`, `OptimizerIsContinuous`, `UsesMomentum`,
  `UsesAdaptivePrecond`, `UsesWeightDecay`, `UsesGradClip`, `UsesLoRA`, `HasABCParam`
  (`IsSPParam`, `IsNTKParam`, `IsMuPParam`, `IsMeanFieldParam`), `HasFrozenMask`, all backed by
  computable white-box checkability and semantic soundness theorems proved directly from
  `Objects.Optimizer.OptimizerSpec.{evalDiscrete,evalContinuous}`;
* **Group-symmetry & algebraic initialization invariants (`S2-GAP-9`)**:
  `InitInvariant`, `AlgoEquivariant` (with proved `of_step_equivariant`, `of_traj_equivariant`,
  `initInvariant`, `paramLaw_equivariant`), `LayerBalanced` (`W₁ W₁ᵀ = W₂ᵀ W₂`, with scaling,
  orthogonal-gauge, and trace-balance theorems), `ChainBalanced`, and `GenericDualInit` (with
  proved `genericDualInit_iff_linearIndependent` in any finite-dimensional real inner-product
  space);
* **Assumption-lattice bridges**: `Region.ofAlgorithm` constructors and inclusion hierarchy.

Uses `namespace OpenTheory.Assumptions.Learner.Optimizer` for zero collision with legacy
`OpenTheory.Assumptions.Algorithm` and `OpenTheory.Assumptions.Grammar`.
-/

noncomputable section

open Spec TorchLean MeasureTheory ProbabilityTheory Matrix
open OpenTheory.Objects OpenTheory.Objects.Architecture OpenTheory.Objects.Optimizer
open OpenTheory.Objects.Derived OpenTheory.Assumptions.Lattice
open scoped NNReal ENNReal RealInnerProductSpace

namespace OpenTheory.Assumptions.Learner.Optimizer

/-! ## Section 1: Semantic Initialization & Dynamics Predicates -/

section InitAndDiscrete

variable {T D U Θ : Type*} [Zero T] [MeasurableSpace U]

/-- The algorithm's initialization law is `ν`. -/
def InitLaw (A : Algorithm T D U Θ) (ν : Measure U) : Prop :=
  A.init = ν

/-- The algorithm starts deterministically at `u₀`. -/
def DeterministicInit (A : Algorithm T D U Θ) (u₀ : U) : Prop :=
  A.init = Measure.dirac u₀

theorem DeterministicInit.initLaw {A : Algorithm T D U Θ} {u₀ : U}
    (h : DeterministicInit A u₀) : InitLaw A (Measure.dirac u₀) := h

theorem DeterministicInit.isProbabilityMeasure_init {A : Algorithm T D U Θ} {u₀ : U}
    (h : DeterministicInit A u₀) : IsProbabilityMeasure A.init := by
  rw [h]
  infer_instance

/-- IID centered Gaussian initialization of `p` real coordinates with variance `v`. -/
def GaussianInit {p : ℕ} (A : Algorithm T D (Fin p → ℝ) Θ) (v : ℝ≥0) : Prop :=
  A.init = Measure.pi fun _ => gaussianReal 0 v

theorem GaussianInit.isProbabilityMeasure_init {p : ℕ} {A : Algorithm T D (Fin p → ℝ) Θ}
    {v : ℝ≥0} (h : GaussianInit A v) : IsProbabilityMeasure A.init := by
  rw [h]
  infer_instance

/-- Coordinatewise centered Gaussian initialization on `TensorPack ℝ ps`. -/
def PackGaussianInit {ps : List Shape} (A : Algorithm T D (TensorPack ℝ ps) Θ)
    (v : PackCoord ps → ℝ≥0) : Prop :=
  A.init = packGaussianMeasure v

theorem PackGaussianInit.isProbabilityMeasure_init {ps : List Shape}
    {A : Algorithm T D (TensorPack ℝ ps) Θ} {v : PackCoord ps → ℝ≥0}
    (h : PackGaussianInit A v) : IsProbabilityMeasure A.init := by
  rw [h]
  exact isProbabilityMeasure_packGaussianMeasure v

/-- Parameter-pack initialization matching an `InitSpec` Borel probability measure. -/
def InitFromSpec {ps : List Shape} (A : Algorithm T D (TensorPack ℝ ps) Θ)
    (init : InitSpec) (ref : TensorPack ℝ ps := 0) : Prop :=
  A.init = init.evalMeasure ps ref

theorem InitFromSpec.isProbabilityMeasure_init {ps : List Shape}
    {A : Algorithm T D (TensorPack ℝ ps) Θ} {init : InitSpec} {ref : TensorPack ℝ ps}
    (h : InitFromSpec A init ref) : IsProbabilityMeasure A.init := by
  rw [h]
  exact init.isProbabilityMeasure_evalMeasure ps ref

/-- Every discrete transition step is a Dirac mass at `upd t d u`. -/
def Deterministic (A : DiscreteAlgorithm D U Θ) (upd : ℕ → D → U → U) : Prop :=
  ∀ t d u, A.step t d u = Measure.dirac (upd t d u)

/-- A deterministic discrete algorithm started from `Measure.dirac u₀` with measurable step
transitions has exact Dirac `stateLaw` tracking `DiscreteAlgorithm.detIterate`. -/
theorem Deterministic.stateLaw_eq_dirac {A : DiscreteAlgorithm D U Θ} {u₀ : U}
    {upd : ℕ → D → U → U}
    (hinit : DeterministicInit A.toAlgorithm u₀)
    (hdet : Deterministic A upd)
    (d : D) (hmeas : ∀ t, Measurable (A.step t d)) (t : ℕ) :
    A.stateLaw d t = Measure.dirac (DiscreteAlgorithm.detIterate upd d u₀ t) :=
  DiscreteAlgorithm.stateLaw_eq_dirac_of_deterministic A d u₀ upd hinit (fun k u => hdet k d u)
    hmeas t

/-- Full-batch deterministic gradient descent with step size `η` on a Hilbert space `E` via
TorchLean's `Optim.GD.step`. -/
def GradientDescent {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (A : DiscreteAlgorithm D E E) (η : ℝ) (grad : D → E → E) : Prop :=
  A.params = id ∧ Deterministic A (fun _ d => Optim.GD.step η (grad d))

theorem GradientDescent.deterministic {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] {A : DiscreteAlgorithm D E E} {η : ℝ} {grad : D → E → E}
    (h : GradientDescent A η grad) :
    Deterministic A (fun _ d => Optim.GD.step η (grad d)) := h.2

/-- Single-example stochastic gradient descent drawing one index uniformly from `Fin n`. -/
def SGD {E Z : Type} {n : ℕ} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (A : DiscreteAlgorithm (Fin n → Z) E E) (η : ℝ)
    (grad : Z → E → E) : Prop :=
  A.params = id ∧ ∀ t d u,
    A.step t d u = (uniformOn (Set.univ : Set (Fin n))).map
      (fun i => Optim.GD.step η (grad (d i)) u)

/-- Full-batch deterministic SignGD on `TensorPack ℝ ps` with step size `η`. -/
def SignGD {ps : List Shape} (A : DiscreteAlgorithm D (TensorPack ℝ ps) (TensorPack ℝ ps))
    (η : ℝ) (grad : D → TensorPack ℝ ps → TensorPack ℝ ps) : Prop :=
  A.params = id ∧
    Deterministic A (fun _ d p =>
      packOfCoord fun c => packCoordGet p c - η * realSign (packCoordGet (grad d p) c))

/-- Full-batch deterministic diagonally preconditioned GD on `TensorPack ℝ ps`. -/
def DiagPrecondGD {ps : List Shape} (A : DiscreteAlgorithm D (TensorPack ℝ ps) (TensorPack ℝ ps))
    (η : ℝ) (diag : PackCoord ps → ℝ) (grad : D → TensorPack ℝ ps → TensorPack ℝ ps) : Prop :=
  A.params = id ∧
    Deterministic A (fun _ d p =>
      packOfCoord fun c => packCoordGet p c - η * diag c * packCoordGet (grad d p) c)

theorem SignGD.deterministic {ps : List Shape}
    {A : DiscreteAlgorithm D (TensorPack ℝ ps) (TensorPack ℝ ps)}
    {η : ℝ} {grad : D → TensorPack ℝ ps → TensorPack ℝ ps}
    (h : SignGD A η grad) :
    Deterministic A (fun _ d p =>
      packOfCoord fun c => packCoordGet p c - η * realSign (packCoordGet (grad d p) c)) := h.2

theorem DiagPrecondGD.deterministic {ps : List Shape}
    {A : DiscreteAlgorithm D (TensorPack ℝ ps) (TensorPack ℝ ps)}
    {η : ℝ} {diag : PackCoord ps → ℝ} {grad : D → TensorPack ℝ ps → TensorPack ℝ ps}
    (h : DiagPrecondGD A η diag grad) :
    Deterministic A (fun _ d p =>
      packOfCoord fun c => packCoordGet p c - η * diag c * packCoordGet (grad d p) c) := h.2

/-- Unit-preconditioned `DiagPrecondGD` coincides identically with Hilbert-space `GradientDescent`
on `TensorPack ℝ ps`. -/
theorem DiagPrecondGD.toGradientDescent_of_one {ps : List Shape}
    {A : DiscreteAlgorithm D (TensorPack ℝ ps) (TensorPack ℝ ps)}
    {η : ℝ} {grad : D → TensorPack ℝ ps → TensorPack ℝ ps}
    (h : DiagPrecondGD A η (fun _ => 1) grad) :
    GradientDescent A η grad := by
  refine ⟨h.1, fun t d p => ?_⟩
  rw [h.2 t d p]
  congr 1
  apply pack_ext
  intro c
  simp only [Optim.GD.step, packCoordGet_packOfCoord, packCoordGet_sub, packCoordGet_smul, mul_one]

end InitAndDiscrete

/-! ## Section 2: Continuous-Time Flows, Clarke Differential Inclusions, Stopping Rules & ERM -/

section ContinuousAndStopping

variable {D U Θ : Type*} [MeasurableSpace U]

/-- Continuous-time deterministic flow realization of a unified `Algorithm ℝ≥0 D U Θ`. -/
def IsContinuousTime (A : Algorithm ℝ≥0 D U Θ) : Prop :=
  ∃ F : FlowAlgorithm D U Θ, A = F.toAlgorithm

theorem IsContinuousTime.of_flow (F : FlowAlgorithm D U Θ) :
    IsContinuousTime F.toAlgorithm := ⟨F, rfl⟩

/-- Smooth continuous-time gradient flow on a Hilbert space `E` solving
`γ'(t) = -η(t) • ∇(L d)(γ(t))` for all `t ≥ 0`. -/
def GradientFlow {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] (F : FlowAlgorithm D E E) (L : D → E → ℝ) (η : ℝ → ℝ) : Prop :=
  F.params = id ∧
    ∀ d p₀ (t : ℝ), 0 ≤ t →
      DifferentiableAt ℝ (L d) (F.traj d t.toNNReal p₀) ∧
      HasDerivAt (fun s : ℝ => F.traj d s.toNNReal p₀)
        (-(η t) • gradient (L d) (F.traj d t.toNNReal p₀)) t

/-- Non-smooth Clarke differential-inclusion gradient flow `γ'(t) ∈ -η(t) • ∂^C(L d)(γ(t))`
(honestly handles ReLU kinks without relying on Mathlib's `gradient = 0` fallback). -/
def ClarkeGradientFlow {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] (F : FlowAlgorithm D E E) (L : D → E → ℝ) (η : ℝ → ℝ) : Prop :=
  F.params = id ∧
    ∀ d p₀ (t : ℝ), 0 ≤ t →
      ∃ v ∈ clarkeSubdiff (L d) (F.traj d t.toNNReal p₀),
        HasDerivAt (fun s : ℝ => F.traj d s.toNNReal p₀) (-(η t) • v) t

/-- Every smooth `GradientFlow` is a valid `ClarkeGradientFlow` (via
`Objects.Derived.mem_clarkeSubdiff_of_hasParamGrad`). -/
theorem GradientFlow.toClarkeGradientFlow {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    {F : FlowAlgorithm D E E} {L : D → E → ℝ} {η : ℝ → ℝ}
    (h : GradientFlow F L η) :
    ClarkeGradientFlow F L η := by
  refine ⟨h.1, fun d p₀ t ht => ?_⟩
  obtain ⟨hdiff, hderiv⟩ := h.2 d p₀ t ht
  exact ⟨gradient (L d) (F.traj d t.toNNReal p₀),
    mem_clarkeSubdiff_of_hasParamGrad hdiff.hasGradientAt, hderiv⟩

/-- Energy dissipation along any smooth `GradientFlow` with nonnegative step rate `η t ≥ 0`:
`deriv (L d ∘ γ) t = -η(t) * ‖∇L(γ(t))‖² ≤ 0`. -/
theorem GradientFlow.dissipates {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E]
    {F : FlowAlgorithm D E E} {L : D → E → ℝ} {η : ℝ → ℝ}
    (h : GradientFlow F L η) (d : D) (p₀ : E) {t : ℝ} (ht : 0 ≤ t) (hη : 0 ≤ η t) :
    deriv (fun s : ℝ => L d (F.traj d s.toNNReal p₀)) t =
      -(η t) * ‖gradient (L d) (F.traj d t.toNNReal p₀)‖ ^ 2 ∧
    deriv (fun s : ℝ => L d (F.traj d s.toNNReal p₀)) t ≤ 0 := by
  obtain ⟨hdiff, hderiv⟩ := h.2 d p₀ t ht
  set x := F.traj d t.toNNReal p₀
  have hfderiv : HasFDerivAt (L d) (InnerProductSpace.toDual ℝ E (gradient (L d) x)) x :=
    hasGradientAt_iff_hasFDerivAt.mp hdiff.hasGradientAt
  have hcomp : HasDerivAt (fun s : ℝ => L d (F.traj d s.toNNReal p₀))
      (InnerProductSpace.toDual ℝ E (gradient (L d) x) (-(η t) • gradient (L d) x)) t :=
    hfderiv.comp_hasDerivAt t hderiv
  have hval : InnerProductSpace.toDual ℝ E (gradient (L d) x) (-(η t) • gradient (L d) x) =
      -(η t) * ‖gradient (L d) x‖ ^ 2 := by
    rw [InnerProductSpace.toDual_apply_apply, inner_smul_right, real_inner_self_eq_norm_sq]
  have hd : deriv (fun s : ℝ => L d (F.traj d s.toNNReal p₀)) t =
      -(η t) * ‖gradient (L d) x‖ ^ 2 := by
    rw [hcomp.deriv, hval]
  refine ⟨hd, ?_⟩
  rw [hd]
  nlinarith [sq_nonneg ‖gradient (L d) x‖]

/-- Operational stopping-rule readiness predicate (`S2-GAP-2`): every trajectory of `F` reaches
loss threshold `ρ` in finite time, guarding `hitTime` / `scaledHitTime` against `sInf ∅ = 0` junk. -/
def HasStoppingRule (F : FlowAlgorithm D U Θ) (rule : StoppingRule D U ℝ≥0)
    (loss : D → U → ℝ) (ρ : ℝ) : Prop :=
  (∀ d u₀, HitsThreshold loss ρ d (fun t => F.traj d t u₀)) ∧
    ∀ d u₀, hitTime loss ρ d (fun t => F.traj d t u₀) ≤ rule d (fun t => F.traj d t u₀)

/-- First hitting-time stopping rule (`rule = hitTime loss ρ`). -/
def HasHitTimeStopping (F : FlowAlgorithm D U Θ) (loss : D → U → ℝ) (ρ : ℝ) : Prop :=
  HasStoppingRule F (hitTime loss ρ) loss ρ

/-- Scaled hitting-time stopping rule (`rule = scaledHitTime c loss ρ`, e.g. `c = 3/2`). -/
def HasScaledHitTimeStopping (F : FlowAlgorithm D U Θ) (c : ℝ≥0)
    (loss : D → U → ℝ) (ρ : ℝ) : Prop :=
  HasStoppingRule F (scaledHitTime c loss ρ) loss ρ

theorem HasHitTimeStopping.of_hitsThreshold {F : FlowAlgorithm D U Θ} {loss : D → U → ℝ} {ρ : ℝ}
    (hhit : ∀ d u₀, HitsThreshold loss ρ d (fun t => F.traj d t u₀)) :
    HasHitTimeStopping F loss ρ :=
  ⟨hhit, fun _ _ => le_rfl⟩

theorem HasScaledHitTimeStopping.of_hitsThreshold {F : FlowAlgorithm D U Θ} {c : ℝ≥0}
    (hc : 1 ≤ c) {loss : D → U → ℝ} {ρ : ℝ}
    (hhit : ∀ d u₀, HitsThreshold loss ρ d (fun t => F.traj d t u₀)) :
    HasScaledHitTimeStopping F c loss ρ := by
  refine ⟨hhit, fun d u₀ => ?_⟩
  unfold scaledHitTime
  calc
    hitTime loss ρ d (fun t => F.traj d t u₀) =
        1 * hitTime loss ρ d (fun t => F.traj d t u₀) := (one_mul _).symm
    _ ≤ c * hitTime loss ρ d (fun t => F.traj d t u₀) :=
      mul_le_mul_of_nonneg_right hc zero_le

theorem HasStoppingRule.mono_threshold {F : FlowAlgorithm D U Θ} {rule : StoppingRule D U ℝ≥0}
    {loss : D → U → ℝ} {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂)
    (h : HasStoppingRule F rule loss ρ₁) :
    HasStoppingRule F rule loss ρ₂ := by
  refine ⟨fun d u₀ => ?_, fun d u₀ => ?_⟩
  · obtain ⟨t, ht⟩ := h.1 d u₀
    exact ⟨t, le_trans ht hρ⟩
  · exact le_trans (hitTime_anti_threshold hρ (h.1 d u₀)) (h.2 d u₀)

/-- Under `HasStoppingRule`, if the loss stays strictly above `ρ` before time `t`, then the
operational stopping time `rule` is at least `t`. -/
theorem HasStoppingRule.le_rule_of_forall_gt {F : FlowAlgorithm D U Θ}
    {rule : StoppingRule D U ℝ≥0} {loss : D → U → ℝ} {ρ : ℝ}
    (h : HasStoppingRule F rule loss ρ) (d : D) (u₀ : U) {t : ℝ≥0}
    (hgt : ∀ s : ℝ≥0, s < t → ρ < loss d (F.traj d s u₀)) :
    t ≤ rule d (fun s => F.traj d s u₀) :=
  le_trans (le_hitTime_of_forall_gt (h.1 d u₀) hgt) (h.2 d u₀)

/-- Under `HasStoppingRule`, if the stopping rule triggers before time `t`, then some strictly
earlier time `s < t` hits the loss threshold `ρ`. -/
theorem HasStoppingRule.exists_hit_lt_of_rule_lt {F : FlowAlgorithm D U Θ}
    {rule : StoppingRule D U ℝ≥0} {loss : D → U → ℝ} {ρ : ℝ}
    (h : HasStoppingRule F rule loss ρ) (d : D) (u₀ : U) {t : ℝ≥0}
    (hlt : rule d (fun s => F.traj d s u₀) < t) :
    ∃ s : ℝ≥0, s < t ∧ loss d (F.traj d s u₀) ≤ ρ := by
  have hhit : HitsThreshold loss ρ d (fun s => F.traj d s u₀) := h.1 d u₀
  have hle : hitTime loss ρ d (fun s => F.traj d s u₀) ≤ rule d (fun s => F.traj d s u₀) :=
    h.2 d u₀
  have hlt_hit : hitTime loss ρ d (fun s => F.traj d s u₀) < t :=
    lt_of_le_of_lt hle hlt
  obtain ⟨s, hs_lt, hs_le⟩ := exists_lt_of_hitTime_lt hhit hlt_hit
  exact ⟨s, hs_lt, hs_le⟩

/-- Pointwise empirical risk minimization predicate on a `Setup` (`θ̂ ∈ empMinSet s d`). -/
def IsERM {X Y O Θ U T D : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]
    {n : ℕ} (s : Setup X Y O Θ U T D) (d : Fin n → X × Y) (θ_hat : Θ) : Prop :=
  θ_hat ∈ empMinSet s d

/-- Pointwise `ε`-approximate empirical risk minimization predicate in `ℝ≥0∞`. -/
def IsApproxERM {X Y O Θ U T D : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]
    {n : ℕ} (s : Setup X Y O Θ U T D) (ε : ℝ≥0∞) (d : Fin n → X × Y) (θ_hat : Θ) : Prop :=
  ennEmpRisk s d θ_hat ≤ (⨅ θ : Θ, ennEmpRisk s d θ) + ε

theorem IsERM.toApproxERM {X Y O Θ U T D : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]
    {n : ℕ} {s : Setup X Y O Θ U T D} {d : Fin n → X × Y} {θ_hat : Θ}
    (h : IsERM s d θ_hat) (ε : ℝ≥0∞) :
    IsApproxERM s ε d θ_hat := by
  unfold IsApproxERM
  rw [show ennEmpRisk s d θ_hat = ⨅ θ : Θ, ennEmpRisk s d θ from h]
  exact le_self_add

theorem IsApproxERM.mono {X Y O Θ U T D : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]
    {n : ℕ} {s : Setup X Y O Θ U T D} {ε₁ ε₂ : ℝ≥0∞} {d : Fin n → X × Y} {θ_hat : Θ}
    (h : IsApproxERM s ε₁ d θ_hat) (hle : ε₁ ≤ ε₂) :
    IsApproxERM s ε₂ d θ_hat :=
  le_trans h (add_le_add_right hle _)

/-- Algorithm-level almost-sure ERM predicate at horizon `t : T` on a batch setup. -/
def AlgoIsERM {X Y O Θ U T : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace Θ]
    {n : ℕ} (s : Setup X Y O Θ U T (Fin n → X × Y)) (t : T) : Prop :=
  ∀ d, ∀ᵐ θ ∂(s.algorithm.paramLaw d t), IsERM s d θ

/-- Algorithm-level almost-sure `ε`-approximate ERM predicate at horizon `t : T`. -/
def AlgoIsApproxERM {X Y O Θ U T : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace Θ]
    {n : ℕ} (s : Setup X Y O Θ U T (Fin n → X × Y)) (ε : ℝ≥0∞) (t : T) : Prop :=
  ∀ d, ∀ᵐ θ ∂(s.algorithm.paramLaw d t), IsApproxERM s ε d θ

theorem AlgoIsERM.toApproxERM {X Y O Θ U T : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace Θ]
    {n : ℕ} {s : Setup X Y O Θ U T (Fin n → X × Y)} {t : T}
    (h : AlgoIsERM s t) (ε : ℝ≥0∞) :
    AlgoIsApproxERM s ε t :=
  fun d => (h d).mono fun _ hθ => hθ.toApproxERM ε

end ContinuousAndStopping

/-! ## Section 3: Group-Symmetry & Algebraic Initialization Invariants (`S2-GAP-9`) -/

section SymmetryAndBalance

/-- Group-invariance of an initialization measure under state-space action `actU`. -/
def InitInvariant {G U : Type*} [MeasurableSpace U]
    (actU : G → U → U) (init : Measure U) : Prop :=
  ∀ g, init.map (actU g) = init

theorem InitInvariant.of_id {G U : Type*} [MeasurableSpace U] (init : Measure U) :
    InitInvariant (fun (_ : G) (u : U) => u) init := by
  intro _
  exact Measure.map_id

theorem InitInvariant.dirac_of_fixed {G U : Type*} [MeasurableSpace U]
    [MeasurableSingletonClass U] {actU : G → U → U} {u₀ : U}
    (hfix : ∀ g, actU g u₀ = u₀) :
    InitInvariant actU (Measure.dirac u₀) := by
  intro g
  rw [map_dirac_any, hfix g]

/-- Group-equivariance of a training algorithm across dataset action `actD` and state action
`actU`: for every group element `g`, dataset `d`, and time `t`,
`A.stateLaw (actD g d) t = (A.stateLaw d t).map (actU g)`. -/
def AlgoEquivariant {G T D U Θ : Type*} [Zero T] [MeasurableSpace U]
    (actD : G → D → D) (actU : G → U → U) (A : Algorithm T D U Θ) : Prop :=
  ∀ g d t, A.stateLaw (actD g d) t = (A.stateLaw d t).map (actU g)

/-- Every `AlgoEquivariant` algorithm on a nonempty dataset space has `InitInvariant` initial
distribution (evaluating at `t = 0`). -/
theorem AlgoEquivariant.initInvariant {G T D U Θ : Type*} [Zero T] [MeasurableSpace U]
    [Nonempty D] {actD : G → D → D} {actU : G → U → U} {A : Algorithm T D U Θ}
    (h : AlgoEquivariant actD actU A) :
    InitInvariant actU A.init := by
  intro g
  obtain ⟨d⟩ := ‹Nonempty D›
  have h0 := h g d 0
  rw [A.stateLaw_zero, A.stateLaw_zero] at h0
  exact h0.symm

/-- Inductive soundness criterion for discrete algorithm equivariance:
`InitInvariant` + step-kernel equivariance implies `AlgoEquivariant` for all steps `t : ℕ`. -/
theorem AlgoEquivariant.of_step_equivariant {G D U Θ : Type*} [MeasurableSpace U]
    {actD : G → D → D} {actU : G → U → U} {A : DiscreteAlgorithm D U Θ}
    (hinit : InitInvariant actU A.init)
    (hmeasU : ∀ g, Measurable (actU g))
    (hmeasStep : ∀ t d, Measurable (A.step t d))
    (hstep : ∀ t g d u, A.step t (actD g d) (actU g u) = (A.step t d u).map (actU g)) :
    AlgoEquivariant actD actU A.toAlgorithm := by
  intro g d t
  induction t with
  | zero =>
    simp only [DiscreteAlgorithm.toAlgorithm_stateLaw, DiscreteAlgorithm.stateLaw_zero]
    exact (hinit g).symm
  | succ t ih =>
    simp only [DiscreteAlgorithm.toAlgorithm_stateLaw, DiscreteAlgorithm.stateLaw_succ] at ih ⊢
    rw [ih, Measure.bind_map (hmeasU g).aemeasurable (hmeasStep t (actD g d)).aemeasurable]
    rw [Measure.map_bind (hmeasStep t d).aemeasurable (hmeasU g).aemeasurable]
    congr 1
    funext u
    exact hstep t g d u

/-- Soundness criterion for continuous-time flow equivariance:
`InitInvariant` + trajectory equivariance implies `AlgoEquivariant` for all times `t : ℝ≥0`. -/
theorem AlgoEquivariant.of_traj_equivariant {G D U Θ : Type*} [MeasurableSpace U]
    {actD : G → D → D} {actU : G → U → U} {F : FlowAlgorithm D U Θ}
    (hinit : InitInvariant actU F.init)
    (hmeasU : ∀ g, Measurable (actU g))
    (hmeasTraj : ∀ d t, Measurable (F.traj d t))
    (htraj : ∀ g d t u, F.traj (actD g d) t (actU g u) = actU g (F.traj d t u)) :
    AlgoEquivariant actD actU F.toAlgorithm := by
  intro g d t
  simp only [FlowAlgorithm.toAlgorithm_stateLaw]
  calc
    F.init.map (F.traj (actD g d) t) = (F.init.map (actU g)).map (F.traj (actD g d) t) := by
      rw [hinit g]
    _ = F.init.map (F.traj (actD g d) t ∘ actU g) :=
      Measure.map_map (hmeasTraj (actD g d) t) (hmeasU g)
    _ = F.init.map (actU g ∘ F.traj d t) := by
      congr 1
      funext u
      exact htraj g d t u
    _ = (F.init.map (F.traj d t)).map (actU g) :=
      (Measure.map_map (hmeasU g) (hmeasTraj d t)).symm

/-- Parameter-law equivariance induced by state-space `AlgoEquivariant` when `params` intertwines
`actU` and `actΘ`. -/
theorem AlgoEquivariant.paramLaw_equivariant {G T D U Θ : Type*} [Zero T]
    [MeasurableSpace U] [MeasurableSpace Θ]
    {actD : G → D → D} {actU : G → U → U} {actΘ : G → Θ → Θ} {A : Algorithm T D U Θ}
    (heq : AlgoEquivariant actD actU A)
    (hmeasU : ∀ g, Measurable (actU g))
    (hmeasΘ : ∀ g, Measurable (actΘ g))
    (hmeasP : Measurable A.params)
    (hinter : ∀ g u, A.params (actU g u) = actΘ g (A.params u))
    (g : G) (d : D) (t : T) :
    A.paramLaw (actD g d) t = (A.paramLaw d t).map (actΘ g) := by
  unfold Algorithm.paramLaw
  rw [heq g d t, Measure.map_map hmeasP (hmeasU g), Measure.map_map (hmeasΘ g) hmeasP]
  congr 1
  funext u
  exact hinter g u

/-- **Two-layer algebraic balance invariant (`S2-GAP-9`, grounding `BalancedFlow` / `BalancedPlateau`)**:
`W₁ * W₁ᵀ = W₂ᵀ * W₂` for adjacent layer matrices `W₁ : H × M` and `W₂ : N × H`. -/
def LayerBalanced {M N H : ℕ}
    (W₁ : Matrix (Fin H) (Fin M) ℝ) (W₂ : Matrix (Fin N) (Fin H) ℝ) : Prop :=
  W₁ * W₁ᵀ = W₂ᵀ * W₂

theorem LayerBalanced.zero (M N H : ℕ) :
    LayerBalanced (0 : Matrix (Fin H) (Fin M) ℝ) (0 : Matrix (Fin N) (Fin H) ℝ) := by
  simp [LayerBalanced]

theorem LayerBalanced.imbalance_eq_zero_iff {M N H : ℕ}
    (W₁ : Matrix (Fin H) (Fin M) ℝ) (W₂ : Matrix (Fin N) (Fin H) ℝ) :
    LayerBalanced W₁ W₂ ↔ W₁ * W₁ᵀ - W₂ᵀ * W₂ = 0 :=
  sub_eq_zero.symm

/-- Balancedness is invariant under uniform scalar rescaling `c • (W₁, W₂)` (including small init
`ε • (A₀, B₀)`). -/
theorem LayerBalanced.smul {M N H : ℕ} {W₁ : Matrix (Fin H) (Fin M) ℝ}
    {W₂ : Matrix (Fin N) (Fin H) ℝ} (h : LayerBalanced W₁ W₂) (c : ℝ) :
    LayerBalanced (c • W₁) (c • W₂) := by
  unfold LayerBalanced at h ⊢
  simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h]

/-- Hidden-layer orthogonal gauge invariance: for any orthogonal `Q : H × H`, `(Q W₁, W₂ Qᵀ)` is
balanced whenever `(W₁, W₂)` is balanced. -/
theorem LayerBalanced.mul_orthogonal_hidden {M N H : ℕ}
    {W₁ : Matrix (Fin H) (Fin M) ℝ} {W₂ : Matrix (Fin N) (Fin H) ℝ}
    (h : LayerBalanced W₁ W₂) (Q : Matrix (Fin H) (Fin H) ℝ) :
    LayerBalanced (Q * W₁) (W₂ * Qᵀ) := by
  unfold LayerBalanced at h ⊢
  calc
    (Q * W₁) * (Q * W₁)ᵀ = Q * (W₁ * W₁ᵀ) * Qᵀ := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Q * (W₂ᵀ * W₂) * Qᵀ := by rw [h]
    _ = (W₂ * Qᵀ)ᵀ * (W₂ * Qᵀ) := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Input/output orthogonal invariance: right-multiplying `W₁` by orthogonal `U` (`U Uᵀ = 1`) and
left-multiplying `W₂` by orthogonal `V` (`Vᵀ V = 1`) preserves `LayerBalanced`. -/
theorem LayerBalanced.mul_orthogonal_io {M N H : ℕ}
    {W₁ : Matrix (Fin H) (Fin M) ℝ} {W₂ : Matrix (Fin N) (Fin H) ℝ}
    (h : LayerBalanced W₁ W₂)
    {U : Matrix (Fin M) (Fin M) ℝ} (hU : U * Uᵀ = 1)
    {V : Matrix (Fin N) (Fin N) ℝ} (hV : Vᵀ * V = 1) :
    LayerBalanced (W₁ * U) (V * W₂) := by
  unfold LayerBalanced at h ⊢
  calc
    (W₁ * U) * (W₁ * U)ᵀ = W₁ * (U * Uᵀ) * W₁ᵀ := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = W₁ * W₁ᵀ := by rw [hU, Matrix.mul_one]
    _ = W₂ᵀ * W₂ := h
    _ = W₂ᵀ * (Vᵀ * V) * W₂ := by rw [hV, Matrix.mul_one]
    _ = (V * W₂)ᵀ * (V * W₂) := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]

/-- Balanced layers have equal squared Frobenius norms (`trace (W₁ W₁ᵀ) = trace (W₂ᵀ W₂)`). -/
theorem LayerBalanced.trace_eq {M N H : ℕ}
    {W₁ : Matrix (Fin H) (Fin M) ℝ} {W₂ : Matrix (Fin N) (Fin H) ℝ}
    (h : LayerBalanced W₁ W₂) :
    Matrix.trace (W₁ * W₁ᵀ) = Matrix.trace (W₂ᵀ * W₂) :=
  congrArg Matrix.trace h

/-- Multi-layer consecutive balance for a depth-`L` linear chain with widths `dims : Fin (L + 1) → ℕ`. -/
def ChainBalanced {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (W : (ℓ : Fin L) → Matrix (Fin (dims ℓ.succ)) (Fin (dims ℓ.castSucc)) ℝ) : Prop :=
  ∀ (ℓ : ℕ) (h : ℓ + 1 < L),
    LayerBalanced (W ⟨ℓ, Nat.lt_of_succ_lt h⟩) (W ⟨ℓ + 1, h⟩)

/-- **Generic dual-vector initialization predicate (`S2-GAP-9`, grounding `BalancedPlateau`)**:
the signal projections `g a` over `a ∈ s` admit biorthogonal dual vectors `d b` satisfying
`⟪g a, d b⟫ = δ_{a, b}` for all `a, b ∈ s`. -/
def GenericDualInit {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq ι] (s : Finset ι) (g : ι → E) : Prop :=
  ∃ d : ι → E, ∀ a ∈ s, ∀ b ∈ s, ⟪g a, d b⟫ = if a = b then 1 else 0

theorem GenericDualInit.subset {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq ι] {s₁ s₂ : Finset ι} {g : ι → E}
    (hsub : s₁ ⊆ s₂) (h : GenericDualInit s₂ g) :
    GenericDualInit s₁ g := by
  obtain ⟨d, hd⟩ := h
  exact ⟨d, fun a ha b hb => hd a (hsub ha) b (hsub hb)⟩

theorem GenericDualInit.of_orthonormal {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [DecidableEq ι] (s : Finset ι) {g : ι → E}
    (horth : Orthonormal ℝ g) :
    GenericDualInit s g := by
  refine ⟨g, fun a _ b _ => ?_⟩
  rw [orthonormal_iff_ite.mp horth a b]

theorem GenericDualInit.smul {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq ι] {s : Finset ι} {g : ι → E} (h : GenericDualInit s g)
    {c : ℝ} (hc : c ≠ 0) :
    GenericDualInit s (fun i => c • g i) := by
  obtain ⟨d, hd⟩ := h
  refine ⟨fun b => c⁻¹ • d b, fun a ha b hb => ?_⟩
  rw [real_inner_smul_left, real_inner_smul_right, hd a ha b hb]
  split_ifs <;> field_simp [hc]

/-- Existence of biorthogonal dual vectors certifies linear independence of `{g a | a ∈ s}`. -/
theorem GenericDualInit.linearIndependent {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [DecidableEq ι] {s : Finset ι} {g : ι → E}
    (h : GenericDualInit s g) :
    LinearIndependent ℝ (fun a : s => g a) := by
  obtain ⟨d, hd⟩ := h
  rw [Fintype.linearIndependent_iff]
  intro coeff hsum b
  have hinner : ⟪∑ a : s, coeff a • g a, d b.1⟫ = 0 := by
    rw [hsum, inner_zero_left]
  rw [sum_inner] at hinner
  have hsingle : (∑ a : s, ⟪coeff a • g a, d b.1⟫) = coeff b := by
    rw [Finset.sum_eq_single b]
    · rw [real_inner_smul_left, hd b.1 b.2 b.1 b.2, ite_eq_left rfl, mul_one]
    · intro a _ hab
      have hne : a.1 ≠ b.1 := fun heq => hab (Subtype.ext heq)
      rw [real_inner_smul_left, hd a.1 a.2 b.1 b.2, ite_eq_right hne, mul_zero]
    · intro hb
      exact absurd (Finset.mem_univ b) hb
  rw [hsingle] at hinner
  exact hinner

/-- In any finite-dimensional real inner-product space, linear independence of `{g a | a ∈ s}`
guarantees `GenericDualInit s g` (via `Module.Basis.span`, complementary projection, and
Fréchet–Riesz `InnerProductSpace.toDual`). -/
theorem GenericDualInit.of_linearIndependent {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq ι]
    {s : Finset ι} {g : ι → E}
    (hli : LinearIndependent ℝ (fun a : s => g a)) :
    GenericDualInit s g := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  let S : Submodule ℝ E := Submodule.span ℝ (Set.range (fun a : s => g a))
  obtain ⟨Q, hcompl⟩ := Submodule.exists_isCompl S
  let proj : E →ₗ[ℝ] S := Submodule.projectionOnto S Q hcompl
  let B : Module.Basis s ℝ S := Module.Basis.span hli
  let coordMap : ι → (E →ₗ[ℝ] ℝ) := fun b =>
    if hb : b ∈ s then (B.coord ⟨b, hb⟩).comp proj else 0
  refine ⟨fun b => (InnerProductSpace.toDual ℝ E).symm (coordMap b).toContinuousLinearMap,
    fun a ha b hb => ?_⟩
  rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  simp only [LinearMap.coe_toContinuousLinearMap', coordMap, hb, ↓reduceDIte,
    LinearMap.comp_apply]
  have hmem : g a ∈ S := Submodule.subset_span ⟨⟨a, ha⟩, rfl⟩
  have hproj : proj (g a) = B ⟨a, ha⟩ := by
    have h1 : proj (g a) = ⟨g a, hmem⟩ := Submodule.projectionOnto_apply_left hcompl ⟨g a, hmem⟩
    rw [h1]
    exact (Module.Basis.span_apply hli ⟨a, ha⟩).symm
  rw [hproj, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases hab : a = b
  · subst hab
    simp
  · have hne : (⟨a, ha⟩ : s) ≠ ⟨b, hb⟩ := fun h => hab (congrArg Subtype.val h)
    simp [hab, hne]

/-- Exact characterization in finite-dimensional real inner-product spaces:
`GenericDualInit s g` holds iff `{g a | a ∈ s}` is linearly independent. -/
theorem genericDualInit_iff_linearIndependent {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq ι]
    (s : Finset ι) (g : ι → E) :
    GenericDualInit s g ↔ LinearIndependent ℝ (fun a : s => g a) :=
  ⟨GenericDualInit.linearIndependent, GenericDualInit.of_linearIndependent⟩

end SymmetryAndBalance

/-! ## Section 4: `OptimizerSpec` Grammar Realization & White-Box Soundness -/

section GrammarRealization

/-- Realization of a discrete `DiscreteAlgorithm` by a compositional `OptimizerSpec` and typed
hyperparameter pack `UpdateConfig spec.update ps` via `OptimizerSpec.evalDiscrete`. -/
def OptimizerIsDiscrete {Z : Type*} {n : ℕ} {ps : List Shape}
    (spec : OptimizerSpec) (hdisc : spec.update ≠ .gradientFlow)
    (cfg : UpdateConfig spec.update ps) [MeasurableSpace (spec.StateType ps)]
    (A : DiscreteAlgorithm (Fin n → Z) (spec.StateType ps) (TensorPack ℝ ps)) : Prop :=
  ∃ (initParamLaw : Measure (TensorPack ℝ ps))
    (fullGrad : (Fin n → Z) → TensorPack ℝ ps → TensorPack ℝ ps)
    (perExGrad : Z → TensorPack ℝ ps → TensorPack ℝ ps),
    A = spec.evalDiscrete hdisc cfg initParamLaw fullGrad perExGrad

/-- Realization of a unified discrete-time `Algorithm ℕ` by `OptimizerSpec.evalDiscrete`. -/
def OptimizerIs {Z : Type*} {n : ℕ} {ps : List Shape}
    (spec : OptimizerSpec) (hdisc : spec.update ≠ .gradientFlow)
    (cfg : UpdateConfig spec.update ps) [MeasurableSpace (spec.StateType ps)]
    (A : Algorithm ℕ (Fin n → Z) (spec.StateType ps) (TensorPack ℝ ps)) : Prop :=
  ∃ (initParamLaw : Measure (TensorPack ℝ ps))
    (fullGrad : (Fin n → Z) → TensorPack ℝ ps → TensorPack ℝ ps)
    (perExGrad : Z → TensorPack ℝ ps → TensorPack ℝ ps),
    A = (spec.evalDiscrete hdisc cfg initParamLaw fullGrad perExGrad).toAlgorithm

/-- Realization of a unified continuous-time `Algorithm ℝ≥0` by `OptimizerSpec.evalContinuous`. -/
def OptimizerIsContinuous {D : Type*} {ps : List Shape}
    (spec : OptimizerSpec) (hcont : spec.update = .gradientFlow)
    (A : Algorithm ℝ≥0 D (TensorPack ℝ ps) (TensorPack ℝ ps)) : Prop :=
  ∃ (initParamLaw : Measure (TensorPack ℝ ps))
    (traj : D → ℝ≥0 → TensorPack ℝ ps → TensorPack ℝ ps)
    (htraj0 : ∀ d p, traj d 0 p = p),
    A = (spec.evalContinuous hcont initParamLaw traj htraj0).toAlgorithm

theorem OptimizerIsDiscrete.toOptimizerIs {Z : Type*} {n : ℕ} {ps : List Shape}
    {spec : OptimizerSpec} {hdisc : spec.update ≠ .gradientFlow}
    {cfg : UpdateConfig spec.update ps} [MeasurableSpace (spec.StateType ps)]
    {A : DiscreteAlgorithm (Fin n → Z) (spec.StateType ps) (TensorPack ℝ ps)}
    (h : OptimizerIsDiscrete spec hdisc cfg A) :
    OptimizerIs spec hdisc cfg A.toAlgorithm := by
  obtain ⟨initParamLaw, fullGrad, perExGrad, rfl⟩ := h
  exact ⟨initParamLaw, fullGrad, perExGrad, rfl⟩

/-- Every continuous `OptimizerSpec` realization satisfies `IsContinuousTime` and has
`spec.isContinuousTime = true`. -/
theorem OptimizerIsContinuous.isContinuousTime {D : Type*} {ps : List Shape}
    {spec : OptimizerSpec} {hcont : spec.update = .gradientFlow}
    {A : Algorithm ℝ≥0 D (TensorPack ℝ ps) (TensorPack ℝ ps)}
    (h : OptimizerIsContinuous spec hcont A) :
    IsContinuousTime A ∧ spec.isContinuousTime = true := by
  obtain ⟨initParamLaw, traj, htraj0, rfl⟩ := h
  exact ⟨IsContinuousTime.of_flow _, isContinuousTime_of_gradientFlow spec hcont⟩

/-- Realized optimizer uses first-order momentum (`spec.usesMomentum = true`). -/
def UsesMomentum {Z : Type*} {n : ℕ} {ps : List Shape}
    (spec : OptimizerSpec) (hdisc : spec.update ≠ .gradientFlow)
    (cfg : UpdateConfig spec.update ps) [MeasurableSpace (spec.StateType ps)]
    (A : DiscreteAlgorithm (Fin n → Z) (spec.StateType ps) (TensorPack ℝ ps)) : Prop :=
  OptimizerIsDiscrete spec hdisc cfg A ∧ spec.usesMomentum = true

/-- Realized optimizer uses gradient-adaptive or matrix/subspace preconditioning. -/
def UsesAdaptivePrecond {Z : Type*} {n : ℕ} {ps : List Shape}
    (spec : OptimizerSpec) (hdisc : spec.update ≠ .gradientFlow)
    (cfg : UpdateConfig spec.update ps) [MeasurableSpace (spec.StateType ps)]
    (A : DiscreteAlgorithm (Fin n → Z) (spec.StateType ps) (TensorPack ℝ ps)) : Prop :=
  OptimizerIsDiscrete spec hdisc cfg A ∧ spec.usesAdaptivePrecond = true

/-- Realized optimizer applies decoupled weight decay (`spec.usesWeightDecay = true`). -/
def UsesWeightDecay {Z : Type*} {n : ℕ} {ps : List Shape}
    (spec : OptimizerSpec) (hdisc : spec.update ≠ .gradientFlow)
    (cfg : UpdateConfig spec.update ps) [MeasurableSpace (spec.StateType ps)]
    (A : DiscreteAlgorithm (Fin n → Z) (spec.StateType ps) (TensorPack ℝ ps)) : Prop :=
  OptimizerIsDiscrete spec hdisc cfg A ∧ spec.usesWeightDecay = true

/-- Realized optimizer applies Euclidean gradient clipping (`spec.usesGradClip = true`). -/
def UsesGradClip {Z : Type*} {n : ℕ} {ps : List Shape}
    (spec : OptimizerSpec) (hdisc : spec.update ≠ .gradientFlow)
    (cfg : UpdateConfig spec.update ps) [MeasurableSpace (spec.StateType ps)]
    (A : DiscreteAlgorithm (Fin n → Z) (spec.StateType ps) (TensorPack ℝ ps)) : Prop :=
  OptimizerIsDiscrete spec hdisc cfg A ∧ spec.usesGradClip = true

/-- Realized optimizer trains a frozen-base LoRA adapter (`spec.usesLowRankAdapter = true`). -/
def UsesLoRA {Z : Type*} {n : ℕ} {ps : List Shape}
    (spec : OptimizerSpec) (hdisc : spec.update ≠ .gradientFlow)
    (cfg : UpdateConfig spec.update ps) [MeasurableSpace (spec.StateType ps)]
    (A : DiscreteAlgorithm (Fin n → Z) (spec.StateType ps) (TensorPack ℝ ps)) : Prop :=
  OptimizerIsDiscrete spec hdisc cfg A ∧ spec.usesLowRankAdapter = true

/-- Realized optimizer uses quantitative Yang–Hu `abc`-parameterization layerwise LRs
`cfg.lrPack = some (abc.lrPack baseLr m)` (`S2-GAP-2`). -/
def HasABCParam {Z : Type*} {n : ℕ} {ps : List Shape}
    (abc : ABCParam ps) (baseLr m : ℝ)
    (spec : OptimizerSpec) (hdisc : spec.update ≠ .gradientFlow)
    (cfg : UpdateConfig spec.update ps) [MeasurableSpace (spec.StateType ps)]
    (A : DiscreteAlgorithm (Fin n → Z) (spec.StateType ps) (TensorPack ℝ ps)) : Prop :=
  OptimizerIsDiscrete spec hdisc cfg A ∧ cfg.lrPack = some (abc.lrPack baseLr m)

/-- Standard Parameterization (`SP`) width scaling. -/
def IsSPParam {Z : Type*} {n : ℕ} {ps : List Shape} (baseLr m : ℝ)
    (spec : OptimizerSpec) (hdisc : spec.update ≠ .gradientFlow)
    (cfg : UpdateConfig spec.update ps) [MeasurableSpace (spec.StateType ps)]
    (A : DiscreteAlgorithm (Fin n → Z) (spec.StateType ps) (TensorPack ℝ ps)) : Prop :=
  HasABCParam (ABCParam.sp ps) baseLr m spec hdisc cfg A

/-- Neural Tangent Kernel (`NTK`) width scaling. -/
def IsNTKParam {Z : Type*} {n : ℕ} {ps : List Shape} (baseLr m : ℝ)
    (spec : OptimizerSpec) (hdisc : spec.update ≠ .gradientFlow)
    (cfg : UpdateConfig spec.update ps) [MeasurableSpace (spec.StateType ps)]
    (A : DiscreteAlgorithm (Fin n → Z) (spec.StateType ps) (TensorPack ℝ ps)) : Prop :=
  HasABCParam (ABCParam.ntk ps) baseLr m spec hdisc cfg A

/-- Maximal Update Parameterization (`μP` absorbed layerwise LR form). -/
def IsMuPParam {Z : Type*} {n : ℕ} {ps : List Shape} (baseLr m : ℝ)
    (spec : OptimizerSpec) (hdisc : spec.update ≠ .gradientFlow)
    (cfg : UpdateConfig spec.update ps) [MeasurableSpace (spec.StateType ps)]
    (A : DiscreteAlgorithm (Fin n → Z) (spec.StateType ps) (TensorPack ℝ ps)) : Prop :=
  HasABCParam (ABCParam.mupAbsorbed ps) baseLr m spec hdisc cfg A

/-- Mean-Field (`MF`) width scaling. -/
def IsMeanFieldParam {Z : Type*} {n : ℕ} {ps : List Shape} (baseLr m : ℝ)
    (spec : OptimizerSpec) (hdisc : spec.update ≠ .gradientFlow)
    (cfg : UpdateConfig spec.update ps) [MeasurableSpace (spec.StateType ps)]
    (A : DiscreteAlgorithm (Fin n → Z) (spec.StateType ps) (TensorPack ℝ ps)) : Prop :=
  HasABCParam (ABCParam.meanField ps) baseLr m spec hdisc cfg A

/-- Realized optimizer freezes every tensor where `mask = false` (`S2-GAP-2`). -/
def HasFrozenMask {Z : Type*} {n : ℕ} {ps : List Shape}
    (mask : PackMask ps) (spec : OptimizerSpec) (hdisc : spec.update ≠ .gradientFlow)
    (cfg : UpdateConfig spec.update ps) [MeasurableSpace (spec.StateType ps)]
    (A : DiscreteAlgorithm (Fin n → Z) (spec.StateType ps) (TensorPack ℝ ps)) : Prop :=
  OptimizerIsDiscrete spec hdisc cfg A ∧ cfg.trainableMask = mask

/-! ### White-Box Decidable Checkability & Semantic Soundness Theorems -/

/-- Decidable white-box soundness: `spec.isDeterministic = true` certifies exact Dirac step
transitions on every `evalDiscrete` realization. -/
theorem evalDiscrete_deterministic_sound {Z : Type*} {n : ℕ} {ps : List Shape}
    (spec : OptimizerSpec) (hdisc : spec.update ≠ .gradientFlow)
    (hchk : spec.isDeterministic = true)
    (cfg : UpdateConfig spec.update ps)
    (initParamLaw : Measure (TensorPack ℝ ps))
    (fullGrad : (Fin n → Z) → TensorPack ℝ ps → TensorPack ℝ ps)
    (perExGrad : Z → TensorPack ℝ ps → TensorPack ℝ ps)
    [MeasurableSpace (spec.StateType ps)] :
    Deterministic (spec.evalDiscrete hdisc cfg initParamLaw fullGrad perExGrad)
      (fun t d u => applyOneStep spec cfg t u (fullGrad d (spec.gradEvalPoint u))) :=
  fun t d u =>
    evalDiscrete_deterministic_of_isDeterministic spec hdisc hchk cfg initParamLaw
      fullGrad perExGrad t d u

theorem UsesMomentum.of_check {Z : Type*} {n : ℕ} {ps : List Shape}
    {spec : OptimizerSpec} {hdisc : spec.update ≠ .gradientFlow}
    {cfg : UpdateConfig spec.update ps} [MeasurableSpace (spec.StateType ps)]
    {A : DiscreteAlgorithm (Fin n → Z) (spec.StateType ps) (TensorPack ℝ ps)}
    (hopt : OptimizerIsDiscrete spec hdisc cfg A) (hchk : spec.usesMomentum = true) :
    UsesMomentum spec hdisc cfg A :=
  ⟨hopt, hchk⟩

theorem UsesAdaptivePrecond.of_check {Z : Type*} {n : ℕ} {ps : List Shape}
    {spec : OptimizerSpec} {hdisc : spec.update ≠ .gradientFlow}
    {cfg : UpdateConfig spec.update ps} [MeasurableSpace (spec.StateType ps)]
    {A : DiscreteAlgorithm (Fin n → Z) (spec.StateType ps) (TensorPack ℝ ps)}
    (hopt : OptimizerIsDiscrete spec hdisc cfg A) (hchk : spec.usesAdaptivePrecond = true) :
    UsesAdaptivePrecond spec hdisc cfg A :=
  ⟨hopt, hchk⟩

theorem UsesWeightDecay.of_check {Z : Type*} {n : ℕ} {ps : List Shape}
    {spec : OptimizerSpec} {hdisc : spec.update ≠ .gradientFlow}
    {cfg : UpdateConfig spec.update ps} [MeasurableSpace (spec.StateType ps)]
    {A : DiscreteAlgorithm (Fin n → Z) (spec.StateType ps) (TensorPack ℝ ps)}
    (hopt : OptimizerIsDiscrete spec hdisc cfg A) (hchk : spec.usesWeightDecay = true) :
    UsesWeightDecay spec hdisc cfg A :=
  ⟨hopt, hchk⟩

theorem UsesGradClip.of_check {Z : Type*} {n : ℕ} {ps : List Shape}
    {spec : OptimizerSpec} {hdisc : spec.update ≠ .gradientFlow}
    {cfg : UpdateConfig spec.update ps} [MeasurableSpace (spec.StateType ps)]
    {A : DiscreteAlgorithm (Fin n → Z) (spec.StateType ps) (TensorPack ℝ ps)}
    (hopt : OptimizerIsDiscrete spec hdisc cfg A) (hchk : spec.usesGradClip = true) :
    UsesGradClip spec hdisc cfg A :=
  ⟨hopt, hchk⟩

theorem UsesLoRA.of_check {Z : Type*} {n : ℕ} {ps : List Shape}
    {spec : OptimizerSpec} {hdisc : spec.update ≠ .gradientFlow}
    {cfg : UpdateConfig spec.update ps} [MeasurableSpace (spec.StateType ps)]
    {A : DiscreteAlgorithm (Fin n → Z) (spec.StateType ps) (TensorPack ℝ ps)}
    (hopt : OptimizerIsDiscrete spec hdisc cfg A) (hchk : spec.usesLowRankAdapter = true) :
    UsesLoRA spec hdisc cfg A :=
  ⟨hopt, hchk⟩

/-- Semantic soundness of `UsesWeightDecay`: at zero gradient and zero momentum buffer, one step
scales every parameter coordinate `c` by `(1 - η_t(c) * wd)`. -/
theorem UsesWeightDecay.zero_grad_shrink {Z : Type*} {n : ℕ} {ps : List Shape}
    {spec : OptimizerSpec} {hdisc : spec.update ≠ .gradientFlow}
    {cfg : UpdateConfig spec.update ps} [MeasurableSpace (spec.StateType ps)]
    {A : DiscreteAlgorithm (Fin n → Z) (spec.StateType ps) (TensorPack ℝ ps)}
    (h : UsesWeightDecay spec hdisc cfg A)
    (hmask : cfg.trainableMask = PackMask.allTrue ps)
    (t : ℕ) (u : spec.StateType ps)
    (hz : PackState.ZeroGradFixed spec.update (spec.activeStep u).1)
    (hadamw_wd : ∀ hu : spec.update = .adamW, spec.modifier = .none →
      ∀ i : Fin ps.length,
        ((cast (by simp [hu, UpdateAtom.TensorState]) (spec.activeStep u).1 :
          PackState (Optim.AdamW.State ℝ) ps).get i).weightDecay = cfg.weightDecay)
    (hmod : spec.modifier = .none ∨ ∃ wd, spec.modifier = .weightDecay wd)
    (c : PackCoord ps) :
    packCoordGet (spec.extractParams (applyOneStep spec cfg t u 0)) c =
      (1 - (effectiveLrPack spec cfg t).getCoord c * spec.effectiveWeightDecay cfg) *
        packCoordGet (spec.extractParams u) c :=
  evalDiscrete_zero_grad_shrink_of_usesWeightDecay spec h.2 cfg hmask t u hz hadamw_wd hmod c

/-- Semantic soundness of `HasFrozenMask`: every frozen coordinate `c` (`mask.getCoord c = false`)
is invariant across one step (for any non-projection modifier). -/
theorem HasFrozenMask.preserves_frozen_coord {Z : Type*} {n : ℕ} {ps : List Shape}
    {mask : PackMask ps} {spec : OptimizerSpec} {hdisc : spec.update ≠ .gradientFlow}
    {cfg : UpdateConfig spec.update ps} [MeasurableSpace (spec.StateType ps)]
    {A : DiscreteAlgorithm (Fin n → Z) (spec.StateType ps) (TensorPack ℝ ps)}
    (h : HasFrozenMask mask spec hdisc cfg A)
    (hnonproj : ∀ ps' proj, spec.modifier ≠ .projection ps' proj)
    (t : ℕ) (u : spec.StateType ps) (g : TensorPack ℝ ps)
    (c : PackCoord ps) (hfrozen : mask.getCoord c = false) :
    packCoordGet (spec.activeStep (applyOneStep spec cfg t u g)).2 c =
      packCoordGet (spec.activeStep u).2 c := by
  have hf : cfg.trainableMask.getCoord c = false := by
    rw [h.2]
    exact hfrozen
  exact evalDiscrete_frozen_mask_invariant spec hnonproj cfg t u g c hf

/-- Semantic soundness of `HasABCParam` under a constant LR schedule: the effective learning-rate
pack at every step `t` equals `abc.lrPack baseLr m`. -/
theorem HasABCParam.effectiveLrPack_constant {Z : Type*} {n : ℕ} {ps : List Shape}
    {abc : ABCParam ps} {baseLr m : ℝ}
    {spec : OptimizerSpec} {hdisc : spec.update ≠ .gradientFlow}
    {cfg : UpdateConfig spec.update ps} [MeasurableSpace (spec.StateType ps)]
    {A : DiscreteAlgorithm (Fin n → Z) (spec.StateType ps) (TensorPack ℝ ps)}
    (h : HasABCParam abc baseLr m spec hdisc cfg A)
    (hsched : spec.schedule = .constant) (t : ℕ) :
    effectiveLrPack spec cfg t = abc.lrPack baseLr m := by
  unfold effectiveLrPack UpdateConfig.baseLrPack
  rw [h.2, hsched]
  simp only [ScheduleSpec.eval_constant]
  exact PackState.map_id _

/-- Two-layer `μP` effective learning rates equal `(baseLr * m, baseLr * m⁻¹)` at every step under
a constant schedule. -/
theorem IsMuPParam.twoLayer_effectiveLrPack {Z : Type*} {n : ℕ} {s₁ s₂ : Shape}
    {baseLr m : ℝ} {spec : OptimizerSpec} {hdisc : spec.update ≠ .gradientFlow}
    {cfg : UpdateConfig spec.update [s₁, s₂]} [MeasurableSpace (spec.StateType [s₁, s₂])]
    {A : DiscreteAlgorithm (Fin n → Z) (spec.StateType [s₁, s₂]) (TensorPack ℝ [s₁, s₂])}
    (h : IsMuPParam baseLr m spec hdisc cfg A)
    (hsched : spec.schedule = .constant) (t : ℕ) :
    effectiveLrPack spec cfg t =
      PackState.cons (baseLr * m) (PackState.cons (baseLr * m⁻¹) PackState.nil) := by
  rw [h.effectiveLrPack_constant hsched t]
  exact ABCParam.mupAbsorbed_twoLayer_lrPack s₁ s₂ baseLr m

/-- Two-layer `NTK` effective learning rates equal `(baseLr, baseLr)` at every step under a
constant schedule. -/
theorem IsNTKParam.twoLayer_effectiveLrPack {Z : Type*} {n : ℕ} {s₁ s₂ : Shape}
    {baseLr m : ℝ} {spec : OptimizerSpec} {hdisc : spec.update ≠ .gradientFlow}
    {cfg : UpdateConfig spec.update [s₁, s₂]} [MeasurableSpace (spec.StateType [s₁, s₂])]
    {A : DiscreteAlgorithm (Fin n → Z) (spec.StateType [s₁, s₂]) (TensorPack ℝ [s₁, s₂])}
    (h : IsNTKParam baseLr m spec hdisc cfg A)
    (hsched : spec.schedule = .constant) (t : ℕ) :
    effectiveLrPack spec cfg t =
      PackState.cons baseLr (PackState.cons baseLr PackState.nil) := by
  rw [h.effectiveLrPack_constant hsched t]
  exact (ABCParam.ntk_twoLayer_scales s₁ s₂ baseLr m).1

/-- Two-layer `MeanField` effective learning rates equal `(baseLr * m, baseLr * m)` at every step
under a constant schedule. -/
theorem IsMeanFieldParam.twoLayer_effectiveLrPack {Z : Type*} {n : ℕ} {s₁ s₂ : Shape}
    {baseLr m : ℝ} {spec : OptimizerSpec} {hdisc : spec.update ≠ .gradientFlow}
    {cfg : UpdateConfig spec.update [s₁, s₂]} [MeasurableSpace (spec.StateType [s₁, s₂])]
    {A : DiscreteAlgorithm (Fin n → Z) (spec.StateType [s₁, s₂]) (TensorPack ℝ [s₁, s₂])}
    (h : IsMeanFieldParam baseLr m spec hdisc cfg A)
    (hsched : spec.schedule = .constant) (t : ℕ) :
    effectiveLrPack spec cfg t =
      PackState.cons (baseLr * m) (PackState.cons (baseLr * m) PackState.nil) := by
  rw [h.effectiveLrPack_constant hsched t]
  exact (ABCParam.meanField_twoLayer_scales s₁ s₂ baseLr m).1

/-- Canonical `OptimizerSpec.adamW` recipe automatically satisfies `UsesMomentum`,
`UsesAdaptivePrecond`, and `UsesWeightDecay`. -/
theorem adamW_recipe_sound {Z : Type*} {n : ℕ} {ps : List Shape}
    (batchSize steps : ℕ) (wd : ℝ) (init : InitSpec)
    (cfg : UpdateConfig .adamW ps)
    [MeasurableSpace ((OptimizerSpec.adamW batchSize steps wd init).StateType ps)]
    {A : DiscreteAlgorithm (Fin n → Z)
      ((OptimizerSpec.adamW batchSize steps wd init).StateType ps) (TensorPack ℝ ps)}
    (h : OptimizerIsDiscrete (OptimizerSpec.adamW batchSize steps wd init)
      (by simp [OptimizerSpec.adamW]) cfg A) :
    UsesMomentum (OptimizerSpec.adamW batchSize steps wd init)
      (by simp [OptimizerSpec.adamW]) cfg A ∧
    UsesAdaptivePrecond (OptimizerSpec.adamW batchSize steps wd init)
      (by simp [OptimizerSpec.adamW]) cfg A ∧
    UsesWeightDecay (OptimizerSpec.adamW batchSize steps wd init)
      (by simp [OptimizerSpec.adamW]) cfg A :=
  ⟨⟨h, rfl⟩, ⟨h, rfl⟩, ⟨h, rfl⟩⟩

/-- Canonical `OptimizerSpec.fullBatchGD` recipe is deterministic (`evalDiscrete` has Dirac
transitions) and agrees step-for-step with Hilbert-space `Optim.GD.step`. -/
theorem fullBatchGD_recipe_sound {Z : Type*} {n : ℕ} {ps : List Shape}
    (steps : ℕ) (init : InitSpec)
    (cfg : UpdateConfig .gd ps) (hlr : cfg.lrPack = none)
    (hmask : cfg.trainableMask = PackMask.allTrue ps)
    (initParamLaw : Measure (TensorPack ℝ ps))
    (fullGrad : (Fin n → Z) → TensorPack ℝ ps → TensorPack ℝ ps)
    (perExGrad : Z → TensorPack ℝ ps → TensorPack ℝ ps)
    [MeasurableSpace ((OptimizerSpec.fullBatchGD steps init).StateType ps)] :
    Deterministic
      ((OptimizerSpec.fullBatchGD steps init).evalDiscrete
        (by simp [OptimizerSpec.fullBatchGD]) cfg initParamLaw fullGrad perExGrad)
      (fun t d u => applyOneStep (OptimizerSpec.fullBatchGD steps init) cfg t u (fullGrad d u.2)) ∧
    ∀ t u g, (applyOneStep (OptimizerSpec.fullBatchGD steps init) cfg t u g).2 =
      Optim.GD.step cfg.lr (fun _ => g) u.2 :=
  ⟨evalDiscrete_deterministic_sound (OptimizerSpec.fullBatchGD steps init)
      (by simp [OptimizerSpec.fullBatchGD]) rfl cfg initParamLaw fullGrad perExGrad,
   fun t u g => evalDiscrete_gd_eq_hilbert_step init .fullBatch (.fixedSteps steps) cfg
      hlr hmask t u g⟩

end GrammarRealization

/-! ## Section 5: `Assumptions.Lattice.Region.ofAlgorithm` Bridges -/

section RegionBridges

variable {X Y O Θ U T D : Type*} [Zero T]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]

/-- Region of setups whose algorithm has initialization law `ν`. -/
def initLawRegion (ν : Measure U) : Region X Y O Θ U T D :=
  Region.ofAlgorithm (fun A => InitLaw A ν)

/-- Region of setups whose algorithm starts deterministically at `u₀`. -/
def deterministicInitRegion (u₀ : U) : Region X Y O Θ U T D :=
  Region.ofAlgorithm (fun A => DeterministicInit A u₀)

/-- Region of setups whose algorithm has IID centered Gaussian initialization on `Fin p → ℝ`. -/
def gaussianInitRegion {p : ℕ} (v : ℝ≥0) : Region X Y O Θ (Fin p → ℝ) T D :=
  Region.ofAlgorithm (fun A => GaussianInit A v)

/-- Region of setups whose algorithm has coordinatewise Gaussian initialization on `TensorPack`. -/
def packGaussianInitRegion {ps : List Shape} (v : PackCoord ps → ℝ≥0) :
    Region X Y O Θ (TensorPack ℝ ps) T D :=
  Region.ofAlgorithm (fun A => PackGaussianInit A v)

/-- Region of setups whose algorithm initializes according to `init : InitSpec`. -/
def initFromSpecRegion {ps : List Shape} (init : InitSpec) (ref : TensorPack ℝ ps := 0) :
    Region X Y O Θ (TensorPack ℝ ps) T D :=
  Region.ofAlgorithm (fun A => InitFromSpec A init ref)

/-- Region of continuous-time setups whose algorithm arises from a `FlowAlgorithm`. -/
def isContinuousTimeRegion : Region X Y O Θ U ℝ≥0 D :=
  Region.ofAlgorithm IsContinuousTime

/-- Region of setups whose algorithm's initialization is invariant under group action `actU`. -/
def initInvariantRegion {G : Type*} (actU : G → U → U) : Region X Y O Θ U T D :=
  Region.ofAlgorithm (fun A => InitInvariant actU A.init)

/-- Region of setups whose algorithm is equivariant under `(actD, actU)`. -/
def algoEquivariantRegion {G : Type*} (actD : G → D → D) (actU : G → U → U) :
    Region X Y O Θ U T D :=
  Region.ofAlgorithm (AlgoEquivariant actD actU)

/-- Region of discrete batch setups whose algorithm is realized by `(spec, cfg)`. -/
def optimizerIsRegion {n : ℕ} {ps : List Shape}
    (spec : OptimizerSpec) (hdisc : spec.update ≠ .gradientFlow)
    (cfg : UpdateConfig spec.update ps) [MeasurableSpace (spec.StateType ps)] :
    BatchRegion X Y O (TensorPack ℝ ps) (spec.StateType ps) n :=
  Region.ofAlgorithm (OptimizerIs spec hdisc cfg)

/-- Region of continuous-time setups whose algorithm is realized by a `.gradientFlow` spec. -/
def optimizerIsContinuousRegion {ps : List Shape}
    (spec : OptimizerSpec) (hcont : spec.update = .gradientFlow) :
    Region X Y O (TensorPack ℝ ps) (TensorPack ℝ ps) ℝ≥0 D :=
  Region.ofAlgorithm (OptimizerIsContinuous spec hcont)

theorem deterministicInitRegion_subset_initLawRegion (u₀ : U) :
    (deterministicInitRegion u₀ : Region X Y O Θ U T D) ⊆ initLawRegion (Measure.dirac u₀) :=
  fun _ h => h

theorem optimizerIsContinuousRegion_subset_isContinuousTimeRegion {ps : List Shape}
    (spec : OptimizerSpec) (hcont : spec.update = .gradientFlow) :
    (optimizerIsContinuousRegion spec hcont :
      Region X Y O (TensorPack ℝ ps) (TensorPack ℝ ps) ℝ≥0 D) ⊆
      isContinuousTimeRegion :=
  fun _ h => (OptimizerIsContinuous.isContinuousTime h).1

theorem algoEquivariantRegion_subset_initInvariantRegion {G : Type*} [Nonempty D]
    (actD : G → D → D) (actU : G → U → U) :
    (algoEquivariantRegion actD actU : Region X Y O Θ U T D) ⊆ initInvariantRegion actU :=
  fun _ h => AlgoEquivariant.initInvariant h

end RegionBridges

end OpenTheory.Assumptions.Learner.Optimizer
