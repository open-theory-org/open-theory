import Objects.Setup
import Objects.Derived
import Objects.Architecture.Sequence
import Objects.Optimizer.Spec
import Assumptions.Lattice
import Assumptions.Learner.Objective
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-! # Cross-Axis Joint Assumptions (`Assumptions/Joint.lean`)

Layer 3 (`Assumptions.Joint`) formalizes all genuinely cross-axis learning-system assumptions
combining World, Architecture, Optimizer, and Objective axes over `Objects.Setup`,
`Objects.Derived`, `Objects.Architecture.CostVector`, and `Objects.Optimizer.ABCParam`:

1. **Cross-axis realizability, interpolation & landscape regularity**:
   `WellPosed`, `Realizable`, `ExactRealizable`, `ZeroLossRealizable`, `Interpolation`,
   `UniformInterpolation`, `PopLossSmooth`, `EmpLossSmooth`, `PopLossConvex`, `EmpLossConvex`,
   `PopLossStronglyConvex`, `EmpLossStronglyConvex`, `PopLossPL`, `EmpLossPL`,
   `LocalQuadraticBound`, **anisotropic coordinate smoothness & preconditioned PL**
   (`AnisotropicEmpSmooth`, `PreconditionedEmpPL` + proved diagonal-preconditioned contraction
   `AnisotropicEmpSmooth.diag_step_contraction`, `S2-GAP-2`), and **singular learning theory**
   (`NormalCrossingSingularity`, `HasFiniteRLCT`, `HasFiniteRLCTWithMult`, `SingularRegularity`
   with improper-prior `IsProperPosterior` soundness, `S2-GAP-5`);
2. **Parameterization & scaling regimes (`S2-GAP-2`, `S2-GAP-3`)**:
   `ABCParamRegime`, `NTKLazyAt`, `NTKLazyRegime`, `MuPFeatureRegime` (+ proved regime
   incompatibility `not_ntkLazy_and_mupFeature`), `Overparameterized`, `SetupOverparameterized`,
   `ArchOverparameterized`, `ResourceBounded`, `HasPowerLaw`, `ComputeOptimalScaling` (over
   `CostVector.activeParams` and `CostVector.activeFlops`), and decoupled `SurrogatePair` (`Δ_eval`);
3. **Algorithmic stability & pure differential privacy on `CoupledSetup`** (general measurable
   spaces, zero `[Fintype]`):
   `ReplaceOneNeighbor` (with symmetry `replaceOneNeighbor_symm`), `UniformLossStable`,
   `UniformReplaceOneStable` (exact equivalence `uniformReplaceOneStable_iff_uniformLossStable`),
   `CoupledUniformLossStable`, `OnAverageStable`, `PureDP`, `PureDPKernel`, `ReplaceOnePureDP`,
   post-processing invariance (`pureDP_postprocess`), sequential product composition
   (`pureDP_prod`), and general-space **`pureDP_implies_uniformLossStable`** /
   **`pureDPKernel_implies_uniformLossStable`** / **`replaceOnePureDP_implies_uniformReplaceOneStable`**;
4. **`Assumptions.Lattice.Region` constructors** lifting every joint condition cleanly onto the
   Assumption Lattice with monotonicity and inclusion theorems.

Uses `namespace OpenTheory.Assumptions.Joint` cleanly with zero legacy `Assumptions.*` imports.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open OpenTheory.Objects OpenTheory.Objects.Derived OpenTheory.Objects.Architecture
open OpenTheory.Objects.Optimizer OpenTheory.Assumptions.Lattice
open OpenTheory.Assumptions.Learner.Objective
open scoped ENNReal NNReal RealInnerProductSpace BigOperators

namespace OpenTheory.Assumptions.Joint

/-! ## 1. Cross-Axis Realizability, Interpolation & Landscape Regularity -/

section RealizabilityAndLandscape

variable {X Y O Θ U T D : Type*} [Zero T]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]

/-- Cross-axis well-posedness lifted from `Objects.Setup.WellPosed`. -/
abbrev WellPosed [MeasurableSpace Θ] (s : Setup X Y O Θ U T D) : Prop :=
  s.WellPosed

/-- Cross-axis realizability: the model class matches the Bayes risk (`ennClassRisk = ennBayesRisk`). -/
def Realizable [MeasurableSpace O] (s : Setup X Y O Θ U T D) : Prop :=
  ennClassRisk s = ennBayesRisk s

/-- Exact (attained) realizability: some parameter `θ` achieves the Bayes risk. -/
def ExactRealizable [MeasurableSpace O] (s : Setup X Y O Θ U T D) : Prop :=
  ∃ θ : Θ, ennRisk s θ = ennBayesRisk s

/-- Zero-loss realizability: some parameter `θ` achieves zero population risk. -/
def ZeroLossRealizable (s : Setup X Y O Θ U T D) : Prop :=
  (zeroPopLossSet s).Nonempty

/-- Empirical interpolation on sample `d`: some parameter achieves zero empirical risk on `d`. -/
def Interpolation (s : Setup X Y O Θ U T D) {n : ℕ} (d : Fin n → X × Y) : Prop :=
  (zeroEmpLossSet s d).Nonempty

/-- Almost-sure empirical interpolation under batch sampling. -/
def UniformInterpolation {n : ℕ} (s : BatchSetup X Y O Θ U n) : Prop :=
  ∀ᵐ d ∂s.sampling, Interpolation s d

/-- Attained realizability implies class realizability whenever all predictors are measurable. -/
theorem ExactRealizable.realizable [MeasurableSpace O] {s : Setup X Y O Θ U T D}
    (hmeas : ∀ θ, Measurable (s.model θ)) (h : ExactRealizable s) :
    Realizable s := by
  obtain ⟨θ, hθ⟩ := h
  refine le_antisymm ?_ (ennBayesRisk_le_ennClassRisk s hmeas)
  calc ennClassRisk s
      ≤ ennRisk s θ := ennClassRisk_le_ennRisk s θ
    _ = ennBayesRisk s := hθ

/-- Zero-loss realizability implies both `ExactRealizable` and `Realizable` (under measurable
predictors). -/
theorem ZeroLossRealizable.exactRealizable [MeasurableSpace O] {s : Setup X Y O Θ U T D}
    (hmeas : ∀ θ, Measurable (s.model θ)) (h : ZeroLossRealizable s) :
    ExactRealizable s := by
  obtain ⟨θ, hθ⟩ := h
  refine ⟨θ, le_antisymm ?_ (ennBayesRisk_le_ennRisk s θ (hmeas θ))⟩
  have hzero : ennRisk s θ = 0 := hθ
  rw [hzero]
  exact bot_le

theorem ZeroLossRealizable.realizable [MeasurableSpace O] {s : Setup X Y O Θ U T D}
    (hmeas : ∀ θ, Measurable (s.model θ)) (h : ZeroLossRealizable s) :
    Realizable s :=
  (h.exactRealizable hmeas).realizable hmeas

/-- Empirical interpolation implies nonemptiness of the global empirical-minimizer set. -/
theorem Interpolation.empMinSet_nonempty {s : Setup X Y O Θ U T D} {n : ℕ}
    {d : Fin n → X × Y} (h : Interpolation s d) :
    (empMinSet s d).Nonempty :=
  Set.Nonempty.mono (zeroEmpLossSet_subset_empMinSet s d) h

/-! ### Population and Empirical Objective Smoothness, Convexity, Strong Convexity & PL -/

/-- Population risk viewed as a finite `EReal`-valued parameter objective. -/
def popObj (s : Setup X Y O Θ U T D) : Θ → EReal :=
  fun θ => (realRisk s θ : EReal)

/-- Empirical risk on sample `d` viewed as a finite `EReal`-valued parameter objective. -/
def empObj (s : Setup X Y O Θ U T D) {n : ℕ} (d : Fin n → X × Y) : Θ → EReal :=
  fun θ => (realEmpRisk s d θ : EReal)

@[simp]
theorem objReal_popObj (s : Setup X Y O Θ U T D) (θ : Θ) :
    objReal (popObj s) θ = realRisk s θ :=
  EReal.toReal_coe (realRisk s θ)

@[simp]
theorem objReal_empObj (s : Setup X Y O Θ U T D) {n : ℕ} (d : Fin n → X × Y) (θ : Θ) :
    objReal (empObj s d) θ = realEmpRisk s d θ :=
  EReal.toReal_coe (realEmpRisk s d θ)

section HilbertLandscape

variable {E : Type*}

/-- Population loss is `L`-smooth on Hilbert parameter space `E`. -/
def PopLossSmooth [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (L : ℝ≥0) (s : Setup X Y O E U T D) : Prop :=
  LSmooth L (popObj s)

/-- Empirical loss on sample `d` is `L`-smooth on Hilbert parameter space `E`. -/
def EmpLossSmooth [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (L : ℝ≥0) (s : Setup X Y O E U T D) {n : ℕ} (d : Fin n → X × Y) : Prop :=
  LSmooth L (empObj s d)

/-- Population loss is convex on parameter space `E`. -/
def PopLossConvex [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Setup X Y O E U T D) : Prop :=
  ConvexOn ℝ Set.univ (realRisk s)

/-- Empirical loss on sample `d` is convex on parameter space `E`. -/
def EmpLossConvex [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Setup X Y O E U T D) {n : ℕ} (d : Fin n → X × Y) : Prop :=
  ConvexOn ℝ Set.univ (realEmpRisk s d)

/-- Population loss is `μ`-strongly convex on normed parameter space `E`. -/
def PopLossStronglyConvex [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : ℝ) (s : Setup X Y O E U T D) : Prop :=
  StronglyConvex μ (popObj s)

/-- Empirical loss on sample `d` is `μ`-strongly convex on normed parameter space `E`. -/
def EmpLossStronglyConvex [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : ℝ) (s : Setup X Y O E U T D) {n : ℕ} (d : Fin n → X × Y) : Prop :=
  StronglyConvex μ (empObj s d)

/-- Population loss satisfies the `μ`-Polyak–Łojasiewicz (PL) condition on Hilbert space `E`. -/
def PopLossPL [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (μ : ℝ) (s : Setup X Y O E U T D) : Prop :=
  PLCondition μ (popObj s)

/-- Empirical loss on sample `d` satisfies the `μ`-PL condition on Hilbert space `E`. -/
def EmpLossPL [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (μ : ℝ) (s : Setup X Y O E U T D) {n : ℕ} (d : Fin n → X × Y) : Prop :=
  PLCondition μ (empObj s d)

/-- Local quadratic growth around `θstar` within radius `r`. -/
def LocalQuadraticBound [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (θstar : E) (r : ℝ) (s : Setup X Y O E U T D) : Prop :=
  ∀ θ : E, ‖θ - θstar‖ ≤ r → c * ‖θ - θstar‖ ^ 2 ≤ realRisk s θ - realRisk s θstar

theorem PopLossSmooth.mono [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {L₁ L₂ : ℝ≥0} {s : Setup X Y O E U T D} (h : PopLossSmooth L₁ s) (hle : L₁ ≤ L₂) :
    PopLossSmooth L₂ s :=
  ⟨h.finite, h.differentiable, h.grad_lipschitz.weaken hle⟩

theorem EmpLossSmooth.mono [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {L₁ L₂ : ℝ≥0} {s : Setup X Y O E U T D} {n : ℕ} {d : Fin n → X × Y}
    (h : EmpLossSmooth L₁ s d) (hle : L₁ ≤ L₂) :
    EmpLossSmooth L₂ s d :=
  ⟨h.finite, h.differentiable, h.grad_lipschitz.weaken hle⟩

/-- Descent lemma for `PopLossSmooth L s`. -/
theorem PopLossSmooth.quadratic_upper_bound [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {L : ℝ≥0} {s : Setup X Y O E U T D} (h : PopLossSmooth L s) (x y : E) :
    realRisk s y ≤
      realRisk s x + ⟪gradient (realRisk s) x, y - x⟫ + ((L : ℝ) / 2) * ‖y - x‖ ^ 2 := by
  have hq := LSmooth.quadratic_upper_bound h x y
  have hfn : objReal (popObj s) = realRisk s := funext (objReal_popObj s)
  simpa only [hfn] using hq

/-- Descent lemma for `EmpLossSmooth L s d`. -/
theorem EmpLossSmooth.quadratic_upper_bound [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {L : ℝ≥0} {s : Setup X Y O E U T D} {n : ℕ} {d : Fin n → X × Y}
    (h : EmpLossSmooth L s d) (x y : E) :
    realEmpRisk s d y ≤
      realEmpRisk s d x + ⟪gradient (realEmpRisk s d) x, y - x⟫ + ((L : ℝ) / 2) * ‖y - x‖ ^ 2 := by
  have hq := LSmooth.quadratic_upper_bound h x y
  have hfn : objReal (empObj s d) = realEmpRisk s d := funext (objReal_empObj s d)
  simpa only [hfn] using hq

/-- Differentiable `μ`-strongly convex population risk implies `μ`-PL (`μ > 0`). -/
theorem PopLossStronglyConvex.plCondition {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {μ : ℝ} {s : Setup X Y O E U T D}
    (hμ : 0 < μ) (h : PopLossStronglyConvex μ s) (hdiff : Differentiable ℝ (realRisk s)) :
    PopLossPL μ s := by
  have hfn : objReal (popObj s) = realRisk s := funext (objReal_popObj s)
  exact StronglyConvex.plCondition (obj := popObj s) hμ h (by rwa [hfn])

/-- Differentiable `μ`-strongly convex empirical risk implies `μ`-PL (`μ > 0`). -/
theorem EmpLossStronglyConvex.plCondition {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {μ : ℝ} {s : Setup X Y O E U T D} {n : ℕ} {d : Fin n → X × Y}
    (hμ : 0 < μ) (h : EmpLossStronglyConvex μ s d) (hdiff : Differentiable ℝ (realEmpRisk s d)) :
    EmpLossPL μ s d := by
  have hfn : objReal (empObj s d) = realEmpRisk s d := funext (objReal_empObj s d)
  exact StronglyConvex.plCondition (obj := empObj s d) hμ h (by rwa [hfn])

theorem PopLossPL.mono [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ₁ μ₂ : ℝ} {s : Setup X Y O E U T D} (h : PopLossPL μ₁ s) (hle : μ₂ ≤ μ₁) :
    PopLossPL μ₂ s := by
  refine ⟨h.finite, h.differentiable, h.bddBelow, fun θ => ?_⟩
  have hnonneg : 0 ≤ objReal (popObj s) θ - sInf (Set.range (objReal (popObj s))) :=
    sub_nonneg.mpr (csInf_le h.bddBelow ⟨θ, rfl⟩)
  calc 2 * μ₂ * (objReal (popObj s) θ - sInf (Set.range (objReal (popObj s))))
      ≤ 2 * μ₁ * (objReal (popObj s) θ - sInf (Set.range (objReal (popObj s)))) :=
        mul_le_mul_of_nonneg_right (by linarith) hnonneg
    _ ≤ ‖gradient (objReal (popObj s)) θ‖ ^ 2 := h.pl_ineq θ

theorem EmpLossPL.mono [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ₁ μ₂ : ℝ} {s : Setup X Y O E U T D} {n : ℕ} {d : Fin n → X × Y}
    (h : EmpLossPL μ₁ s d) (hle : μ₂ ≤ μ₁) :
    EmpLossPL μ₂ s d := by
  refine ⟨h.finite, h.differentiable, h.bddBelow, fun θ => ?_⟩
  have hnonneg : 0 ≤ objReal (empObj s d) θ - sInf (Set.range (objReal (empObj s d))) :=
    sub_nonneg.mpr (csInf_le h.bddBelow ⟨θ, rfl⟩)
  calc 2 * μ₂ * (objReal (empObj s d) θ - sInf (Set.range (objReal (empObj s d))))
      ≤ 2 * μ₁ * (objReal (empObj s d) θ - sInf (Set.range (objReal (empObj s d)))) :=
        mul_le_mul_of_nonneg_right (by linarith) hnonneg
    _ ≤ ‖gradient (objReal (empObj s d)) θ‖ ^ 2 := h.pl_ineq θ

end HilbertLandscape

/-! ### Anisotropic Coordinate Smoothness & Preconditioned PL (`S2-GAP-2`) -/

section AnisotropicAndPreconditioned

variable {ι : Type*} [Fintype ι]

/-- Coordinatewise anisotropic empirical smoothness (`S2-GAP-2`) via `Objects.Derived.AnisotropicSmoothAt`. -/
def AnisotropicEmpSmooth (S : ι → ℝ) (s : Setup X Y O (EuclideanSpace ℝ ι) U T D)
    {n : ℕ} (d : Fin n → X × Y) : Prop :=
  ∀ u g : EuclideanSpace ℝ ι, HasParamGrad (realEmpRisk s d) g u →
    AnisotropicSmoothAt (realEmpRisk s d) u g S

/-- Coordinatewise preconditioned empirical PL inequality (`S2-GAP-2`) via
`Objects.Derived.PreconditionedPL`. -/
def PreconditionedEmpPL (S : ι → ℝ) (μ_P floor : ℝ)
    (s : Setup X Y O (EuclideanSpace ℝ ι) U T D) {n : ℕ} (d : Fin n → X × Y) : Prop :=
  PreconditionedPL (realEmpRisk s d) S μ_P floor

/-- **One-step diagonal-preconditioned contraction (`S2-GAP-2`)**: combining `AnisotropicEmpSmooth S`
and `PreconditionedEmpPL S μ_P floor` with step size `η i = (S i)⁻¹` yields exact linear
contraction `L(u_next) - floor ≤ (1 - μ_P) * (L(u) - floor)`. -/
theorem AnisotropicEmpSmooth.diag_step_contraction
    {S : ι → ℝ} {μ_P floor : ℝ}
    {s : Setup X Y O (EuclideanSpace ℝ ι) U T D} {n : ℕ} {d : Fin n → X × Y}
    (hS : ∀ i, 0 < S i)
    (hsmooth : AnisotropicEmpSmooth S s d)
    (hpl : PreconditionedEmpPL S μ_P floor s d)
    {u g : EuclideanSpace ℝ ι} (hg : HasParamGrad (realEmpRisk s d) g u) :
    realEmpRisk s d (WithLp.toLp 2 (fun i => u i - (S i)⁻¹ * g i)) - floor ≤
      (1 - μ_P) * (realEmpRisk s d u - floor) := by
  have hdesc := hsmooth u g hg (fun i => (S i)⁻¹)
  have hterm : ∀ i : ι, S i * ((S i)⁻¹) ^ 2 * (g i) ^ 2 = (g i) ^ 2 / S i := by
    intro i
    have hne : S i ≠ 0 := ne_of_gt (hS i)
    field_simp [hne]
  have hterm1 : ∀ i : ι, (S i)⁻¹ * (g i) ^ 2 = (g i) ^ 2 / S i := by
    intro i
    rw [div_eq_inv_mul]
  simp_rw [hterm, hterm1] at hdesc
  have hpl_u := hpl u g hg
  linarith

end AnisotropicAndPreconditioned

/-! ### Singular Learning Theory & Bayesian Regularity (`S2-GAP-5`) -/

section SingularTheory

/-- Canonical normal-crossing monomial singularity on a local coordinate chart `U ⊆ Fin d → ℝ`
(`S2-GAP-5`, Watanabe resolution-of-singularities normal form). -/
def NormalCrossingSingularity {d : ℕ} (K : (Fin d → ℝ) → ℝ) (U : Set (Fin d → ℝ))
    (k : Fin d → ℕ) : Prop :=
  ∀ w ∈ U, ∃ c : ℝ, 0 < c ∧ K w = c * ∏ i : Fin d, (w i) ^ (2 * k i)

/-- Strictly positive finite Real Log Canonical Threshold (RLCT) `λ > 0`. -/
def HasFiniteRLCT {E : Type*} [MeasurableSpace E] (K φ : E → ℝ) (prior : Measure E)
    (lam : ℝ) : Prop :=
  0 < lam ∧ IsRLCT K φ prior lam

/-- Strictly positive finite RLCT `(λ, m)` with Watanabe asymptotic multiplicity `m ≥ 1`. -/
def HasFiniteRLCTWithMult {E : Type*} [MeasurableSpace E] (K φ : E → ℝ) (prior : Measure E)
    (lam : ℝ) (m : ℕ) : Prop :=
  0 < lam ∧ IsRLCTWithMult K φ prior lam m

/-- Full singular learning-theory regularity bundle supporting σ-finite improper priors guarded by
`IsProperPosterior K prior β` (`S2-GAP-5`). -/
structure SingularRegularity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (K φ : E → ℝ) (prior : Measure E) (β lam : ℝ) : Prop where
  analytic : AnalyticOnNhd ℝ K Set.univ
  nonneg : ∀ w, 0 ≤ K w
  proper : IsProperPosterior K prior β
  rlct : HasFiniteRLCT K φ prior lam

theorem HasFiniteRLCT.unique {E : Type*} [MeasurableSpace E] {K φ : E → ℝ} {prior : Measure E}
    {lam₁ lam₂ : ℝ} (h₁ : HasFiniteRLCT K φ prior lam₁) (h₂ : HasFiniteRLCT K φ prior lam₂) :
    lam₁ = lam₂ :=
  IsRLCT.unique h₁.2 h₂.2 h₁.1.le h₂.1.le

theorem HasFiniteRLCTWithMult.hasFiniteRLCT {E : Type*} [MeasurableSpace E]
    {K φ : E → ℝ} {prior : Measure E} {lam : ℝ} {m : ℕ}
    (h : HasFiniteRLCTWithMult K φ prior lam m) :
    HasFiniteRLCT K φ prior lam :=
  ⟨h.1, h.2.1⟩

/-- Every `SingularRegularity` bundle certifies a genuine probability Gibbs posterior (without
requiring `[IsProbabilityMeasure prior]`). -/
theorem SingularRegularity.isProbabilityMeasure_gibbsPosterior {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {K φ : E → ℝ} {prior : Measure E} {β lam : ℝ}
    (h : SingularRegularity K φ prior β lam) :
    IsProbabilityMeasure (gibbsPosterior K prior β) :=
  OpenTheory.Objects.Derived.isProbabilityMeasure_gibbsPosterior h.proper

/-- Every `SingularRegularity` bundle yields finite free energy `F(β) = -log Z(β)`. -/
theorem SingularRegularity.freeEnergy_eq_neg_log {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {K φ : E → ℝ} {prior : Measure E} {β lam : ℝ}
    (h : SingularRegularity K φ prior β lam) :
    freeEnergy K prior β = ((-Real.log (partitionFn K prior β).toReal : ℝ) : EReal) :=
  freeEnergy_eq_neg_log_of_isProperPosterior h.proper

end SingularTheory

end RealizabilityAndLandscape

/-! ## 2. Parameterization (`ABCParam`), Overparameterization & Compute-Optimal Scaling -/

section ScalingAndParameterization

/-- Quantitative Yang–Hu `ABCParam` regime attached to a width-indexed `FamilySetup` (`S2-GAP-2`). -/
structure ABCParamRegime {ι : Type*} (F : FamilySetup ι) where
  width : ι → ℝ
  shapes : ι → List Spec.Shape
  abc : ∀ i, ABCParam (shapes i)
  width_pos : ∀ᶠ i in F.indexFilter, 0 < width i
  width_tendsto : Tendsto width F.indexFilter atTop

/-- Single-setup NTK lazy-linearization accuracy bound via `Objects.Derived.tangentLinearizedPredictor`. -/
def NTKLazyAt {E X' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → X' → ℝ) (θ₀ θt : E) (ε : ℝ) : Prop :=
  ∀ x : X', |f θt x - tangentLinearizedPredictor f θ₀ (θt - θ₀) x| ≤ ε

/-- **NTK Lazy Regime (`S2-GAP-2`)**: width-indexed `ABCParam.ntk` scaling paired with vanishing
kernel/feature drift along `F.indexFilter`. -/
structure NTKLazyRegime {ι : Type*} (F : FamilySetup ι) (kernelDrift : ι → ℝ) : Prop where
  regime : Nonempty (ABCParamRegime F)
  uses_ntk : ∀ (r : ABCParamRegime F), ∀ᶠ i in F.indexFilter, r.abc i = ABCParam.ntk (r.shapes i)
  drift_vanishes : Tendsto kernelDrift F.indexFilter (𝓝 0)

/-- **μP Feature-Learning Regime (`S2-GAP-2`)**: width-indexed `ABCParam.mup` / `mupAbsorbed`
scaling paired with non-vanishing `Θ(1)` feature update scale along `F.indexFilter`. -/
structure MuPFeatureRegime {ι : Type*} (F : FamilySetup ι) (featureUpdate : ι → ℝ) : Prop where
  regime : Nonempty (ABCParamRegime F)
  uses_mup : ∀ (r : ABCParamRegime F), ∀ᶠ i in F.indexFilter,
    r.abc i = ABCParam.mup (r.shapes i) ∨ r.abc i = ABCParam.mupAbsorbed (r.shapes i)
  feature_theta_one : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
    ∀ᶠ i in F.indexFilter, c₁ ≤ featureUpdate i ∧ featureUpdate i ≤ c₂

/-- **Regime separation (`NTK Lazy` vs `μP Feature Learning`)**: along any nontrivial limit filter,
a scaling family cannot simultaneously have vanishing drift (`→ 0`) and `Θ(1)` feature updates
(`≥ c₁ > 0` eventually) for the same observable. -/
theorem not_ntkLazy_and_mupFeature {ι : Type*} {F : FamilySetup ι}
    [hnb : F.indexFilter.NeBot] {obs : ι → ℝ}
    (hntk : NTKLazyRegime F obs) (hmup : MuPFeatureRegime F obs) : False := by
  obtain ⟨c₁, _, hc₁, _, hev_ge⟩ := hmup.feature_theta_one
  have hev_lt : ∀ᶠ i in F.indexFilter, obs i < c₁ := by
    have hball : ∀ᶠ i in F.indexFilter, obs i ∈ Set.Iio c₁ :=
      hntk.drift_vanishes.eventually (Iio_mem_nhds hc₁)
    exact hball
  have hboth : ∀ᶠ i in F.indexFilter, (c₁ ≤ obs i ∧ obs i < c₁) :=
    (hev_ge.and hev_lt).mono fun _ h => ⟨h.1.1, h.2⟩
  obtain ⟨i, hge, hlt⟩ := hboth.exists
  exact not_lt_of_ge hge hlt

/-- Overparameterization predicate (`sampleCount < paramDim`). -/
def Overparameterized (paramDim sampleCount : ℕ) : Prop :=
  sampleCount < paramDim

/-- Finite-dimensional Hilbert setup overparameterization (`n < finrank ℝ E`). -/
def SetupOverparameterized {X Y O E U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} (_s : BatchSetup X Y O E U n) : Prop :=
  Overparameterized (Module.finrank ℝ E) n

/-- Grammar-architecture overparameterization (`n < Arch.numParams ps`). -/
def ArchOverparameterized (ps : List Spec.Shape) (n : ℕ) : Prop :=
  Overparameterized (Arch.numParams ps) n

/-- Multi-resource cost budget using `Objects.Architecture.CostVector` (`S2-GAP-3`). -/
def ResourceBounded (cost budget : CostVector) : Prop :=
  cost ≤ budget ∧ cost.ActiveLeTotal

theorem ResourceBounded.mono {cost budget₁ budget₂ : CostVector}
    (h : ResourceBounded cost budget₁) (hle : budget₁ ≤ budget₂) :
    ResourceBounded cost budget₂ :=
  ⟨h.1.trans hle, h.2⟩

theorem ResourceBounded.activeParams_le_params {cost budget : CostVector}
    (h : ResourceBounded cost budget) : cost.activeParams ≤ cost.params :=
  h.2.1

theorem ResourceBounded.activeFlops_le_totalFlops {cost budget : CostVector}
    (h : ResourceBounded cost budget) : cost.activeFlops ≤ cost.totalFlops :=
  h.2.2

/-- Asymptotic power-law decay `obs i / (scale i) ^ (-α) → c` along filter `F`. -/
def HasPowerLaw {ι : Type*} (F : Filter ι) (obs scale : ι → ℝ) (α c : ℝ) : Prop :=
  Tendsto (fun i => obs i / (scale i) ^ (-α)) F (𝓝 c)

/-- **Compute-Optimal Scaling Regime (`S2-GAP-3`)**: tracks `CostVector.activeParams` and
`CostVector.activeFlops` explicitly (supporting both dense models and sparse MoE architectures)
with Chinchilla-style active-FLOP scaling and excess-loss power-law decomposition. -/
structure ComputeOptimalScaling {ι : Type*} (F : Filter ι)
    (cost : ι → CostVector) (dataTokens : ι → ℝ≥0∞) (lossCurve : ι → ℝ)
    (αN αD cN cD lossInf : ℝ) : Prop where
  active_le_total : ∀ i, (cost i).ActiveLeTotal
  exponents_pos : 0 < αN ∧ 0 < αD
  coeffs_pos : 0 < cN ∧ 0 < cD
  flop_scaling : ∃ k_flop : ℝ, 0 < k_flop ∧
    ∀ᶠ i in F, ((cost i).activeFlops).toReal =
      k_flop * ((cost i).activeParams).toReal * (dataTokens i).toReal
  loss_asymptotic :
    Tendsto
      (fun i => lossCurve i - lossInf -
        (cN * (((cost i).activeParams).toReal) ^ (-αN) +
         cD * ((dataTokens i).toReal) ^ (-αD)))
      F (𝓝 0)

/-- Decoupled surrogate-to-evaluation risk domination (`Δ_eval`). -/
def SurrogatePair {X Y O Θ U T D : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]
    (s : Setup X Y O Θ U T D) (evalLoss : O → Y → ℝ≥0∞) (C : ℝ≥0∞) : Prop :=
  ∀ θ : Θ, evalEnnRisk s evalLoss θ ≤ C * ennRisk s θ

/-- Pointwise domination of `evalLoss` by `C * loss` (with finite `C ≠ ⊤`) implies
`SurrogatePair s evalLoss C`. -/
theorem SurrogatePair.of_pointwise {X Y O Θ U T D : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]
    {s : Setup X Y O Θ U T D} {evalLoss : O → Y → ℝ≥0∞} {C : ℝ≥0∞}
    (hC : C ≠ ⊤)
    (hpt : ∀ o y, evalLoss o y ≤ C * (s.loss o y).toENNReal) :
    SurrogatePair s evalLoss C := by
  intro θ
  unfold evalEnnRisk ennRisk pointLossENN pointLoss
  calc ∫⁻ z, evalLoss (s.model θ z.1) z.2 ∂(dataLaw s)
      ≤ ∫⁻ z, C * (s.loss (s.model θ z.1) z.2).toENNReal ∂(dataLaw s) :=
        lintegral_mono fun z => hpt (s.model θ z.1) z.2
    _ = C * ∫⁻ z, (s.loss (s.model θ z.1) z.2).toENNReal ∂(dataLaw s) :=
        lintegral_const_mul' C _ hC

end ScalingAndParameterization

/-! ## 3. Algorithmic Stability & Differential Privacy on `CoupledSetup` -/

section StabilityAndPrivacy

/-- Replace-one dataset neighbor relation on `Fin n → Z`. -/
def ReplaceOneNeighbor {n : ℕ} {Z : Type*} (d₁ d₂ : Fin n → Z) : Prop :=
  ∃ (i : Fin n) (z' : Z), d₂ = Function.update d₁ i z'

theorem replaceOneNeighbor_symm {n : ℕ} {Z : Type*} {d₁ d₂ : Fin n → Z}
    (h : ReplaceOneNeighbor d₁ d₂) : ReplaceOneNeighbor d₂ d₁ := by
  obtain ⟨i, z', rfl⟩ := h
  refine ⟨i, d₁ i, ?_⟩
  rw [Function.update_idem, Function.update_eq_self]

/-- **Uniform loss stability** on an arbitrary dataset neighbor relation `neighbor`. -/
def UniformLossStable {D Z Θ : Type*} (neighbor : D → D → Prop)
    (A : D → Θ) (loss : Θ → Z → ℝ) (β : ℝ) : Prop :=
  ∀ d₁ d₂, neighbor d₁ d₂ → ∀ z : Z, |loss (A d₁) z - loss (A d₂) z| ≤ β

/-- **Bousquet–Elisseeff replace-one uniform loss stability** on fixed-`n` datasets. -/
def UniformReplaceOneStable {n : ℕ} {Z Θ : Type*}
    (A : (Fin n → Z) → Θ) (loss : Θ → Z → ℝ) (β : ℝ) : Prop :=
  ∀ (d : Fin n → Z) (i : Fin n) (z' z : Z),
    |loss (A d) z - loss (A (Function.update d i z')) z| ≤ β

/-- Exact equivalence between `UniformReplaceOneStable` and `UniformLossStable ReplaceOneNeighbor`. -/
theorem uniformReplaceOneStable_iff_uniformLossStable {n : ℕ} {Z Θ : Type*}
    (A : (Fin n → Z) → Θ) (loss : Θ → Z → ℝ) (β : ℝ) :
    UniformReplaceOneStable A loss β ↔ UniformLossStable ReplaceOneNeighbor A loss β := by
  constructor
  · rintro h d₁ d₂ ⟨i, z', rfl⟩ z
    exact h d₁ i z' z
  · intro h d i z' z
    exact h d (Function.update d i z') ⟨i, z', rfl⟩ z

theorem uniformLossStable_mono {D Z Θ : Type*} {neighbor : D → D → Prop}
    {A : D → Θ} {loss : Θ → Z → ℝ} {β₁ β₂ : ℝ}
    (h : UniformLossStable neighbor A loss β₁) (hle : β₁ ≤ β₂) :
    UniformLossStable neighbor A loss β₂ :=
  fun d₁ d₂ hnb z => (h d₁ d₂ hnb z).trans hle

theorem uniformReplaceOneStable_mono {n : ℕ} {Z Θ : Type*}
    {A : (Fin n → Z) → Θ} {loss : Θ → Z → ℝ} {β₁ β₂ : ℝ}
    (h : UniformReplaceOneStable A loss β₁) (hle : β₁ ≤ β₂) :
    UniformReplaceOneStable A loss β₂ :=
  fun d i z' z => (h d i z' z).trans hle

theorem uniformLossStable_anti_neighbor {D Z Θ : Type*} {nb₁ nb₂ : D → D → Prop}
    {A : D → Θ} {loss : Θ → Z → ℝ} {β : ℝ}
    (h : UniformLossStable nb₂ A loss β) (himp : ∀ d₁ d₂, nb₁ d₁ d₂ → nb₂ d₁ d₂) :
    UniformLossStable nb₁ A loss β :=
  fun d₁ d₂ hnb z => h d₁ d₂ (himp d₁ d₂ hnb) z

/-- Noise-conditioned uniform loss stability on `Objects.CoupledSetup`. -/
def CoupledUniformLossStable {X Y O Θ U T D Ω : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    [MeasurableSpace D] [MeasurableSpace Ω]
    (c : CoupledSetup X Y O Θ U T D Ω) (β : ℝ) : Prop :=
  ∀ ω : Ω, UniformLossStable c.neighbor (c.train ω) (pointLossReal c.base) β

/-- On-average stability on `Objects.CoupledSetup`: expected risk difference across coupled
neighboring dataset draws is bounded by `β`. -/
def OnAverageStable {X Y O Θ U T D Ω : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    [MeasurableSpace D] [MeasurableSpace Ω]
    (c : CoupledSetup X Y O Θ U T D Ω) (β : ℝ) : Prop :=
  ∀ ω : Ω,
    |∫ p, (realRisk c.base (c.train ω p.1) - realRisk c.base (c.train ω p.2)) ∂c.coupledData| ≤ β

theorem OnAverageStable.mono {X Y O Θ U T D Ω : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    [MeasurableSpace D] [MeasurableSpace Ω]
    {c : CoupledSetup X Y O Θ U T D Ω} {β₁ β₂ : ℝ}
    (h : OnAverageStable c β₁) (hle : β₁ ≤ β₂) :
    OnAverageStable c β₂ :=
  fun ω => (h ω).trans hle

/-- **Pure Differential Privacy (`ε`-DP)** on an arbitrary measurable parameter space `Θ` and
dataset neighbor relation `neighbor` (zero `[Fintype]` restriction). -/
def PureDP {D Θ : Type*} [MeasurableSpace Θ] (neighbor : D → D → Prop)
    (A : D → Measure Θ) (ε : ℝ) : Prop :=
  ∀ d₁ d₂, neighbor d₁ d₂ → ∀ E : Set Θ, MeasurableSet E →
    A d₁ E ≤ ENNReal.ofReal (Real.exp ε) * A d₂ E

/-- **Pure Differential Privacy for Markov Kernel Learners (`PureDPKernel`)** on general measurable
spaces. -/
def PureDPKernel {D Θ : Type*} [MeasurableSpace D] [MeasurableSpace Θ]
    (neighbor : D → D → Prop) (K : Kernel D Θ) (ε : ℝ) : Prop :=
  PureDP neighbor (fun d => K d) ε

/-- Replace-one pure differential privacy on fixed-`n` datasets. -/
def ReplaceOnePureDP {n : ℕ} {Z Θ : Type*} [MeasurableSpace Θ]
    (A : (Fin n → Z) → Measure Θ) (ε : ℝ) : Prop :=
  PureDP ReplaceOneNeighbor A ε

theorem pureDP_mono {D Θ : Type*} [MeasurableSpace Θ] {neighbor : D → D → Prop}
    {A : D → Measure Θ} {ε₁ ε₂ : ℝ} (h : PureDP neighbor A ε₁) (hle : ε₁ ≤ ε₂) :
    PureDP neighbor A ε₂ := by
  intro d₁ d₂ hnb E hE
  calc A d₁ E
      ≤ ENNReal.ofReal (Real.exp ε₁) * A d₂ E := h d₁ d₂ hnb E hE
    _ ≤ ENNReal.ofReal (Real.exp ε₂) * A d₂ E := by
        gcongr

/-- **Post-processing invariance of `PureDP`**: applying any measurable function `f` to the output
of an `ε`-DP mechanism remains `ε`-DP. -/
theorem pureDP_postprocess {D Θ Θ' : Type*} [MeasurableSpace Θ] [MeasurableSpace Θ']
    {neighbor : D → D → Prop} {A : D → Measure Θ} {ε : ℝ}
    (h : PureDP neighbor A ε) {f : Θ → Θ'} (hf : Measurable f) :
    PureDP neighbor (fun d => (A d).map f) ε := by
  intro d₁ d₂ hnb E hE
  rw [Measure.map_apply hf hE, Measure.map_apply hf hE]
  exact h d₁ d₂ hnb (f ⁻¹' E) (hE.preimage hf)

/-- **Basic sequential composition of `PureDP`** on independent product mechanisms: if `A₁` is
`ε₁`-DP and `A₂` is `ε₂`-DP (with σ-finite output measures), then `d ↦ (A₁ d).prod (A₂ d)` is
`(ε₁ + ε₂)`-DP. -/
theorem pureDP_prod {D Θ₁ Θ₂ : Type*} [MeasurableSpace Θ₁] [MeasurableSpace Θ₂]
    {neighbor : D → D → Prop} {A₁ : D → Measure Θ₁} {A₂ : D → Measure Θ₂}
    [∀ d, SFinite (A₁ d)] [∀ d, SFinite (A₂ d)]
    {ε₁ ε₂ : ℝ} (h₁ : PureDP neighbor A₁ ε₁) (h₂ : PureDP neighbor A₂ ε₂) :
    PureDP neighbor (fun d => (A₁ d).prod (A₂ d)) (ε₁ + ε₂) := by
  intro d₁ d₂ hnb E hE
  have hle₁ : A₁ d₁ ≤ ENNReal.ofReal (Real.exp ε₁) • A₁ d₂ := by
    rw [Measure.le_iff]
    intro s hs
    simpa [Measure.smul_apply, smul_eq_mul] using h₁ d₁ d₂ hnb s hs
  have hle₂ : A₂ d₁ ≤ ENNReal.ofReal (Real.exp ε₂) • A₂ d₂ := by
    rw [Measure.le_iff]
    intro s hs
    simpa [Measure.smul_apply, smul_eq_mul] using h₂ d₁ d₂ hnb s hs
  rw [Measure.prod_apply hE, Measure.prod_apply hE]
  have hinner : ∀ x : Θ₁,
      A₂ d₁ (Prod.mk x ⁻¹' E) ≤ ENNReal.ofReal (Real.exp ε₂) * A₂ d₂ (Prod.mk x ⁻¹' E) := by
    intro x
    exact h₂ d₁ d₂ hnb (Prod.mk x ⁻¹' E) (hE.preimage measurable_prodMk_left)
  calc ∫⁻ x, A₂ d₁ (Prod.mk x ⁻¹' E) ∂(A₁ d₁)
      ≤ ∫⁻ x, ENNReal.ofReal (Real.exp ε₂) * A₂ d₂ (Prod.mk x ⁻¹' E) ∂(A₁ d₁) :=
        lintegral_mono hinner
    _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp ε₂) * A₂ d₂ (Prod.mk x ⁻¹' E)
          ∂(ENNReal.ofReal (Real.exp ε₁) • A₁ d₂) :=
        lintegral_mono' hle₁ le_rfl
    _ = ENNReal.ofReal (Real.exp ε₁) *
          ∫⁻ x, ENNReal.ofReal (Real.exp ε₂) * A₂ d₂ (Prod.mk x ⁻¹' E) ∂(A₁ d₂) :=
        lintegral_smul_measure _ _
    _ = ENNReal.ofReal (Real.exp ε₁) *
          (ENNReal.ofReal (Real.exp ε₂) * ∫⁻ x, A₂ d₂ (Prod.mk x ⁻¹' E) ∂(A₁ d₂)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal (Real.exp (ε₁ + ε₂)) * ∫⁻ x, A₂ d₂ (Prod.mk x ⁻¹' E) ∂(A₁ d₂) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos ε₁).le, ← Real.exp_add]

/-- Helper: measure domination `μ ≤ c • ν` implies `∫ f dμ ≤ c * ∫ f dν` for bounded nonnegative
measurable `f` on any measurable space. -/
private lemma integral_le_of_measure_dom {Θ : Type*} [MeasurableSpace Θ]
    (μ ν : Measure Θ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {c B : ℝ} (hc : 0 ≤ c) (hdom : ∀ E : Set Θ, MeasurableSet E → μ E ≤ ENNReal.ofReal c * ν E)
    {f : Θ → ℝ} (hf_meas : Measurable f) (hf_bound : ∀ θ, 0 ≤ f θ ∧ f θ ≤ B) :
    ∫ θ, f θ ∂μ ≤ c * ∫ θ, f θ ∂ν := by
  have hle_meas : μ ≤ ENNReal.ofReal c • ν := by
    rw [Measure.le_iff]
    intro E hE
    simpa [Measure.smul_apply, smul_eq_mul] using hdom E hE
  have hint_μ : Integrable f μ :=
    Integrable.of_bound hf_meas.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun θ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf_bound θ).1]; exact (hf_bound θ).2)
  have hint_ν : Integrable f ν :=
    Integrable.of_bound hf_meas.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun θ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf_bound θ).1]; exact (hf_bound θ).2)
  have hlint :
      ∫⁻ θ, ENNReal.ofReal (f θ) ∂μ ≤ ENNReal.ofReal c * ∫⁻ θ, ENNReal.ofReal (f θ) ∂ν :=
    calc ∫⁻ θ, ENNReal.ofReal (f θ) ∂μ
        ≤ ∫⁻ θ, ENNReal.ofReal (f θ) ∂(ENNReal.ofReal c • ν) := lintegral_mono' hle_meas le_rfl
      _ = ENNReal.ofReal c * ∫⁻ θ, ENNReal.ofReal (f θ) ∂ν := lintegral_smul_measure _ _
  have hμ_eq := ofReal_integral_eq_lintegral_ofReal hint_μ
    (Filter.Eventually.of_forall fun θ => (hf_bound θ).1)
  have hν_eq := ofReal_integral_eq_lintegral_ofReal hint_ν
    (Filter.Eventually.of_forall fun θ => (hf_bound θ).1)
  rw [← hμ_eq, ← hν_eq, ← ENNReal.ofReal_mul hc] at hlint
  have hnn_μ : 0 ≤ ∫ θ, f θ ∂μ := integral_nonneg fun θ => (hf_bound θ).1
  have hnn_ν : 0 ≤ ∫ θ, f θ ∂ν := integral_nonneg fun θ => (hf_bound θ).1
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint
  rwa [ENNReal.toReal_ofReal hnn_μ, ENNReal.toReal_ofReal (mul_nonneg hc hnn_ν)] at hto

/-- **General-Space `PureDP → UniformLossStable`**: for ANY symmetric dataset neighbor relation
and ANY measurable space `Θ` (zero `[Fintype]` restriction), any `ε`-pure-DP probability learner
with `[0, B]`-bounded measurable loss induces a `B * (exp ε - 1)`-uniformly loss-stable expected
loss functional `(d, z) ↦ ∫ θ, loss θ z ∂(A d)`. -/
theorem pureDP_implies_uniformLossStable {D Z Θ : Type*} [MeasurableSpace Θ]
    {neighbor : D → D → Prop} (hsym : ∀ d₁ d₂, neighbor d₁ d₂ → neighbor d₂ d₁)
    (A : D → Measure Θ) [∀ d, IsProbabilityMeasure (A d)]
    (loss : Θ → Z → ℝ) {B ε : ℝ}
    (hε : 0 ≤ ε)
    (hmeas : ∀ z : Z, Measurable (fun θ : Θ => loss θ z))
    (hbound : ∀ θ z, 0 ≤ loss θ z ∧ loss θ z ≤ B)
    (hdp : PureDP neighbor A ε) :
    UniformLossStable neighbor A (fun (μ : Measure Θ) (z : Z) => ∫ θ, loss θ z ∂μ)
      (B * (Real.exp ε - 1)) := by
  have hexp_sub_nn : 0 ≤ Real.exp ε - 1 := sub_nonneg.mpr (Real.one_le_exp hε)
  have hdir : ∀ d₁ d₂, neighbor d₁ d₂ → ∀ z : Z,
      (∫ θ, loss θ z ∂(A d₁)) - (∫ θ, loss θ z ∂(A d₂)) ≤ B * (Real.exp ε - 1) := by
    intro d₁ d₂ hnb z
    have hmul := integral_le_of_measure_dom (A d₁) (A d₂)
      (Real.exp_pos ε).le (hdp d₁ d₂ hnb) (hmeas z) (fun θ => hbound θ z)
    have hleB : ∫ θ, loss θ z ∂(A d₂) ≤ B := by
      have hint : Integrable (fun θ => loss θ z) (A d₂) :=
        Integrable.of_bound (hmeas z).aestronglyMeasurable B
          (Filter.Eventually.of_forall fun θ => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hbound θ z).1]; exact (hbound θ z).2)
      have hmono := integral_mono hint (integrable_const B) (fun θ => (hbound θ z).2)
      simpa [Measure.real, measure_univ] using hmono
    calc (∫ θ, loss θ z ∂(A d₁)) - (∫ θ, loss θ z ∂(A d₂))
        ≤ (Real.exp ε - 1) * ∫ θ, loss θ z ∂(A d₂) := by linarith
      _ ≤ (Real.exp ε - 1) * B := mul_le_mul_of_nonneg_left hleB hexp_sub_nn
      _ = B * (Real.exp ε - 1) := mul_comm _ _
  intro d₁ d₂ hnb z
  rw [abs_le]
  constructor
  · have hrev := hdir d₂ d₁ (hsym d₁ d₂ hnb) z
    linarith
  · exact hdir d₁ d₂ hnb z

/-- Markov-kernel corollary of `pureDP_implies_uniformLossStable`. -/
theorem pureDPKernel_implies_uniformLossStable {D Z Θ : Type*}
    [MeasurableSpace D] [MeasurableSpace Θ]
    {neighbor : D → D → Prop} (hsym : ∀ d₁ d₂, neighbor d₁ d₂ → neighbor d₂ d₁)
    (K : Kernel D Θ) [IsMarkovKernel K]
    (loss : Θ → Z → ℝ) {B ε : ℝ}
    (hε : 0 ≤ ε)
    (hmeas : ∀ z : Z, Measurable (fun θ : Θ => loss θ z))
    (hbound : ∀ θ z, 0 ≤ loss θ z ∧ loss θ z ≤ B)
    (hdp : PureDPKernel neighbor K ε) :
    UniformLossStable neighbor (fun d => K d) (fun (μ : Measure Θ) (z : Z) => ∫ θ, loss θ z ∂μ)
      (B * (Real.exp ε - 1)) :=
  pureDP_implies_uniformLossStable hsym (fun d => K d) loss hε hmeas hbound hdp

/-- Replace-one corollary: any `ε`-replace-one-DP probability learner induces a
`B * (exp ε - 1)`-replace-one-uniformly-stable expected loss functional. -/
theorem replaceOnePureDP_implies_uniformReplaceOneStable {n : ℕ} {Z Θ : Type*} [MeasurableSpace Θ]
    (A : (Fin n → Z) → Measure Θ) [∀ d, IsProbabilityMeasure (A d)]
    (loss : Θ → Z → ℝ) {B ε : ℝ}
    (hε : 0 ≤ ε)
    (hmeas : ∀ z : Z, Measurable (fun θ : Θ => loss θ z))
    (hbound : ∀ θ z, 0 ≤ loss θ z ∧ loss θ z ≤ B)
    (hdp : ReplaceOnePureDP A ε) :
    UniformReplaceOneStable A (fun (μ : Measure Θ) (z : Z) => ∫ θ, loss θ z ∂μ)
      (B * (Real.exp ε - 1)) :=
  (uniformReplaceOneStable_iff_uniformLossStable _ _ _).mpr
    (pureDP_implies_uniformLossStable (fun _ _ => replaceOneNeighbor_symm) A loss hε hmeas hbound hdp)

end StabilityAndPrivacy

/-! ## 4. `Assumptions.Lattice.Region` Constructors for Joint Conditions -/

section JointRegions

variable {X Y O Θ U T D : Type*} [Zero T]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]

/-- Region of well-posed setups. -/
def wellPosedRegion [MeasurableSpace Θ] : Region X Y O Θ U T D :=
  Region.satisfies WellPosed

/-- Region of realizable setups (`ennClassRisk = ennBayesRisk`). -/
def realizableRegion [MeasurableSpace O] : Region X Y O Θ U T D :=
  Region.satisfies Realizable

/-- Region of attained-realizable setups. -/
def exactRealizableRegion [MeasurableSpace O] : Region X Y O Θ U T D :=
  Region.satisfies ExactRealizable

/-- Region of zero-loss-realizable setups. -/
def zeroLossRealizableRegion : Region X Y O Θ U T D :=
  Region.satisfies ZeroLossRealizable

/-- Region of setups with `L`-smooth population loss on Hilbert parameter space `E`. -/
def popLossSmoothRegion {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : ℝ≥0) : Region X Y O E U T D :=
  Region.satisfies (PopLossSmooth L)

/-- Region of setups with convex population loss on normed parameter space `E`. -/
def popLossConvexRegion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Region X Y O E U T D :=
  Region.satisfies PopLossConvex

/-- Region of setups with `μ`-strongly convex population loss on normed parameter space `E`. -/
def popLossStronglyConvexRegion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : ℝ) :
    Region X Y O E U T D :=
  Region.satisfies (PopLossStronglyConvex μ)

/-- Region of setups with `μ`-PL population loss on Hilbert parameter space `E`. -/
def popLossPLRegion {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (μ : ℝ) : Region X Y O E U T D :=
  Region.satisfies (PopLossPL μ)

/-- Region of setups with `L`-smooth empirical loss on sample `d`. -/
def empLossSmoothRegion {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {n : ℕ} (L : ℝ≥0) (d : Fin n → X × Y) : Region X Y O E U T D :=
  Region.satisfies (fun s => EmpLossSmooth L s d)

/-- Region of setups with convex empirical loss on sample `d`. -/
def empLossConvexRegion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (d : Fin n → X × Y) : Region X Y O E U T D :=
  Region.satisfies (fun s => EmpLossConvex s d)

/-- Region of setups with `μ`-PL empirical loss on sample `d`. -/
def empLossPLRegion {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {n : ℕ} (μ : ℝ) (d : Fin n → X × Y) : Region X Y O E U T D :=
  Region.satisfies (fun s => EmpLossPL μ s d)

/-- Region of setups with coordinatewise anisotropic empirical smoothness `S` on sample `d`. -/
def anisotropicEmpSmoothRegion {ι : Type*} [Fintype ι] {n : ℕ} (S : ι → ℝ)
    (d : Fin n → X × Y) : Region X Y O (EuclideanSpace ℝ ι) U T D :=
  Region.satisfies (fun s => AnisotropicEmpSmooth S s d)

/-- Region of setups with coordinatewise preconditioned empirical PL `(S, μ_P, floor)` on `d`. -/
def preconditionedEmpPLRegion {ι : Type*} [Fintype ι] {n : ℕ} (S : ι → ℝ) (μ_P floor : ℝ)
    (d : Fin n → X × Y) : Region X Y O (EuclideanSpace ℝ ι) U T D :=
  Region.satisfies (fun s => PreconditionedEmpPL S μ_P floor s d)

/-- Region of overparameterized finite-dimensional Hilbert batch setups. -/
def overparameterizedRegion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (n : ℕ) : BatchRegion X Y O E U n :=
  Region.satisfies SetupOverparameterized

/-- Region of setups whose evaluation loss `evalLoss` is dominated by `C * ennRisk`. -/
def surrogatePairRegion (evalLoss : O → Y → ℝ≥0∞) (C : ℝ≥0∞) : Region X Y O Θ U T D :=
  Region.satisfies (fun s => SurrogatePair s evalLoss C)

/-- Region of batch setups whose trained parameter law at step `t` is `ε`-replace-one pure DP. -/
def replaceOnePureDPRegion [MeasurableSpace Θ] {n : ℕ} (t : ℕ) (ε : ℝ) :
    BatchRegion X Y O Θ U n :=
  Region.satisfies (fun s => ReplaceOnePureDP (fun d => s.algorithm.paramLaw d t) ε)

/-- Region of batch setups whose trained expected-loss functional at step `t` is `β`-replace-one
uniformly loss-stable. -/
def uniformReplaceOneStableRegion [MeasurableSpace Θ] {n : ℕ} (t : ℕ) (β : ℝ) :
    BatchRegion X Y O Θ U n :=
  Region.satisfies (fun s =>
    UniformReplaceOneStable (fun d => s.algorithm.paramLaw d t)
      (fun (μ : Measure Θ) (z : X × Y) => ∫ θ, pointLossReal s θ z ∂μ) β)

/-! ### Lattice Monotonicity & Inclusion Theorems -/

theorem popLossSmoothRegion_mono {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {L₁ L₂ : ℝ≥0} (hle : L₁ ≤ L₂) :
    (popLossSmoothRegion (X := X) (Y := Y) (O := O) (E := E) (U := U) (T := T) (D := D) L₁) ⊆
      popLossSmoothRegion L₂ :=
  fun _ hs => PopLossSmooth.mono hs hle

theorem popLossPLRegion_anti {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {μ₁ μ₂ : ℝ} (hle : μ₂ ≤ μ₁) :
    (popLossPLRegion (X := X) (Y := Y) (O := O) (E := E) (U := U) (T := T) (D := D) μ₁) ⊆
      popLossPLRegion μ₂ :=
  fun _ hs => PopLossPL.mono hs hle

theorem replaceOnePureDPRegion_mono [MeasurableSpace Θ] {n : ℕ} (t : ℕ) {ε₁ ε₂ : ℝ}
    (hle : ε₁ ≤ ε₂) :
    (replaceOnePureDPRegion (X := X) (Y := Y) (O := O) (Θ := Θ) (U := U) (n := n) t ε₁) ⊆
      replaceOnePureDPRegion t ε₂ :=
  fun _ hs => pureDP_mono hs hle

theorem uniformReplaceOneStableRegion_mono [MeasurableSpace Θ] {n : ℕ} (t : ℕ) {β₁ β₂ : ℝ}
    (hle : β₁ ≤ β₂) :
    (uniformReplaceOneStableRegion (X := X) (Y := Y) (O := O) (Θ := Θ) (U := U) (n := n) t β₁) ⊆
      uniformReplaceOneStableRegion t β₂ := by
  intro s hs
  exact uniformReplaceOneStable_mono
    (A := fun d => s.algorithm.paramLaw d t)
    (loss := fun (μ : Measure Θ) (z : X × Y) => ∫ θ, pointLossReal s θ z ∂μ)
    hs hle

/-- Lattice inclusion lifting `replaceOnePureDP_implies_uniformReplaceOneStable`:
every well-posed `ε`-replace-one-DP batch setup with `[0, B]`-bounded point loss lies inside
`uniformReplaceOneStableRegion t (B * (exp ε - 1))`. -/
theorem replaceOnePureDPRegion_inter_wellPosed_subset_stable [MeasurableSpace Θ] {n : ℕ}
    (t : ℕ) {B ε : ℝ} (hε : 0 ≤ ε) :
    (replaceOnePureDPRegion (X := X) (Y := Y) (O := O) (Θ := Θ) (U := U) (n := n) t ε ∩
      wellPosedRegion ∩
      Region.satisfies (fun s => ∀ θ z, 0 ≤ pointLossReal s θ z ∧ pointLossReal s θ z ≤ B)) ⊆
      uniformReplaceOneStableRegion t (B * (Real.exp ε - 1)) := by
  rintro s ⟨⟨hdp, hwp⟩, hbdd⟩
  have hprob : ∀ d, IsProbabilityMeasure (s.algorithm.paramLaw d t) :=
    fun d => hwp.isProbabilityMeasure_paramLaw d t
  have hmeas : ∀ z : X × Y, Measurable (fun θ : Θ => pointLossReal s θ z) := fun z =>
    measurable_ereal_toReal.comp (hwp.meas_pointLoss.comp (measurable_id.prodMk measurable_const))
  exact replaceOnePureDP_implies_uniformReplaceOneStable
    (fun d => s.algorithm.paramLaw d t) (pointLossReal s) hε hmeas hbdd hdp

end JointRegions

end OpenTheory.Assumptions.Joint
