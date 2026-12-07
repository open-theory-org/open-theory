import Objects.Objective.LossAtom
import Objects.Objective.Combinators
import Objects.Setup
import Assumptions.Lattice
import NN.MLTheory.Optimization.SmoothStrongConvexBridge
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.EMetricSpace.Lipschitz

/-! # Learner Objective Axis (`Assumptions/Learner/Objective.lean`)

Layer 3 (`Assumptions.Learner.Objective`) formalization of semantic loss-function predicates,
parameter-space optimization geometry predicates, and white-box grammar-realization soundness over
`Objects.Objective.{LossAtom,Combinators}` and `Objects.Setup`:

* **Pointwise loss predicates on `loss : O → Y → EReal`** (aligned with `Setup.loss` and
  `Assumptions.Lattice.Region.ofLoss`, sealing `Real.log 0 = 0` and `⊥` pathologies):
  `NeverBot`, `Nonneg`, `Bounded01`, `BoundedBy`, `FiniteValued`, `ConvexInOutput`,
  `ERealConvexInOutput`, `SmoothInOutput`, `C1InOutput`, `CInftyInOutput`, `LipschitzInOutput`,
  `Squared`, `ZeroOne`, `LogLoss`, plus real-valued lifting `ofRealLoss`;
* **Parameter-space objective geometry predicates on `obj : Θ → EReal`**:
  `ObjNeverBot`, `ObjNonneg`, `ObjFinite`, `LSmooth L`, `StronglyConvex μ`, `PLCondition μ`,
  `RealAnalyticOn U`, with proved optimization-geometry theorems:
  - `LSmooth.quadratic_upper_bound` (exact `(L / 2) ‖y - x‖²` descent lemma via FTC),
  - `StronglyConvex.unique_minimizer` (midpoint uniqueness without differentiability),
  - `StronglyConvex.firstOrder_ineq` & `StronglyConvex.plCondition` (differentiable `μ`-strong
    convexity implies global `PLCondition μ` with automatic lower boundedness),
  - `PLCondition.stationary_is_global_min` and `LSmooth.pl_one_step_contraction` (`1 - μ / L`
    one-step gradient-descent contraction);
* **Grammar-realization & white-box soundness predicates**:
  `LossIs atom loss`, `ObjectiveIs expr obj`, `IsRegularized`, `IsMinimax`, `IsVariational`,
  `DecoupledSurrogate`, all proved sound from `LossAtom` and `ObjectiveExpr` computable checkers,
  plus `Assumptions.Lattice.Region.ofLoss` inclusion lemmas.

Uses `namespace OpenTheory.Assumptions.Learner.Objective` for zero collision with legacy
`OpenTheory.Assumptions.Objective`. -/

noncomputable section

namespace OpenTheory.Assumptions.Learner.Objective

open TorchLean Spec MeasureTheory Objects.Objective
open scoped ENNReal NNReal RealInnerProductSpace Gradient ContDiff

/-! ## Pointwise Loss Predicates on `loss : O → Y → EReal` -/

section PointwiseLoss

variable {O Y : Type*}

/-- Lift a real-valued pointwise loss into `EReal`. -/
def ofRealLoss (l : O → Y → ℝ) : O → Y → EReal :=
  fun o y => (l o y : EReal)

/-- The loss never evaluates to `⊥`. -/
def NeverBot (loss : O → Y → EReal) : Prop :=
  ∀ o y, loss o y ≠ ⊥

/-- The loss is everywhere nonnegative in `EReal`. -/
def Nonneg (loss : O → Y → EReal) : Prop :=
  ∀ o y, 0 ≤ loss o y

/-- The loss takes values in `[0, 1]` (matching Hoeffding, PAC-Bayes, and binomial bounds). -/
def Bounded01 (loss : O → Y → EReal) : Prop :=
  ∀ o y, 0 ≤ loss o y ∧ loss o y ≤ 1

/-- The loss is nonnegative and bounded above by `B : ℝ≥0∞`. -/
def BoundedBy (B : ℝ≥0∞) (loss : O → Y → EReal) : Prop :=
  ∀ o y, 0 ≤ loss o y ∧ loss o y ≤ (B : EReal)

/-- The loss is finite-valued everywhere (neither `⊥` nor `⊤`). -/
def FiniteValued (loss : O → Y → EReal) : Prop :=
  ∀ o y, loss o y ≠ ⊥ ∧ loss o y ≠ ⊤

/-- Finite-valued convexity in the prediction output on a real vector space `O`
(bundles `FiniteValued` so `EReal.toReal ⊤ = 0` cannot mask infinite values). -/
def ConvexInOutput [AddCommGroup O] [Module ℝ O] (loss : O → Y → EReal) : Prop :=
  FiniteValued loss ∧ ∀ y, ConvexOn ℝ Set.univ (fun o => (loss o y).toReal)

/-- Extended-real convexity in the prediction output (admits `+∞` boundary penalties such as
`binaryCrossEntropy` and `poissonDeviance`, while excluding `⊥`). -/
def ERealConvexInOutput [AddCommGroup O] [Module ℝ O] (loss : O → Y → EReal) : Prop :=
  NeverBot loss ∧
    ∀ y o₁ o₂ (a b : ℝ), 0 < a → 0 < b → a + b = 1 →
      loss (a • o₁ + b • o₂) y ≤ (a : EReal) * loss o₁ y + (b : EReal) * loss o₂ y

/-- Finite-valued `C^k` smoothness in the prediction output on a normed space `O`. -/
def SmoothInOutput [NormedAddCommGroup O] [NormedSpace ℝ O] (k : WithTop ℕ∞)
    (loss : O → Y → EReal) : Prop :=
  FiniteValued loss ∧ ∀ y, ContDiff ℝ k (fun o => (loss o y).toReal)

/-- Finite-valued `C¹` differentiability in the prediction output (covers Huber loss). -/
def C1InOutput [NormedAddCommGroup O] [NormedSpace ℝ O] (loss : O → Y → EReal) : Prop :=
  SmoothInOutput 1 loss

/-- Finite-valued `C^∞` smoothness in the prediction output. -/
def CInftyInOutput [NormedAddCommGroup O] [NormedSpace ℝ O] (loss : O → Y → EReal) : Prop :=
  SmoothInOutput ((⊤ : ℕ∞) : WithTop ℕ∞) loss

/-- Finite-valued `L`-Lipschitz regularity in the prediction output. -/
def LipschitzInOutput [PseudoEMetricSpace O] (L : ℝ≥0) (loss : O → Y → EReal) : Prop :=
  FiniteValued loss ∧ ∀ y, LipschitzWith L (fun o => (loss o y).toReal)

/-- Squared error `(o - y)^2` in `EReal`. -/
def Squared (loss : ℝ → ℝ → EReal) : Prop :=
  loss = fun o y => (((o - y) ^ 2 : ℝ) : EReal)

/-- 0-1 classification loss in `EReal`. -/
def ZeroOne [DecidableEq Y] (loss : Y → Y → EReal) : Prop :=
  loss = fun o y => ((if o = y then (0 : ℝ) else 1 : ℝ) : EReal)

/-- Proper `EReal`-safe negative log-likelihood on `PMF Y` (seals `Real.log 0 = 0` via `⊤`). -/
def LogLoss (loss : PMF Y → Y → EReal) : Prop :=
  loss = fun p y => if p y = 0 then ⊤ else ((-Real.log (p y).toReal : ℝ) : EReal)

/-! ### Structural Implications on Pointwise Losses -/

theorem Nonneg.neverBot {loss : O → Y → EReal} (h : Nonneg loss) : NeverBot loss := by
  intro o y hbot
  have h0 := h o y
  rw [hbot] at h0
  exact (not_le_of_gt EReal.bot_lt_zero) h0

theorem FiniteValued.neverBot {loss : O → Y → EReal} (h : FiniteValued loss) : NeverBot loss :=
  fun o y => (h o y).1

theorem FiniteValued.coe_toReal {loss : O → Y → EReal} (h : FiniteValued loss) (o : O) (y : Y) :
    (((loss o y).toReal : ℝ) : EReal) = loss o y :=
  EReal.coe_toReal (h o y).2 (h o y).1

theorem Bounded01.nonneg {loss : O → Y → EReal} (h : Bounded01 loss) : Nonneg loss :=
  fun o y => (h o y).1

theorem Bounded01.finiteValued {loss : O → Y → EReal} (h : Bounded01 loss) : FiniteValued loss := by
  intro o y
  refine ⟨h.nonneg.neverBot o y, ?_⟩
  intro htop
  have h1 := (h o y).2
  rw [htop] at h1
  exact (not_le_of_gt (EReal.coe_lt_top (1 : ℝ))) h1

theorem Bounded01.boundedBy_one {loss : O → Y → EReal} (h : Bounded01 loss) :
    BoundedBy 1 loss :=
  fun o y => ⟨(h o y).1, (h o y).2⟩

theorem BoundedBy.nonneg {B : ℝ≥0∞} {loss : O → Y → EReal} (h : BoundedBy B loss) :
    Nonneg loss :=
  fun o y => (h o y).1

theorem BoundedBy.mono {B₁ B₂ : ℝ≥0∞} {loss : O → Y → EReal}
    (h : BoundedBy B₁ loss) (hle : B₁ ≤ B₂) : BoundedBy B₂ loss :=
  fun o y => ⟨(h o y).1, (h o y).2.trans (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hle)⟩

theorem BoundedBy.finiteValued {B : ℝ≥0∞} (hB : B ≠ ⊤) {loss : O → Y → EReal}
    (h : BoundedBy B loss) : FiniteValued loss := by
  intro o y
  refine ⟨h.nonneg.neverBot o y, ?_⟩
  intro htop
  have hle := (h o y).2
  rw [htop] at hle
  have hlt : (B : EReal) < ⊤ := by
    rw [← EReal.coe_ennreal_top, EReal.coe_ennreal_lt_coe_ennreal_iff]
    exact lt_top_iff_ne_top.mpr hB
  exact (not_le_of_gt hlt) hle

theorem ConvexInOutput.erealConvexInOutput [AddCommGroup O] [Module ℝ O]
    {loss : O → Y → EReal} (h : ConvexInOutput loss) :
    ERealConvexInOutput loss := by
  refine ⟨h.1.neverBot, fun y o₁ o₂ a b ha hb hab => ?_⟩
  have hconv := (h.2 y).2 (Set.mem_univ o₁) (Set.mem_univ o₂) ha.le hb.le hab
  rw [← h.1.coe_toReal (a • o₁ + b • o₂) y, ← h.1.coe_toReal o₁ y, ← h.1.coe_toReal o₂ y,
    ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
  simpa only [smul_eq_mul] using hconv

theorem SmoothInOutput.of_le [NormedAddCommGroup O] [NormedSpace ℝ O]
    {k m : WithTop ℕ∞} {loss : O → Y → EReal}
    (h : SmoothInOutput k loss) (hmk : m ≤ k) : SmoothInOutput m loss :=
  ⟨h.1, fun y => (h.2 y).of_le hmk⟩

theorem CInftyInOutput.c1InOutput [NormedAddCommGroup O] [NormedSpace ℝ O]
    {loss : O → Y → EReal} (h : CInftyInOutput loss) : C1InOutput loss :=
  h.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))

theorem SmoothInOutput.continuous [NormedAddCommGroup O] [NormedSpace ℝ O]
    {k : WithTop ℕ∞} {loss : O → Y → EReal} (h : SmoothInOutput k loss) (y : Y) :
    Continuous (fun o => (loss o y).toReal) :=
  (h.2 y).continuous

theorem LipschitzInOutput.continuous [PseudoEMetricSpace O] {L : ℝ≥0} {loss : O → Y → EReal}
    (h : LipschitzInOutput L loss) (y : Y) :
    Continuous (fun o => (loss o y).toReal) :=
  (h.2 y).continuous

theorem ofRealLoss_finiteValued (l : O → Y → ℝ) : FiniteValued (ofRealLoss l) :=
  fun o y => ⟨EReal.coe_ne_bot (l o y), EReal.coe_ne_top (l o y)⟩

theorem ofRealLoss_nonneg_iff (l : O → Y → ℝ) :
    Nonneg (ofRealLoss l) ↔ ∀ o y, 0 ≤ l o y := by
  simp only [Nonneg, ofRealLoss, ← EReal.coe_zero, EReal.coe_le_coe_iff]

theorem ofRealLoss_bounded01_iff (l : O → Y → ℝ) :
    Bounded01 (ofRealLoss l) ↔ ∀ o y, 0 ≤ l o y ∧ l o y ≤ 1 := by
  simp only [Bounded01, ofRealLoss, ← EReal.coe_zero, ← EReal.coe_one, EReal.coe_le_coe_iff]

theorem ofRealLoss_convexInOutput_iff [AddCommGroup O] [Module ℝ O] (l : O → Y → ℝ) :
    ConvexInOutput (ofRealLoss l) ↔ ∀ y, ConvexOn ℝ Set.univ (fun o => l o y) := by
  simp only [ConvexInOutput, ofRealLoss_finiteValued, true_and, ofRealLoss, EReal.toReal_coe]

theorem ofRealLoss_lipschitzInOutput_iff [PseudoEMetricSpace O] (L : ℝ≥0) (l : O → Y → ℝ) :
    LipschitzInOutput L (ofRealLoss l) ↔ ∀ y, LipschitzWith L (fun o => l o y) := by
  simp only [LipschitzInOutput, ofRealLoss_finiteValued, true_and, ofRealLoss, EReal.toReal_coe]

theorem Squared.nonneg {loss : ℝ → ℝ → EReal} (h : Squared loss) : Nonneg loss := by
  subst h
  intro o y
  rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
  positivity

theorem Squared.finiteValued {loss : ℝ → ℝ → EReal} (h : Squared loss) : FiniteValued loss := by
  subst h
  exact ofRealLoss_finiteValued (fun o y => (o - y) ^ 2)

theorem Squared.convexInOutput {loss : ℝ → ℝ → EReal} (h : Squared loss) : ConvexInOutput loss := by
  refine ⟨h.finiteValued, fun y => ?_⟩
  subst h
  refine ⟨convex_univ, fun o₁ _ o₂ _ a b ha hb hab => ?_⟩
  have hconv := (LossAtom.evalReal_convex_mse y).2 (Set.mem_univ o₁) (Set.mem_univ o₂) ha hb hab
  simpa only [LossAtom.evalReal, LossAtom.evalEReal, EReal.toReal_coe, smul_eq_mul] using hconv

theorem Squared.cInftyInOutput {loss : ℝ → ℝ → EReal} (h : Squared loss) : CInftyInOutput loss := by
  refine ⟨h.finiteValued, fun y => ?_⟩
  subst h
  have heq : (fun o : ℝ => (((o - y) ^ 2 : ℝ) : EReal).toReal) =
      fun o => LossAtom.mse.evalReal o y := by
    funext o
    simp only [LossAtom.evalReal, LossAtom.evalEReal, EReal.toReal_coe]
  rw [heq]
  exact LossAtom.evalReal_contDiff_mse y

theorem ZeroOne.bounded01 [DecidableEq Y] {loss : Y → Y → EReal} (h : ZeroOne loss) :
    Bounded01 loss := by
  subst h
  intro o y
  dsimp only
  split_ifs <;> simp

theorem ZeroOne.finiteValued [DecidableEq Y] {loss : Y → Y → EReal} (h : ZeroOne loss) :
    FiniteValued loss :=
  h.bounded01.finiteValued

theorem LogLoss.nonneg {loss : PMF Y → Y → EReal} (h : LogLoss loss) : Nonneg loss := by
  subst h
  intro p y
  dsimp only
  split_ifs with h0
  · exact le_top
  · rw [← EReal.coe_zero, EReal.coe_le_coe_iff, neg_nonneg]
    exact Real.log_nonpos ENNReal.toReal_nonneg
      (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using p.coe_le_one y))

theorem LogLoss.neverBot {loss : PMF Y → Y → EReal} (h : LogLoss loss) : NeverBot loss :=
  h.nonneg.neverBot

end PointwiseLoss

/-! ## Parameter-Space Objective Geometry Predicates on `obj : Θ → EReal` -/

section ObjectiveGeometry

variable {Θ : Type*}

/-- The parameter objective never evaluates to `⊥`. -/
def ObjNeverBot (obj : Θ → EReal) : Prop :=
  ∀ θ, obj θ ≠ ⊥

/-- The parameter objective is everywhere nonnegative in `EReal`. -/
def ObjNonneg (obj : Θ → EReal) : Prop :=
  ∀ θ, 0 ≤ obj θ

/-- The parameter objective is finite-valued everywhere. -/
def ObjFinite (obj : Θ → EReal) : Prop :=
  ∀ θ, obj θ ≠ ⊥ ∧ obj θ ≠ ⊤

/-- Real-valued projection of an `EReal` parameter objective (exact when `ObjFinite`). -/
def objReal (obj : Θ → EReal) (θ : Θ) : ℝ :=
  (obj θ).toReal

theorem ObjNonneg.neverBot {obj : Θ → EReal} (h : ObjNonneg obj) : ObjNeverBot obj := by
  intro θ hbot
  have h0 := h θ
  rw [hbot] at h0
  exact (not_le_of_gt EReal.bot_lt_zero) h0

theorem ObjFinite.neverBot {obj : Θ → EReal} (h : ObjFinite obj) : ObjNeverBot obj :=
  fun θ => (h θ).1

theorem ObjFinite.coe_objReal {obj : Θ → EReal} (h : ObjFinite obj) (θ : Θ) :
    ((objReal obj θ : ℝ) : EReal) = obj θ :=
  EReal.coe_toReal (h θ).2 (h θ).1

theorem ObjFinite.le_iff {obj : Θ → EReal} (h : ObjFinite obj) (θ₁ θ₂ : Θ) :
    obj θ₁ ≤ obj θ₂ ↔ objReal obj θ₁ ≤ objReal obj θ₂ := by
  rw [← h.coe_objReal θ₁, ← h.coe_objReal θ₂, EReal.coe_le_coe_iff]

variable {E : Type*}

/-- **`L`-Smoothness** of a finite differentiable parameter objective `obj : E → EReal` on a
Hilbert space `E`: `∇ (objReal obj)` is `L`-Lipschitz. -/
structure LSmooth [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (L : ℝ≥0) (obj : E → EReal) : Prop where
  finite : ObjFinite obj
  differentiable : Differentiable ℝ (objReal obj)
  grad_lipschitz : LipschitzWith L (gradient (objReal obj))

/-- **`μ`-Strong Convexity** of a finite parameter objective `obj : E → EReal` on a normed space
`E` (does not require differentiability, covering regularized objectives such as elastic net). -/
structure StronglyConvex [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : ℝ) (obj : E → EReal) : Prop where
  finite : ObjFinite obj
  strongConvexOn : StrongConvexOn Set.univ μ (objReal obj)

/-- **Polyak–Łojasiewicz (PL) Condition** with constant `μ` on a Hilbert space `E`:
finite, differentiable, bounded below, and `2 μ (f(θ) - inf f) ≤ ‖∇ f(θ)‖²` everywhere. -/
structure PLCondition [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (μ : ℝ) (obj : E → EReal) : Prop where
  finite : ObjFinite obj
  differentiable : Differentiable ℝ (objReal obj)
  bddBelow : BddBelow (Set.range (objReal obj))
  pl_ineq : ∀ θ : E,
    2 * μ * (objReal obj θ - sInf (Set.range (objReal obj))) ≤ ‖gradient (objReal obj) θ‖ ^ 2

/-- **Real-Analyticity on `U`** of a parameter objective `obj : E → EReal` (finite on `U` and
`AnalyticOnNhd ℝ (objReal obj) U`). -/
structure RealAnalyticOn [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set E) (obj : E → EReal) : Prop where
  finiteOn : ∀ θ ∈ U, obj θ ≠ ⊥ ∧ obj θ ≠ ⊤
  analyticOn : AnalyticOnNhd ℝ (objReal obj) U

theorem RealAnalyticOn.mono [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U V : Set E} {obj : E → EReal} (h : RealAnalyticOn U obj) (hVU : V ⊆ U) :
    RealAnalyticOn V obj :=
  ⟨fun θ hθ => h.finiteOn θ (hVU hθ), h.analyticOn.mono hVU⟩

theorem RealAnalyticOn.contDiffOn [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : UniqueDiffOn ℝ U) {obj : E → EReal} (h : RealAnalyticOn U obj)
    (k : WithTop ℕ∞) :
    ContDiffOn ℝ k (objReal obj) U :=
  (h.analyticOn.contDiffOn hU).of_le le_top

theorem RealAnalyticOn.continuousOn [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {obj : E → EReal} (h : RealAnalyticOn U obj) :
    ContinuousOn (objReal obj) U :=
  h.analyticOn.continuousOn

/-- **Descent Lemma (Exact Quadratic Upper Bound for `LSmooth L`)**:
Every `L`-smooth objective on a Hilbert space satisfies
`f(y) ≤ f(x) + ⟪∇ f(x), y - x⟫ + (L / 2) * ‖y - x‖²` for all `x, y : E`. -/
theorem LSmooth.quadratic_upper_bound [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {L : ℝ≥0} {obj : E → EReal} (h : LSmooth L obj) (x y : E) :
    objReal obj y ≤
      objReal obj x + ⟪gradient (objReal obj) x, y - x⟫ + ((L : ℝ) / 2) * ‖y - x‖ ^ 2 := by
  let f := objReal obj
  let d : E := y - x
  let γ : ℝ → E := fun t => x + t • d
  have hγ : ∀ t : ℝ, HasDerivAt γ d t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => s • d) ((1 : ℝ) • d) t := (hasDerivAt_id t).smul_const d
    simpa only [one_smul] using h1.const_add x
  have hfg : ∀ t : ℝ, HasDerivAt (fun s => f (γ s)) ⟪gradient f (γ t), d⟫ t := fun t => by
    have hgrad : HasGradientAt f (gradient f (γ t)) (γ t) :=
      (h.differentiable (γ t)).hasGradientAt
    have hcomp := HasFDerivAt.comp_hasDerivAt t hgrad (hγ t)
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hcomp
  have hcont_deriv : Continuous (fun t : ℝ => ⟪gradient f (γ t), d⟫) := by
    have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    exact (h.grad_lipschitz.continuous.comp hγ_cont).inner continuous_const
  have hftc : (∫ t in (0 : ℝ)..1, ⟪gradient f (γ t), d⟫) = f y - f x := by
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => f (γ s)) (f' := fun t => ⟪gradient f (γ t), d⟫)
      (fun t _ => hfg t) (hcont_deriv.intervalIntegrable 0 1)
    simpa [γ, d] using hval
  have hconst_int : (∫ _t in (0 : ℝ)..1, ⟪gradient f x, d⟫) = ⟪gradient f x, d⟫ := by
    simp
  have hdiff_eq : f y - f x - ⟪gradient f x, d⟫ =
      ∫ t in (0 : ℝ)..1, ⟪gradient f (γ t) - gradient f x, d⟫ := by
    rw [← hftc, ← hconst_int, ← intervalIntegral.integral_sub
      (hcont_deriv.intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [inner_sub_left]
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ⟪gradient f (γ t) - gradient f x, d⟫ ≤ (L : ℝ) * ‖d‖ ^ 2 * t := by
    intro t ht
    have hlip := h.grad_lipschitz.dist_le_mul (γ t) x
    rw [dist_eq_norm, dist_eq_norm] at hlip
    have hγsub : γ t - x = t • d := by simp [γ]
    rw [hγsub, norm_smul, Real.norm_of_nonneg ht.1] at hlip
    have hcs : ⟪gradient f (γ t) - gradient f x, d⟫ ≤
        ‖gradient f (γ t) - gradient f x‖ * ‖d‖ := real_inner_le_norm _ _
    calc ⟪gradient f (γ t) - gradient f x, d⟫
        ≤ ‖gradient f (γ t) - gradient f x‖ * ‖d‖ := hcs
      _ ≤ ((L : ℝ) * (t * ‖d‖)) * ‖d‖ :=
          mul_le_mul_of_nonneg_right hlip (norm_nonneg d)
      _ = (L : ℝ) * ‖d‖ ^ 2 * t := by ring
  have hint_le : (∫ t in (0 : ℝ)..1, ⟪gradient f (γ t) - gradient f x, d⟫) ≤
      ∫ t in (0 : ℝ)..1, (L : ℝ) * ‖d‖ ^ 2 * t := by
    refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ hbound
    · exact ((hcont_deriv.sub continuous_const).congr fun t => (inner_sub_left _ _ _).symm).intervalIntegrable 0 1
    · exact (continuous_const.mul continuous_id).intervalIntegrable 0 1
  have hrhs_int : (∫ t in (0 : ℝ)..1, (L : ℝ) * ‖d‖ ^ 2 * t) = ((L : ℝ) / 2) * ‖d‖ ^ 2 := by
    rw [intervalIntegral.integral_const_mul]
    have ht : (∫ t in (0 : ℝ)..1, t) = 1 / 2 := by simp
    rw [ht]
    ring
  linarith

/-- **Uniqueness of Global Minimizers under Strict Strong Convexity** (no differentiability
required): if `StronglyConvex μ obj` with `0 < μ`, any two global minimizers coincide. -/
theorem StronglyConvex.unique_minimizer [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : ℝ} (hμ : 0 < μ) {obj : E → EReal} (h : StronglyConvex μ obj)
    {x y : E} (hx : ∀ z, obj x ≤ obj z) (hy : ∀ z, obj y ≤ obj z) : x = y := by
  have hxy_eq : objReal obj x = objReal obj y :=
    le_antisymm ((h.finite.le_iff x y).mp (hx y)) ((h.finite.le_iff y x).mp (hy x))
  have hmid := h.strongConvexOn.2 (Set.mem_univ x) (Set.mem_univ y)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hmin : objReal obj x ≤ objReal obj ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) :=
    (h.finite.le_iff x _).mp (hx _)
  have hnorm : ‖x - y‖ ^ 2 ≤ 0 := by
    have h1 : (μ / 8) * ‖x - y‖ ^ 2 ≤ 0 := by
      simp only [smul_eq_mul] at hmid
      nlinarith
    nlinarith
  have hzero : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- First-order supporting-quadratic inequality for differentiable `StronglyConvex μ obj`
(delegates directly to TorchLean's `Optim.GD.firstOrderStrongConvex_of_strongConvexOn_univ` for
Hilbert spaces `E : Type`). -/
theorem StronglyConvex.firstOrder_ineq {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {μ : ℝ} {obj : E → EReal}
    (h : StronglyConvex μ obj) (hdiff : Differentiable ℝ (objReal obj)) (x y : E) :
    objReal obj x + ⟪gradient (objReal obj) x, y - x⟫ + (μ / 2) * ‖y - x‖ ^ 2 ≤
      objReal obj y :=
  Optim.GD.firstOrderStrongConvex_of_strongConvexOn_univ μ h.strongConvexOn hdiff x y

/-- **Strong Convexity Implies Global Polyak–Łojasiewicz (`PLCondition μ`)**:
Every differentiable `μ`-strongly convex objective (`μ > 0`) on a Hilbert space is automatically
bounded below and satisfies `PLCondition μ`. -/
theorem StronglyConvex.plCondition {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {μ : ℝ} (hμ : 0 < μ) {obj : E → EReal}
    (h : StronglyConvex μ obj) (hdiff : Differentiable ℝ (objReal obj)) :
    PLCondition μ obj := by
  have hpoint : ∀ x y : E,
      objReal obj x - ‖gradient (objReal obj) x‖ ^ 2 / (2 * μ) ≤ objReal obj y := by
    intro x y
    have hfo := h.firstOrder_ineq hdiff x y
    have hcs : -‖gradient (objReal obj) x‖ * ‖y - x‖ ≤ ⟪gradient (objReal obj) x, y - x⟫ := by
      have h1 := real_inner_le_norm (-gradient (objReal obj) x) (y - x)
      rw [inner_neg_left, norm_neg] at h1
      linarith
    have hsq : 0 ≤ (Real.sqrt (μ / 2) * ‖y - x‖ -
        ‖gradient (objReal obj) x‖ / (2 * Real.sqrt (μ / 2))) ^ 2 := sq_nonneg _
    have hμ2 : 0 < μ / 2 := by linarith
    have hspos : 0 < Real.sqrt (μ / 2) := Real.sqrt_pos.mpr hμ2
    have hssq : Real.sqrt (μ / 2) ^ 2 = μ / 2 := Real.sq_sqrt hμ2.le
    have hquad : -‖gradient (objReal obj) x‖ * ‖y - x‖ + (μ / 2) * ‖y - x‖ ^ 2 ≥
        -(‖gradient (objReal obj) x‖ ^ 2 / (2 * μ)) := by
      have hexp : (Real.sqrt (μ / 2) * ‖y - x‖ -
          ‖gradient (objReal obj) x‖ / (2 * Real.sqrt (μ / 2))) ^ 2 =
          (μ / 2) * ‖y - x‖ ^ 2 - ‖gradient (objReal obj) x‖ * ‖y - x‖ +
            ‖gradient (objReal obj) x‖ ^ 2 / (2 * μ) := by
        have hne : Real.sqrt (μ / 2) ≠ 0 := hspos.ne'
        field_simp [hne]
        rw [hssq]
        ring
      linarith
    linarith
  have hbdd : BddBelow (Set.range (objReal obj)) := by
    refine ⟨objReal obj 0 - ‖gradient (objReal obj) 0‖ ^ 2 / (2 * μ), ?_⟩
    rintro _ ⟨y, rfl⟩
    exact hpoint 0 y
  refine ⟨h.finite, hdiff, hbdd, fun θ => ?_⟩
  have hinf : objReal obj θ - ‖gradient (objReal obj) θ‖ ^ 2 / (2 * μ) ≤
      sInf (Set.range (objReal obj)) := by
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨y, rfl⟩
    exact hpoint θ y
  have hmul : 2 * μ * (objReal obj θ - sInf (Set.range (objReal obj))) ≤
      2 * μ * (‖gradient (objReal obj) θ‖ ^ 2 / (2 * μ)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h2μ : (2 * μ) ≠ 0 := by linarith
  rwa [mul_div_cancel₀ _ h2μ] at hmul

theorem PLCondition.mono [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ₁ μ₂ : ℝ} {obj : E → EReal} (h : PLCondition μ₂ obj) (hle : μ₁ ≤ μ₂) :
    PLCondition μ₁ obj := by
  refine ⟨h.finite, h.differentiable, h.bddBelow, fun θ => ?_⟩
  have hgap : 0 ≤ objReal obj θ - sInf (Set.range (objReal obj)) := by
    have hinf_le : sInf (Set.range (objReal obj)) ≤ objReal obj θ :=
      csInf_le h.bddBelow ⟨θ, rfl⟩
    linarith
  have hmul : 2 * μ₁ * (objReal obj θ - sInf (Set.range (objReal obj))) ≤
      2 * μ₂ * (objReal obj θ - sInf (Set.range (objReal obj))) :=
    mul_le_mul_of_nonneg_right (by linarith) hgap
  exact hmul.trans (h.pl_ineq θ)

/-- **Every Stationary Point of a PL Objective (`μ > 0`) Is a Global Minimizer**. -/
theorem PLCondition.stationary_is_global_min [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {μ : ℝ} (hμ : 0 < μ) {obj : E → EReal} (h : PLCondition μ obj)
    {θ : E} (hstat : gradient (objReal obj) θ = 0) (θ' : E) :
    obj θ ≤ obj θ' := by
  rw [h.finite.le_iff]
  have hpl := h.pl_ineq θ
  rw [hstat, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hpl
  have hle_inf : objReal obj θ ≤ sInf (Set.range (objReal obj)) := by nlinarith
  exact hle_inf.trans (csInf_le h.bddBelow ⟨θ', rfl⟩)

/-- **One-Step Geometric Contraction under `LSmooth L` + `PLCondition μ`**:
At optimal step size `η = 1 / L` (`L > 0`), gradient descent contracts suboptimality by
`(1 - μ / L)` in a single step. -/
theorem LSmooth.pl_one_step_contraction [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {L : ℝ≥0} (hL : 0 < (L : ℝ)) {μ : ℝ} {obj : E → EReal}
    (hsm : LSmooth L obj) (hpl : PLCondition μ obj) (θ : E) :
    objReal obj (θ - (1 / (L : ℝ)) • gradient (objReal obj) θ) -
        sInf (Set.range (objReal obj)) ≤
      (1 - μ / (L : ℝ)) * (objReal obj θ - sInf (Set.range (objReal obj))) := by
  let g := gradient (objReal obj) θ
  have hquad := hsm.quadratic_upper_bound θ (θ - (1 / (L : ℝ)) • g)
  have hsub : (θ - (1 / (L : ℝ)) • g) - θ = -((1 / (L : ℝ)) • g) := by abel
  rw [hsub, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)] at hquad
  have hLne : (L : ℝ) ≠ 0 := hL.ne'
  have hsimp : -(1 / (L : ℝ) * ‖g‖ ^ 2) + (L : ℝ) / 2 * (1 / (L : ℝ) * ‖g‖) ^ 2 =
      -(‖g‖ ^ 2 / (2 * (L : ℝ))) := by
    field_simp [hLne]
    ring
  have hdec : objReal obj (θ - (1 / (L : ℝ)) • g) ≤
      objReal obj θ - ‖g‖ ^ 2 / (2 * (L : ℝ)) := by linarith
  have hplθ : (2 * μ * (objReal obj θ - sInf (Set.range (objReal obj)))) / (2 * (L : ℝ)) ≤
      ‖g‖ ^ 2 / (2 * (L : ℝ)) :=
    div_le_div_of_nonneg_right (hpl.pl_ineq θ) (by linarith)
  have hfrac : (2 * μ * (objReal obj θ - sInf (Set.range (objReal obj)))) / (2 * (L : ℝ)) =
      (μ / (L : ℝ)) * (objReal obj θ - sInf (Set.range (objReal obj))) := by
    field_simp [hLne]
  linarith

end ObjectiveGeometry

/-! ## White-Box Grammar Realization & Soundness (`LossAtom`, `ObjectiveExpr`) -/

section GrammarRealization

/-- The pointwise loss `loss : O → Y → EReal` is realized by the closed grammar atom `atom`. -/
def LossIs {O Y : Type} (atom : LossAtom O Y) (loss : O → Y → EReal) : Prop :=
  loss = atom.evalEReal

/-- The parameter objective `obj : Θ → EReal` is realized by the compositional grammar term
`expr : ObjectiveExpr Θ`. -/
def ObjectiveIs {Θ : Type} (expr : ObjectiveExpr Θ) (obj : Θ → EReal) : Prop :=
  obj = expr.eval

/-- The objective is realized by a regularized `ObjectiveExpr` (`expr.isRegularized = true`). -/
def IsRegularized {Θ : Type} (expr : ObjectiveExpr Θ) (obj : Θ → EReal) : Prop :=
  ObjectiveIs expr obj ∧ expr.isRegularized = true

/-- The objective is realized by a minimax / DRO `ObjectiveExpr` (`expr.isMinimax = true`). -/
def IsMinimax {Θ : Type} (expr : ObjectiveExpr Θ) (obj : Θ → EReal) : Prop :=
  ObjectiveIs expr obj ∧ expr.isMinimax = true

/-- The objective is realized by a variational / score-matching `ObjectiveExpr`
(`expr.isVariational = true`). -/
def IsVariational {Θ : Type} (expr : ObjectiveExpr Θ) (obj : Θ → EReal) : Prop :=
  ObjectiveIs expr obj ∧ expr.isVariational = true

/-- Decoupled training-surrogate vs. deployment evaluation objective realization. -/
def DecoupledSurrogate {O Y Θ : Type} (d : ObjectiveExpr.DecoupledObjective O Y Θ)
    (trainObj : Θ → EReal) (evalLoss : O → Y → EReal) : Prop :=
  ObjectiveIs d.trainObjective trainObj ∧ LossIs d.evalLoss evalLoss

/-! ### Soundness of White-Box `LossAtom` Checkers -/

theorem LossIs.neverBot {O Y : Type} {atom : LossAtom O Y} {loss : O → Y → EReal}
    (h : LossIs atom loss) : NeverBot loss := by
  subst h
  exact fun o y => LossAtom.evalEReal_ne_bot atom o y

theorem LossIs.nonneg_of_isNonneg {O Y : Type} {atom : LossAtom O Y} {loss : O → Y → EReal}
    (h : LossIs atom loss) (hnn : atom.isNonneg = true) : Nonneg loss := by
  subst h
  exact fun o y => LossAtom.evalEReal_nonneg_of_isNonneg atom hnn o y

theorem LossIs.bounded01_of_isBounded01 {O Y : Type} {atom : LossAtom O Y} {loss : O → Y → EReal}
    (h : LossIs atom loss) (hb : atom.isBounded01 = true) : Bounded01 loss := by
  subst h
  intro o y
  have hnn : atom.isNonneg = true := by
    cases atom <;> simp [LossAtom.isBounded01, LossAtom.isNonneg] at hb ⊢
  have h0 : 0 ≤ atom.evalEReal o y := LossAtom.evalEReal_nonneg_of_isNonneg atom hnn o y
  have heq : ((atom.evalENN o y : ℝ≥0∞) : EReal) = atom.evalEReal o y :=
    EReal.coe_toENNReal h0
  refine ⟨h0, ?_⟩
  rw [← heq, show (1 : EReal) = ((1 : ℝ≥0∞) : EReal) from rfl, EReal.coe_ennreal_le_coe_ennreal_iff]
  exact LossAtom.evalENN_le_one_of_isBounded01 atom hb o y

theorem LossIs.finiteValued_of_isFiniteValued {O Y : Type} {atom : LossAtom O Y}
    {loss : O → Y → EReal} (h : LossIs atom loss) (hf : atom.isFiniteValued = true) :
    FiniteValued loss := by
  subst h
  exact fun o y => ⟨LossAtom.evalEReal_ne_bot atom o y,
    LossAtom.evalEReal_ne_top_of_isFiniteValued atom hf o y⟩

theorem LossIs.hasConvexOutput_of_isConvexInOutput {O Y : Type} {atom : LossAtom O Y}
    {loss : O → Y → EReal} (h : LossIs atom loss) (hc : atom.isConvexInOutput = true) :
    LossIs atom loss ∧ atom.HasConvexOutput :=
  ⟨h, LossAtom.isConvexInOutput_sound atom hc⟩

theorem LossIs.hasSmoothOutput_of_isC1 {O Y : Type} {atom : LossAtom O Y}
    {loss : O → Y → EReal} (h : LossIs atom loss) (hc1 : atom.isC1 = true) :
    LossIs atom loss ∧ atom.HasSmoothOutput atom.smoothOrder :=
  ⟨h, LossAtom.isC1_sound atom hc1⟩

theorem LossIs.hasSmoothOutput_one_of_isC1 {O Y : Type} {atom : LossAtom O Y}
    {loss : O → Y → EReal} (h : LossIs atom loss) (hc1 : atom.isC1 = true) :
    LossIs atom loss ∧ atom.HasSmoothOutput 1 :=
  ⟨h, LossAtom.isC1_sound_one atom hc1⟩

theorem LossIs.hasSmoothOutput_infty_of_isSmooth {O Y : Type} {atom : LossAtom O Y}
    {loss : O → Y → EReal} (h : LossIs atom loss) (hsm : atom.isSmooth = true) :
    LossIs atom loss ∧ atom.HasSmoothOutput ((⊤ : ℕ∞) : WithTop ℕ∞) :=
  ⟨h, LossAtom.isSmooth_sound atom hsm⟩

/-! ### Concrete `LossAtom` Bridges to Semantic Predicates -/

theorem lossIs_mse_iff_squared {loss : ℝ → ℝ → EReal} :
    LossIs LossAtom.mse loss ↔ Squared loss := by
  simp only [LossIs, Squared]
  constructor <;> intro h <;> rw [h] <;> funext o y <;> rfl

theorem lossIs_zeroOne_iff_zeroOne {Y : Type} [DecidableEq Y] {loss : Y → Y → EReal} :
    LossIs (LossAtom.zeroOne Y) loss ↔ ZeroOne loss := by
  simp only [LossIs, ZeroOne]
  constructor <;> intro h <;> rw [h] <;> funext o y <;> rfl

theorem lossIs_crossEntropyProb_iff_logLoss {Y : Type} {loss : PMF Y → Y → EReal} :
    LossIs (LossAtom.crossEntropyProb Y) loss ↔ LogLoss loss := by
  simp only [LossIs, LogLoss]
  constructor <;> intro h <;> rw [h] <;> funext p y <;> rfl

theorem LossIs.convexInOutput_mse {loss : ℝ → ℝ → EReal} (h : LossIs LossAtom.mse loss) :
    ConvexInOutput loss :=
  (lossIs_mse_iff_squared.mp h).convexInOutput

theorem LossIs.convexInOutput_huber {δ : ℝ} {hδ : 0 < δ} {loss : ℝ → ℝ → EReal}
    (h : LossIs (LossAtom.huber δ hδ) loss) : ConvexInOutput loss := by
  refine ⟨h.finiteValued_of_isFiniteValued rfl, fun y => ?_⟩
  subst h
  exact LossAtom.evalReal_convex_huber δ hδ y

theorem LossIs.c1InOutput_huber {δ : ℝ} {hδ : 0 < δ} {loss : ℝ → ℝ → EReal}
    (h : LossIs (LossAtom.huber δ hδ) loss) : C1InOutput loss := by
  refine ⟨h.finiteValued_of_isFiniteValued rfl, fun y => ?_⟩
  subst h
  exact LossAtom.evalReal_contDiff_huber δ hδ y

theorem LossIs.convexInOutput_binaryCrossEntropyLogits {loss : ℝ → Bool → EReal}
    (h : LossIs LossAtom.binaryCrossEntropyLogits loss) : ConvexInOutput loss := by
  refine ⟨h.finiteValued_of_isFiniteValued rfl, fun y => ?_⟩
  subst h
  exact LossAtom.evalReal_convex_binaryCrossEntropyLogits y

theorem LossIs.cInftyInOutput_binaryCrossEntropyLogits {loss : ℝ → Bool → EReal}
    (h : LossIs LossAtom.binaryCrossEntropyLogits loss) : CInftyInOutput loss := by
  refine ⟨h.finiteValued_of_isFiniteValued rfl, fun y => ?_⟩
  subst h
  exact LossAtom.evalReal_contDiff_binaryCrossEntropyLogits y

theorem LossIs.convexInOutput_crossEntropyLogits {k : ℕ} {hk : 0 < k}
    {loss : Tensor ℝ [k] → Fin k → EReal}
    (h : LossIs (LossAtom.crossEntropyLogits k hk) loss) : ConvexInOutput loss := by
  refine ⟨h.finiteValued_of_isFiniteValued rfl, fun y => ?_⟩
  subst h
  exact LossAtom.evalReal_convex_crossEntropyLogits hk y

theorem LossIs.cInftyInOutput_crossEntropyLogits {k : ℕ} {hk : 0 < k}
    {loss : Tensor ℝ [k] → Fin k → EReal}
    (h : LossIs (LossAtom.crossEntropyLogits k hk) loss) : CInftyInOutput loss := by
  refine ⟨h.finiteValued_of_isFiniteValued rfl, fun y => ?_⟩
  subst h
  exact LossAtom.evalReal_contDiff_crossEntropyLogits hk y

theorem LossIs.convexInOutput_tensorMse {s : Shape}
    {loss : Tensor ℝ s → Tensor ℝ s → EReal}
    (h : LossIs (LossAtom.tensorMse s) loss) : ConvexInOutput loss := by
  refine ⟨h.finiteValued_of_isFiniteValued rfl, fun y => ?_⟩
  subst h
  exact LossAtom.evalReal_convex_tensorMse s y

theorem LossIs.cInftyInOutput_tensorMse {s : Shape}
    {loss : Tensor ℝ s → Tensor ℝ s → EReal}
    (h : LossIs (LossAtom.tensorMse s) loss) : CInftyInOutput loss := by
  refine ⟨h.finiteValued_of_isFiniteValued rfl, fun y => ?_⟩
  subst h
  exact LossAtom.evalReal_contDiff_tensorMse s y

/-! ### Soundness of White-Box `ObjectiveExpr` & `DecoupledObjective` Realizations -/

theorem ObjectiveIs.objNonneg_of_structurallyNonneg {Θ : Type} {expr : ObjectiveExpr Θ}
    {obj : Θ → EReal} (h : ObjectiveIs expr obj) (hsn : expr.IsStructurallyNonneg) :
    ObjNonneg obj := by
  subst h
  exact fun θ => ObjectiveExpr.eval_nonneg_of_structurallyNonneg expr hsn θ

theorem ObjectiveIs.objNonneg_of_isNonneg {Θ : Type} {expr : ObjectiveExpr Θ}
    {obj : Θ → EReal} (h : ObjectiveIs expr obj) (hnn : expr.isNonneg = true) :
    ObjNonneg obj := by
  subst h
  exact fun θ => ObjectiveExpr.eval_nonneg_of_isNonneg expr hnn θ

theorem ObjectiveIs.objNeverBot_of_isNonneg {Θ : Type} {expr : ObjectiveExpr Θ}
    {obj : Θ → EReal} (h : ObjectiveIs expr obj) (hnn : expr.isNonneg = true) :
    ObjNeverBot obj :=
  (h.objNonneg_of_isNonneg hnn).neverBot

theorem ObjectiveIs.le_one_expected_of_isBounded01 {X Y O Θ : Type}
    [MeasurableSpace X] [MeasurableSpace Y]
    {ρ : Measure (X × Y)} [IsProbabilityMeasure ρ]
    {model : Θ → X → O} {atom : LossAtom O Y} {obj : Θ → EReal}
    (h : ObjectiveIs (ObjectiveExpr.expected ρ model atom) obj)
    (hb : atom.isBounded01 = true) (θ : Θ) :
    obj θ ≤ 1 := by
  subst h
  exact ObjectiveExpr.eval_le_one_expected_of_isBounded01 ρ model atom hb θ

theorem ObjectiveIs.le_one_empirical_of_isBounded01 {X Y O Θ : Type} {n : ℕ}
    {sample : Fin n → X × Y} {model : Θ → X → O} {atom : LossAtom O Y} {obj : Θ → EReal}
    (h : ObjectiveIs (ObjectiveExpr.empirical sample model atom) obj)
    (hb : atom.isBounded01 = true) (θ : Θ) :
    obj θ ≤ 1 := by
  subst h
  exact ObjectiveExpr.eval_le_one_empirical_of_isBounded01 sample model atom hb θ

theorem ObjectiveIs.addReg_ge_base {Θ : Type} {base : ObjectiveExpr Θ} {reg : RegAtom Θ}
    {lam : ℝ≥0} {obj : Θ → EReal}
    (h : ObjectiveIs (ObjectiveExpr.addReg base reg lam) obj) (θ : Θ) :
    base.eval θ ≤ obj θ := by
  subst h
  exact ObjectiveExpr.addReg_ge_base base reg lam θ

theorem ObjectiveIs.saddle_weak_duality {Θ₁ Θ₂ : Type} {D₁ : Set Θ₁} {D₂ : Set Θ₂}
    {payoff : Θ₁ → Θ₂ → EReal} {obj : Θ₁ → EReal}
    (h : ObjectiveIs (ObjectiveExpr.saddle D₁ D₂ payoff) obj) :
    (⨆ θ₂ ∈ D₂, ⨅ θ₁ ∈ D₁, payoff θ₁ θ₂) ≤ ⨅ θ₁ ∈ D₁, obj θ₁ := by
  subst h
  exact ObjectiveExpr.saddle_weak_duality D₁ D₂ payoff

theorem ObjectiveIs.worstGroup_ge_group {G Θ : Type} {groups : G → ObjectiveExpr Θ}
    {obj : Θ → EReal} (h : ObjectiveIs (ObjectiveExpr.worstGroup groups) obj) (g : G) (θ : Θ) :
    (groups g).eval θ ≤ obj θ := by
  subst h
  exact ObjectiveExpr.worstGroup_ge_group groups g θ

theorem DecoupledSurrogate.evalLoss_nonneg {O Y Θ : Type}
    {d : ObjectiveExpr.DecoupledObjective O Y Θ} {trainObj : Θ → EReal}
    {evalLoss : O → Y → EReal} (h : DecoupledSurrogate d trainObj evalLoss) :
    Nonneg evalLoss :=
  h.2.nonneg_of_isNonneg d.evalLoss_nonneg

theorem DecoupledSurrogate.evalLoss_bounded01_and_risk_le_one {X Y O Θ : Type}
    [MeasurableSpace X] [MeasurableSpace Y]
    {d : ObjectiveExpr.DecoupledObjective O Y Θ} {trainObj : Θ → EReal}
    {evalLoss : O → Y → EReal} (h : DecoupledSurrogate d trainObj evalLoss)
    (hb : d.evalLoss.isBounded01 = true)
    (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] (model : Θ → X → O) (θ : Θ) :
    Bounded01 evalLoss ∧ d.evalRisk ρ model θ ≤ 1 :=
  ⟨h.2.bounded01_of_isBounded01 hb, d.evalRisk_le_one_of_isBounded01 hb ρ model θ⟩

theorem DecoupledSurrogate.evalRisk_le_surrogate_mul {X Y O Θ : Type}
    [MeasurableSpace X] [MeasurableSpace Y]
    {d : ObjectiveExpr.DecoupledObjective O Y Θ} {trainObj : Θ → EReal}
    {evalLoss : O → Y → EReal} (h : DecoupledSurrogate d trainObj evalLoss)
    {ρ : Measure (X × Y)} {model : Θ → X → O} {trainLoss : LossAtom O Y}
    (htrain : d.trainObjective = ObjectiveExpr.expected ρ model trainLoss)
    (htrain_nn : trainLoss.isNonneg = true)
    (c : ℝ≥0∞) (hc : c ≠ ⊤) (θ : Θ)
    (hdom : ∀ z : X × Y,
      (evalLoss (model θ z.1) z.2).toENNReal ≤ c * trainLoss.evalENN (model θ z.1) z.2) :
    ((d.evalRisk ρ model θ : ℝ≥0∞) : EReal) ≤ ((c : ℝ≥0∞) : EReal) * trainObj θ := by
  have hobj : trainObj = (ObjectiveExpr.expected ρ model trainLoss).eval := by
    rw [h.1, htrain]
  have hdom' : ∀ z : X × Y,
      d.evalLoss.evalENN (model θ z.1) z.2 ≤ c * trainLoss.evalENN (model θ z.1) z.2 := by
    intro z
    have hz := hdom z
    rw [h.2] at hz
    exact hz
  rw [hobj]
  exact d.evalRisk_le_surrogate_mul ρ model trainLoss htrain_nn c hc θ hdom'

end GrammarRealization

/-! ## Lattice Region Inclusion Helpers (`Assumptions.Lattice.Region.ofLoss`) -/

section LatticeBridges

open Assumptions.Lattice

variable {X Y O Θ U T D : Type*} [Zero T]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]

theorem region_bounded01_subset_nonneg :
    (Region.ofLoss (Bounded01 : (O → Y → EReal) → Prop) : Region X Y O Θ U T D) ⊆
      Region.ofLoss Nonneg :=
  fun _ hs => hs.nonneg

theorem region_bounded01_subset_finiteValued :
    (Region.ofLoss (Bounded01 : (O → Y → EReal) → Prop) : Region X Y O Θ U T D) ⊆
      Region.ofLoss FiniteValued :=
  fun _ hs => hs.finiteValued

theorem region_lossIs_subset_nonneg {O' Y' : Type} [MeasurableSpace Y']
    {atom : LossAtom O' Y'} (hnn : atom.isNonneg = true) :
    (Region.ofLoss (LossIs atom) : Region X Y' O' Θ U T D) ⊆ Region.ofLoss Nonneg :=
  fun _ hs => hs.nonneg_of_isNonneg hnn

theorem region_lossIs_subset_bounded01 {O' Y' : Type} [MeasurableSpace Y']
    {atom : LossAtom O' Y'} (hb : atom.isBounded01 = true) :
    (Region.ofLoss (LossIs atom) : Region X Y' O' Θ U T D) ⊆ Region.ofLoss Bounded01 :=
  fun _ hs => hs.bounded01_of_isBounded01 hb

theorem region_lossIs_subset_finiteValued {O' Y' : Type} [MeasurableSpace Y']
    {atom : LossAtom O' Y'} (hf : atom.isFiniteValued = true) :
    (Region.ofLoss (LossIs atom) : Region X Y' O' Θ U T D) ⊆ Region.ofLoss FiniteValued :=
  fun _ hs => hs.finiteValued_of_isFiniteValued hf

end LatticeBridges

end OpenTheory.Assumptions.Learner.Objective
