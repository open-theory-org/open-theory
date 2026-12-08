import Assumptions.Learner.Optimizer
import Objects.Derived
import Objects.Optimizer.Spec
import Objects.Setup
import Problems.Dominance
import Problems.Guarantees
import Theorems.Representation.FeatureStep
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp

/-!
# One-Step Gradient Update vs. First-Order Tangent Linearization

This module grounds the one-step tangent approximation gap for two-layer networks onto
`Objects.Derived.tangentLinearizedPredictor`, `Objects.Optimizer.ABCParam`, and
`Assumptions.Learner.Optimizer.{HasABCParam,IsNTKParam,IsMuPParam,IsMeanFieldParam,HasFrozenMask}`:

1. **Exact Bridge to `Objects.Derived.tangentLinearizedPredictor`**:
   Embeds first-layer matrices `W₁ : Matrix (Fin m) (Fin d) ℝ` into
   `EuclideanSpace ℝ (Fin m × Fin d)`, proves the exact Hilbert-space gradient formula
   `hasGradientAt_euclidTwoLayerForward`, and proves that the closed-form tangent output
   `tangentOutput` coincides identically with `Objects.Derived.tangentLinearizedPredictor`.
2. **Exact Activation Remainder & Mean-Value Quadratic Bound**:
   If `deriv σ` is `M`-Lipschitz, then
   `|f(W₁', x) - tangentOutput| ≤ M * ∑ i, |w₂_i| * |Δpre_i|²`.
3. **Unified `ABCParam` Tangent-Gap Theorem (`abc_tangent_gap`)**:
   Establishes the single unified width-scaling bound
   `M * m * (abcReadoutScale abc)³ * |abcFirstLr abc baseLr|² * |res|² * L² * ‖x‖₂⁴`,
   recovering all four scaling regimes as exact corollaries:
   - `ABCParam.ntk`: `O(baseLr² / √m)` (lazy kernel regime);
   - `ABCParam.mup` (uniform LR): `O(baseLr² / m²)` (lazy regime);
   - `ABCParam.mupAbsorbed`: `O(baseLr²)` (width-independent nonlinear feature learning);
   - `ABCParam.meanField`: `O(baseLr²)` (width-independent nonlinear feature learning).
4. **Canonical `Problems.TheoremFamily` Exports & Dominance Edges**:
   Exports `abcTangentGapFamily` and its regime specializations on `Objects.Setup`, together with
   kernel-checked `Dominates` edges from the general `ABCParam` family to each regime.
-/

noncomputable section

open scoped BigOperators RealInnerProductSpace
open Set Spec TorchLean
open OpenTheory.Objects OpenTheory.Objects.Derived OpenTheory.Objects.Optimizer
open OpenTheory.Assumptions.Learner.Optimizer
open OpenTheory.Theorems.Representation
open OpenTheory.Problems

namespace OpenTheory.Theorems.Optimization

variable {d m : ℕ}

/-! ## Section 1: Tangent Linearization & Exact Bridge to `Objects.Derived.tangentLinearizedPredictor` -/

/-- Output predicted by replacing each hidden activation with its first-order tangent at the
pre-step preactivation. -/
def tangentOutput (W₁ : Matrix (Fin m) (Fin d) ℝ) (w₂ : Fin m → ℝ) (σ : ℝ → ℝ)
    (x : Fin d → ℝ) (y lr1 : ℝ) : ℝ :=
  twoLayerForward W₁ w₂ σ x +
    ∑ i : Fin m, w₂ i * deriv σ (preactivation W₁ x i) *
      (preactivation (firstLayerStep W₁ w₂ σ x y lr1) x i - preactivation W₁ x i)

/-- Embed a first-layer weight matrix `W₁ : Matrix (Fin m) (Fin d) ℝ` into the Euclidean
inner-product space `EuclideanSpace ℝ (Fin m × Fin d)`. -/
def w1ToEuclid (W₁ : Matrix (Fin m) (Fin d) ℝ) : EuclideanSpace ℝ (Fin m × Fin d) :=
  WithLp.toLp 2 (fun p : Fin m × Fin d => W₁ p.1 p.2)

/-- Read a first-layer weight matrix back from `EuclideanSpace ℝ (Fin m × Fin d)`. -/
def euclidToW1 (θ : EuclideanSpace ℝ (Fin m × Fin d)) : Matrix (Fin m) (Fin d) ℝ :=
  fun i j => θ (i, j)

/-- Two-layer scalar forward pass viewed as a predictor on Euclidean first-layer weights. -/
def euclidTwoLayerForward (w₂ : Fin m → ℝ) (σ : ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin m × Fin d)) (x : Fin d → ℝ) : ℝ :=
  twoLayerForward (euclidToW1 θ) w₂ σ x

/-- Exact Hilbert-space gradient of `θ ↦ euclidTwoLayerForward w₂ σ θ x` on
`EuclideanSpace ℝ (Fin m × Fin d)`. -/
theorem hasGradientAt_euclidTwoLayerForward (w₂ : Fin m → ℝ) (σ : ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin m × Fin d)) (x : Fin d → ℝ)
    (hdiff : ∀ i : Fin m, DifferentiableAt ℝ σ (preactivation (euclidToW1 θ) x i)) :
    HasGradientAt (fun w => euclidTwoLayerForward w₂ σ w x)
      (WithLp.toLp 2 (fun p : Fin m × Fin d =>
        w₂ p.1 * deriv σ (preactivation (euclidToW1 θ) x p.1) * x p.2)) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let g : EuclideanSpace ℝ (Fin m × Fin d) :=
    WithLp.toLp 2 (fun p : Fin m × Fin d =>
      w₂ p.1 * deriv σ (preactivation (euclidToW1 θ) x p.1) * x p.2)
  have hpre : ∀ i : Fin m,
      HasFDerivAt (fun w : EuclideanSpace ℝ (Fin m × Fin d) => preactivation (euclidToW1 w) x i)
        (∑ j : Fin d, (x j) • (EuclideanSpace.proj (i, j) :
          EuclideanSpace ℝ (Fin m × Fin d) →L[ℝ] ℝ)) θ := by
    intro i
    have hterm : ∀ j : Fin d,
        HasFDerivAt (fun w : EuclideanSpace ℝ (Fin m × Fin d) => w (i, j) * x j)
          ((x j) • (EuclideanSpace.proj (i, j) :
            EuclideanSpace ℝ (Fin m × Fin d) →L[ℝ] ℝ)) θ := by
      intro j
      have hp : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin m × Fin d) => w (i, j))
          (EuclideanSpace.proj (i, j) : EuclideanSpace ℝ (Fin m × Fin d) →L[ℝ] ℝ) θ :=
        (EuclideanSpace.proj (i, j) : EuclideanSpace ℝ (Fin m × Fin d) →L[ℝ] ℝ).hasFDerivAt
      simpa [mul_comm] using hp.const_mul (x j)
    have hsum := HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ => hterm j)
    simpa [preactivation, euclidToW1] using hsum
  have hunit : ∀ i : Fin m,
      HasFDerivAt
        (fun w : EuclideanSpace ℝ (Fin m × Fin d) => w₂ i * σ (preactivation (euclidToW1 w) x i))
        ((w₂ i * deriv σ (preactivation (euclidToW1 θ) x i)) •
          ∑ j : Fin d, (x j) • (EuclideanSpace.proj (i, j) :
            EuclideanSpace ℝ (Fin m × Fin d) →L[ℝ] ℝ)) θ := by
    intro i
    have hcomp := (hdiff i).hasDerivAt.comp_hasFDerivAt θ (hpre i)
    simpa [smul_smul] using hcomp.const_mul (w₂ i)
  have htot := HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => hunit i)
  have hmap_eq :
      (∑ i : Fin m, (w₂ i * deriv σ (preactivation (euclidToW1 θ) x i)) •
        ∑ j : Fin d, (x j) • (EuclideanSpace.proj (i, j) :
          EuclideanSpace ℝ (Fin m × Fin d) →L[ℝ] ℝ)) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m × Fin d)) g := by
    ext v
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, PiLp.proj_apply,
      InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      g]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hmap_eq] at htot
  exact htot

/-- **Exact Identity with `Objects.Derived.tangentLinearizedPredictor`**:
for differentiable hidden activations, `tangentOutput` coincides identically with
`Objects.Derived.tangentLinearizedPredictor` evaluated on `EuclideanSpace ℝ (Fin m × Fin d)`
at `θ₀ = w1ToEuclid W₁` and step displacement `Δθ = w1ToEuclid (firstLayerStep - W₁)`. -/
theorem tangentOutput_eq_tangentLinearizedPredictor (W₁ : Matrix (Fin m) (Fin d) ℝ)
    (w₂ : Fin m → ℝ) (σ : ℝ → ℝ) (x : Fin d → ℝ) (y lr1 : ℝ)
    (hdiff : ∀ i : Fin m, DifferentiableAt ℝ σ (preactivation W₁ x i)) :
    tangentOutput W₁ w₂ σ x y lr1 =
      tangentLinearizedPredictor (euclidTwoLayerForward w₂ σ) (w1ToEuclid W₁)
        (w1ToEuclid (fun i j => firstLayerStep W₁ w₂ σ x y lr1 i j - W₁ i j)) x := by
  have heqW1 : euclidToW1 (w1ToEuclid W₁) = W₁ := by
    ext i j
    rfl
  have hgrad := hasGradientAt_euclidTwoLayerForward w₂ σ (w1ToEuclid W₁) x (by
    simpa [heqW1] using hdiff)
  unfold tangentLinearizedPredictor tangentOutput
  rw [hgrad.gradient]
  have hf0 : euclidTwoLayerForward w₂ σ (w1ToEuclid W₁) x = twoLayerForward W₁ w₂ σ x := by
    simp [euclidTwoLayerForward, heqW1]
  rw [hf0]
  congr 1
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, w1ToEuclid]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  have hpre_eq : preactivation (euclidToW1 (WithLp.toLp 2 fun p : Fin m × Fin d => W₁ p.1 p.2)) x i =
      preactivation W₁ x i := rfl
  simp only [hpre_eq]
  unfold preactivation
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-! ## Section 2: Exact Tangent Update, Activation Remainder, and Quadratic MVT Bound -/

/-- Exact tangent update magnitude in terms of the squared gradient factors. -/
theorem tangentUpdate_eq (W₁ : Matrix (Fin m) (Fin d) ℝ) (w₂ : Fin m → ℝ) (σ : ℝ → ℝ)
    (x : Fin d → ℝ) (y lr1 : ℝ) :
    (∑ i : Fin m, w₂ i * deriv σ (preactivation W₁ x i) *
        (preactivation (firstLayerStep W₁ w₂ σ x y lr1) x i - preactivation W₁ x i)) =
      -lr1 * outputResidual W₁ w₂ σ x y * inputEnergy x *
        ∑ i : Fin m, (w₂ i * deriv σ (preactivation W₁ x i)) ^ 2 := by
  have hterm : ∀ i,
      w₂ i * deriv σ (preactivation W₁ x i) *
          (preactivation (firstLayerStep W₁ w₂ σ x y lr1) x i - preactivation W₁ x i) =
        -lr1 * outputResidual W₁ w₂ σ x y * inputEnergy x *
          (w₂ i * deriv σ (preactivation W₁ x i)) ^ 2 := by
    intro i
    rw [preactivation_step]
    ring
  simp_rw [hterm, ← Finset.mul_sum]

/-- The post-step network output minus the tangent output equals the weighted sum of activation
remainders. -/
theorem forward_after_sub_tangent (W₁ : Matrix (Fin m) (Fin d) ℝ) (w₂ : Fin m → ℝ) (σ : ℝ → ℝ)
    (x : Fin d → ℝ) (y lr1 : ℝ) :
    twoLayerForward (firstLayerStep W₁ w₂ σ x y lr1) w₂ σ x - tangentOutput W₁ w₂ σ x y lr1 =
      ∑ i : Fin m, w₂ i *
        (σ (preactivation (firstLayerStep W₁ w₂ σ x y lr1) x i) -
          σ (preactivation W₁ x i) -
          deriv σ (preactivation W₁ x i) *
            (preactivation (firstLayerStep W₁ w₂ σ x y lr1) x i - preactivation W₁ x i)) := by
  unfold tangentOutput twoLayerForward
  rw [← sub_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem abs_forward_after_sub_tangent (W₁ : Matrix (Fin m) (Fin d) ℝ) (w₂ : Fin m → ℝ)
    (σ : ℝ → ℝ) (x : Fin d → ℝ) (y lr1 : ℝ) :
    |twoLayerForward (firstLayerStep W₁ w₂ σ x y lr1) w₂ σ x - tangentOutput W₁ w₂ σ x y lr1| ≤
      ∑ i : Fin m, |w₂ i| *
        |σ (preactivation (firstLayerStep W₁ w₂ σ x y lr1) x i) -
          σ (preactivation W₁ x i) -
          deriv σ (preactivation W₁ x i) *
            (preactivation (firstLayerStep W₁ w₂ σ x y lr1) x i - preactivation W₁ x i)| := by
  rw [forward_after_sub_tangent]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul]

/-- Mean-value quadratic remainder bound: if `σ` is differentiable and `deriv σ` is `M`-Lipschitz,
then `|σ u - σ v - deriv σ v * (u - v)| ≤ M * |u - v|²`. -/
theorem abs_quadratic_remainder (σ : ℝ → ℝ) (hσ : Differentiable ℝ σ) {M : ℝ}
    (hM : 0 ≤ M) (hLip : ∀ a b, |deriv σ a - deriv σ b| ≤ M * |a - b|) (u v : ℝ) :
    |σ u - σ v - deriv σ v * (u - v)| ≤ M * |u - v| ^ 2 := by
  set diff : ℝ := u - v
  let φ : ℝ → ℝ := fun t => σ (v + t * diff) - σ v - t * (deriv σ v * diff)
  have hφdiff : Differentiable ℝ φ :=
    ((hσ.comp ((differentiable_const _).add (differentiable_id.mul (differentiable_const _)))).sub
        (differentiable_const _)).sub
      (differentiable_id.mul (differentiable_const _))
  obtain ⟨c, hc, hslope⟩ :=
    exists_deriv_eq_slope φ zero_lt_one hφdiff.continuous.continuousOn hφdiff.differentiableOn
  have hinner : HasDerivAt (fun t => v + t * diff) diff c := by
    simpa using HasDerivAt.const_add v ((hasDerivAt_id c).mul_const diff)
  have hcomp : HasDerivAt (fun t => σ (v + t * diff)) (deriv σ (v + c * diff) * diff) c := by
    simpa [Function.comp_def] using
      HasDerivAt.comp c ((hσ (v + c * diff)).hasDerivAt) hinner
  have hlin : HasDerivAt (fun t => t * (deriv σ v * diff)) (deriv σ v * diff) c := by
    simpa using (hasDerivAt_id c).mul_const (deriv σ v * diff)
  have hφ : HasDerivAt φ ((deriv σ (v + c * diff) - deriv σ v) * diff) c := by
    have hsub := (hcomp.sub (hasDerivAt_const c (σ v))).sub hlin
    have heq : φ =ᶠ[nhds c]
        ((fun t => σ (v + t * diff)) - fun _ => σ v) - fun t => t * (deriv σ v * diff) := by
      refine Filter.EventuallyEq.of_eq ?_
      ext t
      simp [φ]
    exact (hsub.congr_of_eventuallyEq heq.symm).congr_deriv (by ring)
  have hderiv : deriv φ c = (deriv σ (v + c * diff) - deriv σ v) * diff := hφ.deriv
  have hφ1 : deriv φ c = φ 1 := by
    simpa [show φ 0 = 0 by simp [φ], sub_zero] using hslope
  have hlipc : |deriv σ (v + c * diff) - deriv σ v| ≤ M * |c| * |diff| := by
    have hpt : v + c * diff - v = c * diff := by ring
    calc
      |deriv σ (v + c * diff) - deriv σ v| ≤ M * |(v + c * diff) - v| := hLip _ _
      _ = M * |c * diff| := by rw [hpt]
      _ = M * |c| * |diff| := by rw [abs_mul]; ring
  have hcabs : |c| ≤ 1 := by
    rw [abs_of_pos hc.1]
    exact le_of_lt hc.2
  calc
    |σ u - σ v - deriv σ v * (u - v)| = |φ 1| := by simp [φ, diff]
    _ = |(deriv σ (v + c * diff) - deriv σ v) * diff| := by rw [← hφ1, hderiv]
    _ = |deriv σ (v + c * diff) - deriv σ v| * |diff| := abs_mul _ _
    _ ≤ (M * |c| * |diff|) * |diff| := mul_le_mul_of_nonneg_right hlipc (abs_nonneg _)
    _ = M * |c| * (|diff| * |diff|) := by ring
    _ ≤ M * 1 * (|diff| * |diff|) := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        exact mul_le_mul_of_nonneg_left hcabs hM
    _ = M * |u - v| ^ 2 := by simp [diff, sq, mul_one]

/-- Weighted squared-displacement bound on the tangent approximation error. -/
theorem abs_forward_quadratic (W₁ : Matrix (Fin m) (Fin d) ℝ) (w₂ : Fin m → ℝ) (σ : ℝ → ℝ)
    (hσdiff : Differentiable ℝ σ) (x : Fin d → ℝ) (y lr1 : ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hLip : ∀ a b, |deriv σ a - deriv σ b| ≤ M * |a - b|) :
    |twoLayerForward (firstLayerStep W₁ w₂ σ x y lr1) w₂ σ x - tangentOutput W₁ w₂ σ x y lr1| ≤
      M * ∑ i : Fin m, |w₂ i| *
        |preactivation (firstLayerStep W₁ w₂ σ x y lr1) x i - preactivation W₁ x i| ^ 2 := by
  refine (abs_forward_after_sub_tangent W₁ w₂ σ x y lr1).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  calc
    |w₂ i| *
        |σ (preactivation (firstLayerStep W₁ w₂ σ x y lr1) x i) -
          σ (preactivation W₁ x i) -
          deriv σ (preactivation W₁ x i) *
            (preactivation (firstLayerStep W₁ w₂ σ x y lr1) x i - preactivation W₁ x i)| ≤
        |w₂ i| * (M *
          |preactivation (firstLayerStep W₁ w₂ σ x y lr1) x i - preactivation W₁ x i| ^ 2) :=
      mul_le_mul_of_nonneg_left (abs_quadratic_remainder σ hσdiff hM hLip _ _) (abs_nonneg _)
    _ = M * (|w₂ i| *
        |preactivation (firstLayerStep W₁ w₂ σ x y lr1) x i - preactivation W₁ x i| ^ 2) := by ring

/-! ## Section 3: Unified `ABCParam` Tangent-Gap Theorem & Regime Corollaries -/

/-- **Unified `ABCParam` Tangent-Gap Bound (`abc_tangent_gap`)**:
for any `abc : ABCParam (twoLayerShapes d m)`, any base learning rate `baseLr`, and any readout
weights bounded by `abcReadoutScale abc`, the gap between the actual post-step output and its
first-order tangent approximation is bounded by
`M * ((m : ℝ) * (abcReadoutScale abc)³ * |abcFirstLr abc baseLr|²) * |res|² * L² * ‖x‖₂⁴`. -/
theorem abc_tangent_gap (abc : ABCParam (twoLayerShapes d m)) (baseLr : ℝ)
    (W₁ : Matrix (Fin m) (Fin d) ℝ) (w₂ : Fin m → ℝ) (σ : ℝ → ℝ)
    (hσdiff : Differentiable ℝ σ) (x : Fin d → ℝ) (y : ℝ) {L M : ℝ}
    (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hLip : ∀ a b, |deriv σ a - deriv σ b| ≤ M * |a - b|)
    (hW : ∀ i, |w₂ i| ≤ abcReadoutScale abc)
    (hσ : ∀ i, |deriv σ (preactivation W₁ x i)| ≤ L) :
    |twoLayerForward (firstLayerStep W₁ w₂ σ x y (abcFirstLr abc baseLr)) w₂ σ x -
        tangentOutput W₁ w₂ σ x y (abcFirstLr abc baseLr)| ≤
      M * ((m : ℝ) * abcReadoutScale abc ^ 3 * |abcFirstLr abc baseLr| ^ 2) *
        (|outputResidual W₁ w₂ σ x y| ^ 2 * L ^ 2 * inputEnergy x ^ 2) := by
  let lr1 : ℝ := abcFirstLr abc baseLr
  refine (abs_forward_quadratic W₁ w₂ σ hσdiff x y lr1 hM hLip).trans ?_
  set stepBound : ℝ := (|lr1| * abcReadoutScale abc) *
    (|outputResidual W₁ w₂ σ x y| * L * inputEnergy x)
  have hstep : ∀ i,
      |preactivation (firstLayerStep W₁ w₂ σ x y lr1) x i - preactivation W₁ x i| ≤ stepBound :=
    fun i => abc_preactivation_step_le abc baseLr W₁ w₂ σ x y i hL (hW i) (hσ i)
  have hscale_nn : 0 ≤ abcReadoutScale abc := abcReadoutScale_nonneg abc
  have hterm : ∀ i, |w₂ i| *
      |preactivation (firstLayerStep W₁ w₂ σ x y lr1) x i - preactivation W₁ x i| ^ 2 ≤
      abcReadoutScale abc * stepBound ^ 2 := by
    intro i
    have hsq : |preactivation (firstLayerStep W₁ w₂ σ x y lr1) x i - preactivation W₁ x i| ^ 2 ≤
        stepBound ^ 2 := by
      simpa [sq] using mul_self_le_mul_self (abs_nonneg _) (hstep i)
    exact mul_le_mul (hW i) hsq (sq_nonneg _) hscale_nn
  have hsum : ∑ i : Fin m, |w₂ i| *
      |preactivation (firstLayerStep W₁ w₂ σ x y lr1) x i - preactivation W₁ x i| ^ 2 ≤
      (m : ℝ) * (abcReadoutScale abc * stepBound ^ 2) := by
    refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hMsum := mul_le_mul_of_nonneg_left hsum hM
  have hrewrite : M * ((m : ℝ) * (abcReadoutScale abc * stepBound ^ 2)) =
      M * ((m : ℝ) * abcReadoutScale abc ^ 3 * |abcFirstLr abc baseLr| ^ 2) *
        (|outputResidual W₁ w₂ σ x y| ^ 2 * L ^ 2 * inputEnergy x ^ 2) := by
    simp only [stepBound, lr1]
    ring
  rw [hrewrite] at hMsum
  exact hMsum

/-- Direct `Objects.Derived.tangentLinearizedPredictor` form of `abc_tangent_gap`. -/
theorem abc_tangentLinearizedPredictor_gap (abc : ABCParam (twoLayerShapes d m))
    (baseLr : ℝ) (W₁ : Matrix (Fin m) (Fin d) ℝ) (w₂ : Fin m → ℝ) (σ : ℝ → ℝ)
    (hσdiff : Differentiable ℝ σ) (x : Fin d → ℝ) (y : ℝ) {L M : ℝ}
    (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hLip : ∀ a b, |deriv σ a - deriv σ b| ≤ M * |a - b|)
    (hW : ∀ i, |w₂ i| ≤ abcReadoutScale abc)
    (hσ : ∀ i, |deriv σ (preactivation W₁ x i)| ≤ L) :
    |twoLayerForward (firstLayerStep W₁ w₂ σ x y (abcFirstLr abc baseLr)) w₂ σ x -
        tangentLinearizedPredictor (euclidTwoLayerForward w₂ σ) (w1ToEuclid W₁)
          (w1ToEuclid (fun i j =>
            firstLayerStep W₁ w₂ σ x y (abcFirstLr abc baseLr) i j - W₁ i j)) x| ≤
      M * ((m : ℝ) * abcReadoutScale abc ^ 3 * |abcFirstLr abc baseLr| ^ 2) *
        (|outputResidual W₁ w₂ σ x y| ^ 2 * L ^ 2 * inputEnergy x ^ 2) := by
  rw [← tangentOutput_eq_tangentLinearizedPredictor W₁ w₂ σ x y (abcFirstLr abc baseLr)
    (fun i => hσdiff _)]
  exact abc_tangent_gap abc baseLr W₁ w₂ σ hσdiff x y hL hM hLip hW hσ

/-- **NTK Scaling (`ABCParam.ntk`)**: tangent approximation error vanishes at rate
`O(baseLr² / √m)`. -/
theorem ntk_tangent_gap (hm : 0 < m) {baseLr : ℝ} (hbase : 0 ≤ baseLr)
    (W₁ : Matrix (Fin m) (Fin d) ℝ) (w₂ : Fin m → ℝ) (σ : ℝ → ℝ)
    (hσdiff : Differentiable ℝ σ) (x : Fin d → ℝ) (y : ℝ) {L M : ℝ}
    (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hLip : ∀ a b, |deriv σ a - deriv σ b| ≤ M * |a - b|)
    (hW : ∀ i, |w₂ i| ≤ abcReadoutScale (ABCParam.ntk (twoLayerShapes d m)))
    (hσ : ∀ i, |deriv σ (preactivation W₁ x i)| ≤ L) :
    |twoLayerForward (firstLayerStep W₁ w₂ σ x y
          (abcFirstLr (ABCParam.ntk (twoLayerShapes d m)) baseLr)) w₂ σ x -
        tangentOutput W₁ w₂ σ x y (abcFirstLr (ABCParam.ntk (twoLayerShapes d m)) baseLr)| ≤
      M * (baseLr ^ 2 * |outputResidual W₁ w₂ σ x y| ^ 2 * L ^ 2 *
        inputEnergy x ^ 2 / Real.sqrt (m : ℝ)) := by
  have h := abc_tangent_gap (ABCParam.ntk (twoLayerShapes d m)) baseLr W₁ w₂ σ hσdiff x y
    hL hM hLip hW hσ
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsqrt_ne : Real.sqrt (m : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hm_pos
  have hsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
  have hfac : (m : ℝ) * abcReadoutScale (ABCParam.ntk (twoLayerShapes d m)) ^ 3 *
      |abcFirstLr (ABCParam.ntk (twoLayerShapes d m)) baseLr| ^ 2 =
      baseLr ^ 2 / Real.sqrt (m : ℝ) := by
    rw [abcFirstLr_ntk, abcReadoutScale_ntk, abs_of_nonneg hbase]
    field_simp [hsqrt_ne]
    rw [hsq]
  rw [hfac] at h
  calc
    |twoLayerForward _ w₂ σ x - tangentOutput _ w₂ σ x y _|
      ≤ M * (baseLr ^ 2 / Real.sqrt (m : ℝ)) *
          (|outputResidual W₁ w₂ σ x y| ^ 2 * L ^ 2 * inputEnergy x ^ 2) := h
    _ = M * (baseLr ^ 2 * |outputResidual W₁ w₂ σ x y| ^ 2 * L ^ 2 *
          inputEnergy x ^ 2 / Real.sqrt (m : ℝ)) := by ring

/-- **Canonical Uniform-LR `μP` Scaling (`ABCParam.mup`)**: tangent approximation error vanishes at
rate `O(baseLr² / m²)`. -/
theorem mup_uniformLR_tangent_gap (hm : 0 < m) {baseLr : ℝ} (hbase : 0 ≤ baseLr)
    (W₁ : Matrix (Fin m) (Fin d) ℝ) (w₂ : Fin m → ℝ) (σ : ℝ → ℝ)
    (hσdiff : Differentiable ℝ σ) (x : Fin d → ℝ) (y : ℝ) {L M : ℝ}
    (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hLip : ∀ a b, |deriv σ a - deriv σ b| ≤ M * |a - b|)
    (hW : ∀ i, |w₂ i| ≤ abcReadoutScale (ABCParam.mup (twoLayerShapes d m)))
    (hσ : ∀ i, |deriv σ (preactivation W₁ x i)| ≤ L) :
    |twoLayerForward (firstLayerStep W₁ w₂ σ x y
          (abcFirstLr (ABCParam.mup (twoLayerShapes d m)) baseLr)) w₂ σ x -
        tangentOutput W₁ w₂ σ x y (abcFirstLr (ABCParam.mup (twoLayerShapes d m)) baseLr)| ≤
      M * (baseLr ^ 2 * |outputResidual W₁ w₂ σ x y| ^ 2 * L ^ 2 *
        inputEnergy x ^ 2) / (m : ℝ) ^ 2 := by
  have h := abc_tangent_gap (ABCParam.mup (twoLayerShapes d m)) baseLr W₁ w₂ σ hσdiff x y
    hL hM hLip hW hσ
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hm)
  have hfac : (m : ℝ) * abcReadoutScale (ABCParam.mup (twoLayerShapes d m)) ^ 3 *
      |abcFirstLr (ABCParam.mup (twoLayerShapes d m)) baseLr| ^ 2 =
      baseLr ^ 2 / (m : ℝ) ^ 2 := by
    rw [abcFirstLr_mup, abcReadoutScale_mup, abs_of_nonneg hbase]
    field_simp [hm_ne]
  rw [hfac] at h
  calc
    |twoLayerForward _ w₂ σ x - tangentOutput _ w₂ σ x y _|
      ≤ M * (baseLr ^ 2 / (m : ℝ) ^ 2) *
          (|outputResidual W₁ w₂ σ x y| ^ 2 * L ^ 2 * inputEnergy x ^ 2) := h
    _ = M * (baseLr ^ 2 * |outputResidual W₁ w₂ σ x y| ^ 2 * L ^ 2 *
          inputEnergy x ^ 2) / (m : ℝ) ^ 2 := by ring

/-- **Absorbed Maximal-Update Scaling (`ABCParam.mupAbsorbed`)**: the tangent remainder stays
`O(baseLr² * |f(x) - y|²)`, independent of width `m`. -/
theorem mupAbsorbed_tangent_gap (hm : 0 < m) {baseLr : ℝ} (hbase : 0 ≤ baseLr)
    (W₁ : Matrix (Fin m) (Fin d) ℝ) (w₂ : Fin m → ℝ) (σ : ℝ → ℝ)
    (hσdiff : Differentiable ℝ σ) (x : Fin d → ℝ) (y : ℝ) {L M : ℝ}
    (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hLip : ∀ a b, |deriv σ a - deriv σ b| ≤ M * |a - b|)
    (hW : ∀ i, |w₂ i| ≤ abcReadoutScale (ABCParam.mupAbsorbed (twoLayerShapes d m)))
    (hσ : ∀ i, |deriv σ (preactivation W₁ x i)| ≤ L) :
    |twoLayerForward (firstLayerStep W₁ w₂ σ x y
          (abcFirstLr (ABCParam.mupAbsorbed (twoLayerShapes d m)) baseLr)) w₂ σ x -
        tangentOutput W₁ w₂ σ x y
          (abcFirstLr (ABCParam.mupAbsorbed (twoLayerShapes d m)) baseLr)| ≤
      M * baseLr ^ 2 * |outputResidual W₁ w₂ σ x y| ^ 2 * L ^ 2 * inputEnergy x ^ 2 := by
  have h := abc_tangent_gap (ABCParam.mupAbsorbed (twoLayerShapes d m)) baseLr W₁ w₂ σ hσdiff
    x y hL hM hLip hW hσ
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hm)
  have hfac : (m : ℝ) * abcReadoutScale (ABCParam.mupAbsorbed (twoLayerShapes d m)) ^ 3 *
      |abcFirstLr (ABCParam.mupAbsorbed (twoLayerShapes d m)) baseLr| ^ 2 = baseLr ^ 2 := by
    rw [abcFirstLr_mupAbsorbed, abcReadoutScale_mupAbsorbed,
      abs_of_nonneg (mul_nonneg hbase (Nat.cast_nonneg m))]
    field_simp [hm_ne]
  rw [hfac] at h
  linarith

/-- **Mean-Field Scaling (`ABCParam.meanField`)**: the tangent remainder likewise stays
`O(baseLr² * |f(x) - y|²)`, independent of width `m`. -/
theorem meanField_tangent_gap (hm : 0 < m) {baseLr : ℝ} (hbase : 0 ≤ baseLr)
    (W₁ : Matrix (Fin m) (Fin d) ℝ) (w₂ : Fin m → ℝ) (σ : ℝ → ℝ)
    (hσdiff : Differentiable ℝ σ) (x : Fin d → ℝ) (y : ℝ) {L M : ℝ}
    (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hLip : ∀ a b, |deriv σ a - deriv σ b| ≤ M * |a - b|)
    (hW : ∀ i, |w₂ i| ≤ abcReadoutScale (ABCParam.meanField (twoLayerShapes d m)))
    (hσ : ∀ i, |deriv σ (preactivation W₁ x i)| ≤ L) :
    |twoLayerForward (firstLayerStep W₁ w₂ σ x y
          (abcFirstLr (ABCParam.meanField (twoLayerShapes d m)) baseLr)) w₂ σ x -
        tangentOutput W₁ w₂ σ x y
          (abcFirstLr (ABCParam.meanField (twoLayerShapes d m)) baseLr)| ≤
      M * baseLr ^ 2 * |outputResidual W₁ w₂ σ x y| ^ 2 * L ^ 2 * inputEnergy x ^ 2 := by
  have h := abc_tangent_gap (ABCParam.meanField (twoLayerShapes d m)) baseLr W₁ w₂ σ hσdiff
    x y hL hM hLip hW hσ
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hm)
  have hfac : (m : ℝ) * abcReadoutScale (ABCParam.meanField (twoLayerShapes d m)) ^ 3 *
      |abcFirstLr (ABCParam.meanField (twoLayerShapes d m)) baseLr| ^ 2 = baseLr ^ 2 := by
    rw [abcFirstLr_meanField, abcReadoutScale_meanField,
      abs_of_nonneg (mul_nonneg hbase (Nat.cast_nonneg m))]
    field_simp [hm_ne]
  rw [hfac] at h
  linarith

/-! ## Section 4: Canonical `Problems.TheoremFamily` Exports & Dominance Edges -/

section TheoremFamilies

/-- Canonical `TheoremFamily`: unified `ABCParam` + `HasFrozenMask` tangent-linearization gap
grounded directly on `Objects.Derived.tangentLinearizedPredictor` and `Objects.Setup`. -/
def abcTangentGapFamily {d m n : ℕ}
    (abc : ABCParam (twoLayerShapes d m)) (baseLr : ℝ)
    (spec : OptimizerSpec) (hdisc : spec.update ≠ .gradientFlow) (hsched : spec.schedule = .constant)
    (cfg : UpdateConfig spec.update (twoLayerShapes d m))
    [MeasurableSpace (spec.StateType (twoLayerShapes d m))]
    (σ : ℝ → ℝ) (hσdiff : Differentiable ℝ σ) (x : Fin d → ℝ) (y : ℝ) {L M : ℝ}
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hLip : ∀ a b, |deriv σ a - deriv σ b| ≤ M * |a - b|) :
    TheoremFamily
      (Setup (Fin d → ℝ) ℝ ℝ (TensorPack ℝ (twoLayerShapes d m))
        (spec.StateType (twoLayerShapes d m)) ℕ (Fin n → (Fin d → ℝ) × ℝ)) where
  region := {s | (∀ p, s.model p = twoLayerForward (unpackW1 p) (unpackW2 p) σ) ∧
      ∃ A : DiscreteAlgorithm (Fin n → (Fin d → ℝ) × ℝ)
          (spec.StateType (twoLayerShapes d m)) (TensorPack ℝ (twoLayerShapes d m)),
        s.algorithm = A.toAlgorithm ∧
        HasABCParam abc baseLr (m : ℝ) spec hdisc cfg A ∧
        HasFrozenMask (firstLayerOnlyMask d m) spec hdisc cfg A}
  conclusion := fun _ =>
    ∀ (p : TensorPack ℝ (twoLayerShapes d m)) (t : ℕ),
      (∀ i, |unpackW2 p i| ≤ abcReadoutScale abc) →
      (∀ i, |deriv σ (preactivation (unpackW1 p) x i)| ≤ L) →
      |twoLayerForward
            (firstLayerStep (unpackW1 p) (unpackW2 p) σ x y
              (PackState.get (effectiveLrPack spec cfg t) ⟨0, Nat.zero_lt_succ 1⟩))
            (unpackW2 p) σ x -
          tangentLinearizedPredictor (euclidTwoLayerForward (unpackW2 p) σ)
            (w1ToEuclid (unpackW1 p))
            (w1ToEuclid (fun i j =>
              firstLayerStep (unpackW1 p) (unpackW2 p) σ x y
                (PackState.get (effectiveLrPack spec cfg t) ⟨0, Nat.zero_lt_succ 1⟩) i j -
                unpackW1 p i j)) x| ≤
        M * ((m : ℝ) * abcReadoutScale abc ^ 3 * |abcFirstLr abc baseLr| ^ 2) *
          (|outputResidual (unpackW1 p) (unpackW2 p) σ x y| ^ 2 * L ^ 2 * inputEnergy x ^ 2)
  family := .optimization
  signature := {
    observable := .optimization
    operator := .sensitivityShift
    quantifier := .deterministic
    modality := .upper
  }
  proved := fun _ ⟨_, _, _, habc, _⟩ p t hW hσ => by
    rw [hasABCParam_firstLayer_effectiveLr habc hsched t]
    exact abc_tangentLinearizedPredictor_gap abc baseLr (unpackW1 p) (unpackW2 p) σ hσdiff
      x y hL hM hLip hW hσ

/-- Specialized `TheoremFamily` for `IsNTKParam`: `O(baseLr² / √m)` tangent-linearization gap. -/
def ntkTangentGapFamily {d m n : ℕ} (hm : 0 < m) {baseLr : ℝ} (hbase : 0 ≤ baseLr)
    (spec : OptimizerSpec) (hdisc : spec.update ≠ .gradientFlow) (hsched : spec.schedule = .constant)
    (cfg : UpdateConfig spec.update (twoLayerShapes d m))
    [MeasurableSpace (spec.StateType (twoLayerShapes d m))]
    (σ : ℝ → ℝ) (hσdiff : Differentiable ℝ σ) (x : Fin d → ℝ) (y : ℝ) {L M : ℝ}
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hLip : ∀ a b, |deriv σ a - deriv σ b| ≤ M * |a - b|) :
    TheoremFamily
      (Setup (Fin d → ℝ) ℝ ℝ (TensorPack ℝ (twoLayerShapes d m))
        (spec.StateType (twoLayerShapes d m)) ℕ (Fin n → (Fin d → ℝ) × ℝ)) where
  region := {s | (∀ p, s.model p = twoLayerForward (unpackW1 p) (unpackW2 p) σ) ∧
      ∃ A : DiscreteAlgorithm (Fin n → (Fin d → ℝ) × ℝ)
          (spec.StateType (twoLayerShapes d m)) (TensorPack ℝ (twoLayerShapes d m)),
        s.algorithm = A.toAlgorithm ∧
        IsNTKParam baseLr (m : ℝ) spec hdisc cfg A ∧
        HasFrozenMask (firstLayerOnlyMask d m) spec hdisc cfg A}
  conclusion := fun _ =>
    ∀ (p : TensorPack ℝ (twoLayerShapes d m)) (t : ℕ),
      (∀ i, |unpackW2 p i| ≤ abcReadoutScale (ABCParam.ntk (twoLayerShapes d m))) →
      (∀ i, |deriv σ (preactivation (unpackW1 p) x i)| ≤ L) →
      |twoLayerForward
            (firstLayerStep (unpackW1 p) (unpackW2 p) σ x y
              (PackState.get (effectiveLrPack spec cfg t) ⟨0, Nat.zero_lt_succ 1⟩))
            (unpackW2 p) σ x -
          tangentLinearizedPredictor (euclidTwoLayerForward (unpackW2 p) σ)
            (w1ToEuclid (unpackW1 p))
            (w1ToEuclid (fun i j =>
              firstLayerStep (unpackW1 p) (unpackW2 p) σ x y
                (PackState.get (effectiveLrPack spec cfg t) ⟨0, Nat.zero_lt_succ 1⟩) i j -
                unpackW1 p i j)) x| ≤
        M * (baseLr ^ 2 * |outputResidual (unpackW1 p) (unpackW2 p) σ x y| ^ 2 * L ^ 2 *
          inputEnergy x ^ 2 / Real.sqrt (m : ℝ))
  family := .optimization
  signature := {
    observable := .optimization
    operator := .sensitivityShift
    quantifier := .deterministic
    modality := .upper
  }
  proved := fun _ ⟨_, _, _, habc, _⟩ p t hW hσ => by
    rw [hasABCParam_firstLayer_effectiveLr habc hsched t]
    rw [← tangentOutput_eq_tangentLinearizedPredictor (unpackW1 p) (unpackW2 p) σ x y _
      (fun i => hσdiff _)]
    exact ntk_tangent_gap hm hbase (unpackW1 p) (unpackW2 p) σ hσdiff x y hL hM hLip hW hσ

/-- Specialized `TheoremFamily` for `IsMuPParam` (`ABCParam.mupAbsorbed`): width-independent
`O(baseLr²)` nonlinear tangent gap. -/
def mupAbsorbedTangentGapFamily {d m n : ℕ} (hm : 0 < m) {baseLr : ℝ} (hbase : 0 ≤ baseLr)
    (spec : OptimizerSpec) (hdisc : spec.update ≠ .gradientFlow) (hsched : spec.schedule = .constant)
    (cfg : UpdateConfig spec.update (twoLayerShapes d m))
    [MeasurableSpace (spec.StateType (twoLayerShapes d m))]
    (σ : ℝ → ℝ) (hσdiff : Differentiable ℝ σ) (x : Fin d → ℝ) (y : ℝ) {L M : ℝ}
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hLip : ∀ a b, |deriv σ a - deriv σ b| ≤ M * |a - b|) :
    TheoremFamily
      (Setup (Fin d → ℝ) ℝ ℝ (TensorPack ℝ (twoLayerShapes d m))
        (spec.StateType (twoLayerShapes d m)) ℕ (Fin n → (Fin d → ℝ) × ℝ)) where
  region := {s | (∀ p, s.model p = twoLayerForward (unpackW1 p) (unpackW2 p) σ) ∧
      ∃ A : DiscreteAlgorithm (Fin n → (Fin d → ℝ) × ℝ)
          (spec.StateType (twoLayerShapes d m)) (TensorPack ℝ (twoLayerShapes d m)),
        s.algorithm = A.toAlgorithm ∧
        IsMuPParam baseLr (m : ℝ) spec hdisc cfg A ∧
        HasFrozenMask (firstLayerOnlyMask d m) spec hdisc cfg A}
  conclusion := fun _ =>
    ∀ (p : TensorPack ℝ (twoLayerShapes d m)) (t : ℕ),
      (∀ i, |unpackW2 p i| ≤ abcReadoutScale (ABCParam.mupAbsorbed (twoLayerShapes d m))) →
      (∀ i, |deriv σ (preactivation (unpackW1 p) x i)| ≤ L) →
      |twoLayerForward
            (firstLayerStep (unpackW1 p) (unpackW2 p) σ x y
              (PackState.get (effectiveLrPack spec cfg t) ⟨0, Nat.zero_lt_succ 1⟩))
            (unpackW2 p) σ x -
          tangentLinearizedPredictor (euclidTwoLayerForward (unpackW2 p) σ)
            (w1ToEuclid (unpackW1 p))
            (w1ToEuclid (fun i j =>
              firstLayerStep (unpackW1 p) (unpackW2 p) σ x y
                (PackState.get (effectiveLrPack spec cfg t) ⟨0, Nat.zero_lt_succ 1⟩) i j -
                unpackW1 p i j)) x| ≤
        M * baseLr ^ 2 * |outputResidual (unpackW1 p) (unpackW2 p) σ x y| ^ 2 * L ^ 2 *
          inputEnergy x ^ 2
  family := .optimization
  signature := {
    observable := .optimization
    operator := .sensitivityShift
    quantifier := .deterministic
    modality := .upper
  }
  proved := fun _ ⟨_, _, _, habc, _⟩ p t hW hσ => by
    rw [hasABCParam_firstLayer_effectiveLr habc hsched t]
    rw [← tangentOutput_eq_tangentLinearizedPredictor (unpackW1 p) (unpackW2 p) σ x y _
      (fun i => hσdiff _)]
    exact mupAbsorbed_tangent_gap hm hbase (unpackW1 p) (unpackW2 p) σ hσdiff x y hL hM hLip hW hσ

/-- Kernel-checked dominance edge: the unified `ABCParam` tangent-gap family instantiated at
`ABCParam.ntk` dominates `ntkTangentGapFamily`. -/
theorem abcTangentGap_dominates_ntk {d m n : ℕ} (hm : 0 < m) {baseLr : ℝ} (hbase : 0 ≤ baseLr)
    (spec : OptimizerSpec) (hdisc : spec.update ≠ .gradientFlow) (hsched : spec.schedule = .constant)
    (cfg : UpdateConfig spec.update (twoLayerShapes d m))
    [MeasurableSpace (spec.StateType (twoLayerShapes d m))]
    (σ : ℝ → ℝ) (hσdiff : Differentiable ℝ σ) (x : Fin d → ℝ) (y : ℝ) {L M : ℝ}
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hLip : ∀ a b, |deriv σ a - deriv σ b| ≤ M * |a - b|) :
    Dominates
      (abcTangentGapFamily (n := n) (ABCParam.ntk (twoLayerShapes d m)) baseLr
        spec hdisc hsched cfg σ hσdiff x y hL hM hLip).toClaimSpec
      (ntkTangentGapFamily (n := n) hm hbase spec hdisc hsched cfg σ hσdiff x y
        hL hM hLip).toClaimSpec := by
  refine ⟨fun _ hs => hs, fun _ _ h p t hW hσ => ?_⟩
  have h1 := h p t hW hσ
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsqrt_ne : Real.sqrt (m : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hm_pos
  have hsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
  have hfac : (m : ℝ) * abcReadoutScale (ABCParam.ntk (twoLayerShapes d m)) ^ 3 *
      |abcFirstLr (ABCParam.ntk (twoLayerShapes d m)) baseLr| ^ 2 =
      baseLr ^ 2 / Real.sqrt (m : ℝ) := by
    rw [abcFirstLr_ntk, abcReadoutScale_ntk, abs_of_nonneg hbase]
    field_simp [hsqrt_ne]
    rw [hsq]
  rw [hfac] at h1
  calc
    |twoLayerForward
          (firstLayerStep (unpackW1 p) (unpackW2 p) σ x y
            (PackState.get (effectiveLrPack spec cfg t) ⟨0, Nat.zero_lt_succ 1⟩))
          (unpackW2 p) σ x -
        tangentLinearizedPredictor (euclidTwoLayerForward (unpackW2 p) σ)
          (w1ToEuclid (unpackW1 p))
          (w1ToEuclid (fun i j =>
            firstLayerStep (unpackW1 p) (unpackW2 p) σ x y
              (PackState.get (effectiveLrPack spec cfg t) ⟨0, Nat.zero_lt_succ 1⟩) i j -
              unpackW1 p i j)) x|
      ≤ M * (baseLr ^ 2 / Real.sqrt (m : ℝ)) *
          (|outputResidual (unpackW1 p) (unpackW2 p) σ x y| ^ 2 * L ^ 2 * inputEnergy x ^ 2) := h1
    _ = M * (baseLr ^ 2 * |outputResidual (unpackW1 p) (unpackW2 p) σ x y| ^ 2 * L ^ 2 *
          inputEnergy x ^ 2 / Real.sqrt (m : ℝ)) := by ring

/-- Kernel-checked dominance edge: the unified `ABCParam` tangent-gap family instantiated at
`ABCParam.mupAbsorbed` dominates `mupAbsorbedTangentGapFamily`. -/
theorem abcTangentGap_dominates_mupAbsorbed {d m n : ℕ} (hm : 0 < m)
    {baseLr : ℝ} (hbase : 0 ≤ baseLr)
    (spec : OptimizerSpec) (hdisc : spec.update ≠ .gradientFlow) (hsched : spec.schedule = .constant)
    (cfg : UpdateConfig spec.update (twoLayerShapes d m))
    [MeasurableSpace (spec.StateType (twoLayerShapes d m))]
    (σ : ℝ → ℝ) (hσdiff : Differentiable ℝ σ) (x : Fin d → ℝ) (y : ℝ) {L M : ℝ}
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hLip : ∀ a b, |deriv σ a - deriv σ b| ≤ M * |a - b|) :
    Dominates
      (abcTangentGapFamily (n := n) (ABCParam.mupAbsorbed (twoLayerShapes d m)) baseLr
        spec hdisc hsched cfg σ hσdiff x y hL hM hLip).toClaimSpec
      (mupAbsorbedTangentGapFamily (n := n) hm hbase spec hdisc hsched cfg σ hσdiff x y
        hL hM hLip).toClaimSpec := by
  refine ⟨fun _ hs => hs, fun _ _ h p t hW hσ => ?_⟩
  have h1 := h p t hW hσ
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hm)
  have hfac : (m : ℝ) * abcReadoutScale (ABCParam.mupAbsorbed (twoLayerShapes d m)) ^ 3 *
      |abcFirstLr (ABCParam.mupAbsorbed (twoLayerShapes d m)) baseLr| ^ 2 = baseLr ^ 2 := by
    rw [abcFirstLr_mupAbsorbed, abcReadoutScale_mupAbsorbed,
      abs_of_nonneg (mul_nonneg hbase (Nat.cast_nonneg m))]
    field_simp [hm_ne]
  rw [hfac] at h1
  linarith

end TheoremFamilies

end OpenTheory.Theorems.Optimization
