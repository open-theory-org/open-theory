import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Gaussian integration by parts (Stein's identity)

Pure Layer 1 Gaussian calculus and integrability infrastructure on `ℝ`:

* `integrable_abs_rpow_mul_exp`: integrability of `u ↦ |u| ^ s * exp (-b * u ^ 2)` for `b > 0`
  and `s > -1`;
* `exp_shift_le`: uniform Gaussian shift domination `exp (-(z - u)²/2) ≤ exp (R²/2) * exp (-u²/4)`
  for `|z| ≤ R`;
* `stdGaussDensity`, `hasDerivAt_stdGaussDensity`, `integral_stdGaussDensity`, and
  `integrable_poly_stdGaussDensity`: the unnormalized standard Gaussian density
  `z ↦ exp (-(1 / 2) * z ^ 2)` and quadratic-growth integrability;
* `gaussian_ibp`: unnormalized Stein's identity
  `∫ g' z * stdGaussDensity z = ∫ z * g z * stdGaussDensity z` for differentiable `g` of linear
  growth with derivative of quadratic growth;
* `integral_gaussianReal_deriv_eq_mul`: normalized Stein's identity
  `∫ z, g' z ∂gaussianReal 0 1 = ∫ z, z * g z ∂gaussianReal 0 1`.
-/

noncomputable section

open Real MeasureTheory Filter Topology Set

namespace OpenTheory.Foundations.Probability.SteinIdentity

/-! ## Integrability of `|u|^s e^{-b u²}` and Gaussian shift domination -/

/-- Integrability of `u ↦ |u| ^ s * exp (-b * u ^ 2)` over `ℝ` for `b > 0` and `s > -1`. -/
theorem integrable_abs_rpow_mul_exp {b s : ℝ} (hb : 0 < b) (hs : -1 < s) :
    Integrable (fun u : ℝ => |u| ^ s * exp (-b * u ^ 2)) := by
  set g : ℝ → ℝ := fun u => |u| ^ s * exp (-b * u ^ 2)
  have hpos : IntegrableOn g (Ioi 0) := by
    refine (integrableOn_rpow_mul_exp_neg_mul_sq hb hs).congr_fun (fun u hu => ?_) measurableSet_Ioi
    simp [g, abs_of_pos (mem_Ioi.mp hu)]
  have h1 : Integrable ((Ioi (0 : ℝ)).indicator g) := hpos.integrable_indicator measurableSet_Ioi
  have h2 : Integrable (fun u => (Ioi (0 : ℝ)).indicator g (-u)) := h1.comp_neg
  refine (h1.add h2).congr ?_
  have hae : ∀ᵐ u : ℝ, u ∉ ({0} : Set ℝ) := measure_eq_zero_iff_ae_notMem.1 (measure_singleton 0)
  filter_upwards [hae] with u hu
  have hu : u ≠ 0 := by simpa using hu
  show (Ioi (0 : ℝ)).indicator g u + (Ioi (0 : ℝ)).indicator g (-u) = g u
  rcases lt_or_gt_of_ne hu with h | h
  · rw [Set.indicator_of_notMem (show u ∉ Ioi (0 : ℝ) from not_lt.2 h.le),
      Set.indicator_of_mem (show -u ∈ Ioi (0 : ℝ) from neg_pos.2 h)]
    simp [g, abs_neg]
  · rw [Set.indicator_of_mem (show u ∈ Ioi (0 : ℝ) from h),
      Set.indicator_of_notMem (show -u ∉ Ioi (0 : ℝ) from by simp; linarith)]
    simp

/-- Uniform Gaussian shift domination on compact intervals `|z| ≤ R`. -/
theorem exp_shift_le {z u R : ℝ} (hz : |z| ≤ R) :
    exp (-((z - u) ^ 2 / 2)) ≤ exp (R ^ 2 / 2) * exp (-(1 / 4) * u ^ 2) := by
  rw [← exp_add]
  apply exp_le_exp.2
  have hz2 : z ^ 2 ≤ R ^ 2 := by
    have := abs_nonneg z
    nlinarith [sq_abs z]
  nlinarith [sq_nonneg (u - 2 * z)]

/-! ## Unnormalized standard Gaussian density and Stein's identity -/

/-- The unnormalized standard Gaussian weight `z ↦ e^{-z²/2}`. -/
def stdGaussDensity : ℝ → ℝ := fun z => exp (-(1 / 2) * z ^ 2)

theorem hasDerivAt_stdGaussDensity (z : ℝ) :
    HasDerivAt stdGaussDensity (-z * stdGaussDensity z) z := by
  have h : HasDerivAt (fun z : ℝ => -(1 / 2) * z ^ 2) (-z) z :=
    ((hasDerivAt_pow 2 z).const_mul (-(1 / 2))).congr_deriv (by ring)
  exact h.exp.congr_deriv (by simp only [stdGaussDensity]; ring)

theorem integral_stdGaussDensity : ∫ z, stdGaussDensity z = √(2 * π) := by
  simp only [stdGaussDensity]
  rw [integral_gaussian]
  congr 1
  ring

theorem integrable_poly_stdGaussDensity {f : ℝ → ℝ} (hf : AEStronglyMeasurable f) {A B : ℝ}
    (hb : ∀ z, |f z| ≤ A + B * z ^ 2) : Integrable (fun z => f z * stdGaussDensity z) := by
  have h0 := integrable_abs_rpow_mul_exp (b := 1 / 2) (by norm_num) (s := 0) (by norm_num)
  have h2 := integrable_abs_rpow_mul_exp (b := 1 / 2) (by norm_num) (s := 2) (by norm_num)
  refine ((h0.const_mul |A|).add (h2.const_mul |B|)).mono'
    (hf.mul (by unfold stdGaussDensity; fun_prop)) (Eventually.of_forall fun z => ?_)
  simp only [Real.norm_eq_abs, abs_mul, stdGaussDensity, abs_of_pos (exp_pos _), Pi.add_apply,
    rpow_zero, rpow_two, sq_abs, one_mul]
  have hz := hb z
  have e : 0 < exp (-(1 / 2) * z ^ 2) := exp_pos _
  have : A + B * z ^ 2 ≤ |A| + |B| * z ^ 2 := by
    nlinarith [le_abs_self A, le_abs_self B, sq_nonneg z]
  nlinarith

/-- **Gaussian integration by parts (Stein's identity, unnormalized):** for `g` of linear growth
with derivative `g'` of quadratic growth, `∫ g' e^{-z²/2} = ∫ z g e^{-z²/2}`. -/
theorem gaussian_ibp {g g' : ℝ → ℝ} (hg : ∀ z, HasDerivAt g (g' z) z)
    (hg'm : AEStronglyMeasurable g') {A B C D : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hgb : ∀ z, |g z| ≤ A + B * |z|) (hg'b : ∀ z, |g' z| ≤ C + D * z ^ 2) :
    ∫ z, g' z * stdGaussDensity z = ∫ z, z * g z * stdGaussDensity z := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun z => (hg z).continuousAt
  have hgm : AEStronglyMeasurable g := hgc.aestronglyMeasurable
  have hz : ∀ z : ℝ, |z| ≤ 1 + z ^ 2 := fun z => by nlinarith [sq_abs z, abs_nonneg z]
  have i1 : Integrable (fun z => g' z * stdGaussDensity z) :=
    integrable_poly_stdGaussDensity hg'm hg'b
  have i2 : Integrable (fun z => (z * g z) * stdGaussDensity z) :=
    integrable_poly_stdGaussDensity (continuous_id.mul hgc).aestronglyMeasurable (A := A) (B := A + B)
      fun z => by
        rw [abs_mul]
        have := hgb z
        have h1 : |z| * |g z| ≤ |z| * (A + B * |z|) :=
          mul_le_mul_of_nonneg_left this (abs_nonneg z)
        nlinarith [hz z, sq_abs z, abs_nonneg z]
  have i3 : Integrable (fun z => g z * stdGaussDensity z) :=
    integrable_poly_stdGaussDensity hgm (A := A + B) (B := B) fun z => by
      have := hgb z; nlinarith [hz z]
  have hd : ∀ z, HasDerivAt (fun z => g z * stdGaussDensity z)
      (g' z * stdGaussDensity z + g z * (-z * stdGaussDensity z)) z :=
    fun z => (hg z).mul (hasDerivAt_stdGaussDensity z)
  have i4 : Integrable (fun z => g' z * stdGaussDensity z + g z * (-z * stdGaussDensity z)) :=
    (i1.sub i2).congr (Eventually.of_forall fun z => by simp only [Pi.sub_apply]; ring)
  have htop := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0) (fun z _ => hd z)
    i4.integrableOn i3.integrableOn
  have hbot := tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := 0) (fun z _ => hd z)
    i4.integrableOn i3.integrableOn
  have key := integral_mul_deriv_eq_deriv_mul (u := g) (v := stdGaussDensity) (u' := g')
    (v' := fun z => -z * stdGaussDensity z) (fun z _ => hg z)
    (fun z _ => hasDerivAt_stdGaussDensity z)
    (i2.neg.congr (Eventually.of_forall fun z => by simp only [Pi.neg_apply, Pi.mul_apply]; ring))
    i1 hbot htop
  have e1 : ∫ z, g z * (-z * stdGaussDensity z) = -∫ z, z * g z * stdGaussDensity z := by
    rw [← integral_neg]; congr 1; funext z; ring
  rw [e1] at key
  linarith

/-- **Stein's identity under the standard normal distribution `gaussianReal 0 1`:**
for `g` of linear growth with derivative `g'` of quadratic growth,
`E_{Z ~ N(0, 1)}[g'(Z)] = E_{Z ~ N(0, 1)}[Z * g(Z)]`. -/
theorem integral_gaussianReal_deriv_eq_mul {g g' : ℝ → ℝ} (hg : ∀ z, HasDerivAt g (g' z) z)
    (hg'm : AEStronglyMeasurable g') {A B C D : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hgb : ∀ z, |g z| ≤ A + B * |z|) (hg'b : ∀ z, |g' z| ≤ C + D * z ^ 2) :
    ∫ z, g' z ∂(ProbabilityTheory.gaussianReal 0 1) =
      ∫ z, z * g z ∂(ProbabilityTheory.gaussianReal 0 1) := by
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero,
    ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hpdf : ∀ x, ProbabilityTheory.gaussianPDFReal 0 1 x = (√(2 * π))⁻¹ * stdGaussDensity x :=
    fun x => by
      simp only [ProbabilityTheory.gaussianPDFReal, stdGaussDensity, NNReal.coe_one, mul_one,
        sub_zero]
      congr 2; ring
  simp_rw [smul_eq_mul, hpdf]
  have eL : (fun x => (√(2 * π))⁻¹ * stdGaussDensity x * g' x) =
      fun x => (√(2 * π))⁻¹ * (g' x * stdGaussDensity x) := by funext x; ring
  have eR : (fun x => (√(2 * π))⁻¹ * stdGaussDensity x * (x * g x)) =
      fun x => (√(2 * π))⁻¹ * (x * g x * stdGaussDensity x) := by funext x; ring
  rw [eL, eR, integral_const_mul, integral_const_mul, gaussian_ibp hg hg'm hA hB hgb hg'b]

end OpenTheory.Foundations.Probability.SteinIdentity
