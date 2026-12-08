import Foundations.Probability.SteinIdentity
import Objects.Derived
import Assumptions.Lattice
import Problems.Taxonomy
import Problems.Guarantees
import Problems.Dominance
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Exact Bayes Risk for a Scale-Invariant Improper Prior (`Theorems/Generalization/ScaleInvariantPrior.lean`)

Layer 5 (`Theorems.Generalization.ScaleInvariantPrior`) proves the exact singular-Bayes risk
identity `E_{z ~ N(0, 1)}[m(z)²] = α` for the improper scale-invariant prior `|u|^{α - 1} du`
(`α > 0`) under Gaussian observation `z ~ N(u, 1)` (the local singular limit of toy models
`y = a b^k x` with `α = 1 / k`, Bayes learning coefficient `λ = α / 2`), grounded directly onto
Layer 1–4 abstractions:
- `Foundations.Probability.SteinIdentity`: reuses `integrable_abs_rpow_mul_exp`, `exp_shift_le`,
  `stdGaussDensity`, `integral_stdGaussDensity`, `integrable_poly_stdGaussDensity`, and
  `gaussian_ibp` (Stein's identity) with zero duplication;
- `Objects.Derived.{gibbsPosterior, IsProperPosterior, bayesPredictiveMean}` (`S2-GAP-5`):
  instantiates the σ-finite improper prior `scaleInvariantPrior α`, proves `IsProperPosterior`
  (sealing `tilted_of_not_integrable = 0` junk) and `IsProbabilityMeasure`, and proves exact
  agreement between `Objects.Derived.bayesPredictiveMean` and the log-marginal-derivative formula
  `z + L'(z)`;
- `Problems.TheoremFamily`: exports `scaleInvariantBayesRisk_theoremFamily`.
-/

noncomputable section
open Real MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
open OpenTheory.Foundations.Probability.SteinIdentity
open OpenTheory.Objects.Derived OpenTheory.Assumptions.Lattice OpenTheory.Problems

namespace OpenTheory.Theorems.Generalization.ScaleInvariantPrior

/-! ### Improper Prior, Quadratic Likelihood, and Posterior Kernel Functions -/

/-- The σ-finite improper scale-invariant prior measure `|u|^{α - 1} du` on `ℝ` (`S2-GAP-5`). -/
def scaleInvariantPrior (α : ℝ) : Measure ℝ :=
  volume.withDensity (fun u => ((Real.toNNReal (|u| ^ (α - 1)) : ℝ≥0) : ℝ≥0∞))

/-- Quadratic negative log-likelihood `u ↦ (z - u)² / 2` for observing `z ~ N(u, 1)`. -/
def gaussNegLogLik (z : ℝ) : ℝ → ℝ :=
  fun u => (z - u) ^ 2 / 2

/-- The unnormalized posterior density `u ↦ |u|^{α - 1} exp(-(z - u)² / 2)`. -/
def posteriorKernel (α z : ℝ) : ℝ → ℝ :=
  fun u => |u| ^ (α - 1) * exp (-((z - u) ^ 2 / 2))

/-- Uniform integrable dominating envelope on `|z| ≤ R` for `(1 + |u|)² posteriorKernel α z u`. -/
def domEnvelope (α R : ℝ) : ℝ → ℝ :=
  fun u => exp (R ^ 2 / 2) * (|u| ^ (α - 1) + |u| ^ α + |u| ^ (α + 1)) * exp (-(1 / 4) * u ^ 2)

/-- Marginal normalization weight `z ↦ ∫ |u|^{α - 1} exp(-(z - u)² / 2) du`. -/
def marginalWeight (α : ℝ) : ℝ → ℝ :=
  fun z => ∫ u, posteriorKernel α z u

/-- First derivative kernel integral `z ↦ ∫ (u - z) posteriorKernel α z u du`. -/
def marginalWeightDeriv (α : ℝ) : ℝ → ℝ :=
  fun z => ∫ u, (u - z) * posteriorKernel α z u

/-- Second derivative kernel integral `z ↦ ∫ ((u - z)² - 1) posteriorKernel α z u du`. -/
def marginalWeightDeriv2 (α : ℝ) : ℝ → ℝ :=
  fun z => ∫ u, ((u - z) ^ 2 - 1) * posteriorKernel α z u

/-- Primitive `u ↦ u |u|^{α - 1} exp(-(z - u)² / 2)` for the integration-by-parts ODE. -/
def odePrimitive (α z : ℝ) : ℝ → ℝ :=
  fun u => u * posteriorKernel α z u

/-- Derivative of `odePrimitive α z` away from `0`. -/
def odePrimitiveDeriv (α z : ℝ) : ℝ → ℝ :=
  fun u => ((α - 1) - ((u - z) ^ 2 - 1) - z * (u - z)) * posteriorKernel α z u

/-- Log-marginal derivative `z ↦ q'(z) / q(z)`. -/
def logMarginalDeriv (α : ℝ) : ℝ → ℝ :=
  fun z => marginalWeightDeriv α z / marginalWeight α z

/-- Second log-marginal derivative `z ↦ q''(z) / q(z) - (q'(z) / q(z))²`. -/
def logMarginalDeriv2 (α : ℝ) : ℝ → ℝ :=
  fun z => marginalWeightDeriv2 α z / marginalWeight α z -
    (marginalWeightDeriv α z / marginalWeight α z) ^ 2

/-- Canonical Layer 2 Gibbs posterior `Objects.Derived.gibbsPosterior` for the improper
scale-invariant prior `scaleInvariantPrior α` and likelihood `gaussNegLogLik z` at `β = 1`. -/
def scaleInvariantPosterior (α z : ℝ) : Measure ℝ :=
  gibbsPosterior (gaussNegLogLik z) (scaleInvariantPrior α) 1

/-- Canonical Layer 2 Bayes predictive-mean estimator `z ↦ E_{u ~ π(·|z)}[u]` via
`Objects.Derived.bayesPredictiveMean`. -/
def scaleInvariantBayesPred (α : ℝ) : ℝ → ℝ :=
  fun z => bayesPredictiveMean (fun u (_ : Unit) => u) (scaleInvariantPosterior α z) ()

/-! ### Integrability & Domination (Reusing `Foundations.Probability.SteinIdentity`) -/

theorem posteriorKernel_nonneg (α z u : ℝ) : 0 ≤ posteriorKernel α z u := by
  unfold posteriorKernel; positivity

theorem domEnvelope_integrable {α : ℝ} (hα : 0 < α) (R : ℝ) : Integrable (domEnvelope α R) := by
  have h0 := integrable_abs_rpow_mul_exp (b := 1 / 4) (by norm_num) (s := α - 1) (by linarith)
  have h1 := integrable_abs_rpow_mul_exp (b := 1 / 4) (by norm_num) (s := α) (by linarith)
  have h2 := integrable_abs_rpow_mul_exp (b := 1 / 4) (by norm_num) (s := α + 1) (by linarith)
  refine ((h0.add h1).add h2).const_mul (exp (R ^ 2 / 2)) |>.congr (Eventually.of_forall fun u => ?_)
  simp only [domEnvelope, Pi.add_apply]
  ring

theorem abs_mul_rpow {α : ℝ} (hα : 0 < α) (u : ℝ) : |u| * |u| ^ (α - 1) = |u| ^ α := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp [zero_rpow hα.ne']
  · have hpos : 0 < |u| := abs_pos.2 hu
    rw [mul_comm, ← rpow_add_one hpos.ne', sub_add_cancel]

theorem sq_mul_rpow {α : ℝ} (hα : 0 < α) (u : ℝ) : u ^ 2 * |u| ^ (α - 1) = |u| ^ (α + 1) := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp [zero_rpow (by linarith : α + 1 ≠ 0)]
  · have hpos : 0 < |u| := abs_pos.2 hu
    rw [← sq_abs, ← rpow_natCast, ← rpow_add hpos]; norm_num; ring_nf

theorem measurable_posteriorKernel (α z : ℝ) : Measurable (posteriorKernel α z) := by
  unfold posteriorKernel; fun_prop

theorem posteriorKernel_le {α z R : ℝ} (hz : |z| ≤ R) (u : ℝ) :
    posteriorKernel α z u ≤ exp (R ^ 2 / 2) * |u| ^ (α - 1) * exp (-(1 / 4) * u ^ 2) := by
  unfold posteriorKernel
  calc |u| ^ (α - 1) * exp (-((z - u) ^ 2 / 2))
      ≤ |u| ^ (α - 1) * (exp (R ^ 2 / 2) * exp (-(1 / 4) * u ^ 2)) :=
        mul_le_mul_of_nonneg_left (exp_shift_le hz) (by positivity)
    _ = _ := by ring

theorem poly_posteriorKernel_le {α z R : ℝ} (hα : 0 < α) (hz : |z| ≤ R) (u : ℝ) :
    (1 + (|u| + R) ^ 2) * posteriorKernel α z u ≤ (3 + 2 * R ^ 2) * domEnvelope α R u := by
  have hw := posteriorKernel_le (α := α) hz u
  have hp : (1 + (|u| + R) ^ 2) ≤ (1 + 2 * R ^ 2) + 2 * u ^ 2 := by
    nlinarith [sq_abs u, sq_nonneg (|u| - R), abs_nonneg u]
  have hdom : (1 + 2 * R ^ 2 + 2 * u ^ 2) *
        (exp (R ^ 2 / 2) * |u| ^ (α - 1) * exp (-(1 / 4) * u ^ 2))
      ≤ (3 + 2 * R ^ 2) * domEnvelope α R u := by
    unfold domEnvelope
    have e1 : 0 ≤ exp (R ^ 2 / 2) := (exp_pos _).le
    have e2 : 0 ≤ exp (-(1 / 4) * u ^ 2) := (exp_pos _).le
    have a0 : 0 ≤ |u| ^ (α - 1) := by positivity
    have a1 : 0 ≤ |u| ^ α := by positivity
    have a2 : 0 ≤ |u| ^ (α + 1) := by positivity
    have hsq := sq_mul_rpow hα u
    have key : (1 + 2 * R ^ 2 + 2 * u ^ 2) * |u| ^ (α - 1) ≤
        (3 + 2 * R ^ 2) * (|u| ^ (α - 1) + |u| ^ α + |u| ^ (α + 1)) := by nlinarith
    calc (1 + 2 * R ^ 2 + 2 * u ^ 2) * (exp (R ^ 2 / 2) * |u| ^ (α - 1) * exp (-(1 / 4) * u ^ 2))
        = exp (R ^ 2 / 2) * ((1 + 2 * R ^ 2 + 2 * u ^ 2) * |u| ^ (α - 1)) *
            exp (-(1 / 4) * u ^ 2) := by ring
      _ ≤ exp (R ^ 2 / 2) * ((3 + 2 * R ^ 2) * (|u| ^ (α - 1) + |u| ^ α + |u| ^ (α + 1))) *
            exp (-(1 / 4) * u ^ 2) := by gcongr
      _ = _ := by ring
  calc (1 + (|u| + R) ^ 2) * posteriorKernel α z u
      ≤ (1 + 2 * R ^ 2 + 2 * u ^ 2) *
          (exp (R ^ 2 / 2) * |u| ^ (α - 1) * exp (-(1 / 4) * u ^ 2)) :=
        mul_le_mul hp hw (posteriorKernel_nonneg _ _ _) (by positivity)
    _ ≤ _ := hdom

theorem abs_sub_le_of_abs_le {u z R : ℝ} (hz : |z| ≤ R) : |u - z| ≤ |u| + R :=
  (abs_sub _ _).trans (by linarith)

theorem integrable_poly_kernel {α : ℝ} (hα : 0 < α) (z : ℝ) {p : ℝ → ℝ} (hp : Measurable p)
    (hpb : ∀ u, |p u| ≤ 1 + (|u| + |z|) ^ 2) :
    Integrable (fun u => p u * posteriorKernel α z u) := by
  refine ((domEnvelope_integrable hα |z|).const_mul (3 + 2 * |z| ^ 2)).mono'
    (hp.mul (measurable_posteriorKernel α z)).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (posteriorKernel_nonneg _ _ _)]
  exact (mul_le_mul_of_nonneg_right (hpb u) (posteriorKernel_nonneg _ _ _)).trans
    (poly_posteriorKernel_le hα le_rfl u)

theorem integrable_posteriorKernel {α : ℝ} (hα : 0 < α) (z : ℝ) :
    Integrable (posteriorKernel α z) := by
  simpa using integrable_poly_kernel hα z (p := fun _ => 1) measurable_const
    (fun u => by simp; positivity)

theorem integrable_q1Kernel {α : ℝ} (hα : 0 < α) (z : ℝ) :
    Integrable (fun u => (u - z) * posteriorKernel α z u) :=
  integrable_poly_kernel hα z (by fun_prop) fun u => by
    have := abs_sub_le_of_abs_le (u := u) (le_refl |z|)
    nlinarith [abs_nonneg (u - z), abs_nonneg u, abs_nonneg z]

theorem integrable_q2Kernel {α : ℝ} (hα : 0 < α) (z : ℝ) :
    Integrable (fun u => ((u - z) ^ 2 - 1) * posteriorKernel α z u) :=
  integrable_poly_kernel hα z (by fun_prop) fun u => by
    have h := abs_sub_le_of_abs_le (u := u) (le_refl |z|)
    have h2 : (u - z) ^ 2 ≤ (|u| + |z|) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (u - z)]

/-! ### `Objects.Derived.IsProperPosterior` & `bayesPredictiveMean` Bridge (`S2-GAP-5`) -/

/-- The improper scale-invariant prior measure is strictly nonzero on `ℝ`. -/
theorem neZero_scaleInvariantPrior (α : ℝ) : NeZero (scaleInvariantPrior α) := by
  constructor
  intro h0
  have hval : scaleInvariantPrior α (Ioo (1 : ℝ) 2) = 0 := by rw [h0]; simp
  unfold scaleInvariantPrior at hval
  rw [withDensity_apply _ measurableSet_Ioo] at hval
  let c : ℝ := min 1 ((2 : ℝ) ^ (α - 1))
  have hcpos : 0 < c := lt_min one_pos (rpow_pos_of_pos (by norm_num) _)
  have hlb : ENNReal.ofReal c * volume (Ioo (1 : ℝ) 2) ≤
      ∫⁻ u in Ioo (1 : ℝ) 2, ((Real.toNNReal (|u| ^ (α - 1)) : ℝ≥0) : ℝ≥0∞) := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono_ae (by fun_prop) (Eventually.of_forall fun u hu => ?_)
    have hu1 : 1 < u := hu.1
    have hu2 : u < 2 := hu.2
    have habs : |u| = u := abs_of_pos (by linarith)
    have hcle : c ≤ |u| ^ (α - 1) := by
      rw [habs]
      by_cases hα1 : 0 ≤ α - 1
      · exact (min_le_left _ _).trans (Real.one_le_rpow hu1.le hα1)
      · push Not at hα1
        exact (min_le_right _ _).trans
          (Real.rpow_le_rpow_of_nonpos (by linarith) hu2.le hα1.le)
    exact ENNReal.ofReal_le_ofReal hcle
  have hvol : volume (Ioo (1 : ℝ) 2) = 1 := by
    rw [Real.volume_Ioo]; norm_num
  rw [hval, hvol, mul_one] at hlb
  have hne : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hcpos).ne'
  exact hne (le_antisymm hlb bot_le)

/-- **Improper-prior posterior properness (`Objects.Derived.IsProperPosterior`, `S2-GAP-5`)**:
for every `α > 0` and observation `z : ℝ`, the Gibbs posterior of `gaussNegLogLik z` under the
improper σ-finite prior `scaleInvariantPrior α` is proper (`0 < Z < ⊤`), sealing
`tilted_of_not_integrable = 0` junk. -/
theorem isProperPosterior_scaleInvariant {α : ℝ} (hα : 0 < α) (z : ℝ) :
    IsProperPosterior (gaussNegLogLik z) (scaleInvariantPrior α) 1 := by
  refine ⟨neZero_scaleInvariantPrior α, ?_⟩
  unfold scaleInvariantPrior
  rw [integrable_withDensity_iff_integrable_smul (by fun_prop)]
  refine (integrable_posteriorKernel hα z).congr (Eventually.of_forall fun u => ?_)
  simp only [posteriorKernel, gaussNegLogLik, NNReal.smul_def, smul_eq_mul,
    Real.coe_toNNReal _ (rpow_nonneg (abs_nonneg u) _)]
  ring_nf

/-- For every `α > 0` and `z : ℝ`, `scaleInvariantPosterior α z` is a genuine probability measure
(via `Objects.Derived.isProbabilityMeasure_gibbsPosterior`). -/
theorem isProbabilityMeasure_scaleInvariantPosterior {α : ℝ} (hα : 0 < α) (z : ℝ) :
    IsProbabilityMeasure (scaleInvariantPosterior α z) :=
  isProbabilityMeasure_gibbsPosterior (isProperPosterior_scaleInvariant hα z)

/-- Exact normalization integral under the improper prior equals `marginalWeight α z`. -/
theorem integral_exp_scaleInvariantPrior (α z : ℝ) :
    ∫ u, exp (-1 * gaussNegLogLik z u) ∂(scaleInvariantPrior α) = marginalWeight α z := by
  unfold scaleInvariantPrior marginalWeight
  rw [integral_withDensity_eq_integral_smul (by fun_prop)]
  congr 1
  funext u
  simp only [posteriorKernel, gaussNegLogLik, NNReal.smul_def, smul_eq_mul,
    Real.coe_toNNReal _ (rpow_nonneg (abs_nonneg u) _)]
  ring_nf

/-- Exact bridge from `Objects.Derived.bayesPredictiveMean` to `(∫ u w) / q`. -/
theorem scaleInvariantBayesPred_eq_ratio (α z : ℝ) :
    scaleInvariantBayesPred α z = (∫ u, u * posteriorKernel α z u) / marginalWeight α z := by
  unfold scaleInvariantBayesPred bayesPredictiveMean scaleInvariantPosterior gibbsPosterior
  rw [MeasureTheory.integral_tilted, integral_exp_scaleInvariantPrior]
  unfold scaleInvariantPrior
  rw [integral_withDensity_eq_integral_smul (by fun_prop), ← integral_div]
  congr 1
  funext u
  simp only [NNReal.smul_def, smul_eq_mul, posteriorKernel, gaussNegLogLik,
    Real.coe_toNNReal _ (rpow_nonneg (abs_nonneg u) _)]
  ring_nf

/-! ### Derivatives of `marginalWeight` and `marginalWeightDeriv` in `z` -/

theorem hasDerivAt_posteriorKernel (α z u : ℝ) :
    HasDerivAt (fun z => posteriorKernel α z u) ((u - z) * posteriorKernel α z u) z := by
  have h1 : HasDerivAt (fun z => (z - u) ^ 2) (2 * (z - u)) z :=
    (((hasDerivAt_id z).sub_const u).pow 2).congr_deriv (by simp)
  have hg : HasDerivAt (fun z => -((z - u) ^ 2 / 2)) (-(z - u)) z :=
    (h1.div_const 2).neg.congr_deriv (by ring)
  exact (hg.exp.const_mul (|u| ^ (α - 1))).congr_deriv (by simp only [posteriorKernel]; ring)

theorem hasDerivAt_q1Kernel (α z u : ℝ) :
    HasDerivAt (fun z => (u - z) * posteriorKernel α z u)
      (((u - z) ^ 2 - 1) * posteriorKernel α z u) z :=
  (((hasDerivAt_const z u).sub (hasDerivAt_id z)).mul (hasDerivAt_posteriorKernel α z u)).congr_deriv
    (by simp; ring)

theorem deriv_bound {α z₀ x : ℝ} (hα : 0 < α) (hx : x ∈ Metric.ball z₀ 1) (u : ℝ) {p : ℝ → ℝ}
    (hpb : ∀ x, |p x| ≤ 1 + (|u| + |x|) ^ 2) :
    ‖p x * posteriorKernel α x u‖ ≤ (3 + 2 * (|z₀| + 1) ^ 2) * domEnvelope α (|z₀| + 1) u := by
  have hxz : |x| ≤ |z₀| + 1 := by
    have := Metric.mem_ball.1 hx
    rw [Real.dist_eq] at this
    have := abs_sub_abs_le_abs_sub x z₀
    linarith
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (posteriorKernel_nonneg _ _ _)]
  have h1 : |p x| ≤ 1 + (|u| + (|z₀| + 1)) ^ 2 :=
    (hpb x).trans (by gcongr)
  exact (mul_le_mul_of_nonneg_right h1 (posteriorKernel_nonneg _ _ _)).trans
    (poly_posteriorKernel_le hα hxz u)

theorem hasDerivAt_marginalWeight {α : ℝ} (hα : 0 < α) (z₀ : ℝ) :
    HasDerivAt (marginalWeight α) (marginalWeightDeriv α z₀) z₀ := by
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun z u => posteriorKernel α z u) (F' := fun z u => (u - z) * posteriorKernel α z u)
    (bound := fun u => (3 + 2 * (|z₀| + 1) ^ 2) * domEnvelope α (|z₀| + 1) u) (x₀ := z₀)
    (Metric.ball_mem_nhds z₀ one_pos)
    (Eventually.of_forall fun z => (measurable_posteriorKernel α z).aestronglyMeasurable)
    (integrable_posteriorKernel hα z₀)
    ((measurable_id.sub_const z₀).mul (measurable_posteriorKernel α z₀)).aestronglyMeasurable
    (Eventually.of_forall fun u x hx => deriv_bound hα hx u (p := fun x => u - x) fun x => by
      have := abs_sub_le_of_abs_le (u := u) (le_refl |x|)
      nlinarith [abs_nonneg (u - x), abs_nonneg u, abs_nonneg x])
    (((domEnvelope_integrable hα _).const_mul _))
    (Eventually.of_forall fun u x _ => hasDerivAt_posteriorKernel α x u)
  exact this.2

theorem hasDerivAt_marginalWeightDeriv {α : ℝ} (hα : 0 < α) (z₀ : ℝ) :
    HasDerivAt (marginalWeightDeriv α) (marginalWeightDeriv2 α z₀) z₀ := by
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun z u => (u - z) * posteriorKernel α z u)
    (F' := fun z u => ((u - z) ^ 2 - 1) * posteriorKernel α z u)
    (bound := fun u => (3 + 2 * (|z₀| + 1) ^ 2) * domEnvelope α (|z₀| + 1) u) (x₀ := z₀)
    (Metric.ball_mem_nhds z₀ one_pos)
    (Eventually.of_forall fun z =>
      ((measurable_id.sub_const z).mul (measurable_posteriorKernel α z)).aestronglyMeasurable)
    (integrable_q1Kernel hα z₀)
    (((measurable_id.sub_const z₀).pow_const 2 |>.sub_const 1).mul
      (measurable_posteriorKernel α z₀)).aestronglyMeasurable
    (Eventually.of_forall fun u x hx => deriv_bound hα hx u (p := fun x => (u - x) ^ 2 - 1)
      fun x => by
        have h := abs_sub_le_of_abs_le (u := u) (le_refl |x|)
        have h2 : (u - x) ^ 2 ≤ (|u| + |x|) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (u - x)])
    (((domEnvelope_integrable hα _).const_mul _))
    (Eventually.of_forall fun u x _ => hasDerivAt_q1Kernel α x u)
  exact this.2

/-! ### The Differential Equation `q'' + z q' = (α - 1) q` -/

theorem hasDerivAt_mul_abs_rpow {α u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun v => v * |v| ^ (α - 1)) (α * |u| ^ (α - 1)) u := by
  rcases lt_or_gt_of_ne hu with h | h
  · have hev : (fun v => -((-v) ^ α)) =ᶠ[𝓝 u] fun v => v * |v| ^ (α - 1) := by
      filter_upwards [eventually_lt_nhds h] with v hv
      have hpos : 0 < -v := neg_pos.2 hv
      rw [abs_of_neg hv]
      have : (-v) ^ α = (-v) ^ (α - 1) * (-v) := by
        rw [← rpow_add_one hpos.ne', sub_add_cancel]
      rw [this]; ring
    have hd : HasDerivAt (fun v => -((-v) ^ α)) (α * |u| ^ (α - 1)) u := by
      have h1 := (Real.hasDerivAt_rpow_const (p := α) (Or.inl (neg_pos.2 h).ne')).comp u
        (hasDerivAt_neg u)
      exact h1.neg.congr_deriv (by rw [abs_of_neg h]; ring)
    exact hd.congr_of_eventuallyEq hev.symm
  · have hev : (fun v => v ^ α) =ᶠ[𝓝 u] fun v => v * |v| ^ (α - 1) := by
      filter_upwards [eventually_gt_nhds h] with v hv
      rw [abs_of_pos hv, mul_comm, ← rpow_add_one hv.ne', sub_add_cancel]
    have hd : HasDerivAt (fun v => v ^ α) (α * |u| ^ (α - 1)) u := by
      rw [abs_of_pos h]; exact Real.hasDerivAt_rpow_const (Or.inl h.ne')
    exact hd.congr_of_eventuallyEq hev.symm

theorem hasDerivAt_odePrimitive (α z : ℝ) {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (odePrimitive α z) (odePrimitiveDeriv α z u) u := by
  have h1 : HasDerivAt (fun v => (z - v) ^ 2) (-(2 * (z - u))) u :=
    (((hasDerivAt_const u z).sub (hasDerivAt_id u)).pow 2).congr_deriv (by simp)
  have hg : HasDerivAt (fun v => -((z - v) ^ 2 / 2)) (z - u) u :=
    (h1.div_const 2).neg.congr_deriv (by ring)
  have hm := (hasDerivAt_mul_abs_rpow (α := α) hu).mul hg.exp
  have hf : odePrimitive α z = fun v => (v * |v| ^ (α - 1)) * exp (-((z - v) ^ 2 / 2)) := by
    funext v; simp only [odePrimitive, posteriorKernel]; ring
  rw [hf]
  exact hm.congr_deriv (by simp only [odePrimitiveDeriv, posteriorKernel]; ring)

theorem odePrimitive_zero (α z : ℝ) : odePrimitive α z 0 = 0 := by simp [odePrimitive]

theorem continuousAt_odePrimitive_zero {α : ℝ} (hα : 0 < α) (z : ℝ) :
    ContinuousAt (odePrimitive α z) 0 := by
  rw [ContinuousAt, odePrimitive_zero]
  have hlim : Tendsto (fun v : ℝ => |v| ^ α) (𝓝 0) (𝓝 0) := by
    have := ((continuous_abs.continuousAt (x := (0 : ℝ))).rpow_const (p := α) (Or.inr hα.le))
    simpa [zero_rpow hα.ne'] using this.tendsto
  refine squeeze_zero_norm (fun v => ?_) hlim
  rw [Real.norm_eq_abs, odePrimitive, posteriorKernel, ← mul_assoc, abs_mul, abs_mul,
    abs_of_nonneg (rpow_nonneg (abs_nonneg _) _), abs_mul_rpow hα, abs_of_pos (exp_pos _)]
  exact mul_le_of_le_one_right (rpow_nonneg (abs_nonneg _) _)
    (exp_le_one_iff.2 (by nlinarith [sq_nonneg (z - v)]))

theorem integrable_odePrimitive {α : ℝ} (hα : 0 < α) (z : ℝ) :
    Integrable (odePrimitive α z) :=
  integrable_poly_kernel hα z (p := id) measurable_id fun u => by
    simp only [id]; nlinarith [abs_nonneg u, abs_nonneg z, le_abs_self u, neg_abs_le u]

theorem odePrimitiveDeriv_eq (α z u : ℝ) :
    odePrimitiveDeriv α z u =
      (α - 1) * posteriorKernel α z u - ((u - z) ^ 2 - 1) * posteriorKernel α z u -
        z * ((u - z) * posteriorKernel α z u) := by
  simp only [odePrimitiveDeriv]; ring

theorem integrable_odePrimitiveDeriv {α : ℝ} (hα : 0 < α) (z : ℝ) :
    Integrable (odePrimitiveDeriv α z) := by
  have := (((integrable_posteriorKernel hα z).const_mul (α - 1)).sub
    (integrable_q2Kernel hα z)).sub ((integrable_q1Kernel hα z).const_mul z)
  exact this.congr (Eventually.of_forall fun u => (odePrimitiveDeriv_eq α z u).symm)

theorem integral_odePrimitiveDeriv {α : ℝ} (hα : 0 < α) (z : ℝ) :
    ∫ u, odePrimitiveDeriv α z u = 0 := by
  have hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (odePrimitive α z) (odePrimitiveDeriv α z x) x :=
    fun x hx => hasDerivAt_odePrimitive α z (ne_of_gt hx)
  have hd' : ∀ x ∈ Iio (0 : ℝ), HasDerivAt (odePrimitive α z) (odePrimitiveDeriv α z x) x :=
    fun x hx => hasDerivAt_odePrimitive α z (ne_of_lt hx)
  have hcont := continuousAt_odePrimitive_zero hα z
  have htop := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hd
    (integrable_odePrimitiveDeriv hα z).integrableOn (integrable_odePrimitive hα z).integrableOn
  have hbot := tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := -1)
    (fun x hx => hasDerivAt_odePrimitive α z (by simp at hx; linarith))
    (integrable_odePrimitiveDeriv hα z).integrableOn (integrable_odePrimitive hα z).integrableOn
  have hR := integral_Ioi_of_hasDerivAt_of_tendsto hcont.continuousWithinAt hd
    (integrable_odePrimitiveDeriv hα z).integrableOn htop
  have hL := integral_Iic_of_hasDerivAt_of_tendsto hcont.continuousWithinAt hd'
    (integrable_odePrimitiveDeriv hα z).integrableOn hbot
  rw [← intervalIntegral.integral_Iic_add_Ioi (integrable_odePrimitiveDeriv hα z).integrableOn
    (integrable_odePrimitiveDeriv hα z).integrableOn, hL, hR, odePrimitive_zero]
  ring

/-- **Differential equation for the marginal weight**: `q''(z) + z q'(z) = (α - 1) q(z)`. -/
theorem ode {α : ℝ} (hα : 0 < α) (z : ℝ) :
    marginalWeightDeriv2 α z + z * marginalWeightDeriv α z = (α - 1) * marginalWeight α z := by
  have h := integral_odePrimitiveDeriv hα z
  simp_rw [odePrimitiveDeriv_eq] at h
  have i1 : Integrable (fun u =>
      (α - 1) * posteriorKernel α z u - ((u - z) ^ 2 - 1) * posteriorKernel α z u) :=
    ((integrable_posteriorKernel hα z).const_mul _).sub (integrable_q2Kernel hα z)
  have i2 : Integrable (fun u => z * ((u - z) * posteriorKernel α z u)) :=
    (integrable_q1Kernel hα z).const_mul z
  have i3 : Integrable (fun u => (α - 1) * posteriorKernel α z u) :=
    (integrable_posteriorKernel hα z).const_mul _
  rw [integral_sub i1 i2, integral_sub i3 (integrable_q2Kernel hα z),
    integral_const_mul, integral_const_mul] at h
  simp only [marginalWeight, marginalWeightDeriv, marginalWeightDeriv2]
  linarith

/-! ### Positivity, Log-Derivative Growth, and Stein's Identity -/

theorem marginalWeight_pos {α : ℝ} (hα : 0 < α) (z : ℝ) : 0 < marginalWeight α z := by
  rw [marginalWeight, integral_pos_iff_support_of_nonneg (fun u => posteriorKernel_nonneg α z u)
    (integrable_posteriorKernel hα z)]
  have hsub : Ioi (0 : ℝ) ⊆ Function.support (posteriorKernel α z) := fun u hu => by
    have hu : 0 < u := hu
    simp only [Function.mem_support, posteriorKernel]
    exact (mul_pos (rpow_pos_of_pos (abs_pos.2 hu.ne') _) (exp_pos _)).ne'
  exact lt_of_lt_of_le (by simp) (measure_mono hsub)

theorem integral_sq_kernel {α : ℝ} (hα : 0 < α) (z : ℝ) :
    ∫ u, (u - z) ^ 2 * posteriorKernel α z u =
      marginalWeightDeriv2 α z + marginalWeight α z := by
  rw [marginalWeightDeriv2, marginalWeight,
    ← integral_add (integrable_q2Kernel hα z) (integrable_posteriorKernel hα z)]
  congr 1; funext u; ring

/-- **Cauchy–Schwarz for the posterior**: `q'(z)² ≤ q(z) (q''(z) + q(z))`. -/
theorem marginalWeightDeriv_sq_le {α : ℝ} (hα : 0 < α) (z : ℝ) :
    marginalWeightDeriv α z ^ 2 ≤
      marginalWeight α z * (marginalWeightDeriv2 α z + marginalWeight α z) := by
  set t := marginalWeightDeriv α z / marginalWeight α z
  have hq := marginalWeight_pos hα z
  have hnn : 0 ≤ ∫ u, ((u - z) - t) ^ 2 * posteriorKernel α z u :=
    integral_nonneg fun u => mul_nonneg (sq_nonneg _) (posteriorKernel_nonneg α z u)
  have hexp : ∫ u, ((u - z) - t) ^ 2 * posteriorKernel α z u =
      (marginalWeightDeriv2 α z + marginalWeight α z) -
        2 * t * marginalWeightDeriv α z + t ^ 2 * marginalWeight α z := by
    have e : (fun u => ((u - z) - t) ^ 2 * posteriorKernel α z u) =
        fun u => ((u - z) ^ 2 * posteriorKernel α z u -
          (2 * t) * ((u - z) * posteriorKernel α z u)) + t ^ 2 * posteriorKernel α z u := by
      funext u; ring
    have i2 : Integrable (fun u => (u - z) ^ 2 * posteriorKernel α z u) :=
      ((integrable_q2Kernel hα z).add (integrable_posteriorKernel hα z)).congr
        (Eventually.of_forall fun u => by simp only [Pi.add_apply]; ring)
    have j3 : Integrable (fun u => 2 * t * ((u - z) * posteriorKernel α z u)) :=
      (integrable_q1Kernel hα z).const_mul _
    have j1 : Integrable (fun u =>
        (u - z) ^ 2 * posteriorKernel α z u - 2 * t * ((u - z) * posteriorKernel α z u)) :=
      i2.sub j3
    have j2 : Integrable (fun u => t ^ 2 * posteriorKernel α z u) :=
      (integrable_posteriorKernel hα z).const_mul _
    rw [e, integral_add j1 j2, integral_sub i2 j3, integral_const_mul, integral_const_mul,
      integral_sq_kernel hα z]
    rfl
  rw [hexp] at hnn
  have ht : t * marginalWeight α z = marginalWeightDeriv α z := div_mul_cancel₀ _ hq.ne'
  nlinarith [ht]

theorem logMarginalDeriv_sq_le {α : ℝ} (hα : 0 < α) (z : ℝ) :
    logMarginalDeriv α z ^ 2 ≤ α - z * logMarginalDeriv α z := by
  have hq := marginalWeight_pos hα z
  have hcs := marginalWeightDeriv_sq_le hα z
  have hode := ode hα z
  rw [logMarginalDeriv, div_pow, div_le_iff₀ (by positivity)]
  have : (α - z * (marginalWeightDeriv α z / marginalWeight α z)) * marginalWeight α z ^ 2 =
      marginalWeight α z * (marginalWeightDeriv2 α z + marginalWeight α z) := by
    field_simp
    nlinarith [hode]
  linarith

/-- **Linear growth bound**: `|L'(z)| ≤ |z| + √α`. -/
theorem abs_logMarginalDeriv_le {α : ℝ} (hα : 0 < α) (z : ℝ) :
    |logMarginalDeriv α z| ≤ |z| + √α := by
  have h := logMarginalDeriv_sq_le hα z
  have hs : √α ^ 2 = α := sq_sqrt hα.le
  have hzl : -(z * logMarginalDeriv α z) ≤ |z| * |logMarginalDeriv α z| := by
    rw [← abs_mul]; exact neg_le_abs _
  by_contra hc
  rw [not_le] at hc
  have hsq : 0 ≤ √α := sqrt_nonneg α
  have hLpos : 0 < |logMarginalDeriv α z| := lt_of_le_of_lt (by positivity) hc
  have h1 : |logMarginalDeriv α z| * (|z| + √α) < |logMarginalDeriv α z| * |logMarginalDeriv α z| :=
    mul_lt_mul_of_pos_left hc hLpos
  have hgt : √α < |logMarginalDeriv α z| := lt_of_le_of_lt (le_add_of_nonneg_left (abs_nonneg z)) hc
  have h2 : α ≤ |logMarginalDeriv α z| * √α := by nlinarith
  have h3 : |logMarginalDeriv α z| * |logMarginalDeriv α z| = logMarginalDeriv α z ^ 2 := by
    rw [← sq, sq_abs]
  nlinarith

theorem hasDerivAt_logMarginalDeriv {α : ℝ} (hα : 0 < α) (z : ℝ) :
    HasDerivAt (logMarginalDeriv α) (logMarginalDeriv2 α z) z := by
  have hq := (marginalWeight_pos hα z).ne'
  exact ((hasDerivAt_marginalWeightDeriv hα z).div (hasDerivAt_marginalWeight hα z) hq).congr_deriv
    (by simp only [logMarginalDeriv2]; field_simp)

/-- Log-form ODE: `L''(z) = (α - 1) - z L'(z) - L'(z)²`. -/
theorem logMarginalDeriv2_eq {α : ℝ} (hα : 0 < α) (z : ℝ) :
    logMarginalDeriv2 α z = (α - 1) - z * logMarginalDeriv α z - logMarginalDeriv α z ^ 2 := by
  have hq := (marginalWeight_pos hα z).ne'
  have hode := ode hα z
  have h2 : marginalWeightDeriv2 α z = (α - 1) * marginalWeight α z - z * marginalWeightDeriv α z := by
    linarith
  simp only [logMarginalDeriv2, logMarginalDeriv, h2]
  field_simp

theorem abs_logMarginalDeriv2_le {α : ℝ} (hα : 0 < α) (z : ℝ) :
    |logMarginalDeriv2 α z| ≤ (|α - 1| + 3 * α) + 4 * z ^ 2 := by
  rw [logMarginalDeriv2_eq hα z]
  have hL := abs_logMarginalDeriv_le hα z
  have hs : √α ^ 2 = α := sq_sqrt hα.le
  have hsq := sqrt_nonneg α
  have hL0 := abs_nonneg (logMarginalDeriv α z)
  have hzL : |z * logMarginalDeriv α z| ≤ |z| * (|z| + √α) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hL (abs_nonneg z)
  have hL2 : logMarginalDeriv α z ^ 2 ≤ (|z| + √α) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ hL0 hL 2
  have hamgm : |z| * √α ≤ (z ^ 2 + α) / 2 := by nlinarith [sq_nonneg (|z| - √α), sq_abs z]
  calc |α - 1 - z * logMarginalDeriv α z - logMarginalDeriv α z ^ 2|
      ≤ |α - 1| + |z * logMarginalDeriv α z| + logMarginalDeriv α z ^ 2 := by
        have := abs_sub (α - 1 - z * logMarginalDeriv α z) (logMarginalDeriv α z ^ 2)
        have := abs_sub (α - 1) (z * logMarginalDeriv α z)
        rw [abs_of_nonneg (sq_nonneg (logMarginalDeriv α z))] at *
        linarith
    _ ≤ (|α - 1| + 3 * α) + 4 * z ^ 2 := by nlinarith [sq_abs z, abs_nonneg z]

/-- **Main unnormalized moment identity** via `Foundations.Probability.SteinIdentity.gaussian_ibp`:
`∫ (z + L'(z))² e^{-z²/2} dz = α ∫ e^{-z²/2} dz`. -/
theorem moment_identity {α : ℝ} (hα : 0 < α) :
    ∫ z, (z + logMarginalDeriv α z) ^ 2 * stdGaussDensity z = α * ∫ z, stdGaussDensity z := by
  have hL1c : Continuous (logMarginalDeriv α) :=
    continuous_iff_continuousAt.2 fun z => (hasDerivAt_logMarginalDeriv hα z).continuousAt
  have hL1b : ∀ z, |logMarginalDeriv α z| ≤ √α + 1 * |z| := fun z => by
    linarith [abs_logMarginalDeriv_le hα z]
  have hL2m : AEStronglyMeasurable (logMarginalDeriv2 α) := by
    have : logMarginalDeriv2 α =
        fun z => (α - 1) - z * logMarginalDeriv α z - logMarginalDeriv α z ^ 2 :=
      funext (logMarginalDeriv2_eq hα)
    rw [this]
    exact (by fun_prop : Continuous fun z =>
      (α - 1) - z * logMarginalDeriv α z - logMarginalDeriv α z ^ 2).aestronglyMeasurable
  have ibp1 := gaussian_ibp (g := logMarginalDeriv α) (g' := logMarginalDeriv2 α)
    (hasDerivAt_logMarginalDeriv hα) hL2m (sqrt_nonneg α) zero_le_one hL1b
    (abs_logMarginalDeriv2_le hα)
  have ibp2 := gaussian_ibp (g := id) (g' := fun _ => 1) (fun z => hasDerivAt_id z)
    aestronglyMeasurable_const le_rfl zero_le_one (fun z => by simp) (C := 1) (D := 0)
    (fun z => by simp)
  have hz2 : Integrable (fun z => z ^ 2 * stdGaussDensity z) :=
    integrable_poly_stdGaussDensity (by fun_prop) (A := 0) (B := 1) fun z => by simp
  have hzL : Integrable (fun z => z * logMarginalDeriv α z * stdGaussDensity z) :=
    integrable_poly_stdGaussDensity (continuous_id.mul hL1c).aestronglyMeasurable
      (A := α + 1) (B := 2) fun z => by
        rw [abs_mul]
        have := abs_logMarginalDeriv_le hα z
        have h1 : |z| * |logMarginalDeriv α z| ≤ |z| * (|z| + √α) :=
          mul_le_mul_of_nonneg_left this (abs_nonneg z)
        nlinarith [sq_abs z, abs_nonneg z, sq_sqrt hα.le, sqrt_nonneg α, sq_nonneg (|z| - √α)]
  have hg : Integrable stdGaussDensity := by
    simpa using integrable_poly_stdGaussDensity (f := fun _ => 1) aestronglyMeasurable_const
      (A := 1) (B := 0) (fun z => by simp)
  have hL2i : Integrable (fun z => logMarginalDeriv2 α z * stdGaussDensity z) :=
    integrable_poly_stdGaussDensity hL2m (abs_logMarginalDeriv2_le hα)
  have hpt : ∀ z, (z + logMarginalDeriv α z) ^ 2 * stdGaussDensity z =
      z ^ 2 * stdGaussDensity z + z * logMarginalDeriv α z * stdGaussDensity z +
        (α - 1) * stdGaussDensity z - logMarginalDeriv2 α z * stdGaussDensity z := fun z => by
    rw [logMarginalDeriv2_eq hα z]; ring
  simp_rw [hpt]
  have j1 : Integrable (fun z =>
      z ^ 2 * stdGaussDensity z + z * logMarginalDeriv α z * stdGaussDensity z) := hz2.add hzL
  have j2 : Integrable (fun z => (α - 1) * stdGaussDensity z) := hg.const_mul _
  have j3 : Integrable (fun z =>
      z ^ 2 * stdGaussDensity z + z * logMarginalDeriv α z * stdGaussDensity z +
        (α - 1) * stdGaussDensity z) := j1.add j2
  rw [integral_sub j3 hL2i, integral_add j1 j2, integral_add hz2 hzL, integral_const_mul]
  have e2 : ∫ z, z ^ 2 * stdGaussDensity z = ∫ z, stdGaussDensity z := by
    have h := ibp2
    simp only [one_mul, id] at h
    rw [h]; congr 1; funext z; ring
  rw [e2, ibp1]
  ring

/-! ### Exact Bayes Predictive-Mean Risk Theorem & `Problems.TheoremFamily` Export -/

/-- Exact Tweedie representation of the canonical Layer 2 `Objects.Derived.bayesPredictiveMean`:
`m(z) = z + L'(z)`. -/
theorem scaleInvariantBayesPred_eq {α : ℝ} (hα : 0 < α) (z : ℝ) :
    scaleInvariantBayesPred α z = z + logMarginalDeriv α z := by
  rw [scaleInvariantBayesPred_eq_ratio]
  have hq := (marginalWeight_pos hα z).ne'
  have h : ∫ u, u * posteriorKernel α z u =
      marginalWeightDeriv α z + z * marginalWeight α z := by
    rw [marginalWeightDeriv, marginalWeight, ← integral_const_mul,
      ← integral_add (integrable_q1Kernel hα z) ((integrable_posteriorKernel hα z).const_mul z)]
    congr 1; funext u; ring
  rw [h, logMarginalDeriv]
  field_simp
  ring

/-- **Exact Bayes second moment (`Objects.Derived.bayesPredictiveMean` form)**:
under the improper scale-invariant prior `|u|^{α - 1} du` (`α > 0`, `IsProperPosterior`) and
truth `u = 0` (`z ~ N(0, 1)`), the canonical Bayes predictive-mean estimator satisfies
`E[m(z)²] = α` (hence Bayes KL generalization coefficient `E[m(z)²] / 2 = α / 2`). -/
theorem bayes_second_moment {α : ℝ} (hα : 0 < α) :
    ∫ z, scaleInvariantBayesPred α z ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1) = α := by
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hpdf : ∀ x, ProbabilityTheory.gaussianPDFReal 0 1 x =
      (√(2 * π))⁻¹ * stdGaussDensity x := fun x => by
    simp only [ProbabilityTheory.gaussianPDFReal, stdGaussDensity, NNReal.coe_one, mul_one,
      sub_zero]
    congr 2; ring
  simp_rw [smul_eq_mul, hpdf, scaleInvariantBayesPred_eq hα]
  have e : (fun x => (√(2 * π))⁻¹ * stdGaussDensity x * (x + logMarginalDeriv α x) ^ 2) =
      fun x => (√(2 * π))⁻¹ * ((x + logMarginalDeriv α x) ^ 2 * stdGaussDensity x) := by
    funext x; ring
  rw [e, integral_const_mul, moment_identity hα, integral_stdGaussDensity]
  have : 0 < √(2 * π) := by positivity
  field_simp

/-- Exact population-risk guarantee signature for the scale-invariant Bayes identity. -/
def scaleInvariantBayesRiskSignature : GuaranteeSignature where
  observable := .populationRisk
  operator := .valueBound
  quantifier := .expectation
  modality := .exact

/-- First-class `Problems.TheoremFamily` for the scale-invariant improper-prior Bayes risk
identity `E_{z ~ N(0, 1)}[bayesPredictiveMean(z)²] = α` (`α > 0`), bundled with posterior
properness (`Objects.Derived.IsProperPosterior`). -/
def scaleInvariantBayesRisk_theoremFamily : TheoremFamily ℝ where
  region := {α : ℝ | 0 < α}
  conclusion := fun α =>
    (∀ z : ℝ, IsProperPosterior (gaussNegLogLik z) (scaleInvariantPrior α) 1) ∧
    ∫ z, scaleInvariantBayesPred α z ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1) = α
  family := .generalization
  signature := scaleInvariantBayesRiskSignature
  proved := fun _ hα =>
    ⟨fun z => isProperPosterior_scaleInvariant hα z, bayes_second_moment hα⟩

/-- Kernel-proved Tier-A non-vacuity witness for `scaleInvariantBayesRisk_theoremFamily` (`α = 1`). -/
theorem scaleInvariantBayesRisk_region_witnessed :
    Witnessed scaleInvariantBayesRisk_theoremFamily.region :=
  ⟨1, by show (0 : ℝ) < 1; norm_num⟩

end OpenTheory.Theorems.Generalization.ScaleInvariantPrior
