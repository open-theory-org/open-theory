import Foundations.Probability.ProductCodes
import Objects.Setup
import Objects.Derived
import Objects.Metrics
import Assumptions.Lattice
import Assumptions.World.Sampling
import Assumptions.Learner.Objective
import Assumptions.Learner.Architecture
import Problems.Taxonomy
import Problems.Guarantees
import Problems.Dominance
import StatLean.StatisticalLearning.Core.SampleLaw
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.InformationTheory.KullbackLeibler.Basic

/-! # Catoni's PAC-Bayes Bounds on General and Finite Parameter Spaces

Layer 5 (`Theorems.Generalization.PACBayes`) grounds Catoni's PAC-Bayes generalization theory
directly onto the Stage 2 spine (`Objects.Setup.BatchSetup`, `Objects.Derived.{gibbsEnnRisk,
gibbsEnnEmpRisk, gibbsRealRisk, gibbsRealEmpRisk}`, `Objects.Metrics.klDiv`,
`Assumptions.World.Sampling.IID`, `Assumptions.Learner.Objective.Bounded01`,
`Problems.Guarantees.PACBayesUniform`, and `Problems.Dominance`), while reusing
`Foundations.Probability.ProductCodes.{IsDist, expect, kl}` with zero duplication:

1. **Catoni convex link** (`catoni`, `catoni_convexOn`, `catoni_continuousOn`, `catoni_le_iff`,
   `abs_catoni_le`);
2. **General measurable-space Donsker–Varadhan** (`integral_le_klDiv_add_log`) for arbitrary
   `[MeasurableSpace Θ]` via `InformationTheory.klDiv`, alongside finite-space Donsker–Varadhan
   (`expect_le_kl_add_log`);
3. **General-space simultaneous `∀ Q` Catoni PAC-Bayes** (`catoni_pacBayes_uniform` inhabiting
   `Problems.PACBayesUniform`), temperature-grid union bound (`catoni_grid_uniform`), and
   Dirac-posterior Occam specialization (`occam_catoni_uniform`), with **no `[Fintype Θ]`
   restriction** (`S2-GAP-5`);
4. **Finite discrete-vector specialization** (`ofDist` bridge to `ProductCodes`, `catoni_pacBayes`,
   `catoni_grid`, `occam_catoni`);
5. **First-class `Problems.TheoremFamily` records and kernel-checked `Problems.Dominates` chains**:
   - `catoniGridFamily ⪰ catoniPacBayesFamily ⪰ occamCatoniFamily` (general `[MeasurableSpace Θ]`);
   - `catoniGridFiniteFamily ⪰ catoniPacBayesFiniteFamily ⪰ occamCatoniFiniteFamily`;
   - `catoniPacBayesFamily ⪰ catoniPacBayesFiniteFamily` (general measure-space PAC-Bayes
     dominating finite-vector PAC-Bayes).
-/

noncomputable section

open MeasureTheory ProbabilityTheory StatLean.StatisticalLearning
open OpenTheory.Foundations.Probability.ProductCodes
open OpenTheory.Objects OpenTheory.Objects.Derived OpenTheory.Objects.Metrics
open OpenTheory.Assumptions.Lattice OpenTheory.Assumptions.World OpenTheory.Assumptions.Learner
open OpenTheory.Problems
open scoped ENNReal BigOperators

namespace OpenTheory.Theorems.Generalization.PACBayes

/-! ## 1. Catoni's Convex Link Function -/

/-- Catoni's convex link `Φ_t(p) = -log (1 - (1 - e^{-t}) p)` as a function `ℝ → ℝ`. -/
def catoniLink (t : ℝ) : ℝ → ℝ :=
  fun p => -Real.log (1 - (1 - Real.exp (-t)) * p)

theorem catoniLink_base_pos (t : ℝ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    0 < 1 - (1 - Real.exp (-t)) * p := by
  have he := Real.exp_pos (-t)
  rcases le_total 0 (1 - Real.exp (-t)) with ha | ha <;> nlinarith [hp.1, hp.2]

theorem catoniLink_convexOn (t : ℝ) : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (catoniLink t) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hc := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.2 (catoniLink_base_pos t hx))
    (Set.mem_Ioi.2 (catoniLink_base_pos t hy)) ha hb hab
  simp only [smul_eq_mul, catoniLink] at hc ⊢
  have hlin : a * (1 - (1 - Real.exp (-t)) * x) + b * (1 - (1 - Real.exp (-t)) * y) =
      1 - (1 - Real.exp (-t)) * (a * x + b * y) := by linear_combination hab
  rw [hlin] at hc
  linarith

theorem catoniLink_continuousOn (t : ℝ) : ContinuousOn (catoniLink t) (Set.Icc (0 : ℝ) 1) := by
  refine ContinuousOn.neg ?_
  refine ContinuousOn.log ?_ (fun p hp => (catoniLink_base_pos t hp).ne')
  exact (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn

/-- Inverting Catoni's link: a bound on `Φ_t(p)` is equivalent to a bound on `p` for `t > 0`. -/
theorem catoniLink_le_iff {t p c : ℝ} (ht : 0 < t) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    catoniLink t p ≤ c ↔ p ≤ (1 - Real.exp (-c)) / (1 - Real.exp (-t)) := by
  have hk : 0 < 1 - Real.exp (-t) := by
    have : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith
  rw [catoniLink, neg_le, Real.le_log_iff_exp_le (catoniLink_base_pos t hp), le_div_iff₀ hk]
  constructor <;> intro h <;> linarith

/-- Uniform magnitude bound `|Φ_t(p)| ≤ |t|` for every `t : ℝ` and `p ∈ [0, 1]`. -/
theorem abs_catoniLink_le (t : ℝ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    |catoniLink t p| ≤ |t| := by
  have hpos := catoniLink_base_pos t hp
  rcases le_total 0 t with ht | ht
  · have he1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hlo : Real.exp (-t) ≤ 1 - (1 - Real.exp (-t)) * p := by nlinarith [hp.1, hp.2]
    have hhi : 1 - (1 - Real.exp (-t)) * p ≤ 1 := by nlinarith [hp.1, hp.2]
    have hlog_lo : -t ≤ Real.log (1 - (1 - Real.exp (-t)) * p) := by
      have := Real.log_le_log (Real.exp_pos (-t)) hlo
      rwa [Real.log_exp] at this
    have hlog_hi : Real.log (1 - (1 - Real.exp (-t)) * p) ≤ 0 := by
      have := Real.log_le_log hpos hhi
      rwa [Real.log_one] at this
    rw [catoniLink, abs_of_nonneg (by linarith), abs_of_nonneg ht]
    linarith
  · have he1 : 1 ≤ Real.exp (-t) := Real.one_le_exp (by linarith)
    have hlo : 1 ≤ 1 - (1 - Real.exp (-t)) * p := by nlinarith [hp.1, hp.2]
    have hhi : 1 - (1 - Real.exp (-t)) * p ≤ Real.exp (-t) := by nlinarith [hp.1, hp.2]
    have hlog_lo : 0 ≤ Real.log (1 - (1 - Real.exp (-t)) * p) := by
      have := Real.log_le_log zero_lt_one hlo
      rwa [Real.log_one] at this
    have hlog_hi : Real.log (1 - (1 - Real.exp (-t)) * p) ≤ -t := by
      have := Real.log_le_log hpos hhi
      rwa [Real.log_exp] at this
    rw [catoniLink, abs_of_nonpos (by linarith), abs_of_nonpos ht]
    linarith

/-- Convexity of `exp`: a `[0, 1]` variable is dominated by a Bernoulli variable. -/
theorem exp_neg_mul_le (t : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Real.exp (-t * x) ≤ 1 - (1 - Real.exp (-t)) * x := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-t))
    (sub_nonneg.2 hx.2) hx.1 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  calc Real.exp (-t * x) = Real.exp (x * -t) := by ring_nf
    _ ≤ 1 - x + x * Real.exp (-t) := h
    _ = 1 - (1 - Real.exp (-t)) * x := by ring

/-! ## 2. Exponential Moment of a Single Hypothesis -/

section ExponentialMoment

variable {Z H : Type*} [MeasurableSpace Z] {D : Measure Z} [IsProbabilityMeasure D]
  {ℓ : H → Z → ℝ}

theorem loss_integrable (hrange : ∀ h z, ℓ h z ∈ Set.Icc (0 : ℝ) 1)
    (hmeas : ∀ h, Measurable (ℓ h)) (h : H) : Integrable (ℓ h) D :=
  Integrable.of_bound (hmeas h).aestronglyMeasurable 1 (ae_of_all _ fun z => by
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(hrange h z).1, (hrange h z).2])

theorem risk_mem (hrange : ∀ h z, ℓ h z ∈ Set.Icc (0 : ℝ) 1)
    (hmeas : ∀ h, Measurable (ℓ h)) (h : H) : risk D ℓ h ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg fun z => (hrange h z).1, ?_⟩
  calc risk D ℓ h ≤ ∫ _, (1 : ℝ) ∂D :=
        integral_mono (loss_integrable hrange hmeas h) (integrable_const 1)
          fun z => (hrange h z).2
    _ = 1 := by simp

theorem mgf_le (hrange : ∀ h z, ℓ h z ∈ Set.Icc (0 : ℝ) 1)
    (hmeas : ∀ h, Measurable (ℓ h)) (t : ℝ) (h : H) :
    ∫ z, Real.exp (-t * ℓ h z) ∂D ≤ 1 - (1 - Real.exp (-t)) * risk D ℓ h := by
  have hlin : Integrable (fun z => 1 - (1 - Real.exp (-t)) * ℓ h z) D :=
    (integrable_const 1).sub ((loss_integrable hrange hmeas h).const_mul _)
  have hexp : Integrable (fun z => Real.exp (-t * ℓ h z)) D :=
    hlin.mono' (((hmeas h).const_mul (-t)).exp.aestronglyMeasurable)
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact exp_neg_mul_le t (hrange h z))
  calc ∫ z, Real.exp (-t * ℓ h z) ∂D ≤ ∫ z, (1 - (1 - Real.exp (-t)) * ℓ h z) ∂D :=
        integral_mono hexp hlin fun z => exp_neg_mul_le t (hrange h z)
    _ = 1 - (1 - Real.exp (-t)) * risk D ℓ h := by
        rw [integral_sub (integrable_const 1) ((loss_integrable hrange hmeas h).const_mul _),
          integral_const_mul]
        simp [risk]

omit [MeasurableSpace Z] [IsProbabilityMeasure D] in
theorem sum_loss_mem (hrange : ∀ h z, ℓ h z ∈ Set.Icc (0 : ℝ) 1) {n : ℕ}
    (d : Sample Z n) (h : H) : ∑ i, ℓ h (d i) ∈ Set.Icc (0 : ℝ) n := by
  refine ⟨Finset.sum_nonneg fun i _ => (hrange h (d i)).1, ?_⟩
  calc ∑ i, ℓ h (d i) ≤ ∑ _i : Fin n, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => (hrange h (d i)).2
    _ = n := by simp

omit [MeasurableSpace Z] [IsProbabilityMeasure D] in
theorem natCast_mul_empRisk {n : ℕ} (d : Sample Z n) (h : H) :
    (n : ℝ) * empRisk ℓ d h = ∑ i, ℓ h (d i) := by
  unfold empRisk
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

theorem exp_moment_integrable (hrange : ∀ h z, ℓ h z ∈ Set.Icc (0 : ℝ) 1)
    (hmeas : ∀ h, Measurable (ℓ h)) (n : ℕ) (c t : ℝ) (h : H) :
    Integrable (fun d : Sample Z n => Real.exp (c - t * ∑ i, ℓ h (d i)))
      (sampleLaw D n) := by
  refine Integrable.of_bound ?_ (Real.exp (c + |t| * n)) (ae_of_all _ fun d => ?_)
  · exact (measurable_const.sub (measurable_const.mul (Finset.measurable_sum _
      fun i _ => (hmeas h).comp (measurable_pi_apply i)))).exp.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    have hd := sum_loss_mem hrange d h
    have : -(t * ∑ i, ℓ h (d i)) ≤ |t| * n := by
      calc -(t * ∑ i, ℓ h (d i)) ≤ |t * ∑ i, ℓ h (d i)| := neg_le_abs _
        _ = |t| * ∑ i, ℓ h (d i) := by rw [abs_mul, abs_of_nonneg hd.1]
        _ ≤ |t| * n := mul_le_mul_of_nonneg_left hd.2 (abs_nonneg t)
    linarith

/-- The IID exponential moment: `𝔼 exp(n Φ_t(R(h)) - t ∑ ℓ(h, dᵢ)) ≤ 1` for every `t`. -/
theorem exp_moment_le (hrange : ∀ h z, ℓ h z ∈ Set.Icc (0 : ℝ) 1)
    (hmeas : ∀ h, Measurable (ℓ h)) (n : ℕ) (t : ℝ) (h : H) :
    ∫ d, Real.exp (n * catoniLink t (risk D ℓ h) - t * ∑ i, ℓ h (d i)) ∂(sampleLaw D n) ≤ 1 := by
  set b := 1 - (1 - Real.exp (-t)) * risk D ℓ h with hb_def
  have hb : 0 < b := catoniLink_base_pos t (risk_mem hrange hmeas h)
  have hsplit : (fun d : Sample Z n =>
      Real.exp (n * catoniLink t (risk D ℓ h) - t * ∑ i, ℓ h (d i))) =
      fun d => Real.exp (n * catoniLink t (risk D ℓ h)) * ∏ i, Real.exp (-t * ℓ h (d i)) := by
    funext d
    rw [← Real.exp_sum, ← Real.exp_add, ← Finset.mul_sum]
    ring_nf
  rw [hsplit, integral_const_mul, sampleLaw,
    integral_fintype_prod_eq_pow (fun z => Real.exp (-t * ℓ h z)), Fintype.card_fin]
  have hpow : (∫ z, Real.exp (-t * ℓ h z) ∂D) ^ n ≤ b ^ n :=
    pow_le_pow_left₀ (integral_nonneg fun _ => (Real.exp_pos _).le)
      (mgf_le hrange hmeas t h) n
  have hone : Real.exp (n * catoniLink t (risk D ℓ h)) * b ^ n = 1 := by
    rw [catoniLink, ← hb_def, ← Real.exp_log hb, ← Real.exp_nat_mul, ← Real.exp_add,
      Real.log_exp]
    simp
  calc Real.exp (n * catoniLink t (risk D ℓ h)) * (∫ z, Real.exp (-t * ℓ h z) ∂D) ^ n
      ≤ Real.exp (n * catoniLink t (risk D ℓ h)) * b ^ n :=
        mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
    _ = 1 := hone

end ExponentialMoment

/-! ## 3. Donsker–Varadhan Change of Measure (General Measurable Space & Finite Vector) -/

/-- Pointwise Fenchel–Young conjugate inequality for `InformationTheory.klFun`:
`a * y ≤ klFun a + (exp y - 1)` for all `a ≥ 0` and `y : ℝ`. -/
private lemma mul_le_klFun_add_exp_sub_one {a y : ℝ} (ha : 0 ≤ a) :
    a * y ≤ InformationTheory.klFun a + (Real.exp y - 1) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [InformationTheory.klFun, (Real.exp_pos y).le]
  · have hnonneg : 0 ≤ InformationTheory.klFun (a * Real.exp (-y)) :=
      InformationTheory.klFun_nonneg (mul_nonneg ha (Real.exp_pos (-y)).le)
    have hmul : 0 ≤ Real.exp y * InformationTheory.klFun (a * Real.exp (-y)) :=
      mul_nonneg (Real.exp_pos y).le hnonneg
    have hcancel : Real.exp y * (a * Real.exp (-y)) = a := by
      rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have hlog : Real.log (a * Real.exp (-y)) = Real.log a - y := by
      rw [Real.log_mul ha_pos.ne' (Real.exp_pos (-y)).ne', Real.log_exp]
      ring
    have hexpand : Real.exp y * InformationTheory.klFun (a * Real.exp (-y)) =
        InformationTheory.klFun a + (Real.exp y - 1) - a * y := by
      simp only [InformationTheory.klFun, hlog]
      calc Real.exp y * (a * Real.exp (-y) * (Real.log a - y) + 1 - a * Real.exp (-y))
          = (Real.exp y * (a * Real.exp (-y))) * (Real.log a - y) +
              Real.exp y - Real.exp y * (a * Real.exp (-y)) := by ring
        _ = a * (Real.log a - y) + Real.exp y - a := by rw [hcancel]
        _ = a * Real.log a + 1 - a + (Real.exp y - 1) - a * y := by ring
    linarith

/-- **General measurable-space Donsker–Varadhan variational inequality**: on any
`[MeasurableSpace Θ]` with probability measures `Q, prior` of finite KL divergence and any bounded
measurable `f : Θ → ℝ`, `∫ f dQ ≤ klDiv(Q ‖ prior) + log ∫ exp(f) dprior`. -/
theorem integral_le_klDiv_add_log {Θ : Type*} [MeasurableSpace Θ]
    (Q prior : Measure Θ) [IsProbabilityMeasure Q] [IsProbabilityMeasure prior]
    {f : Θ → ℝ} {M : ℝ} (hf_meas : Measurable f) (hf_bound : ∀ θ, |f θ| ≤ M)
    (hkl : Objects.Metrics.klDiv Q prior ≠ ⊤) :
    ∫ θ, f θ ∂Q ≤
      (Objects.Metrics.klDiv Q prior).toReal + Real.log (∫ θ, Real.exp (f θ) ∂prior) := by
  obtain ⟨hQac, hllr_int⟩ := InformationTheory.klDiv_ne_top_iff.mp hkl
  have hexp_int : Integrable (fun θ => Real.exp (f θ)) prior :=
    Integrable.of_bound hf_meas.exp.aestronglyMeasurable (Real.exp M) (ae_of_all _ fun θ => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      exact (abs_le.mp (hf_bound θ)).2)
  have hM_nonneg : 0 ≤ M := by
    by_cases hne : Nonempty Θ
    · obtain ⟨θ₀⟩ := hne
      exact (abs_nonneg (f θ₀)).trans (hf_bound θ₀)
    · have : IsEmpty Θ := not_nonempty_iff.mp hne
      have h1 : prior Set.univ = 1 := measure_univ
      rw [Set.univ_eq_empty_iff.mpr inferInstance, measure_empty] at h1
      exact absurd h1 zero_ne_one
  set Z : ℝ := ∫ θ, Real.exp (f θ) ∂prior with hZ_def
  have hZ_pos : 0 < Z := by
    have hlo : Real.exp (-M) ≤ Z := by
      calc Real.exp (-M) = ∫ _θ, Real.exp (-M) ∂prior := by simp
        _ ≤ ∫ θ, Real.exp (f θ) ∂prior :=
            integral_mono (integrable_const _) hexp_int fun θ =>
              Real.exp_le_exp.mpr (abs_le.mp (hf_bound θ)).1
    exact lt_of_lt_of_le (Real.exp_pos (-M)) hlo
  set g : Θ → ℝ := fun θ => f θ - Real.log Z with hg_def
  have hg_int_Q : Integrable g Q := by
    refine Integrable.of_bound (hf_meas.sub_const _).aestronglyMeasurable (M + |Real.log Z|)
      (ae_of_all _ fun θ => ?_)
    rw [Real.norm_eq_abs]
    calc |f θ - Real.log Z| ≤ |f θ| + |Real.log Z| := abs_sub _ _
      _ ≤ M + |Real.log Z| := add_le_add_left (hf_bound θ) _
  have hLHS_int : Integrable (fun θ => (Q.rnDeriv prior θ).toReal * g θ) prior :=
    (integrable_toReal_rnDeriv_mul_iff hQac).mpr hg_int_Q
  have hklFun_int : Integrable (fun θ => InformationTheory.klFun (Q.rnDeriv prior θ).toReal) prior :=
    (InformationTheory.integrable_klFun_rnDeriv_iff hQac).mpr hllr_int
  have hexpg_eq : ∀ θ, Real.exp (g θ) = Z⁻¹ * Real.exp (f θ) := fun θ => by
    simp only [hg_def, Real.exp_sub, Real.exp_log hZ_pos, div_eq_inv_mul]
  have hexpg_int : Integrable (fun θ => Real.exp (g θ) - 1) prior := by
    simp_rw [hexpg_eq]
    exact (hexp_int.const_mul Z⁻¹).sub (integrable_const 1)
  have hmono :
      ∫ θ, (Q.rnDeriv prior θ).toReal * g θ ∂prior ≤
        ∫ θ, (InformationTheory.klFun (Q.rnDeriv prior θ).toReal + (Real.exp (g θ) - 1)) ∂prior :=
    integral_mono hLHS_int (hklFun_int.add hexpg_int) fun θ =>
      mul_le_klFun_add_exp_sub_one ENNReal.toReal_nonneg
  have hLHS_eq : ∫ θ, (Q.rnDeriv prior θ).toReal * g θ ∂prior = (∫ θ, f θ ∂Q) - Real.log Z := by
    rw [integral_toReal_rnDeriv_mul hQac]
    have hf_int_Q : Integrable f Q :=
      Integrable.of_bound hf_meas.aestronglyMeasurable M
        (ae_of_all _ fun θ => by rw [Real.norm_eq_abs]; exact hf_bound θ)
    rw [integral_sub hf_int_Q (integrable_const _)]
    simp
  have hexpg_zero : ∫ θ, (Real.exp (g θ) - 1) ∂prior = 0 := by
    simp_rw [hexpg_eq]
    rw [integral_sub (hexp_int.const_mul Z⁻¹) (integrable_const 1),
      integral_const_mul, ← hZ_def, inv_mul_cancel₀ hZ_pos.ne']
    simp
  rw [hLHS_eq, integral_add hklFun_int hexpg_int, hexpg_zero, add_zero,
    ← InformationTheory.toReal_klDiv_eq_integral_klFun hQac] at hmono
  linarith

/-- Finite-space Donsker–Varadhan reusing `Foundations.Probability.ProductCodes`:
`expect Q f ≤ kl Q π + log ∑ π h exp(f h)`. -/
theorem expect_le_kl_add_log {H : Type*} [Fintype H] (Q π f : H → ℝ) (hQ : IsDist Q)
    (hπ : ∀ h, 0 < π h) :
    expect Q f ≤ kl Q π + Real.log (∑ h, π h * Real.exp (f h)) := by
  classical
  set S := Finset.univ.filter fun h => 0 < Q h
  have hpos : ∀ h, Q h ≠ 0 → 0 < Q h := fun h hne => lt_of_le_of_ne (hQ.nonneg h) hne.symm
  have hS : ∑ h ∈ S, Q h = 1 := by
    rw [Finset.sum_filter_of_ne fun h _ hne => hpos h hne, hQ.sum_eq_one]
  have hSne : S.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty] at hS
    exact zero_ne_one hS
  set p : H → ℝ := fun h => π h * Real.exp (f h) / Q h
  have hgap : expect Q f - kl Q π = ∑ h ∈ S, Q h * Real.log (p h) := by
    rw [expect, kl, ← Finset.sum_sub_distrib]
    rw [← Finset.sum_filter_of_ne (p := fun h => 0 < Q h) fun h _ hne => by
      refine hpos h fun hq => hne ?_
      simp [hq]]
    refine Finset.sum_congr rfl fun h hh => ?_
    have hq := (Finset.mem_filter.1 hh).2
    simp only [p]
    rw [Real.log_div (mul_pos (hπ h) (Real.exp_pos _)).ne' hq.ne',
      Real.log_mul (hπ h).ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_div hq.ne' (hπ h).ne']
    ring
  have hjensen := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := S) (w := Q) (p := p)
    (fun h _ => hQ.nonneg h) hS fun h hh => by
      have hq := (Finset.mem_filter.1 hh).2
      exact Set.mem_Ioi.2 (by simp only [p]; have := hπ h; positivity)
  simp only [smul_eq_mul] at hjensen
  have hcancel : ∑ h ∈ S, Q h * p h = ∑ h ∈ S, π h * Real.exp (f h) :=
    Finset.sum_congr rfl fun h hh => by
      simp only [p]; field_simp [(Finset.mem_filter.1 hh).2.ne']
  rw [hcancel] at hjensen
  have hSpos : 0 < ∑ h ∈ S, π h * Real.exp (f h) :=
    Finset.sum_pos (fun h _ => by have := hπ h; positivity) hSne
  have hsub : ∑ h ∈ S, π h * Real.exp (f h) ≤ ∑ h, π h * Real.exp (f h) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      fun h _ _ => by have := hπ h; positivity
  have := Real.log_le_log hSpos hsub
  linarith

/-! ## 4. Dirac & Finite-Vector Measure Bridges for `Objects.Metrics.klDiv` -/

/-- Exact KL divergence of a point-mass posterior `Measure.dirac θ` against any probability prior
with positive mass at `{θ}`: `klDiv (dirac θ) prior = log (1 / prior {θ})`. -/
theorem klDiv_dirac_eq {Θ : Type*} [MeasurableSpace Θ] [MeasurableSingletonClass Θ]
    (prior : Measure Θ) [IsProbabilityMeasure prior] (θ : Θ)
    (hpos : 0 < (prior {θ}).toReal) :
    Objects.Metrics.klDiv (Measure.dirac θ) prior =
      ENNReal.ofReal (Real.log (1 / (prior {θ}).toReal)) := by
  have hne0 : prior {θ} ≠ 0 := by
    intro h0
    simp [h0] at hpos
  have hnetop : prior {θ} ≠ ⊤ := measure_ne_top prior {θ}
  let ρ : Θ → ℝ≥0∞ := Set.indicator {θ} (fun _ => (prior {θ})⁻¹)
  have hρ_meas : Measurable ρ := measurable_const.indicator (measurableSet_singleton θ)
  have hwd : prior.withDensity ρ = Measure.dirac θ := by
    ext E hE
    rw [withDensity_apply ρ hE, Measure.dirac_apply' θ hE]
    have hrestrict : ∫⁻ x in E, ρ x ∂prior =
        (prior {θ})⁻¹ * prior (E ∩ {θ}) := by
      simp only [ρ]
      rw [lintegral_indicator (measurableSet_singleton θ), Measure.restrict_restrict
        (measurableSet_singleton θ), lintegral_const, Set.inter_comm]
      simp
    rw [hrestrict]
    by_cases hθE : θ ∈ E
    · have hinter : E ∩ {θ} = {θ} := Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hθE)
      rw [hinter, ENNReal.inv_mul_cancel hne0 hnetop, Set.indicator_of_mem hθE]
      rfl
    · have hinter : E ∩ {θ} = ∅ := Set.inter_singleton_eq_empty.mpr hθE
      rw [hinter, measure_empty, mul_zero, Set.indicator_of_notMem hθE]
  have hac : Measure.dirac θ ≪ prior := by
    rw [← hwd]
    exact withDensity_absolutelyContinuous prior ρ
  have hrn_ae : (Measure.dirac θ).rnDeriv prior =ᵐ[prior] ρ := by
    rw [← hwd]
    exact Measure.rnDeriv_withDensity prior hρ_meas
  have hrn_dirac : (Measure.dirac θ).rnDeriv prior =ᵐ[Measure.dirac θ] ρ := hac hrn_ae
  have hrn_pt : (Measure.dirac θ).rnDeriv prior θ = (prior {θ})⁻¹ := by
    have heq : (Measure.dirac θ).rnDeriv prior θ = ρ θ := by
      by_contra hne
      have h0 : Measure.dirac θ {x : Θ | (Measure.dirac θ).rnDeriv prior x ≠ ρ x} = 0 :=
        ae_iff.mp hrn_dirac
      have h1 : Measure.dirac θ {x : Θ | (Measure.dirac θ).rnDeriv prior x ≠ ρ x} = 1 :=
        Measure.dirac_apply_of_mem hne
      exact zero_ne_one (h0.symm.trans h1)
    simpa [ρ] using heq
  have hint : Integrable (MeasureTheory.llr (Measure.dirac θ) prior) (Measure.dirac θ) :=
    integrable_dirac (by simp)
  rw [Objects.Metrics.klDiv, InformationTheory.klDiv_of_ac_of_integrable hac hint, integral_dirac]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, add_sub_cancel_right]
  simp only [MeasureTheory.llr_def, hrn_pt, ENNReal.toReal_inv, one_div]

section FiniteVectorBridge

variable {Θ : Type*} [Fintype Θ] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]

/-- Realize a discrete weight vector `Q : Θ → ℝ` as a `Measure Θ` via `Measure.count.withDensity`. -/
def ofDist (Q : Θ → ℝ) : Measure Θ :=
  Measure.count.withDensity fun θ => ENNReal.ofReal (Q θ)

theorem ofDist_singleton (Q : Θ → ℝ) (θ : Θ) :
    ofDist Q {θ} = ENNReal.ofReal (Q θ) := by
  rw [ofDist, withDensity_apply _ MeasurableSet.of_discrete,
    Measure.restrict_singleton, Measure.count_singleton', one_smul, lintegral_dirac]
  exact MeasurableSet.of_discrete

theorem ofDist_isProbabilityMeasure {Q : Θ → ℝ} (hQ : IsDist Q) :
    IsProbabilityMeasure (ofDist Q) := by
  constructor
  rw [ofDist, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_count, tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun θ _ => hQ.nonneg θ),
    hQ.sum_eq_one, ENNReal.ofReal_one]

theorem lintegral_ofDist {Q : Θ → ℝ} (f : Θ → ℝ≥0∞) :
    ∫⁻ θ, f θ ∂(ofDist Q) = ∑ θ, ENNReal.ofReal (Q θ) * f θ := by
  rw [ofDist, lintegral_withDensity_eq_lintegral_mul _ (measurable_of_countable _)
    (measurable_of_countable _), lintegral_count, tsum_fintype]
  rfl

theorem integral_ofDist {Q : Θ → ℝ} (hQ : IsDist Q) (f : Θ → ℝ) :
    ∫ θ, f θ ∂(ofDist Q) = expect Q f := by
  have hlt : ∀ᵐ θ ∂Measure.count, ENNReal.ofReal (Q θ) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [ofDist, integral_withDensity_eq_integral_toReal_smul (measurable_of_countable _) hlt]
  have hfin : ∀ θ, (ENNReal.ofReal (Q θ)).toReal • f θ = Q θ * f θ := fun θ => by
    rw [ENNReal.toReal_ofReal (hQ.nonneg θ), smul_eq_mul]
  simp_rw [hfin]
  rw [integral_count, expect]

theorem klDiv_ofDist {Q π : Θ → ℝ} (hQ : IsDist Q) (hπ : ∀ θ, 0 < π θ) (hπ1 : ∑ θ, π θ = 1) :
    Objects.Metrics.klDiv (ofDist Q) (ofDist π) = ENNReal.ofReal (kl Q π) := by
  have hπdist : IsDist π := ⟨fun θ => (hπ θ).le, hπ1⟩
  have : IsProbabilityMeasure (ofDist Q) := ofDist_isProbabilityMeasure hQ
  have : IsProbabilityMeasure (ofDist π) := ofDist_isProbabilityMeasure hπdist
  let ρ : Θ → ℝ≥0∞ := fun θ => ENNReal.ofReal (Q θ / π θ)
  have hwd : (ofDist π).withDensity ρ = ofDist Q := by
    rw [ofDist, ofDist, ← withDensity_mul _ (measurable_of_countable _) (measurable_of_countable _)]
    congr 1
    funext θ
    simp only [Pi.mul_apply, ρ, ← ENNReal.ofReal_mul (hπ θ).le,
      mul_div_cancel₀ _ (hπ θ).ne']
  have hac : ofDist Q ≪ ofDist π := by
    rw [← hwd]
    exact withDensity_absolutelyContinuous (ofDist π) ρ
  have hrn_ae : (ofDist Q).rnDeriv (ofDist π) =ᵐ[ofDist π] ρ := by
    rw [← hwd]
    exact Measure.rnDeriv_withDensity (ofDist π) (measurable_of_countable _)
  have hrn_all : ∀ θ : Θ, (ofDist Q).rnDeriv (ofDist π) θ = ρ θ := by
    intro θ
    by_contra hne
    have h0 : ofDist π {x : Θ | (ofDist Q).rnDeriv (ofDist π) x ≠ ρ x} = 0 :=
      ae_iff.mp hrn_ae
    have hle : ofDist π {θ} ≤ ofDist π {x : Θ | (ofDist Q).rnDeriv (ofDist π) x ≠ ρ x} :=
      measure_mono (Set.singleton_subset_iff.mpr hne)
    rw [ofDist_singleton, h0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
    exact not_lt_of_ge hle (hπ θ)
  have hint : Integrable (MeasureTheory.llr (ofDist Q) (ofDist π)) (ofDist Q) :=
    Integrable.of_finite
  rw [Objects.Metrics.klDiv, InformationTheory.klDiv_of_ac_of_integrable hac hint]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, add_sub_cancel_right]
  rw [integral_ofDist hQ]
  congr 1
  unfold expect kl
  refine Finset.sum_congr rfl fun θ _ => ?_
  simp only [MeasureTheory.llr_def, hrn_all θ, ρ,
    ENNReal.toReal_ofReal (div_nonneg (hQ.nonneg θ) (hπ θ).le)]

end FiniteVectorBridge

/-! ## 5. Grounding `Objects.Derived` Gibbs Observables Under `Bounded01` -/

section SetupHelpers

variable {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace U] [MeasurableSpace Θ] {n : ℕ}

omit [MeasurableSpace Θ] in
/-- Pointwise `[0, 1]` membership of `pointLossReal` under `Objective.Bounded01`. -/
theorem pointLossReal_mem_Icc (s : BatchSetup X Y O Θ U n)
    (hloss : Objective.Bounded01 s.loss) (θ : Θ) (z : X × Y) :
    pointLossReal s θ z ∈ Set.Icc (0 : ℝ) 1 := by
  have h01 := hloss (s.model θ z.1) z.2
  have hfin := hloss.finiteValued (s.model θ z.1) z.2
  refine ⟨EReal.toReal_nonneg h01.1, ?_⟩
  have hcoe : ((pointLossReal s θ z : ℝ) : EReal) = pointLoss s θ z :=
    EReal.coe_toReal hfin.2 hfin.1
  have hle : ((pointLossReal s θ z : ℝ) : EReal) ≤ ((1 : ℝ) : EReal) := by
    rw [hcoe]
    exact h01.2
  exact EReal.coe_le_coe_iff.mp hle

omit [MeasurableSpace Θ] in
theorem pointLoss_nonneg_of_bounded01 (s : BatchSetup X Y O Θ U n)
    (hloss : Objective.Bounded01 s.loss) (θ : Θ) (z : X × Y) :
    0 ≤ pointLoss s θ z :=
  (hloss (s.model θ z.1) z.2).1

omit [MeasurableSpace Θ] in
theorem pointLoss_ne_top_of_bounded01 (s : BatchSetup X Y O Θ U n)
    (hloss : Objective.Bounded01 s.loss) (θ : Θ) (z : X × Y) :
    pointLoss s θ z ≠ ⊤ :=
  (hloss.finiteValued (s.model θ z.1) z.2).2

/-- Agreement of `gibbsEnnRisk` with `ENNReal.ofReal (gibbsRealRisk s Q)` under `Bounded01` and
joint loss measurability. -/
theorem gibbsEnnRisk_eq_ofReal_gibbsRealRisk (s : BatchSetup X Y O Θ U n)
    [IsProbabilityMeasure (dataLaw s)] (hloss : Objective.Bounded01 s.loss)
    (hmeas : Measurable (fun p : Θ × (X × Y) => pointLossReal s p.1 p.2))
    (Q : Measure Θ) [IsProbabilityMeasure Q] :
    gibbsEnnRisk s Q = ENNReal.ofReal (gibbsRealRisk s Q) := by
  have hmeas_fiber : ∀ θ, Measurable (pointLossReal s θ) := fun θ =>
    hmeas.comp (measurable_const.prodMk measurable_id)
  have hrange : ∀ θ z, pointLossReal s θ z ∈ Set.Icc (0 : ℝ) 1 :=
    pointLossReal_mem_Icc s hloss
  have hrisk_meas : StronglyMeasurable (realRisk s) :=
    hmeas.stronglyMeasurable.integral_prod_right'
  have hrisk_int : Integrable (realRisk s) Q :=
    Integrable.of_bound hrisk_meas.aestronglyMeasurable 1 (ae_of_all _ fun θ => by
      have hm : realRisk s θ ∈ Set.Icc (0 : ℝ) 1 := risk_mem (D := dataLaw s) hrange hmeas_fiber θ
      rw [Real.norm_eq_abs, abs_of_nonneg hm.1]
      exact hm.2)
  have hpt : ∀ θ, ennRisk s θ = ENNReal.ofReal (realRisk s θ) := fun θ =>
    ennRisk_eq_ofReal_realRisk s θ (pointLoss_nonneg_of_bounded01 s hloss θ)
      (pointLoss_ne_top_of_bounded01 s hloss θ) (loss_integrable hrange hmeas_fiber θ)
  have hae : 0 ≤ᵐ[Q] realRisk s :=
    ae_of_all _ fun θ => (risk_mem (D := dataLaw s) hrange hmeas_fiber θ).1
  unfold gibbsEnnRisk gibbsRealRisk
  calc ∫⁻ θ, ennRisk s θ ∂Q
      = ∫⁻ θ, ENNReal.ofReal (realRisk s θ) ∂Q := by congr 1; funext θ; exact hpt θ
    _ = ENNReal.ofReal (∫ θ, realRisk s θ ∂Q) :=
        (ofReal_integral_eq_lintegral_ofReal hrisk_int hae).symm

/-- Agreement of `gibbsEnnEmpRisk` with `ENNReal.ofReal (gibbsRealEmpRisk s d Q)` under
`Bounded01` and joint loss measurability. -/
theorem gibbsEnnEmpRisk_eq_ofReal_gibbsRealEmpRisk (s : BatchSetup X Y O Θ U n)
    (hloss : Objective.Bounded01 s.loss)
    (hmeas : Measurable (fun p : Θ × (X × Y) => pointLossReal s p.1 p.2))
    (d : Fin n → X × Y) (Q : Measure Θ) [IsProbabilityMeasure Q] :
    gibbsEnnEmpRisk s d Q = ENNReal.ofReal (gibbsRealEmpRisk s d Q) := by
  have hrange : ∀ θ z, pointLossReal s θ z ∈ Set.Icc (0 : ℝ) 1 :=
    pointLossReal_mem_Icc s hloss
  have hemp_meas : Measurable (fun θ => realEmpRisk s d θ) := by
    unfold realEmpRisk StatLean.StatisticalLearning.empRisk
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ => ?_)
    exact hmeas.comp (measurable_id.prodMk measurable_const)
  have hemp_mem : ∀ θ, realEmpRisk s d θ ∈ Set.Icc (0 : ℝ) 1 := fun θ => by
    unfold realEmpRisk StatLean.StatisticalLearning.empRisk
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hsum := sum_loss_mem hrange d θ
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      refine ⟨mul_nonneg (inv_nonneg.mpr hn_pos.le) hsum.1, ?_⟩
      calc (n : ℝ)⁻¹ * ∑ i : Fin n, pointLossReal s θ (d i)
          ≤ (n : ℝ)⁻¹ * n := mul_le_mul_of_nonneg_left hsum.2 (inv_nonneg.mpr hn_pos.le)
        _ = 1 := inv_mul_cancel₀ hn_pos.ne'
  have hemp_int : Integrable (fun θ => realEmpRisk s d θ) Q :=
    Integrable.of_bound hemp_meas.aestronglyMeasurable 1 (ae_of_all _ fun θ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hemp_mem θ).1]
      exact (hemp_mem θ).2)
  have hpt : ∀ θ, ennEmpRisk s d θ = ENNReal.ofReal (realEmpRisk s d θ) := fun θ =>
    ennEmpRisk_eq_ofReal_realEmpRisk s d θ
      (fun i => pointLoss_nonneg_of_bounded01 s hloss θ (d i))
      (fun i => pointLoss_ne_top_of_bounded01 s hloss θ (d i))
  have hae : 0 ≤ᵐ[Q] fun θ => realEmpRisk s d θ := ae_of_all _ fun θ => (hemp_mem θ).1
  unfold gibbsEnnEmpRisk gibbsRealEmpRisk
  calc ∫⁻ θ, ennEmpRisk s d θ ∂Q
      = ∫⁻ θ, ENNReal.ofReal (realEmpRisk s d θ) ∂Q := by congr 1; funext θ; exact hpt θ
    _ = ENNReal.ofReal (∫ θ, realEmpRisk s d θ ∂Q) :=
        (ofReal_integral_eq_lintegral_ofReal hemp_int hae).symm

theorem gibbsEnnRisk_ofDist {Θ' : Type*} [Fintype Θ'] [MeasurableSpace Θ']
    [DiscreteMeasurableSpace Θ'] (s : BatchSetup X Y O Θ' U n)
    [IsProbabilityMeasure (dataLaw s)] (hloss : Objective.Bounded01 s.loss)
    (hmeas : ∀ θ, Measurable (pointLossReal s θ))
    {Q : Θ' → ℝ} (hQ : IsDist Q) :
    gibbsEnnRisk s (ofDist Q) = ENNReal.ofReal (expect Q (realRisk s)) := by
  have : IsProbabilityMeasure (ofDist Q) := ofDist_isProbabilityMeasure hQ
  have hjoint : Measurable (fun p : Θ' × (X × Y) => pointLossReal s p.1 p.2) :=
    measurable_from_prod_countable_right hmeas
  rw [gibbsEnnRisk_eq_ofReal_gibbsRealRisk s hloss hjoint (ofDist Q), gibbsRealRisk,
    integral_ofDist hQ]

theorem gibbsEnnEmpRisk_ofDist {Θ' : Type*} [Fintype Θ'] [MeasurableSpace Θ']
    [DiscreteMeasurableSpace Θ'] (s : BatchSetup X Y O Θ' U n)
    (hloss : Objective.Bounded01 s.loss)
    (hmeas : ∀ θ, Measurable (pointLossReal s θ))
    (d : Fin n → X × Y) {Q : Θ' → ℝ} (hQ : IsDist Q) :
    gibbsEnnEmpRisk s d (ofDist Q) = ENNReal.ofReal (expect Q (realEmpRisk s d)) := by
  have : IsProbabilityMeasure (ofDist Q) := ofDist_isProbabilityMeasure hQ
  have hjoint : Measurable (fun p : Θ' × (X × Y) => pointLossReal s p.1 p.2) :=
    measurable_from_prod_countable_right hmeas
  rw [gibbsEnnEmpRisk_eq_ofReal_gibbsRealEmpRisk s hloss hjoint d (ofDist Q), gibbsRealEmpRisk,
    integral_ofDist hQ]

end SetupHelpers

/-! ## 6. General-Space Catoni PAC-Bayes Grounded in `Problems.PACBayesUniform` -/

/-- `ℝ≥0∞`-valued Catoni divergence link `Φ(p, q) = ofReal (n Φ_t(p) - t n q)` matching
`Problems.PACBayesUniform`. -/
def catoniDivergence (n : ℕ) (t : ℝ) (p q : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal ((n : ℝ) * catoniLink t p.toReal - t * (n : ℝ) * q.toReal)

/-- `ℝ≥0∞`-valued Catoni complexity slack `kl ↦ kl + ofReal (log (1 / δ))`. -/
def catoniSlack (δ : ℝ) (klVal : ℝ≥0∞) : ℝ≥0∞ :=
  klVal + ENNReal.ofReal (Real.log (1 / δ))

/-- The general-space simultaneous Catoni bad event on `BatchSetup`, identical to the bad event of
`Problems.PACBayesUniform s prior (catoniDivergence n t) (catoniSlack δ)`. -/
def catoniBadEvent {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] [MeasurableSpace Θ] {n : ℕ}
    (s : BatchSetup X Y O Θ U n) (prior : Measure Θ) (t δ : ℝ) :
    Set (Fin n → X × Y) :=
  {d | ∃ (Q : Measure Θ), IsProbabilityMeasure Q ∧
    catoniSlack δ (Objects.Metrics.klDiv Q prior) <
      catoniDivergence n t (gibbsEnnRisk s Q) (gibbsEnnEmpRisk s d Q)}

/-- Admissible region for general measurable-space PAC-Bayes bounds on `BatchSetup`. -/
def pacBayesRegion {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] [MeasurableSpace Θ] {n : ℕ} : BatchRegion X Y O Θ U n :=
  {s | IsProbabilityMeasure (dataLaw s) ∧
       Sampling.IID (dataLaw s) s.sampling ∧
       Objective.Bounded01 s.loss ∧
       Measurable (fun p : Θ × (X × Y) => pointLossReal s p.1 p.2)}

section GeneralPACBayes

variable {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace U] [MeasurableSpace Θ] {n : ℕ}

/-- **General-space simultaneous `∀ Q` Catoni PAC-Bayes theorem (`S2-GAP-5`)**:
on ANY measurable parameter space `Θ` (finite, countable, or continuous `TensorPack`) with
probability prior `prior : Measure Θ`, IID sampling, `[0, 1]`-bounded loss, and jointly measurable
pointwise loss, `s` satisfies `Problems.PACBayesUniform` with `catoniDivergence n t` and
`catoniSlack δ` at confidence `ENNReal.ofReal δ`. -/
theorem catoni_pacBayes_uniform (s : BatchSetup X Y O Θ U n)
    [IsProbabilityMeasure (dataLaw s)]
    (hS : Sampling.IID (dataLaw s) s.sampling)
    (hloss : Objective.Bounded01 s.loss)
    (hmeas : Measurable (fun p : Θ × (X × Y) => pointLossReal s p.1 p.2))
    (prior : Measure Θ) [IsProbabilityMeasure prior]
    (t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    PACBayesUniform s prior (catoniDivergence n t) (catoniSlack δ) (ENNReal.ofReal δ) := by
  unfold PACBayesUniform
  rw [hS]
  by_cases hδ1 : 1 ≤ δ
  · calc sampleLaw (dataLaw s) n _ ≤ 1 := prob_le_one
      _ ≤ ENNReal.ofReal δ := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hδ1
  · push Not at hδ1
    have hlog_nn : 0 ≤ Real.log (1 / δ) :=
      Real.log_nonneg ((one_le_div hδ).mpr hδ1.le)
    have hmeas_fiber : ∀ θ, Measurable (pointLossReal s θ) := fun θ =>
      hmeas.comp (measurable_const.prodMk measurable_id)
    have hrange : ∀ θ z, pointLossReal s θ z ∈ Set.Icc (0 : ℝ) 1 :=
      pointLossReal_mem_Icc s hloss
    have hrisk_meas : Measurable (realRisk s) :=
      (hmeas.stronglyMeasurable.integral_prod_right').measurable
    have hrisk_mem : ∀ θ, realRisk s θ ∈ Set.Icc (0 : ℝ) 1 := fun θ =>
      risk_mem (D := dataLaw s) hrange hmeas_fiber θ
    -- Jointly measurable bounded exponential integrand `g (θ, d)`
    let g : Θ → (Fin n → X × Y) → ℝ := fun θ d =>
      Real.exp ((n : ℝ) * catoniLink t (realRisk s θ) - t * ∑ i : Fin n, pointLossReal s θ (d i))
    have hg_joint_meas : Measurable (fun p : Θ × (Fin n → X × Y) => g p.1 p.2) := by
      have hcat_meas : Measurable (fun θ => catoniLink t (realRisk s θ)) := by
        unfold catoniLink
        exact (Real.measurable_log.comp
          (measurable_const.sub (measurable_const.mul hrisk_meas))).neg
      have hsum_meas : Measurable (fun p : Θ × (Fin n → X × Y) =>
          ∑ i : Fin n, pointLossReal s p.1 (p.2 i)) :=
        Finset.measurable_sum Finset.univ fun i _ =>
          hmeas.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
      exact ((measurable_const.mul (hcat_meas.comp measurable_fst)).sub
        (measurable_const.mul hsum_meas)).exp
    have hg_bound : ∀ θ d, 0 < g θ d ∧ g θ d ≤ Real.exp (2 * (n : ℝ) * |t|) := fun θ d => by
      refine ⟨Real.exp_pos _, Real.exp_le_exp.mpr ?_⟩
      have hcat_le : |catoniLink t (realRisk s θ)| ≤ |t| := abs_catoniLink_le t (hrisk_mem θ)
      have hcat_upper : (n : ℝ) * catoniLink t (realRisk s θ) ≤ (n : ℝ) * |t| :=
        mul_le_mul_of_nonneg_left (le_abs_self _ |>.trans hcat_le) (Nat.cast_nonneg n)
      have hsum := sum_loss_mem hrange d θ
      have hsum_upper : -(t * ∑ i, pointLossReal s θ (d i)) ≤ (n : ℝ) * |t| := by
        calc -(t * ∑ i, pointLossReal s θ (d i))
            ≤ |t * ∑ i, pointLossReal s θ (d i)| := neg_le_abs _
          _ = |t| * ∑ i, pointLossReal s θ (d i) := by rw [abs_mul, abs_of_nonneg hsum.1]
          _ ≤ |t| * (n : ℝ) := mul_le_mul_of_nonneg_left hsum.2 (abs_nonneg t)
          _ = (n : ℝ) * |t| := mul_comm _ _
      linarith
    have hg_prod_int : Integrable (fun p : Θ × (Fin n → X × Y) => g p.1 p.2)
        (prior.prod (sampleLaw (dataLaw s) n)) :=
      Integrable.of_bound hg_joint_meas.aestronglyMeasurable (Real.exp (2 * (n : ℝ) * |t|))
        (ae_of_all _ fun p => by
          rw [Real.norm_eq_abs, abs_of_pos (hg_bound p.1 p.2).1]
          exact (hg_bound p.1 p.2).2)
    let F : (Fin n → X × Y) → ℝ := fun d => ∫ θ, g θ d ∂prior
    have hF_int : Integrable F (sampleLaw (dataLaw s) n) := hg_prod_int.integral_prod_right
    have hF_pos : ∀ d, 0 < F d := fun d => by
      have hg_d_int : Integrable (fun θ => g θ d) prior :=
        Integrable.of_bound
          (hg_joint_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
          (Real.exp (2 * (n : ℝ) * |t|)) (ae_of_all _ fun θ => by
            rw [Real.norm_eq_abs, abs_of_pos (hg_bound θ d).1]
            exact (hg_bound θ d).2)
      have hlo : Real.exp (-(2 * (n : ℝ) * |t|)) ≤ F d := by
        calc Real.exp (-(2 * (n : ℝ) * |t|))
            = ∫ _θ, Real.exp (-(2 * (n : ℝ) * |t|)) ∂prior := by simp
          _ ≤ ∫ θ, g θ d ∂prior := integral_mono (integrable_const _) hg_d_int fun θ => by
              apply Real.exp_le_exp.mpr
              have hcat_le : |catoniLink t (realRisk s θ)| ≤ |t| := abs_catoniLink_le t (hrisk_mem θ)
              have hcat_lower : -((n : ℝ) * |t|) ≤ (n : ℝ) * catoniLink t (realRisk s θ) := by
                have h1 := (abs_le.mp hcat_le).1
                nlinarith [Nat.cast_nonneg (α := ℝ) n]
              have hsum := sum_loss_mem hrange d θ
              have hsum_lower : -((n : ℝ) * |t|) ≤ -(t * ∑ i, pointLossReal s θ (d i)) := by
                have h1 : t * ∑ i, pointLossReal s θ (d i) ≤ |t| * (n : ℝ) := by
                  calc t * ∑ i, pointLossReal s θ (d i)
                      ≤ |t * ∑ i, pointLossReal s θ (d i)| := le_abs_self _
                    _ = |t| * ∑ i, pointLossReal s θ (d i) := by
                        rw [abs_mul, abs_of_nonneg hsum.1]
                    _ ≤ |t| * (n : ℝ) := mul_le_mul_of_nonneg_left hsum.2 (abs_nonneg t)
                linarith
              linarith
      exact lt_of_lt_of_le (Real.exp_pos _) hlo
    have hF_le_one : ∫ d, F d ∂(sampleLaw (dataLaw s) n) ≤ 1 := by
      have hswap : ∫ d, F d ∂(sampleLaw (dataLaw s) n) =
          ∫ θ, (∫ d, g θ d ∂(sampleLaw (dataLaw s) n)) ∂prior :=
        (integral_integral_swap hg_prod_int).symm
      rw [hswap]
      calc ∫ θ, (∫ d, g θ d ∂(sampleLaw (dataLaw s) n)) ∂prior
          ≤ ∫ _θ, (1 : ℝ) ∂prior :=
            integral_mono hg_prod_int.integral_prod_left (integrable_const 1) fun θ =>
              exp_moment_le (D := dataLaw s) hrange hmeas_fiber n t θ
        _ = 1 := by simp
    -- Every bad sample satisfies `1 / δ ≤ F d` via Jensen + general Donsker–Varadhan
    have hsub :
        {d | ∃ (Q : Measure Θ), IsProbabilityMeasure Q ∧
          catoniSlack δ (Objects.Metrics.klDiv Q prior) <
            catoniDivergence n t (gibbsEnnRisk s Q) (gibbsEnnEmpRisk s d Q)} ⊆
        {d | 1 / δ ≤ F d} := by
      rintro d ⟨Q, hQ, hbad⟩
      have hkl_ne_top : Objects.Metrics.klDiv Q prior ≠ ⊤ := by
        intro htop
        rw [catoniSlack, htop, top_add] at hbad
        exact not_lt_of_ge le_top hbad
      have hgr_eq : gibbsEnnRisk s Q = ENNReal.ofReal (gibbsRealRisk s Q) :=
        gibbsEnnRisk_eq_ofReal_gibbsRealRisk s hloss hmeas Q
      have hge_eq : gibbsEnnEmpRisk s d Q = ENNReal.ofReal (gibbsRealEmpRisk s d Q) :=
        gibbsEnnEmpRisk_eq_ofReal_gibbsRealEmpRisk s hloss hmeas d Q
      have hgr_nn : 0 ≤ gibbsRealRisk s Q :=
        integral_nonneg fun θ => (hrisk_mem θ).1
      have hge_nn : 0 ≤ gibbsRealEmpRisk s d Q :=
        integral_nonneg fun θ => by
          unfold realEmpRisk StatLean.StatisticalLearning.empRisk
          exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
            (Finset.sum_nonneg fun i _ => (hrange θ (d i)).1)
      have hbad_real :
          (Objects.Metrics.klDiv Q prior).toReal + Real.log (1 / δ) <
            (n : ℝ) * catoniLink t (gibbsRealRisk s Q) - t * (n : ℝ) * gibbsRealEmpRisk s d Q := by
        rw [catoniSlack, catoniDivergence, hgr_eq, hge_eq,
          ENNReal.toReal_ofReal hgr_nn, ENNReal.toReal_ofReal hge_nn,
          ← ENNReal.ofReal_toReal hkl_ne_top,
          ← ENNReal.ofReal_add ENNReal.toReal_nonneg hlog_nn] at hbad
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
          (add_nonneg ENNReal.toReal_nonneg hlog_nn)).mp hbad
      -- Jensen on `catoniLink t` under `Q`
      have hrisk_int_Q : Integrable (realRisk s) Q :=
        Integrable.of_bound hrisk_meas.aestronglyMeasurable 1 (ae_of_all _ fun θ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hrisk_mem θ).1]; exact (hrisk_mem θ).2)
      have hcat_meas : Measurable (fun θ => catoniLink t (realRisk s θ)) := by
        unfold catoniLink
        exact (Real.measurable_log.comp
          (measurable_const.sub (measurable_const.mul hrisk_meas))).neg
      have hcat_int_Q : Integrable (fun θ => catoniLink t (realRisk s θ)) Q :=
        Integrable.of_bound hcat_meas.aestronglyMeasurable |t| (ae_of_all _ fun θ => by
          rw [Real.norm_eq_abs]; exact abs_catoniLink_le t (hrisk_mem θ))
      have hjensen : catoniLink t (gibbsRealRisk s Q) ≤ ∫ θ, catoniLink t (realRisk s θ) ∂Q :=
        (catoniLink_convexOn t).map_integral_le (catoniLink_continuousOn t) isClosed_Icc
          (ae_of_all _ hrisk_mem) hrisk_int_Q hcat_int_Q
      -- Donsker–Varadhan applied to `f_d θ = n * Φ_t(R(θ)) - t * ∑ ℓ(θ, dᵢ)`
      let fd : Θ → ℝ := fun θ =>
        (n : ℝ) * catoniLink t (realRisk s θ) - t * ∑ i : Fin n, pointLossReal s θ (d i)
      have hfd_meas : Measurable fd :=
        (measurable_const.mul hcat_meas).sub (measurable_const.mul
          (Finset.measurable_sum Finset.univ fun i _ =>
            hmeas.comp (measurable_id.prodMk measurable_const)))
      have hfd_bound : ∀ θ, |fd θ| ≤ 2 * (n : ℝ) * |t| := fun θ => by
        have hcat_le : |catoniLink t (realRisk s θ)| ≤ |t| := abs_catoniLink_le t (hrisk_mem θ)
        have hsum := sum_loss_mem hrange d θ
        calc |fd θ|
            ≤ |(n : ℝ) * catoniLink t (realRisk s θ)| + |t * ∑ i, pointLossReal s θ (d i)| :=
              abs_sub _ _
          _ = (n : ℝ) * |catoniLink t (realRisk s θ)| + |t| * ∑ i, pointLossReal s θ (d i) := by
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n), abs_mul, abs_of_nonneg hsum.1]
          _ ≤ (n : ℝ) * |t| + |t| * (n : ℝ) :=
              add_le_add (mul_le_mul_of_nonneg_left hcat_le (Nat.cast_nonneg n))
                (mul_le_mul_of_nonneg_left hsum.2 (abs_nonneg t))
          _ = 2 * (n : ℝ) * |t| := by ring
      have hdv := integral_le_klDiv_add_log Q prior hfd_meas hfd_bound hkl_ne_top
      have hemp_int_Q : Integrable (fun θ => realEmpRisk s d θ) Q := by
        have hm : Measurable (fun θ => realEmpRisk s d θ) := by
          unfold realEmpRisk StatLean.StatisticalLearning.empRisk
          exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ =>
            hmeas.comp (measurable_id.prodMk measurable_const))
        refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun θ => ?_)
        have hsum := sum_loss_mem hrange d θ
        unfold realEmpRisk StatLean.StatisticalLearning.empRisk
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hn_pos.le) hsum.1)]
          calc (n : ℝ)⁻¹ * ∑ i : Fin n, pointLossReal s θ (d i)
              ≤ (n : ℝ)⁻¹ * n := mul_le_mul_of_nonneg_left hsum.2 (inv_nonneg.mpr hn_pos.le)
            _ = 1 := inv_mul_cancel₀ hn_pos.ne'
      have hfd_int_eq : ∫ θ, fd θ ∂Q =
          (n : ℝ) * (∫ θ, catoniLink t (realRisk s θ) ∂Q) - t * (n : ℝ) * gibbsRealEmpRisk s d Q := by
        have hfd_rw : fd = fun θ =>
            (n : ℝ) * catoniLink t (realRisk s θ) - (t * (n : ℝ)) * realEmpRisk s d θ := by
          funext θ
          simp only [fd, realEmpRisk]
          rw [← natCast_mul_empRisk d θ, mul_assoc]
        rw [hfd_rw, integral_sub (hcat_int_Q.const_mul _) (hemp_int_Q.const_mul _),
          integral_const_mul, integral_const_mul]
        rfl
      rw [hfd_int_eq] at hdv
      have hlog : Real.log (1 / δ) < Real.log (F d) := by
        have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have hj := mul_le_mul_of_nonneg_left hjensen hn_nn
        change (n : ℝ) * (∫ θ, catoniLink t (realRisk s θ) ∂Q) - t * (n : ℝ) * gibbsRealEmpRisk s d Q ≤
          (Objects.Metrics.klDiv Q prior).toReal + Real.log (F d) at hdv
        linarith
      exact (Real.log_lt_log_iff (by positivity) (hF_pos d)).mp hlog |>.le
    -- Markov inequality on `F`
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun d => (hF_pos d).le) hF_int (1 / δ)
    have hreal : (sampleLaw (dataLaw s) n).real {d | 1 / δ ≤ F d} ≤ δ := by
      have h1 : 1 / δ * (sampleLaw (dataLaw s) n).real {d | 1 / δ ≤ F d} ≤ 1 :=
        hmarkov.trans hF_le_one
      rw [div_mul_eq_mul_div, one_mul, div_le_one hδ] at h1
      exact h1
    calc sampleLaw (dataLaw s) n _
        ≤ sampleLaw (dataLaw s) n {d | 1 / δ ≤ F d} := measure_mono hsub
      _ = ENNReal.ofReal ((sampleLaw (dataLaw s) n).real {d | 1 / δ ≤ F d}) :=
          (ofReal_measureReal).symm
      _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal hreal

/-- **General-space Catoni temperature-grid PAC-Bayes bound**: choosing the temperature `t`
data-dependently from a finite nonempty grid `T : Finset ℝ` pays `log |T|` in the confidence. -/
theorem catoni_grid_uniform (s : BatchSetup X Y O Θ U n)
    [IsProbabilityMeasure (dataLaw s)]
    (hS : Sampling.IID (dataLaw s) s.sampling)
    (hloss : Objective.Bounded01 s.loss)
    (hmeas : Measurable (fun p : Θ × (X × Y) => pointLossReal s p.1 p.2))
    (prior : Measure Θ) [IsProbabilityMeasure prior]
    (T : Finset ℝ) (hT : T.Nonempty) {δ : ℝ} (hδ : 0 < δ) :
    s.sampling (⋃ t ∈ T, catoniBadEvent s prior t (δ / T.card)) ≤ ENNReal.ofReal δ := by
  have hc : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  calc s.sampling (⋃ t ∈ T, catoniBadEvent s prior t (δ / T.card))
      ≤ ∑ t ∈ T, s.sampling (catoniBadEvent s prior t (δ / T.card)) :=
        measure_biUnion_finset_le T _
    _ ≤ ∑ _t ∈ T, ENNReal.ofReal (δ / T.card) := Finset.sum_le_sum fun t _ =>
        catoni_pacBayes_uniform s hS hloss hmeas prior t (by positivity)
    _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, Finset.sum_const,
          nsmul_eq_mul, mul_div_cancel₀ _ hc.ne']

/-- **General-space Occam–Catoni bound** for an arbitrary data-dependent learner selecting point
hypotheses with positive prior atom mass `(prior {learner d}).toReal > 0`, derived directly by
specializing `catoni_pacBayes_uniform` to Dirac posteriors. -/
theorem occam_catoni_uniform [MeasurableSingletonClass Θ] (s : BatchSetup X Y O Θ U n)
    [IsProbabilityMeasure (dataLaw s)]
    (hS : Sampling.IID (dataLaw s) s.sampling)
    (hloss : Objective.Bounded01 s.loss)
    (hmeas : Measurable (fun p : Θ × (X × Y) => pointLossReal s p.1 p.2))
    (prior : Measure Θ) [IsProbabilityMeasure prior]
    (learner : (Fin n → X × Y) → Θ) (t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    s.sampling {d | 0 < (prior {learner d}).toReal ∧
      t * (n : ℝ) * realEmpRisk s d (learner d) + Real.log (1 / (prior {learner d}).toReal) +
        Real.log (1 / δ) < (n : ℝ) * catoniLink t (realRisk s (learner d))} ≤ ENNReal.ofReal δ := by
  by_cases hδ1 : 1 ≤ δ
  · have hprob : IsProbabilityMeasure s.sampling := by rw [hS]; infer_instance
    calc s.sampling _ ≤ 1 := prob_le_one
      _ ≤ ENNReal.ofReal δ := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hδ1
  · push Not at hδ1
    have hlogδ_nn : 0 ≤ Real.log (1 / δ) :=
      Real.log_nonneg ((one_le_div hδ).mpr hδ1.le)
    refine (measure_mono ?_).trans
      (catoni_pacBayes_uniform s hS hloss hmeas prior t hδ)
    rintro d ⟨hpos, hlt⟩
    refine ⟨Measure.dirac (learner d), inferInstance, ?_⟩
    have hprob_le : (prior {learner d}).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := prior))
    have hlogπ_nn : 0 ≤ Real.log (1 / (prior {learner d}).toReal) :=
      Real.log_nonneg ((one_le_div hpos).mpr hprob_le)
    have hmeas_fiber : ∀ θ, Measurable (pointLossReal s θ) := fun θ =>
      hmeas.comp (measurable_const.prodMk measurable_id)
    have hrange : ∀ θ z, pointLossReal s θ z ∈ Set.Icc (0 : ℝ) 1 :=
      pointLossReal_mem_Icc s hloss
    have hgr_eq : gibbsEnnRisk s (Measure.dirac (learner d)) =
        ENNReal.ofReal (realRisk s (learner d)) := by
      rw [gibbsEnnRisk_eq_ofReal_gibbsRealRisk s hloss hmeas (Measure.dirac (learner d)),
        gibbsRealRisk, integral_dirac]
    have hge_eq : gibbsEnnEmpRisk s d (Measure.dirac (learner d)) =
        ENNReal.ofReal (realEmpRisk s d (learner d)) := by
      rw [gibbsEnnEmpRisk_eq_ofReal_gibbsRealEmpRisk s hloss hmeas d (Measure.dirac (learner d)),
        gibbsRealEmpRisk, integral_dirac]
    have hgr_nn : 0 ≤ realRisk s (learner d) :=
      (risk_mem (D := dataLaw s) hrange hmeas_fiber (learner d)).1
    have hge_nn : 0 ≤ realEmpRisk s d (learner d) := by
      unfold realEmpRisk StatLean.StatisticalLearning.empRisk
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
        (Finset.sum_nonneg fun i _ => (hrange (learner d) (d i)).1)
    rw [catoniSlack, catoniDivergence, klDiv_dirac_eq prior (learner d) hpos,
      hgr_eq, hge_eq, ENNReal.toReal_ofReal hgr_nn, ENNReal.toReal_ofReal hge_nn,
      ← ENNReal.ofReal_add hlogπ_nn hlogδ_nn]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)

end GeneralPACBayes

/-! ## 7. Finite-Space Discrete-Vector Catoni Bounds (Reusing `ProductCodes`) -/

section FinitePACBayes

variable {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
  [Fintype Θ] {n : ℕ}

/-- Discrete-vector Catoni bad event on a finite parameter space `Θ` using `ProductCodes`. -/
def finiteBadEvent (s : BatchSetup X Y O Θ U n) (π : Θ → ℝ) (t δ : ℝ) :
    Set (Fin n → X × Y) :=
  {d | ∃ Q, IsDist Q ∧
    t * (n : ℝ) * expect Q (realEmpRisk s d) + kl Q π + Real.log (1 / δ) <
      (n : ℝ) * catoniLink t (expect Q (realRisk s))}

/-- **Catoni's PAC-Bayes bound (finite discrete-vector form)** grounded on `BatchSetup`. -/
theorem catoni_pacBayes (s : BatchSetup X Y O Θ U n) [IsProbabilityMeasure (dataLaw s)]
    (hS : Sampling.IID (dataLaw s) s.sampling)
    (hloss : Objective.Bounded01 s.loss)
    (hmeas : ∀ θ, Measurable (pointLossReal s θ))
    {π : Θ → ℝ} (hπ : ∀ θ, 0 < π θ) (hπ1 : ∑ θ, π θ = 1)
    (t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    s.sampling (finiteBadEvent s π t δ) ≤ ENNReal.ofReal δ := by
  let : MeasurableSpace Θ := ⊤
  have : DiscreteMeasurableSpace Θ := ⟨fun _ => trivial⟩
  have hπdist : IsDist π := ⟨fun θ => (hπ θ).le, hπ1⟩
  have : IsProbabilityMeasure (ofDist π) := ofDist_isProbabilityMeasure hπdist
  by_cases hδ1 : 1 ≤ δ
  · have hprob : IsProbabilityMeasure s.sampling := by rw [hS]; infer_instance
    calc s.sampling _ ≤ 1 := prob_le_one
      _ ≤ ENNReal.ofReal δ := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hδ1
  · push Not at hδ1
    have hlogδ_nn : 0 ≤ Real.log (1 / δ) :=
      Real.log_nonneg ((one_le_div hδ).mpr hδ1.le)
    have hjoint : Measurable (fun p : Θ × (X × Y) => pointLossReal s p.1 p.2) :=
      measurable_from_prod_countable_right hmeas
    have hrange : ∀ θ z, pointLossReal s θ z ∈ Set.Icc (0 : ℝ) 1 :=
      pointLossReal_mem_Icc s hloss
    refine (measure_mono ?_).trans
      (catoni_pacBayes_uniform s hS hloss hjoint (ofDist π) t hδ)
    rintro d ⟨Q, hQ, hbad⟩
    have : IsProbabilityMeasure (ofDist Q) := ofDist_isProbabilityMeasure hQ
    refine ⟨ofDist Q, inferInstance, ?_⟩
    have hgr_eq := gibbsEnnRisk_ofDist s hloss hmeas hQ
    have hge_eq := gibbsEnnEmpRisk_ofDist s hloss hmeas d hQ
    have hkl_eq := klDiv_ofDist hQ hπ hπ1
    have hkl_nn : 0 ≤ kl Q π := by
      have hdv := expect_le_kl_add_log Q π (fun _ => 0) hQ hπ
      have hexp0 : expect Q (fun _ => (0 : ℝ)) = 0 := by simp [expect]
      have hsum1 : ∑ θ, π θ * Real.exp 0 = 1 := by simp [hπ1]
      rw [hexp0, hsum1, Real.log_one, add_zero] at hdv
      exact hdv
    have hgr_nn : 0 ≤ expect Q (realRisk s) :=
      Finset.sum_nonneg fun θ _ =>
        mul_nonneg (hQ.nonneg θ) (risk_mem (D := dataLaw s) hrange hmeas θ).1
    have hge_nn : 0 ≤ expect Q (realEmpRisk s d) :=
      Finset.sum_nonneg fun θ _ => by
        refine mul_nonneg (hQ.nonneg θ) ?_
        unfold realEmpRisk StatLean.StatisticalLearning.empRisk
        exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
          (Finset.sum_nonneg fun i _ => (hrange θ (d i)).1)
    rw [catoniSlack, catoniDivergence, hkl_eq, hgr_eq, hge_eq,
      ENNReal.toReal_ofReal hgr_nn, ENNReal.toReal_ofReal hge_nn,
      ← ENNReal.ofReal_add hkl_nn hlogδ_nn]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)

/-- **Catoni temperature-grid PAC-Bayes bound (finite discrete-vector form)**. -/
theorem catoni_grid (s : BatchSetup X Y O Θ U n) [IsProbabilityMeasure (dataLaw s)]
    (hS : Sampling.IID (dataLaw s) s.sampling)
    (hloss : Objective.Bounded01 s.loss)
    (hmeas : ∀ θ, Measurable (pointLossReal s θ))
    {π : Θ → ℝ} (hπ : ∀ θ, 0 < π θ) (hπ1 : ∑ θ, π θ = 1)
    (T : Finset ℝ) (hT : T.Nonempty) {δ : ℝ} (hδ : 0 < δ) :
    s.sampling (⋃ t ∈ T, finiteBadEvent s π t (δ / T.card)) ≤ ENNReal.ofReal δ := by
  have hc : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  calc s.sampling (⋃ t ∈ T, finiteBadEvent s π t (δ / T.card))
      ≤ ∑ t ∈ T, s.sampling (finiteBadEvent s π t (δ / T.card)) :=
        measure_biUnion_finset_le T _
    _ ≤ ∑ _t ∈ T, ENNReal.ofReal (δ / T.card) := Finset.sum_le_sum fun t _ =>
        catoni_pacBayes s hS hloss hmeas hπ hπ1 t (by positivity)
    _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, Finset.sum_const,
          nsmul_eq_mul, mul_div_cancel₀ _ hc.ne']

/-- Point-mass probability vector at `θ` on a finite space `Θ`. -/
def diracVec [DecidableEq Θ] (θ : Θ) : Θ → ℝ :=
  fun θ' => if θ' = θ then 1 else 0

theorem diracVec_isDist [DecidableEq Θ] (θ : Θ) : IsDist (diracVec θ) :=
  ⟨fun θ' => by unfold diracVec; split <;> norm_num, by simp [diracVec]⟩

theorem expect_diracVec [DecidableEq Θ] (θ : Θ) (f : Θ → ℝ) :
    expect (diracVec θ) f = f θ := by
  simp [expect, diracVec]

theorem kl_diracVec [DecidableEq Θ] (θ : Θ) (π : Θ → ℝ) :
    kl (diracVec θ) π = Real.log (1 / π θ) := by
  simp [kl, diracVec]

/-- **Occam–Catoni bound (finite discrete-vector form)** for an arbitrary data-dependent learner:
the code length `log (1 / π (learner d))` replaces `log |Θ|`. -/
theorem occam_catoni [DecidableEq Θ] (s : BatchSetup X Y O Θ U n)
    [IsProbabilityMeasure (dataLaw s)]
    (hS : Sampling.IID (dataLaw s) s.sampling)
    (hloss : Objective.Bounded01 s.loss)
    (hmeas : ∀ θ, Measurable (pointLossReal s θ))
    {π : Θ → ℝ} (hπ : ∀ θ, 0 < π θ) (hπ1 : ∑ θ, π θ = 1)
    (learner : (Fin n → X × Y) → Θ) (t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    s.sampling {d | t * (n : ℝ) * realEmpRisk s d (learner d) +
      Real.log (1 / π (learner d)) + Real.log (1 / δ) <
      (n : ℝ) * catoniLink t (realRisk s (learner d))} ≤ ENNReal.ofReal δ := by
  refine (measure_mono ?_).trans (catoni_pacBayes s hS hloss hmeas hπ hπ1 t hδ)
  intro d hd
  refine ⟨diracVec (learner d), diracVec_isDist _, ?_⟩
  rwa [expect_diracVec, expect_diracVec, kl_diracVec]

end FinitePACBayes

/-! ## 8. First-Class `TheoremFamily` Exports & Kernel-Checked `Dominates` Chains -/

section TheoremFamiliesAndDominance

variable {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace U] {n : ℕ}

private def pacBayesSig : GuaranteeSignature :=
  { observable := .generalization
    operator := .valueBound
    quantifier := .highProb
    modality := .upper }

/-- General-space Catoni temperature-grid PAC-Bayes `TheoremFamily`. -/
def catoniGridFamily [MeasurableSpace Θ] (prior : Measure Θ) [IsProbabilityMeasure prior] :
    TheoremFamily (BatchSetup X Y O Θ U n) where
  region := pacBayesRegion
  conclusion := fun s =>
    ∀ (T : Finset ℝ), T.Nonempty → ∀ δ : ℝ, 0 < δ →
      s.sampling (⋃ t ∈ T, catoniBadEvent s prior t (δ / T.card)) ≤ ENNReal.ofReal δ
  family := .generalization
  signature := pacBayesSig
  proved := fun s ⟨hprob, hS, hloss, hmeas⟩ T hT _ hδ =>
    @catoni_grid_uniform X Y O Θ U _ _ _ _ n s hprob hS hloss hmeas prior _ T hT _ hδ

/-- General-space simultaneous `∀ Q` Catoni PAC-Bayes `TheoremFamily` (`PACBayesUniform`). -/
def catoniPacBayesFamily [MeasurableSpace Θ] (prior : Measure Θ) [IsProbabilityMeasure prior] :
    TheoremFamily (BatchSetup X Y O Θ U n) where
  region := pacBayesRegion
  conclusion := fun s =>
    ∀ (t δ : ℝ), 0 < δ →
      PACBayesUniform s prior (catoniDivergence n t) (catoniSlack δ) (ENNReal.ofReal δ)
  family := .generalization
  signature := pacBayesSig
  proved := fun s ⟨hprob, hS, hloss, hmeas⟩ t _ hδ =>
    @catoni_pacBayes_uniform X Y O Θ U _ _ _ _ n s hprob hS hloss hmeas prior _ t _ hδ

/-- General-space Dirac Occam–Catoni `TheoremFamily`. -/
def occamCatoniFamily [MeasurableSpace Θ] [MeasurableSingletonClass Θ]
    (prior : Measure Θ) [IsProbabilityMeasure prior] :
    TheoremFamily (BatchSetup X Y O Θ U n) where
  region := pacBayesRegion
  conclusion := fun s =>
    ∀ (learner : (Fin n → X × Y) → Θ) (t δ : ℝ), 0 < δ →
      s.sampling {d | 0 < (prior {learner d}).toReal ∧
        t * (n : ℝ) * realEmpRisk s d (learner d) +
          Real.log (1 / (prior {learner d}).toReal) + Real.log (1 / δ) <
        (n : ℝ) * catoniLink t (realRisk s (learner d))} ≤ ENNReal.ofReal δ
  family := .generalization
  signature := pacBayesSig
  proved := fun s ⟨hprob, hS, hloss, hmeas⟩ learner t _ hδ =>
    @occam_catoni_uniform X Y O Θ U _ _ _ _ n _ s hprob hS hloss hmeas prior _ learner t _ hδ

/-- **Kernel-checked dominance `catoni_grid ⪰ catoni_pacBayes`** (general measurable space):
specializing the temperature grid to the singleton `T = {t}` yields `PACBayesUniform` directly. -/
theorem catoniGrid_dominates_catoniPacBayes [MeasurableSpace Θ]
    (prior : Measure Θ) [IsProbabilityMeasure prior] :
    Dominates (catoniGridFamily (X := X) (Y := Y) (O := O) (U := U) (n := n) prior).toClaimSpec
      (catoniPacBayesFamily (X := X) (Y := Y) (O := O) (U := U) (n := n) prior).toClaimSpec := by
  refine ⟨Set.Subset.rfl, fun s _ hgrid t δ hδ => ?_⟩
  have h1 := hgrid {t} (Finset.singleton_nonempty t) δ hδ
  simpa [catoniBadEvent, PACBayesUniform] using h1

/-- **Kernel-checked dominance `catoni_pacBayes ⪰ occam_catoni`** (general measurable space):
specializing `PACBayesUniform` to Dirac posteriors `Q = Measure.dirac (learner d)` derives the
Occam–Catoni bound directly from the simultaneous PAC-Bayes conclusion. -/
theorem catoniPacBayes_dominates_occamCatoni [MeasurableSpace Θ] [MeasurableSingletonClass Θ]
    (prior : Measure Θ) [IsProbabilityMeasure prior] :
    Dominates
      (catoniPacBayesFamily (X := X) (Y := Y) (O := O) (U := U) (n := n) prior).toClaimSpec
      (occamCatoniFamily (X := X) (Y := Y) (O := O) (U := U) (n := n) prior).toClaimSpec := by
  refine ⟨Set.Subset.rfl, fun s ⟨hprob, hS, hloss, hmeas⟩ hpb learner t δ hδ => ?_⟩
  have : IsProbabilityMeasure (dataLaw s) := hprob
  by_cases hδ1 : 1 ≤ δ
  · have hprobS : IsProbabilityMeasure s.sampling := by rw [hS]; infer_instance
    calc s.sampling _ ≤ 1 := prob_le_one
      _ ≤ ENNReal.ofReal δ := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hδ1
  · push Not at hδ1
    have hlogδ_nn : 0 ≤ Real.log (1 / δ) :=
      Real.log_nonneg ((one_le_div hδ).mpr hδ1.le)
    refine (measure_mono ?_).trans (hpb t δ hδ)
    rintro d ⟨hpos, hlt⟩
    refine ⟨Measure.dirac (learner d), inferInstance, ?_⟩
    have hprob_le : (prior {learner d}).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := prior))
    have hlogπ_nn : 0 ≤ Real.log (1 / (prior {learner d}).toReal) :=
      Real.log_nonneg ((one_le_div hpos).mpr hprob_le)
    have hmeas_fiber : ∀ θ, Measurable (pointLossReal s θ) := fun θ =>
      hmeas.comp (measurable_const.prodMk measurable_id)
    have hrange : ∀ θ z, pointLossReal s θ z ∈ Set.Icc (0 : ℝ) 1 :=
      pointLossReal_mem_Icc s hloss
    have hgr_eq : gibbsEnnRisk s (Measure.dirac (learner d)) =
        ENNReal.ofReal (realRisk s (learner d)) := by
      rw [gibbsEnnRisk_eq_ofReal_gibbsRealRisk s hloss hmeas (Measure.dirac (learner d)),
        gibbsRealRisk, integral_dirac]
    have hge_eq : gibbsEnnEmpRisk s d (Measure.dirac (learner d)) =
        ENNReal.ofReal (realEmpRisk s d (learner d)) := by
      rw [gibbsEnnEmpRisk_eq_ofReal_gibbsRealEmpRisk s hloss hmeas d (Measure.dirac (learner d)),
        gibbsRealEmpRisk, integral_dirac]
    have hgr_nn : 0 ≤ realRisk s (learner d) :=
      (risk_mem (D := dataLaw s) hrange hmeas_fiber (learner d)).1
    have hge_nn : 0 ≤ realEmpRisk s d (learner d) := by
      unfold realEmpRisk StatLean.StatisticalLearning.empRisk
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
        (Finset.sum_nonneg fun i _ => (hrange (learner d) (d i)).1)
    rw [catoniSlack, catoniDivergence, klDiv_dirac_eq prior (learner d) hpos,
      hgr_eq, hge_eq, ENNReal.toReal_ofReal hgr_nn, ENNReal.toReal_ofReal hge_nn,
      ← ENNReal.ofReal_add hlogπ_nn hlogδ_nn]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)

/-- **Kernel-checked transitive dominance `catoni_grid ⪰ occam_catoni`** (general space). -/
theorem catoniGrid_dominates_occamCatoni [MeasurableSpace Θ] [MeasurableSingletonClass Θ]
    (prior : Measure Θ) [IsProbabilityMeasure prior] :
    Dominates (catoniGridFamily (X := X) (Y := Y) (O := O) (U := U) (n := n) prior).toClaimSpec
      (occamCatoniFamily (X := X) (Y := Y) (O := O) (U := U) (n := n) prior).toClaimSpec :=
  (catoniGrid_dominates_catoniPacBayes prior).trans (catoniPacBayes_dominates_occamCatoni prior)

/-- Finite discrete-vector region on `BatchSetup`. -/
def finitePacBayesRegion [Fintype Θ] : BatchRegion X Y O Θ U n :=
  {s | IsProbabilityMeasure (dataLaw s) ∧
       Sampling.IID (dataLaw s) s.sampling ∧
       Objective.Bounded01 s.loss ∧
       (∀ θ, Measurable (pointLossReal s θ))}

/-- Finite discrete-vector Catoni temperature-grid `TheoremFamily`. -/
def catoniGridFiniteFamily [Fintype Θ] (π : Θ → ℝ) (hπ : ∀ θ, 0 < π θ) (hπ1 : ∑ θ, π θ = 1) :
    TheoremFamily (BatchSetup X Y O Θ U n) where
  region := finitePacBayesRegion
  conclusion := fun s =>
    ∀ (T : Finset ℝ), T.Nonempty → ∀ δ : ℝ, 0 < δ →
      s.sampling (⋃ t ∈ T, finiteBadEvent s π t (δ / T.card)) ≤ ENNReal.ofReal δ
  family := .generalization
  signature := pacBayesSig
  proved := fun s ⟨hprob, hS, hloss, hmeas⟩ T hT _ hδ =>
    @catoni_grid X Y O Θ U _ _ _ _ n s hprob hS hloss hmeas π hπ hπ1 T hT _ hδ

/-- Finite discrete-vector Catoni PAC-Bayes `TheoremFamily`. -/
def catoniPacBayesFiniteFamily [Fintype Θ] (π : Θ → ℝ) (hπ : ∀ θ, 0 < π θ) (hπ1 : ∑ θ, π θ = 1) :
    TheoremFamily (BatchSetup X Y O Θ U n) where
  region := finitePacBayesRegion
  conclusion := fun s =>
    ∀ (t δ : ℝ), 0 < δ → s.sampling (finiteBadEvent s π t δ) ≤ ENNReal.ofReal δ
  family := .generalization
  signature := pacBayesSig
  proved := fun s ⟨hprob, hS, hloss, hmeas⟩ t _ hδ =>
    @catoni_pacBayes X Y O Θ U _ _ _ _ n s hprob hS hloss hmeas π hπ hπ1 t _ hδ

/-- Finite discrete-vector Occam–Catoni `TheoremFamily`. -/
def occamCatoniFiniteFamily [Fintype Θ] [DecidableEq Θ] (π : Θ → ℝ) (hπ : ∀ θ, 0 < π θ)
    (hπ1 : ∑ θ, π θ = 1) :
    TheoremFamily (BatchSetup X Y O Θ U n) where
  region := finitePacBayesRegion
  conclusion := fun s =>
    ∀ (learner : (Fin n → X × Y) → Θ) (t δ : ℝ), 0 < δ →
      s.sampling {d | t * (n : ℝ) * realEmpRisk s d (learner d) +
        Real.log (1 / π (learner d)) + Real.log (1 / δ) <
        (n : ℝ) * catoniLink t (realRisk s (learner d))} ≤ ENNReal.ofReal δ
  family := .generalization
  signature := pacBayesSig
  proved := fun s ⟨hprob, hS, hloss, hmeas⟩ learner t _ hδ =>
    @occam_catoni X Y O Θ U _ _ _ _ n _ s hprob hS hloss hmeas π hπ hπ1 learner t _ hδ

/-- **Kernel-checked dominance `catoni_grid ⪰ catoni_pacBayes`** (finite discrete-vector form). -/
theorem catoniGridFinite_dominates_catoniPacBayesFinite [Fintype Θ]
    (π : Θ → ℝ) (hπ : ∀ θ, 0 < π θ) (hπ1 : ∑ θ, π θ = 1) :
    Dominates
      (catoniGridFiniteFamily (X := X) (Y := Y) (O := O) (U := U) (n := n) π hπ hπ1).toClaimSpec
      (catoniPacBayesFiniteFamily (X := X) (Y := Y) (O := O) (U := U) (n := n) π hπ hπ1).toClaimSpec := by
  refine ⟨Set.Subset.rfl, fun s _ hgrid t δ hδ => ?_⟩
  have h1 := hgrid {t} (Finset.singleton_nonempty t) δ hδ
  simpa using h1

/-- **Kernel-checked dominance `catoni_pacBayes ⪰ occam_catoni`** (finite discrete-vector form). -/
theorem catoniPacBayesFinite_dominates_occamCatoniFinite [Fintype Θ] [DecidableEq Θ]
    (π : Θ → ℝ) (hπ : ∀ θ, 0 < π θ) (hπ1 : ∑ θ, π θ = 1) :
    Dominates
      (catoniPacBayesFiniteFamily (X := X) (Y := Y) (O := O) (U := U) (n := n) π hπ hπ1).toClaimSpec
      (occamCatoniFiniteFamily (X := X) (Y := Y) (O := O) (U := U) (n := n) π hπ hπ1).toClaimSpec := by
  refine ⟨Set.Subset.rfl, fun s _ hpb learner t δ hδ => ?_⟩
  refine (measure_mono ?_).trans (hpb t δ hδ)
  intro d hd
  refine ⟨diracVec (learner d), diracVec_isDist _, ?_⟩
  rwa [expect_diracVec, expect_diracVec, kl_diracVec]

/-- **Kernel-checked transitive dominance `catoni_grid ⪰ occam_catoni`** (finite vector form). -/
theorem catoniGridFinite_dominates_occamCatoniFinite [Fintype Θ] [DecidableEq Θ]
    (π : Θ → ℝ) (hπ : ∀ θ, 0 < π θ) (hπ1 : ∑ θ, π θ = 1) :
    Dominates
      (catoniGridFiniteFamily (X := X) (Y := Y) (O := O) (U := U) (n := n) π hπ hπ1).toClaimSpec
      (occamCatoniFiniteFamily (X := X) (Y := Y) (O := O) (U := U) (n := n) π hπ hπ1).toClaimSpec :=
  (catoniGridFinite_dominates_catoniPacBayesFinite π hπ hπ1).trans
    (catoniPacBayesFinite_dominates_occamCatoniFinite π hπ hπ1)

/-- **General-to-finite dominance**: the general measurable-space `PACBayesUniform` family with
prior `ofDist π` dominates the finite discrete-vector Catoni PAC-Bayes family. -/
theorem catoniPacBayes_dominates_catoniPacBayesFinite [Fintype Θ] [MeasurableSpace Θ]
    [DiscreteMeasurableSpace Θ]
    (π : Θ → ℝ) (hπ : ∀ θ, 0 < π θ) (hπ1 : ∑ θ, π θ = 1) :
    Dominates
      (@catoniPacBayesFamily X Y O Θ U _ _ _ n _ (ofDist π)
        (ofDist_isProbabilityMeasure ⟨fun θ => (hπ θ).le, hπ1⟩)).toClaimSpec
      (catoniPacBayesFiniteFamily (X := X) (Y := Y) (O := O) (U := U) (n := n) π hπ hπ1).toClaimSpec := by
  have : IsProbabilityMeasure (ofDist π) := ofDist_isProbabilityMeasure ⟨fun θ => (hπ θ).le, hπ1⟩
  refine ⟨fun s ⟨hprob, hS, hloss, hmeas⟩ => ?_, fun s ⟨hprob, hS, hloss, hmeas⟩ hpb t δ hδ => ?_⟩
  · exact ⟨hprob, hS, hloss, measurable_from_prod_countable_right hmeas⟩
  · have : IsProbabilityMeasure (dataLaw s) := hprob
    by_cases hδ1 : 1 ≤ δ
    · have hprobS : IsProbabilityMeasure s.sampling := by rw [hS]; infer_instance
      calc s.sampling _ ≤ 1 := prob_le_one
        _ ≤ ENNReal.ofReal δ := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hδ1
    · push Not at hδ1
      have hlogδ_nn : 0 ≤ Real.log (1 / δ) :=
        Real.log_nonneg ((one_le_div hδ).mpr hδ1.le)
      have hrange : ∀ θ z, pointLossReal s θ z ∈ Set.Icc (0 : ℝ) 1 :=
        pointLossReal_mem_Icc s hloss
      refine (measure_mono ?_).trans (hpb t δ hδ)
      rintro d ⟨Q, hQ, hbad⟩
      have : IsProbabilityMeasure (ofDist Q) := ofDist_isProbabilityMeasure hQ
      refine ⟨ofDist Q, inferInstance, ?_⟩
      have hgr_eq := gibbsEnnRisk_ofDist s hloss hmeas hQ
      have hge_eq := gibbsEnnEmpRisk_ofDist s hloss hmeas d hQ
      have hkl_eq := klDiv_ofDist hQ hπ hπ1
      have hkl_nn : 0 ≤ kl Q π := by
        have hdv := expect_le_kl_add_log Q π (fun _ => 0) hQ hπ
        have hexp0 : expect Q (fun _ => (0 : ℝ)) = 0 := by simp [expect]
        have hsum1 : ∑ θ, π θ * Real.exp 0 = 1 := by simp [hπ1]
        rw [hexp0, hsum1, Real.log_one, add_zero] at hdv
        exact hdv
      have hgr_nn : 0 ≤ expect Q (realRisk s) :=
        Finset.sum_nonneg fun θ _ =>
          mul_nonneg (hQ.nonneg θ) (risk_mem (D := dataLaw s) hrange hmeas θ).1
      have hge_nn : 0 ≤ expect Q (realEmpRisk s d) :=
        Finset.sum_nonneg fun θ _ => by
          refine mul_nonneg (hQ.nonneg θ) ?_
          unfold realEmpRisk StatLean.StatisticalLearning.empRisk
          exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
            (Finset.sum_nonneg fun i _ => (hrange θ (d i)).1)
      rw [catoniSlack, catoniDivergence, hkl_eq, hgr_eq, hge_eq,
        ENNReal.toReal_ofReal hgr_nn, ENNReal.toReal_ofReal hge_nn,
        ← ENNReal.ofReal_add hkl_nn hlogδ_nn]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)

end TheoremFamiliesAndDominance

end OpenTheory.Theorems.Generalization.PACBayes
