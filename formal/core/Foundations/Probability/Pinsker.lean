import Foundations.Probability.TotalVariation
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Analysis.Calculus.MeanValue

/-! # Pinsker's inequality and the KL Le Cam two-point minimax lower bound

Reuses Mathlib's `InformationTheory.klDiv` directly (no redefinition of KL divergence) and proves:
* `three_mul_sq_div_le_klFun`: the sharp elementary Csiszár–Kullback–Kemperman lower bound
  `3 * (x - 1) ^ 2 / (2 * (x + 2)) ≤ klFun x` for all `x ≥ 0`;
* `two_mul_tvDist_sq_le_klDiv` & `pinsker_ineq`: **Pinsker's inequality**
  `2 * (tvDist μ ν).toReal ^ 2 ≤ (klDiv μ ν).toReal` and
  `ENNReal.ofReal (2 * (tvDist μ ν).toReal ^ 2) ≤ klDiv μ ν` for probability measures `μ, ν`;
* `tvDist_toReal_le_sqrt_half_klDiv`: `(tvDist μ ν).toReal ≤ Real.sqrt ((klDiv μ ν).toReal / 2)`;
* `leCam_testing_kl`, `leCam_two_point_kl`, and `leCam_two_point_kl_kernel`: **KL Le Cam
  two-point minimax lower bounds** combining `leCam_two_point_tv` with Pinsker's inequality.
-/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal

namespace OpenTheory.Probability

variable {α Ω Θ : Type*} [MeasurableSpace α] [MeasurableSpace Ω]

/-- Sharp elementary Csiszár–Kullback–Kemperman inequality:
`3 * (x - 1)^2 / (2 * (x + 2)) ≤ x * log x + 1 - x` for all `x ≥ 0`. -/
private lemma three_mul_sq_div_le_klFun {x : ℝ} (hx : 0 ≤ x) :
    3 * (x - 1) ^ 2 / (2 * (x + 2)) ≤ klFun x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [klFun_zero]
    norm_num
  let h : ℝ → ℝ := fun t => klFun t - 3 * (t - 1) ^ 2 / (2 * (t + 2))
  let φ : ℝ → ℝ := fun t => Real.log t - 3 * (t - 1) * (t + 5) / (2 * (t + 2) ^ 2)
  have hderiv_h : ∀ t : ℝ, 0 < t → HasDerivAt h (φ t) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    have hden : 2 * (t + 2) ≠ 0 := by positivity
    have hnum : HasDerivAt (fun u : ℝ => 3 * (u - 1) ^ 2) (6 * (t - 1)) t := by
      have h1 : HasDerivAt (fun u : ℝ => u - 1) 1 t := (hasDerivAt_id t).sub_const 1
      have h2 : HasDerivAt (fun u : ℝ => (u - 1) ^ 2) (2 * (t - 1) ^ 1 * 1) t := h1.pow 2
      convert h2.const_mul 3 using 1
      ring
    have hbot : HasDerivAt (fun u : ℝ => 2 * (u + 2)) 2 t := by
      have h1 : HasDerivAt (fun u : ℝ => u + 2) 1 t := (hasDerivAt_id t).add_const 2
      convert h1.const_mul 2 using 1
      ring
    have hfrac := hnum.div hbot hden
    convert (hasDerivAt_klFun ht0).sub hfrac using 1
    simp only [φ]
    field_simp
    ring
  have hderiv_φ : ∀ t : ℝ, 0 < t → HasDerivAt φ (1 / t - 27 / (t + 2) ^ 3) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    have hden : 2 * (t + 2) ^ 2 ≠ 0 := by positivity
    have hnum : HasDerivAt (fun u : ℝ => 3 * (u - 1) * (u + 5)) (6 * (t + 2)) t := by
      have h1 : HasDerivAt (fun u : ℝ => 3 * (u - 1)) 3 t := by
        simpa using ((hasDerivAt_id t).sub_const 1).const_mul 3
      have h2 : HasDerivAt (fun u : ℝ => u + 5) 1 t := (hasDerivAt_id t).add_const 5
      convert h1.mul h2 using 1
      ring
    have hbot : HasDerivAt (fun u : ℝ => 2 * (u + 2) ^ 2) (4 * (t + 2)) t := by
      have h1 : HasDerivAt (fun u : ℝ => u + 2) 1 t := (hasDerivAt_id t).add_const 2
      have h2 : HasDerivAt (fun u : ℝ => (u + 2) ^ 2) (2 * (t + 2) ^ 1 * 1) t := h1.pow 2
      convert h2.const_mul 2 using 1
      ring
    have hfrac := hnum.div hbot hden
    convert (Real.hasDerivAt_log ht0).sub hfrac using 1
    field_simp
    ring
  have hφ_mono : MonotoneOn φ (Set.Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi (0 : ℝ)) ?_ ?_ ?_
    · exact fun t ht => (hderiv_φ t ht).continuousAt.continuousWithinAt
    · rw [interior_Ioi]
      exact fun t ht => (hderiv_φ t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]
      intro t ht
      have ht_pos : 0 < t := ht
      have ht2_pos : 0 < t + 2 := by linarith
      rw [(hderiv_φ t ht_pos).deriv]
      have hne1 : t ≠ 0 := ne_of_gt ht_pos
      have hne2 : t + 2 ≠ 0 := ne_of_gt ht2_pos
      have heq : 1 / t - 27 / (t + 2) ^ 3 = (t - 1) ^ 2 * (t + 8) / (t * (t + 2) ^ 3) := by
        field_simp
        ring
      rw [heq]
      positivity
  have hφ1 : φ 1 = 0 := by simp [φ]
  have hh1 : h 1 = 0 := by simp [h, klFun_one]
  suffices h0 : 0 ≤ h x by
    simp only [h] at h0
    linarith
  rcases le_total x 1 with hx1 | h1x
  · have hanti : AntitoneOn h (Set.Icc x 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc x 1) ?_ ?_ ?_
      · intro t ht
        have ht_pos : 0 < t := lt_of_lt_of_le hx_pos ht.1
        exact (hderiv_h t ht_pos).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht_pos : 0 < t := lt_trans hx_pos ht.1
        exact (hderiv_h t ht_pos).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht_pos : 0 < t := lt_trans hx_pos ht.1
        rw [(hderiv_h t ht_pos).deriv]
        have hle := hφ_mono ht_pos (by norm_num : (0 : ℝ) < 1) (le_of_lt ht.2)
        linarith
    have hge := hanti (Set.left_mem_Icc.mpr hx1) (Set.right_mem_Icc.mpr hx1) hx1
    linarith
  · have hmono : MonotoneOn h (Set.Icc 1 x) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 1 x) ?_ ?_ ?_
      · intro t ht
        have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
        exact (hderiv_h t ht_pos).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht_pos : 0 < t := lt_trans (by norm_num) ht.1
        exact (hderiv_h t ht_pos).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht_pos : 0 < t := lt_trans (by norm_num) ht.1
        rw [(hderiv_h t ht_pos).deriv]
        have hle := hφ_mono (by norm_num : (0 : ℝ) < 1) ht_pos (le_of_lt ht.1)
        linarith
    have hge := hmono (Set.left_mem_Icc.mpr h1x) (Set.right_mem_Icc.mpr h1x) h1x
    linarith

/-- **Pinsker's inequality (`ℝ` form)**: for probability measures `μ, ν` with finite KL divergence,
`2 * (tvDist μ ν).toReal ^ 2 ≤ (InformationTheory.klDiv μ ν).toReal`. -/
theorem two_mul_tvDist_sq_le_klDiv (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hkl : InformationTheory.klDiv μ ν ≠ ⊤) :
    2 * (tvDist μ ν).toReal ^ 2 ≤ (InformationTheory.klDiv μ ν).toReal := by
  obtain ⟨hμν, h_int⟩ := InformationTheory.klDiv_ne_top_iff.mp hkl
  let f : α → ℝ := fun x => (μ.rnDeriv ν x).toReal
  let q : α → ℝ := fun x => (f x - 1) ^ 2 / (f x + 2)
  have hf_nn : ∀ x, 0 ≤ f x := fun _ => ENNReal.toReal_nonneg
  have hf_int : Integrable f ν := Measure.integrable_toReal_rnDeriv
  have hf_meas : Measurable f := (Measure.measurable_rnDeriv μ ν).ennreal_toReal
  have hkl_int : Integrable (fun x => klFun (f x)) ν :=
    (integrable_klFun_rnDeriv_iff hμν).mpr h_int
  have hq_le : ∀ x, q x ≤ (2 / 3 : ℝ) * klFun (f x) := by
    intro x
    have hckk := three_mul_sq_div_le_klFun (hf_nn x)
    have hden : 0 < f x + 2 := by linarith [hf_nn x]
    have hmul : (2 / 3 : ℝ) * (3 * (f x - 1) ^ 2 / (2 * (f x + 2))) = q x := by
      simp only [q]
      field_simp
    rw [← hmul]
    exact mul_le_mul_of_nonneg_left hckk (by norm_num)
  have hq_nn : ∀ x, 0 ≤ q x := fun x => by
    simp only [q]
    have hden : 0 ≤ f x + 2 := by linarith [hf_nn x]
    exact div_nonneg (sq_nonneg _) hden
  have hq_int : Integrable q ν := by
    refine Integrable.mono' (hkl_int.const_mul (2 / 3 : ℝ)) ?_ ?_
    · exact (((hf_meas.sub_const 1).pow_const 2).div (hf_meas.add_const 2)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hq_nn x)]
        exact hq_le x
  have hf2_int : Integrable (fun x => f x + 2) ν := hf_int.add (integrable_const (2 : ℝ))
  have habs_int : Integrable (fun x => |1 - f x|) ν := ((integrable_const (1 : ℝ)).sub hf_int).abs
  have hf2_val : ∫ x, (f x + 2) ∂ν = 3 := by
    rw [integral_add hf_int (integrable_const (2 : ℝ)), Measure.integral_toReal_rnDeriv hμν,
      integral_const, smul_eq_mul, Measure.real, Measure.real, measure_univ, measure_univ,
      ENNReal.toReal_one]
    norm_num
  have hA_eq : ∫ x, |1 - f x| ∂ν = 2 * (tvDist μ ν).toReal := by
    rw [two_mul_tvDist_toReal_eq_mathlib_tvDist μ ν,
      MeasureTheory.tvDist_eq_integral_abs_rnDeriv_of_ac hμν]
  have hK_eq : ∫ x, klFun (f x) ∂ν = (InformationTheory.klDiv μ ν).toReal :=
    (InformationTheory.toReal_klDiv_eq_integral_klFun hμν).symm
  set A : ℝ := ∫ x, |1 - f x| ∂ν
  set B : ℝ := ∫ x, q x ∂ν
  have hB_le : B ≤ (2 / 3 : ℝ) * (InformationTheory.klDiv μ ν).toReal := by
    rw [← hK_eq, ← integral_const_mul]
    exact integral_mono hq_int (hkl_int.const_mul (2 / 3 : ℝ)) hq_le
  have hB_nn : 0 ≤ B := integral_nonneg hq_nn
  have hquad : ∀ t : ℝ, 2 * t * A ≤ t ^ 2 * B + 3 := by
    intro t
    have hpt : ∀ x, 2 * t * |1 - f x| ≤ t ^ 2 * q x + (f x + 2) := by
      intro x
      have hden : 0 < f x + 2 := by linarith [hf_nn x]
      have hsq : 0 ≤ (t * |1 - f x| - (f x + 2)) ^ 2 := sq_nonneg _
      have habs_sq : |1 - f x| ^ 2 = (f x - 1) ^ 2 := by
        rw [sq_abs]
        ring
      have hmul : 2 * t * |1 - f x| * (f x + 2) ≤ t ^ 2 * (f x - 1) ^ 2 + (f x + 2) ^ 2 := by
        nlinarith [hsq, habs_sq]
      have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt hden)
      have h1 : 2 * t * |1 - f x| * (f x + 2) / (f x + 2) = 2 * t * |1 - f x| :=
        mul_div_cancel_right₀ _ (ne_of_gt hden)
      have h2 : (t ^ 2 * (f x - 1) ^ 2 + (f x + 2) ^ 2) / (f x + 2) =
          t ^ 2 * q x + (f x + 2) := by
        simp only [q]
        field_simp
      linarith
    have hint_l : Integrable (fun x => 2 * t * |1 - f x|) ν := habs_int.const_mul (2 * t)
    have hint_r : Integrable (fun x => t ^ 2 * q x + (f x + 2)) ν :=
      (hq_int.const_mul (t ^ 2)).add hf2_int
    have hmono := integral_mono hint_l hint_r hpt
    rw [integral_const_mul, integral_add (hq_int.const_mul (t ^ 2)) hf2_int, integral_const_mul,
      hf2_val] at hmono
    exact hmono
  have hAsq : A ^ 2 ≤ 3 * B := by
    rcases eq_or_lt_of_le hB_nn with hB0 | hBpos
    · have hA0 : A = 0 := by
        by_contra hAne
        have hAnn : 0 ≤ A := integral_nonneg fun _ => abs_nonneg _
        have hApos : 0 < A := lt_of_le_of_ne hAnn (Ne.symm hAne)
        have hcontra := hquad (2 / A)
        rw [← hB0, mul_zero, zero_add] at hcontra
        have hval : 2 * (2 / A) * A = 4 := by field_simp; ring
        linarith
      rw [hA0, ← hB0]
      norm_num
    · have hspec := hquad (A / B)
      have h1 : 2 * (A / B) * A = 2 * (A ^ 2 / B) := by ring
      have h2 : (A / B) ^ 2 * B = A ^ 2 / B := by field_simp
      have h3 : A ^ 2 / B ≤ 3 := by linarith
      exact (div_le_iff₀ hBpos).mp h3
  have hfinal : A ^ 2 ≤ 2 * (InformationTheory.klDiv μ ν).toReal := by linarith
  rw [hA_eq] at hfinal
  nlinarith

/-- **Pinsker's inequality (`ℝ≥0∞` form)**: unconditional bound for any probability measures
`μ, ν`, holding even when `klDiv μ ν = ⊤`. -/
theorem pinsker_ineq (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ENNReal.ofReal (2 * (tvDist μ ν).toReal ^ 2) ≤ InformationTheory.klDiv μ ν := by
  by_cases hkl : InformationTheory.klDiv μ ν = ⊤
  · rw [hkl]
    exact le_top
  · rw [← ENNReal.ofReal_toReal hkl]
    exact ENNReal.ofReal_le_ofReal (two_mul_tvDist_sq_le_klDiv μ ν hkl)

/-- **Square-root Pinsker inequality**: `(tvDist μ ν).toReal ≤ √((klDiv μ ν).toReal / 2)`. -/
theorem tvDist_toReal_le_sqrt_half_klDiv (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hkl : InformationTheory.klDiv μ ν ≠ ⊤) :
    (tvDist μ ν).toReal ≤ Real.sqrt ((InformationTheory.klDiv μ ν).toReal / 2) := by
  have h := two_mul_tvDist_sq_le_klDiv μ ν hkl
  have hsq : (tvDist μ ν).toReal ^ 2 ≤ (InformationTheory.klDiv μ ν).toReal / 2 := by linarith
  calc (tvDist μ ν).toReal
      = Real.sqrt ((tvDist μ ν).toReal ^ 2) := (Real.sqrt_sq ENNReal.toReal_nonneg).symm
    _ ≤ Real.sqrt ((InformationTheory.klDiv μ ν).toReal / 2) := Real.sqrt_le_sqrt hsq

/-- **`ℝ≥0∞` square-root Pinsker bound**: `tvDist μ ν ≤ ENNReal.ofReal √((klDiv μ ν).toReal / 2)`. -/
theorem tvDist_le_ofReal_sqrt_half_klDiv (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hkl : InformationTheory.klDiv μ ν ≠ ⊤) :
    tvDist μ ν ≤ ENNReal.ofReal (Real.sqrt ((InformationTheory.klDiv μ ν).toReal / 2)) := by
  rw [← ENNReal.ofReal_toReal (tvDist_ne_top μ ν)]
  exact ENNReal.ofReal_le_ofReal (tvDist_toReal_le_sqrt_half_klDiv μ ν hkl)

/-! ## KL Le Cam two-point minimax lower bounds -/

/-- **KL Le Cam binary testing lower bound**: for any measurable test event `E`,
`1 - √((klDiv μ ν).toReal / 2) ≤ μ.real E + ν.real Eᶜ`. -/
theorem leCam_testing_kl (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hkl : InformationTheory.klDiv μ ν ≠ ⊤)
    {E : Set α} (hE : MeasurableSet E) :
    1 - Real.sqrt ((InformationTheory.klDiv μ ν).toReal / 2) ≤ μ.real E + ν.real Eᶜ := by
  linarith [leCam_testing_tv_real μ ν hE, tvDist_toReal_le_sqrt_half_klDiv μ ν hkl]

/-- **KL Le Cam two-point minimax lower bound** for any measurable estimator `h : Ω → Θ`,
combining `leCam_two_point_tv` with Pinsker's inequality. -/
theorem leCam_two_point_kl (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hkl : InformationTheory.klDiv μ ν ≠ ⊤)
    {L₁ L₂ : Θ → ℝ} {h : Ω → Θ}
    (hmeas₁ : Measurable (fun ω => L₁ (h ω)))
    (hmeas₂ : Measurable (fun ω => L₂ (h ω)))
    {Δ : ℝ} (hsep : ∀ θ, Δ ≤ L₁ θ + L₂ θ) :
    ENNReal.ofReal (Δ / 2) *
        (1 - ENNReal.ofReal (Real.sqrt ((InformationTheory.klDiv μ ν).toReal / 2))) ≤
      max (∫⁻ ω, ENNReal.ofReal (L₁ (h ω)) ∂μ) (∫⁻ ω, ENNReal.ofReal (L₂ (h ω)) ∂ν) := by
  have hle : 1 - ENNReal.ofReal (Real.sqrt ((InformationTheory.klDiv μ ν).toReal / 2)) ≤
      1 - tvDist μ ν :=
    tsub_le_tsub_left (tvDist_le_ofReal_sqrt_half_klDiv μ ν hkl) 1
  calc ENNReal.ofReal (Δ / 2) *
          (1 - ENNReal.ofReal (Real.sqrt ((InformationTheory.klDiv μ ν).toReal / 2)))
      ≤ ENNReal.ofReal (Δ / 2) * (1 - tvDist μ ν) := by gcongr
    _ ≤ max (∫⁻ ω, ENNReal.ofReal (L₁ (h ω)) ∂μ) (∫⁻ ω, ENNReal.ofReal (L₂ (h ω)) ∂ν) :=
        leCam_two_point_tv μ ν hmeas₁ hmeas₂ hsep

/-- **KL Le Cam two-point minimax lower bound for randomized algorithms (Markov kernels)**:
combines `leCam_two_point_tv_kernel` with Pinsker's inequality. -/
theorem leCam_two_point_kl_kernel [MeasurableSpace Θ] (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hkl : InformationTheory.klDiv μ ν ≠ ⊤)
    (A : Kernel Ω Θ) [IsMarkovKernel A]
    {L₁ L₂ : Θ → ℝ} (hmeas₁ : Measurable L₁) (hmeas₂ : Measurable L₂)
    {Δ : ℝ} (hsep : ∀ θ, Δ ≤ L₁ θ + L₂ θ) :
    ENNReal.ofReal (Δ / 2) *
        (1 - ENNReal.ofReal (Real.sqrt ((InformationTheory.klDiv μ ν).toReal / 2))) ≤
      max (∫⁻ θ, ENNReal.ofReal (L₁ θ) ∂(A ∘ₘ μ)) (∫⁻ θ, ENNReal.ofReal (L₂ θ) ∂(A ∘ₘ ν)) := by
  have hle : 1 - ENNReal.ofReal (Real.sqrt ((InformationTheory.klDiv μ ν).toReal / 2)) ≤
      1 - tvDist μ ν :=
    tsub_le_tsub_left (tvDist_le_ofReal_sqrt_half_klDiv μ ν hkl) 1
  calc ENNReal.ofReal (Δ / 2) *
          (1 - ENNReal.ofReal (Real.sqrt ((InformationTheory.klDiv μ ν).toReal / 2)))
      ≤ ENNReal.ofReal (Δ / 2) * (1 - tvDist μ ν) := by gcongr
    _ ≤ max (∫⁻ θ, ENNReal.ofReal (L₁ θ) ∂(A ∘ₘ μ)) (∫⁻ θ, ENNReal.ofReal (L₂ θ) ∂(A ∘ₘ ν)) :=
        leCam_two_point_tv_kernel μ ν A hmeas₁ hmeas₂ hsep

end OpenTheory.Probability

/-! ## Drop-one necessity countermodels for Pinsker's inequality -/

namespace OpenTheory.Foundations.Probability

open OpenTheory.Probability
open scoped NNReal

/-- **Drop `IsProbabilityMeasure` from both arguments of `pinsker_ineq`:** taking `μ = 0` and
`ν = 2 • dirac true` on `Bool` gives `tvDist μ ν = 2` (`2 * tvDist² = 8`) while
`klDiv 0 ν = ν Set.univ = 2 < 8`, strictly refuting Pinsker's inequality. -/
theorem cm_pinsker_drop_prob :
    ∃ (μ ν : Measure Bool),
      ¬ IsProbabilityMeasure μ ∧ ¬ IsProbabilityMeasure ν ∧
      ¬ (ENNReal.ofReal (2 * (Probability.tvDist μ ν).toReal ^ 2) ≤
          InformationTheory.klDiv μ ν) := by
  let μ : Measure Bool := 0
  let ν : Measure Bool := (2 : ℝ≥0∞) • Measure.dirac true
  have hμ_not : ¬ IsProbabilityMeasure μ := by
    intro h; have h1 := h.measure_univ; simp [μ] at h1
  have hν_not : ¬ IsProbabilityMeasure ν := by
    intro h; have h1 := h.measure_univ
    simp [ν] at h1
  have hν_univ : ν Set.univ = 2 := by simp [ν]
  have hν_fin : IsFiniteMeasure ν := by
    constructor; rw [hν_univ]; exact ENNReal.ofNat_lt_top
  have htv_ge : (2 : ℝ≥0∞) ≤ Probability.tvDist μ ν := by
    have h := abs_measure_real_sub_le_tvDist μ ν MeasurableSet.univ
    rw [hν_univ] at h
    simpa [μ] using h
  have htv_le : Probability.tvDist μ ν ≤ 2 := by
    have : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
    have h := tvDist_le_max_univ μ ν
    rw [hν_univ] at h
    simpa [μ] using h
  have htv_eq : Probability.tvDist μ ν = 2 := le_antisymm htv_le htv_ge
  have hkl : InformationTheory.klDiv μ ν = 2 := by
    rw [show μ = 0 from rfl, InformationTheory.klDiv_zero_left, hν_univ]
  refine ⟨μ, ν, hμ_not, hν_not, ?_⟩
  rw [htv_eq, hkl]
  norm_num

/-- **Drop ONLY `IsProbabilityMeasure μ` from `pinsker_ineq` (keeping `IsProbabilityMeasure ν`):**
taking `μ = 0` and `ν = dirac true` on `Bool` keeps `IsProbabilityMeasure ν` while giving
`tvDist μ ν = 1` (`2 * tvDist² = 2`) and `klDiv 0 ν = ν Set.univ = 1 < 2`. -/
theorem cm_pinsker_drop_prob_left :
    ∃ (μ ν : Measure Bool),
      ¬ IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      ¬ (ENNReal.ofReal (2 * (Probability.tvDist μ ν).toReal ^ 2) ≤
          InformationTheory.klDiv μ ν) := by
  let μ : Measure Bool := 0
  let ν : Measure Bool := Measure.dirac true
  have hμ_not : ¬ IsProbabilityMeasure μ := by
    intro h; have h1 := h.measure_univ; simp [μ] at h1
  have hν_prob : IsProbabilityMeasure ν := inferInstance
  have htv_ge : (1 : ℝ≥0∞) ≤ Probability.tvDist μ ν := by
    have h := abs_measure_real_sub_le_tvDist μ ν MeasurableSet.univ
    simpa [μ, ν] using h
  have htv_le : Probability.tvDist μ ν ≤ 1 := by
    have : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
    have h := tvDist_le_max_univ μ ν
    simpa [μ, ν] using h
  have htv_eq : Probability.tvDist μ ν = 1 := le_antisymm htv_le htv_ge
  have hkl : InformationTheory.klDiv μ ν = 1 := by
    rw [show μ = 0 from rfl, InformationTheory.klDiv_zero_left]
    simp [ν]
  refine ⟨μ, ν, hμ_not, hν_prob, ?_⟩
  rw [htv_eq, hkl]
  norm_num

/-- **Drop ONLY `IsProbabilityMeasure ν` from `pinsker_ineq` (keeping `IsProbabilityMeasure μ`):**
taking `μ = dirac true` and `ν = (2 : ℝ≥0) • dirac true` on `Bool` keeps `IsProbabilityMeasure μ`
while giving `tvDist μ ν ≥ 1` (`2 * tvDist² ≥ 2`) and `(klDiv μ ν).toReal = 1 - log 2 < 2`. -/
theorem cm_pinsker_drop_prob_right :
    ∃ (μ ν : Measure Bool),
      IsProbabilityMeasure μ ∧ ¬ IsProbabilityMeasure ν ∧
      ¬ (ENNReal.ofReal (2 * (Probability.tvDist μ ν).toReal ^ 2) ≤
          InformationTheory.klDiv μ ν) := by
  let μ : Measure Bool := Measure.dirac true
  let ν : Measure Bool := (2 : ℝ≥0) • μ
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  have hν_univ : ν Set.univ = 2 := by
    simp [ν, μ]
  have hν_not : ¬ IsProbabilityMeasure ν := by
    intro h; have h1 := h.measure_univ; rw [hν_univ] at h1; norm_num at h1
  have hν_fin : IsFiniteMeasure ν := by
    constructor; rw [hν_univ]; exact ENNReal.ofNat_lt_top
  have htv_ge : (1 : ℝ≥0∞) ≤ Probability.tvDist μ ν := by
    have h := abs_measure_real_sub_le_tvDist μ ν MeasurableSet.univ
    have hμu : μ Set.univ = 1 := by simp [μ]
    rw [hμu, hν_univ] at h
    norm_num at h
    exact h
  have htv_ne_top : Probability.tvDist μ ν ≠ ⊤ := by
    have h := tvDist_le_max_univ μ ν
    have hmax : max (μ Set.univ) (ν Set.univ) ≠ ⊤ := by
      rw [show μ Set.univ = 1 by simp [μ], hν_univ]
      norm_num
    exact ne_top_of_le_ne_top hmax h
  have htv_real_ge : (1 : ℝ) ≤ (Probability.tvDist μ ν).toReal := by
    have h := ENNReal.toReal_mono htv_ne_top htv_ge
    simpa using h
  have hμν : μ ≪ ν := by
    intro s hs
    have h2ne : ((2 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by norm_num
    change ((2 : ℝ≥0) : ℝ≥0∞) * μ s = 0 at hs
    exact (mul_eq_zero.mp hs).resolve_left h2ne
  have hkl_ne_top : InformationTheory.klDiv μ ν ≠ ⊤ :=
    InformationTheory.klDiv_ne_top hμν (Integrable.of_finite)
  have hkl_toReal : (InformationTheory.klDiv μ ν).toReal = 1 - Real.log 2 := by
    have h := InformationTheory.toReal_klDiv_smul_right
      (μ := μ) (ν := μ) Measure.AbsolutelyContinuous.rfl Integrable.of_finite
      (c := (2 : ℝ≥0)) (by norm_num)
    simp only [InformationTheory.klDiv_self, ENNReal.toReal_zero, zero_add, NNReal.coe_ofNat] at h
    have hμr : μ.real Set.univ = 1 := by simp [Measure.real, μ]
    rw [hμr] at h
    linarith
  refine ⟨μ, ν, hμ_prob, hν_not, ?_⟩
  intro hle
  have hle_real := ENNReal.toReal_mono hkl_ne_top hle
  rw [ENNReal.toReal_ofReal (by positivity), hkl_toReal] at hle_real
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  nlinarith

end OpenTheory.Foundations.Probability
