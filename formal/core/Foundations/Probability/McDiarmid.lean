import StatLean.StatisticalLearning.Core.SampleLaw
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Finite-space McDiarmid bounded-differences concentration

Pure Layer 1 concentration inequalities for replace-one bounded-difference functions
`f : (Fin n → Z) → ℝ` under IID product laws `StatLean.StatisticalLearning.sampleLaw ρ n` on
finite measurable spaces `(Z, ρ)`:

* `finite_mcdiarmid_hasSubgaussianMGF`: proves `HasSubgaussianMGF` for the centered observable
  `S ↦ f S - E[f]` with exact sharp variance proxy `n * (β² / 4)` by Doob-martingale induction
  over coordinates and Hoeffding's lemma (`hasSubgaussianMGF_of_mem_Icc`);
* `finite_mcdiarmid_upper_tail`: `P(f S ≥ E[f] + η) ≤ exp (-2 * η² / (n * β²))`;
* `finite_mcdiarmid_lower_tail`: `P(f S ≤ E[f] - η) ≤ exp (-2 * η² / (n * β²))`;
* `finite_mcdiarmid_two_sided_tail`: `P(|f S - E[f]| ≥ η) ≤ 2 * exp (-2 * η² / (n * β²))`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Finset StatLean.StatisticalLearning
open scoped Classical ENNReal NNReal

namespace OpenTheory.Foundations.Probability.McDiarmid

private lemma integrable_of_fintype_local {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ) :
    Integrable f μ := by
  refine Integrable.of_bound (measurable_of_countable f).aestronglyMeasurable
    (∑ x : α, |f x|) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun y _ => abs_nonneg (f y)) (Finset.mem_univ x)

private lemma measurableSingletonClass_fin_local {n : ℕ} {Z : Type*}
    [MeasurableSpace Z] [MeasurableSingletonClass Z] :
    MeasurableSingletonClass (Fin n → Z) := by
  refine ⟨fun S => ?_⟩
  have heq : ({S} : Set (Fin n → Z)) = Set.univ.pi (fun i => {S i}) := by
    ext T
    simp [Set.mem_pi, funext_iff]
  rw [heq]
  exact MeasurableSet.univ_pi fun i => measurableSet_singleton (S i)

private lemma integral_eq_sum_toReal_local {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ) :
    ∫ x, f x ∂μ = ∑ x : α, (μ {x}).toReal * f x := by
  rw [integral_fintype (integrable_of_fintype_local μ f)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Measure.real, smul_eq_mul]

private lemma sum_singleton_toReal_eq_one_local {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] :
    ∑ x : α, (μ {x}).toReal = 1 := by
  have h1 : (∫ _ : α, (1 : ℝ) ∂μ) = 1 := by
    rw [integral_const, smul_eq_mul, mul_one, Measure.real, measure_univ, ENNReal.toReal_one]
  rw [integral_eq_sum_toReal_local] at h1
  simpa using h1

private lemma sampleLaw_singleton_toReal_local {n : ℕ} {Z : Type*}
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (ρ : Measure Z) [IsProbabilityMeasure ρ] (S : Fin n → Z) :
    (sampleLaw ρ n {S}).toReal = ∏ i : Fin n, (ρ {S i}).toReal := by
  have heq : ({S} : Set (Fin n → Z)) = Set.univ.pi (fun i => {S i}) := by
    ext T
    simp [Set.mem_pi, funext_iff]
  unfold sampleLaw
  rw [heq, Measure.pi_pi, ENNReal.toReal_prod]

private lemma integral_sampleLaw_eq_sum_local {n : ℕ} {Z : Type*} [Fintype Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] (ρ : Measure Z) [IsProbabilityMeasure ρ]
    (g : (Fin n → Z) → ℝ) :
    ∫ S, g S ∂(sampleLaw ρ n) = ∑ S : Fin n → Z, (∏ i : Fin n, (ρ {S i}).toReal) * g S := by
  have : MeasurableSingletonClass (Fin n → Z) := measurableSingletonClass_fin_local
  rw [integral_eq_sum_toReal_local]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [sampleLaw_singleton_toReal_local]

private lemma integral_sampleLaw_succ_eq {n : ℕ} {Z : Type*} [Fintype Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] (ρ : Measure Z) [IsProbabilityMeasure ρ]
    (h : (Fin (n + 1) → Z) → ℝ) :
    ∫ S, h S ∂(sampleLaw ρ (n + 1)) =
      ∫ S_rest, (∫ z, h (Fin.cons z S_rest) ∂ρ) ∂(sampleLaw ρ n) := by
  let e : (Z × (Fin n → Z)) ≃ (Fin (n + 1) → Z) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun S => (S 0, Fin.tail S)
      left_inv := fun p => by
        rcases p with ⟨z, S_rest⟩
        ext
        · simp
        · simp [Fin.tail_cons]
      right_inv := fun S => Fin.cons_self_tail S }
  rw [integral_sampleLaw_eq_sum_local, integral_sampleLaw_eq_sum_local]
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun S_rest _ => ?_
  rw [integral_eq_sum_toReal_local, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [e, Equiv.coe_fn_mk]
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

private lemma fin_cons_update_succ {n : ℕ} {Z : Type*} (z : Z) (S_rest : Fin n → Z)
    (j : Fin n) (z' : Z) :
    (Fin.cons z (Function.update S_rest j z') : Fin (n + 1) → Z) =
      Function.update (Fin.cons z S_rest : Fin (n + 1) → Z) j.succ z' := by
  funext k
  refine Fin.cases ?_ ?_ k
  · simp [Function.update_of_ne (Fin.succ_ne_zero j).symm]
  · intro i
    by_cases hij : i = j
    · subst hij
      simp
    · have hne : i.succ ≠ j.succ := fun h => hij (Fin.succ_inj.mp h)
      simp [Function.update_of_ne hij, Function.update_of_ne hne]

private lemma fin_cons_update_zero {n : ℕ} {Z : Type*} (z z' : Z) (S_rest : Fin n → Z) :
    (Fin.cons z' S_rest : Fin (n + 1) → Z) =
      Function.update (Fin.cons z S_rest : Fin (n + 1) → Z) 0 z' := by
  funext k
  refine Fin.cases ?_ ?_ k
  · simp
  · intro i
    simp

/-- **Finite-Space McDiarmid Sub-Gaussian MGF:** any function `f : (Fin n → Z) → ℝ` on a finite
probability space `(Z, ρ)` with replace-one bounded difference at most `β ≥ 0` has centered
sub-Gaussian MGF with sharp variance proxy `n * (β² / 4)` under `sampleLaw ρ n`. -/
theorem finite_mcdiarmid_hasSubgaussianMGF
    {Z : Type*} [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (ρ : Measure Z) [IsProbabilityMeasure ρ] {β : ℝ} (hβ : 0 ≤ β) :
    ∀ (n : ℕ) (f : (Fin n → Z) → ℝ),
      (∀ (S : Fin n → Z) (i : Fin n) (z' : Z), |f S - f (Function.update S i z')| ≤ β) →
      HasSubgaussianMGF (fun S => f S - ∫ S', f S' ∂(sampleLaw ρ n))
        ⟨(n : ℝ) * (β ^ 2 / 4), mul_nonneg (Nat.cast_nonneg n) (by positivity)⟩
        (sampleLaw ρ n) := by
  intro n
  induction n with
  | zero =>
    intro f _
    have : MeasurableSingletonClass (Fin 0 → Z) := measurableSingletonClass_fin_local
    refine ⟨fun t => integrable_of_fintype_local _ _, fun t => ?_⟩
    unfold mgf
    have hconst : ∀ S : Fin 0 → Z, f S = f Fin.elim0 := fun S => by
      congr 1; funext i; exact i.elim0
    have hmean : ∫ S', f S' ∂(sampleLaw ρ 0) = f Fin.elim0 := by
      simp_rw [hconst]
      rw [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
    have hzero : ∀ S : Fin 0 → Z, Real.exp (t * (f S - ∫ S', f S' ∂(sampleLaw ρ 0))) = 1 := by
      intro S
      rw [hconst S, hmean, sub_self, mul_zero, Real.exp_zero]
    simp_rw [hzero]
    rw [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
    change (1 : ℝ) ≤ Real.exp (((0 : ℕ) : ℝ) * (β ^ 2 / 4) * t ^ 2 / 2)
    simp
  | succ n ih =>
    intro f hdiff
    have : MeasurableSingletonClass (Fin (n + 1) → Z) := measurableSingletonClass_fin_local
    have : MeasurableSingletonClass (Fin n → Z) := measurableSingletonClass_fin_local
    obtain ⟨z₀, _⟩ :=
      MeasureTheory.nonempty_of_measure_ne_zero (μ := ρ) (s := Set.univ)
        (by rw [measure_univ]; exact one_ne_zero)
    have hZ_nonempty : (Finset.univ : Finset Z).Nonempty := ⟨z₀, Finset.mem_univ z₀⟩
    let g : (Fin n → Z) → ℝ := fun S_rest => ∫ z, f (Fin.cons z S_rest) ∂ρ
    have hg_diff : ∀ (S_rest : Fin n → Z) (j : Fin n) (z' : Z),
        |g S_rest - g (Function.update S_rest j z')| ≤ β := by
      intro S_rest j z'
      dsimp only [g]
      rw [integral_eq_sum_toReal_local, integral_eq_sum_toReal_local, ← Finset.sum_sub_distrib]
      have hre :
          ∑ z : Z, ((ρ {z}).toReal * f (Fin.cons z S_rest) -
              (ρ {z}).toReal * f (Fin.cons z (Function.update S_rest j z'))) =
            ∑ z : Z, (ρ {z}).toReal *
              (f (Fin.cons z S_rest) - f (Function.update (Fin.cons z S_rest) j.succ z')) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [fin_cons_update_succ]
        ring
      rw [hre]
      calc |∑ z : Z, (ρ {z}).toReal *
              (f (Fin.cons z S_rest) - f (Function.update (Fin.cons z S_rest) j.succ z'))|
          ≤ ∑ z : Z, |(ρ {z}).toReal *
              (f (Fin.cons z S_rest) - f (Function.update (Fin.cons z S_rest) j.succ z'))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ z : Z, (ρ {z}).toReal * β := by
            refine Finset.sum_le_sum fun z _ => ?_
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
            exact mul_le_mul_of_nonneg_left (hdiff (Fin.cons z S_rest) j.succ z')
              ENNReal.toReal_nonneg
        _ = β := by
            rw [← Finset.sum_mul, sum_singleton_toReal_eq_one_local ρ, one_mul]
    have hg_sub := ih g hg_diff
    have hmean_eq : ∫ S', f S' ∂(sampleLaw ρ (n + 1)) = ∫ S_rest, g S_rest ∂(sampleLaw ρ n) :=
      integral_sampleLaw_succ_eq ρ f
    refine ⟨fun t => integrable_of_fintype_local _ _, fun t => ?_⟩
    unfold mgf
    rw [integral_sampleLaw_succ_eq ρ]
    have hstep : ∀ S_rest : Fin n → Z,
        ∫ z, Real.exp (t * (f (Fin.cons z S_rest) - g S_rest)) ∂ρ ≤
          Real.exp ((β ^ 2 / 4) * t ^ 2 / 2) := by
      intro S_rest
      let a : ℝ := Finset.univ.inf' hZ_nonempty (fun z => f (Fin.cons z S_rest))
      obtain ⟨z_min, _, hz_min⟩ := Finset.exists_mem_eq_inf' hZ_nonempty (fun z => f (Fin.cons z S_rest))
      have hmem : ∀ z : Z, f (Fin.cons z S_rest) ∈ Set.Icc a (a + β) := by
        intro z
        constructor
        · exact Finset.inf'_le (fun z' => f (Fin.cons z' S_rest)) (Finset.mem_univ z)
        · have hle : f (Fin.cons z S_rest) - f (Fin.cons z_min S_rest) ≤ β := by
            rw [fin_cons_update_zero z z_min S_rest]
            exact (le_abs_self _).trans (hdiff (Fin.cons z S_rest) 0 z_min)
          linarith [hz_min]
      have hsub_z := hasSubgaussianMGF_of_mem_Icc (μ := ρ) (a := a) (b := a + β)
        (X := fun z => f (Fin.cons z S_rest))
        (measurable_of_countable _).aemeasurable
        (Filter.Eventually.of_forall hmem)
      have hmgf_z := hsub_z.mgf_le t
      have hprox : (((‖(a + β) - a‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = β ^ 2 / 4 := by
        have hsub_eq : (a + β) - a = β := by ring
        rw [hsub_eq]
        push_cast
        rw [Real.norm_eq_abs, abs_of_nonneg hβ]
        ring
      rw [hprox] at hmgf_z
      exact hmgf_z
    have hfactor : ∀ S_rest : Fin n → Z,
        ∫ z, Real.exp (t * (f (Fin.cons z S_rest) - ∫ S', f S' ∂(sampleLaw ρ (n + 1)))) ∂ρ ≤
          Real.exp (t * (g S_rest - ∫ S', g S' ∂(sampleLaw ρ n))) *
            Real.exp ((β ^ 2 / 4) * t ^ 2 / 2) := by
      intro S_rest
      have hsplit : ∀ z : Z,
          Real.exp (t * (f (Fin.cons z S_rest) - ∫ S', f S' ∂(sampleLaw ρ (n + 1)))) =
            Real.exp (t * (g S_rest - ∫ S', g S' ∂(sampleLaw ρ n))) *
              Real.exp (t * (f (Fin.cons z S_rest) - g S_rest)) := by
        intro z
        rw [hmean_eq, ← Real.exp_add]
        congr 1
        ring
      simp_rw [hsplit]
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hstep S_rest) (Real.exp_pos _).le
    calc ∫ S_rest,
            (∫ z, Real.exp (t * (f (Fin.cons z S_rest) - ∫ S', f S' ∂(sampleLaw ρ (n + 1)))) ∂ρ)
            ∂(sampleLaw ρ n)
        ≤ ∫ S_rest,
            (Real.exp (t * (g S_rest - ∫ S', g S' ∂(sampleLaw ρ n))) *
              Real.exp ((β ^ 2 / 4) * t ^ 2 / 2))
            ∂(sampleLaw ρ n) :=
          integral_mono (integrable_of_fintype_local _ _) (integrable_of_fintype_local _ _) hfactor
      _ = (∫ S_rest, Real.exp (t * (g S_rest - ∫ S', g S' ∂(sampleLaw ρ n))) ∂(sampleLaw ρ n)) *
            Real.exp ((β ^ 2 / 4) * t ^ 2 / 2) :=
          integral_mul_const _ _
      _ ≤ Real.exp (((n : ℝ) * (β ^ 2 / 4)) * t ^ 2 / 2) *
            Real.exp ((β ^ 2 / 4) * t ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right (hg_sub.mgf_le t) (Real.exp_pos _).le
      _ = Real.exp ((((n + 1 : ℕ) : ℝ) * (β ^ 2 / 4)) * t ^ 2 / 2) := by
          rw [← Real.exp_add]
          congr 1
          push_cast
          ring

/-- **Finite-Space McDiarmid Upper Tail:** for `n ≥ 1`, `β > 0`, and `η ≥ 0`, any function with
replace-one bounded difference at most `β` exceeds its mean by at least `η` with probability at
most `exp (-2 * η² / (n * β²))`. -/
theorem finite_mcdiarmid_upper_tail
    {Z : Type*} [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (ρ : Measure Z) [IsProbabilityMeasure ρ] {n : ℕ} (hn : 1 ≤ n)
    (f : (Fin n → Z) → ℝ) {β η : ℝ} (hβ : 0 < β) (hη : 0 ≤ η)
    (hdiff : ∀ (S : Fin n → Z) (i : Fin n) (z' : Z), |f S - f (Function.update S i z')| ≤ β) :
    sampleLaw ρ n {S | (∫ S', f S' ∂(sampleLaw ρ n)) + η ≤ f S} ≤
      ENNReal.ofReal (Real.exp (-2 * η ^ 2 / ((n : ℝ) * β ^ 2))) := by
  have hsub := finite_mcdiarmid_hasSubgaussianMGF ρ hβ.le n f hdiff
  have htail := hsub.measure_ge_le hη
  have hset : {S : Fin n → Z | (∫ S', f S' ∂(sampleLaw ρ n)) + η ≤ f S} =
      {S : Fin n → Z | η ≤ f S - ∫ S', f S' ∂(sampleLaw ρ n)} := by
    ext S
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  have hexp : -η ^ 2 / (2 * ((n : ℝ) * (β ^ 2 / 4))) = -2 * η ^ 2 / ((n : ℝ) * β ^ 2) := by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hβ_ne : β ≠ 0 := ne_of_gt hβ
    field_simp [hn_ne, hβ_ne]
    ring
  rw [hset]
  calc sampleLaw ρ n {S | η ≤ f S - ∫ S', f S' ∂(sampleLaw ρ n)}
      = ENNReal.ofReal ((sampleLaw ρ n).real {S | η ≤ f S - ∫ S', f S' ∂(sampleLaw ρ n)}) :=
        (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (Real.exp (-η ^ 2 / (2 * ((n : ℝ) * (β ^ 2 / 4))))) :=
        ENNReal.ofReal_le_ofReal htail
    _ = ENNReal.ofReal (Real.exp (-2 * η ^ 2 / ((n : ℝ) * β ^ 2))) := by
        rw [hexp]

/-- **Finite-Space McDiarmid Lower Tail:** symmetric lower tail bound obtained by applying
`finite_mcdiarmid_upper_tail` to `-f`. -/
theorem finite_mcdiarmid_lower_tail
    {Z : Type*} [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (ρ : Measure Z) [IsProbabilityMeasure ρ] {n : ℕ} (hn : 1 ≤ n)
    (f : (Fin n → Z) → ℝ) {β η : ℝ} (hβ : 0 < β) (hη : 0 ≤ η)
    (hdiff : ∀ (S : Fin n → Z) (i : Fin n) (z' : Z), |f S - f (Function.update S i z')| ≤ β) :
    sampleLaw ρ n {S | f S ≤ (∫ S', f S' ∂(sampleLaw ρ n)) - η} ≤
      ENNReal.ofReal (Real.exp (-2 * η ^ 2 / ((n : ℝ) * β ^ 2))) := by
  have hneg_diff : ∀ (S : Fin n → Z) (i : Fin n) (z' : Z),
      |(-f S) - (-f (Function.update S i z'))| ≤ β := by
    intro S i z'
    have heq : -f S - -f (Function.update S i z') = -(f S - f (Function.update S i z')) := by ring
    rw [heq, abs_neg]
    exact hdiff S i z'
  have hup := finite_mcdiarmid_upper_tail ρ hn (fun S => -f S) hβ hη hneg_diff
  have hset : {S : Fin n → Z | f S ≤ (∫ S', f S' ∂(sampleLaw ρ n)) - η} =
      {S : Fin n → Z | (∫ S', -f S' ∂(sampleLaw ρ n)) + η ≤ -f S} := by
    ext S
    simp only [Set.mem_ofPred_eq, integral_neg]
    constructor <;> intro h <;> linarith
  rwa [hset]

/-- **Finite-Space McDiarmid Two-Sided Tail:** union bound combining upper and lower tails. -/
theorem finite_mcdiarmid_two_sided_tail
    {Z : Type*} [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (ρ : Measure Z) [IsProbabilityMeasure ρ] {n : ℕ} (hn : 1 ≤ n)
    (f : (Fin n → Z) → ℝ) {β η : ℝ} (hβ : 0 < β) (hη : 0 ≤ η)
    (hdiff : ∀ (S : Fin n → Z) (i : Fin n) (z' : Z), |f S - f (Function.update S i z')| ≤ β) :
    sampleLaw ρ n {S | η ≤ |f S - ∫ S', f S' ∂(sampleLaw ρ n)|} ≤
      2 * ENNReal.ofReal (Real.exp (-2 * η ^ 2 / ((n : ℝ) * β ^ 2))) := by
  have hsub : {S : Fin n → Z | η ≤ |f S - ∫ S', f S' ∂(sampleLaw ρ n)|} ⊆
      {S | (∫ S', f S' ∂(sampleLaw ρ n)) + η ≤ f S} ∪
      {S | f S ≤ (∫ S', f S' ∂(sampleLaw ρ n)) - η} := by
    intro S hS
    simp only [Set.mem_ofPred_eq, Set.mem_union, le_abs] at hS ⊢
    rcases hS with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  calc sampleLaw ρ n {S | η ≤ |f S - ∫ S', f S' ∂(sampleLaw ρ n)|}
      ≤ sampleLaw ρ n ({S | (∫ S', f S' ∂(sampleLaw ρ n)) + η ≤ f S} ∪
          {S | f S ≤ (∫ S', f S' ∂(sampleLaw ρ n)) - η}) := measure_mono hsub
    _ ≤ sampleLaw ρ n {S | (∫ S', f S' ∂(sampleLaw ρ n)) + η ≤ f S} +
          sampleLaw ρ n {S | f S ≤ (∫ S', f S' ∂(sampleLaw ρ n)) - η} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-2 * η ^ 2 / ((n : ℝ) * β ^ 2))) +
          ENNReal.ofReal (Real.exp (-2 * η ^ 2 / ((n : ℝ) * β ^ 2))) :=
        add_le_add (finite_mcdiarmid_upper_tail ρ hn f hβ hη hdiff)
          (finite_mcdiarmid_lower_tail ρ hn f hβ hη hdiff)
    _ = 2 * ENNReal.ofReal (Real.exp (-2 * η ^ 2 / ((n : ℝ) * β ^ 2))) := (two_mul _).symm

end OpenTheory.Foundations.Probability.McDiarmid
