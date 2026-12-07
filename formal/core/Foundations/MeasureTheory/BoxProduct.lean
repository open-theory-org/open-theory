import Mathlib.MeasureTheory.Integral.Pi

/-!
# Tonelli's theorem for finite products of one-variable functions

Extracts the pure measure-theoretic Tonelli factorization `lintegral_fin_prod_eq_prod` for
products of nonnegative measurable functions on finite product spaces `Fin n → α` (and restricted
coordinate boxes `Set.univ.pi s`) into Layer 1 (`Foundations.MeasureTheory`) so downstream
singular-learning and box-integration modules never cycle through `Theory/`.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace OpenTheory.Foundations.MeasureTheory

/-- **Tonelli** in `n` variables for a product of one-variable nonnegative measurable functions
against a finite product of `σ`-finite measures. -/
theorem lintegral_fin_prod_eq_prod {α : Type*} [MeasurableSpace α] {n : ℕ}
    {μ : Fin n → Measure α} [∀ i, SigmaFinite (μ i)]
    (f : Fin n → α → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : Fin n → α, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ x, f i x ∂μ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = ∫⁻ x : α × (Fin n → α), f 0 x.1 * ∏ i : Fin n, f i.succ (x.2 i)
          ∂((μ 0).prod (Measure.pi fun i => μ i.succ)) := by
        rw [← ((measurePreserving_piFinSuccAbove μ 0).symm).lintegral_comp_emb
          (MeasurableEquiv.measurableEmbedding _)]
        simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
          Fin.zero_succAbove, cast_eq, Fin.cons_zero]
      _ = (∫⁻ x, f 0 x ∂μ 0) * ∏ i : Fin n, ∫⁻ x, f i.succ x ∂μ i.succ := by
        rw [← ih (fun i => f i.succ) (fun i => hf _), ← lintegral_prod_mul (hf 0).aemeasurable]
        exact (Finset.measurable_prod _ fun i _ =>
          (hf i.succ).comp (measurable_pi_apply i)).aemeasurable
      _ = _ := by rw [Fin.prod_univ_succ]

/-- **Box Tonelli**: factorizes the lower Lebesgue integral of a coordinatewise product over a
coordinate box `Set.univ.pi s` into the product of the 1D integrals over `s i`. -/
theorem lintegral_pi_restrict_prod {α : Type*} [MeasurableSpace α] {n : ℕ}
    {μ : Fin n → Measure α} [∀ i, SigmaFinite (μ i)]
    (s : Fin n → Set α) (f : Fin n → α → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x in Set.univ.pi s, ∏ i, f i (x i) ∂Measure.pi μ =
      ∏ i, ∫⁻ x in s i, f i x ∂μ i := by
  rw [Measure.restrict_pi_pi]
  exact lintegral_fin_prod_eq_prod f hf

end OpenTheory.Foundations.MeasureTheory
