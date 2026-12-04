import Assumptions.Generative.Guarded
import Assumptions.Instances.RelabelledModularAddition
import Foundations.Probability.BinomialTail
import Foundations.Probability.ChernoffWitness
import Foundations.Probability.Pinsker
import Foundations.Probability.TotalVariation
import Theory.Generative.FiniteWithoutReplacement
import Theory.Instances.ModArith.RelabelledModAdd
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Sampling Regimes & Minimax Risk Bounds for Relabelled Modular Addition

Completes the sampling-axis and minimax theory for relabelled modular addition
`relabelTarget π (a, b) = π (π.symm a + π.symm b)` on `ZMod p × ZMod p` across all four
guarded sampling regimes:

1. **Regime 1 (`Sampling.WithoutReplacement`, in `RelabelledModAdd` & lifted here):**
   strictly dominates IID single-hypothesis survival (`withoutReplacement_le_iid_zero_empErr`,
   `withoutReplacement_lt_iid_zero_empErr`), with matching `Θ(p log p)` exact recovery and
   algorithm-independent minimax expected 0-1 risk lower bounds.
2. **Regime 2 (`Sampling.IID`):**
   exact single-hypothesis survival `(1 - disagreeFrac f f*)^n ≤ exp (-n * disagreeFrac f f*)`,
   distance-stratified `Θ(p log p)` exact recovery (`iid_distance_stratified_recovery_bound`),
   and matching `Ω(p log p)` missing-symbol coupon-collector lower bound
   (`iid_recovery_lower_bound_missing_symbol`).
3. **Regime 3 (`Sampling.Contaminated`, fenced by `GuardedContaminated`):**
   1-sample and `n`-sample product-measure total variation bounds (`tvDist_contaminated_one_le`,
   `tvDist_contaminated_le`), sharp `Θ(p log p)` robust minimum-empirical-error recovery below
   the `1 / (36 * p)` contamination threshold (`contaminated_minEmpErr_recovery_bound`), and
   matching information-theoretic breakdown at `ε ≥ 6 / p` where explicit adversarial noise
   distributions `Q₁, Q₂` make two distinct hypotheses indistinguishable (`tvDist = 0`), forcing
   minimax exact-recovery error `≥ 1 / 2` and expected 0-1 risk `≥ (p - 4) / p²`
   (`contaminated_breakdown_leCam_lower_bound`).
4. **Regime 4 (`Sampling.SelectionBiased`, fenced by `GuardedSelectionBiased`):**
   effective-sample-size `Θ((p / c) log p)` recovery when `sel / Z ≥ c > 0`
   (`selectionBiased_recovery_bound`), and matching vanishing-weight blind-spot lower bound
   forcing `tvDist = 0` and minimax error `≥ 1 / 2` (`selectionBiased_blindSpot_lower_bound`).
5. **Algorithm-Independent Minimax 0-1 Risk Lifts:**
   lifts both two-point transposition couplings (via `leCam_two_point_tv`) and full `Ω(p log p)`
   missing-symbol ambiguity (via absent-token involution symmetrization) to expected 0-1 risk
   lower bounds across all measurable estimators. -/

noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped Classical ENNReal

namespace OpenTheory.Generative.RelabelledModAddSampling

open OpenTheory.Assumptions
open OpenTheory.Assumptions.Instances.RelabelledModularAddition
open OpenTheory.BinomialTail
open OpenTheory.ChernoffWitness
open OpenTheory.Generative
open OpenTheory.Generative.FiniteWithoutReplacement
open OpenTheory.Generative.RelabelledModAdd
open OpenTheory.Probability

/-! ## Section 1: Shared disagreement geometry and stratified exponential sum -/

section SharedPrimitives

variable {p : ℕ} [NeZero p]

omit [NeZero p] in
/-- Population disagreement fraction is always at most `1`. -/
theorem disagreeFrac_le_one {X Y : Type*} [Fintype X] (h f : X → Y) :
    disagreeFrac h f ≤ 1 := by
  unfold disagreeFrac
  rcases Nat.eq_zero_or_pos (Fintype.card X) with h0 | hpos
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr hpos)]
    exact_mod_cast disagreeCount_le_card h f

omit [NeZero p] in
/-- Population disagreement count is symmetric. -/
theorem disagreeCount_symm {X Y : Type*} [Fintype X] (h f : X → Y) :
    disagreeCount h f = disagreeCount f h := by
  unfold disagreeCount disagreeSet
  congr 1
  ext x
  simp [ne_comm]

omit [NeZero p] in
/-- Population disagreement fraction is symmetric. -/
theorem disagreeFrac_symm {X Y : Type*} [Fintype X] (h f : X → Y) :
    disagreeFrac h f = disagreeFrac f h := by
  unfold disagreeFrac
  rw [disagreeCount_symm]

omit [NeZero p] in
/-- Triangle inequality for finite-domain disagreement count. -/
theorem disagreeCount_triangle {X Y : Type*} [Fintype X] (f₁ f₂ h : X → Y) :
    disagreeCount f₁ f₂ ≤ disagreeCount h f₁ + disagreeCount h f₂ := by
  unfold disagreeCount
  have hsub : disagreeSet f₁ f₂ ⊆ disagreeSet h f₁ ∪ disagreeSet h f₂ := by
    intro x hx
    rw [disagreeSet, Finset.mem_filter] at hx
    rw [Finset.mem_union, disagreeSet, disagreeSet, Finset.mem_filter, Finset.mem_filter]
    by_cases h1 : h x = f₁ x
    · exact Or.inr ⟨Finset.mem_univ x, fun h2 => hx.2 (h1.symm.trans h2)⟩
    · exact Or.inl ⟨Finset.mem_univ x, h1⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

omit [NeZero p] in
/-- Triangle inequality for population 0-1 disagreement risk. -/
theorem disagreeFrac_triangle {X Y : Type*} [Fintype X] (f₁ f₂ h : X → Y) :
    disagreeFrac f₁ f₂ ≤ disagreeFrac h f₁ + disagreeFrac h f₂ := by
  unfold disagreeFrac
  rw [← add_div]
  rcases Nat.eq_zero_or_pos (Fintype.card X) with h0 | hpos
  · simp [h0]
  · refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact_mod_cast disagreeCount_triangle f₁ f₂ h

omit [NeZero p] in
/-- Conjugation identity: `Equiv.swap u v * π = π * Equiv.swap (π.symm u) (π.symm v)`. -/
theorem swap_mul_eq_mul_swap (π : Equiv.Perm (ZMod p)) (u v : ZMod p) :
    Equiv.swap u v * π = π * Equiv.swap (π.symm u) (π.symm v) := by
  ext x
  simp only [Equiv.Perm.mul_apply]
  by_cases h1 : x = π.symm u
  · subst h1
    simp
  by_cases h2 : x = π.symm v
  · subst h2
    simp
  have hp1 : π x ≠ u := fun h => h1 (by simp [← h])
  have hp2 : π x ≠ v := fun h => h2 (by simp [← h])
  rw [Equiv.swap_apply_of_ne_of_ne hp1 hp2, Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- Any transposition `Equiv.swap u v * π` disagrees with `relabelTarget π` on at most `6 * p`
pairs. -/
theorem disagreeCount_swap_mul_le (π : Equiv.Perm (ZMod p)) (u v : ZMod p) :
    disagreeCount (relabelTarget (Equiv.swap u v * π)) (relabelTarget π) ≤ 6 * p := by
  rw [swap_mul_eq_mul_swap, disagreeCount_relabel_mul]
  exact transposition_disagreement_le (π.symm u) (π.symm v)

/-- Any transposition `Equiv.swap u v * π` has population disagreement at most `6 / p` from
`relabelTarget π`. -/
theorem disagreeFrac_swap_mul_le (π : Equiv.Perm (ZMod p)) (u v : ZMod p) :
    disagreeFrac (relabelTarget (Equiv.swap u v * π)) (relabelTarget π) ≤ 6 / (p : ℝ) := by
  unfold disagreeFrac
  rw [swap_mul_eq_mul_swap, disagreeCount_relabel_mul]
  exact transposition_disagreeFrac_le (π.symm u) (π.symm v)

/-- For distinct `a ≠ b`, the permutation `Equiv.swap a b` moves exactly the two points `{a, b}`. -/
theorem card_movedPoints_swap {a b : ZMod p} (hab : a ≠ b) :
    (movedPoints (Equiv.swap a b)).card = 2 := by
  have hset : movedPoints (Equiv.swap a b) = {a, b} := by
    ext x
    simp only [movedPoints, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hne
      by_contra hnot
      push Not at hnot
      exact hne (Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2)
    · rintro (rfl | rfl)
      · rw [Equiv.swap_apply_left]; exact hab.symm
      · rw [Equiv.swap_apply_right]; exact hab
  rw [hset, Finset.card_pair hab]

/-- Lower bound on the disagreement count of any transposition neighbor `Equiv.swap u v * π`
(`u ≠ v`): at least `2 * (p - 4)` pairs disagree. -/
theorem disagreeCount_swap_mul_ge (π : Equiv.Perm (ZMod p)) {u v : ZMod p} (huv : u ≠ v) :
    2 * (p - 4) ≤ disagreeCount (relabelTarget (Equiv.swap u v * π)) (relabelTarget π) := by
  rw [swap_mul_eq_mul_swap, disagreeCount_relabel_mul]
  have hab : π.symm u ≠ π.symm v := fun h => huv (π.symm.injective h)
  have hsym : (Equiv.swap (π.symm u) (π.symm v)).symm = Equiv.swap (π.symm u) (π.symm v) :=
    Equiv.symm_swap _ _
  have hge := disagreement_count_ge_of_movedPoints (Equiv.swap (π.symm u) (π.symm v))
  rw [hsym, card_movedPoints_swap hab] at hge
  simpa using hge

/-- Lower bound on the population 0-1 disagreement risk of any transposition neighbor (`u ≠ v`):
at least `2 * (p - 4) / p²`. -/
theorem disagreeFrac_swap_mul_ge (π : Equiv.Perm (ZMod p)) {u v : ZMod p} (huv : u ≠ v) :
    2 * ((p - 4 : ℕ) : ℝ) / ((p : ℝ) * (p : ℝ)) ≤
      disagreeFrac (relabelTarget (Equiv.swap u v * π)) (relabelTarget π) := by
  unfold disagreeFrac
  rw [Fintype.card_prod, ZMod.card, Nat.cast_mul]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast disagreeCount_swap_mul_ge π huv

/-- Helper geometric series bound `∑_{k=1}^M r^k ≤ 2 r` for `0 ≤ r ≤ 1/2`. -/
private theorem geom_sum_Icc_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, r ^ k ≤ 2 * r := by
  have haux : ∀ m : ℕ, (∑ k ∈ Finset.Icc 1 m, r ^ k) + 2 * r ^ (m + 1) ≤ 2 * r := by
    intro m
    induction m with
    | zero => simp
    | succ j ih =>
      have hsplit : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : j + 1 ∉ Finset.Icc 1 j := by simp
      rw [hsplit, Finset.sum_insert hnotmem]
      have hpow : 2 * r ^ (j + 2) ≤ r ^ (j + 1) := by
        rw [pow_succ]
        have hrp : 0 ≤ r ^ (j + 1) := pow_nonneg hr0 _
        nlinarith
      linarith
  have hnn : 0 ≤ 2 * r ^ (M + 1) := by positivity
  linarith [haux M]

private theorem factorial_le_pow_self (m : ℕ) : m.factorial ≤ m ^ m := by
  have haux : ∀ k : ℕ, k ≤ m → k.factorial ≤ m ^ k := by
    intro k hk
    induction k with
    | zero => simp
    | succ j ih =>
      rw [Nat.factorial_succ, pow_succ']
      exact Nat.mul_le_mul hk (ih (Nat.le_of_succ_le hk))
  exact haux m le_rfl

private theorem exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1 : 1 + 2 * x ≤ Real.exp (2 * x) := by
    linarith [Real.add_one_le_exp (2 * x)]
  have hprod : 1 ≤ (1 - x) * Real.exp (2 * x) := by
    have h2 : 1 ≤ (1 - x) * (1 + 2 * x) := by nlinarith
    exact h2.trans (mul_le_mul_of_nonneg_left h1 (by linarith))
  rw [show -2 * x = -(2 * x) by ring, Real.exp_neg, inv_eq_one_div,
    div_le_iff₀ (Real.exp_pos (2 * x))]
  linarith

/-- **Reusable BLR-stratified exponential sum bound** parameterized by an effective sample size
`n_eff : ℝ`: whenever `2 ≤ p`, `0 < δ ≤ 1`, and `8 * p * log (4 * p / δ) ≤ n_eff`, the sum of
`exp (-n_eff * disagreeFrac f (relabelTarget π))` over all incorrect hypotheses
`f ∈ hypothesisClass p \ {relabelTarget π}` is at most `δ`.

Directly drives the sharp `Θ(p log p)` upper bounds under IID sampling (`n_eff = n`) and
selection-biased sampling (`n_eff = c * n`). -/
theorem stratified_exp_sum_le (hp : 2 ≤ p) (π : Equiv.Perm (ZMod p))
    {δ n_eff : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsample : 8 * (p : ℝ) * Real.log (4 * (p : ℝ) / δ) ≤ n_eff) :
    ∑ f ∈ (Finset.univ.image (relabelTarget (p := p))).filter (fun f => f ≠ relabelTarget π),
        ENNReal.ofReal (Real.exp (-n_eff * disagreeFrac f (relabelTarget π))) ≤
      ENNReal.ofReal δ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have h4p : 1 ≤ 4 * (p : ℝ) / δ := (one_le_div hδ0).mpr (by linarith)
  have hlog_nn : 0 ≤ Real.log (4 * (p : ℝ) / δ) := Real.log_nonneg h4p
  have hneff_nn : 0 ≤ n_eff := by nlinarith
  have hXcard : Fintype.card (ZMod p × ZMod p) = p * p := by
    rw [Fintype.card_prod, ZMod.card]
  let H : Finset (ZMod p × ZMod p → ZMod p) := Finset.univ.image (relabelTarget (p := p))
  let Hwrong : Finset (ZMod p × ZMod p → ZMod p) := H.filter (fun f => f ≠ relabelTarget π)
  let Hfar : Finset (ZMod p × ZMod p → ZMod p) :=
    Hwrong.filter (fun f => p * p ≤ 8 * disagreeCount f (relabelTarget π))
  let Hclose : Finset (ZMod p × ZMod p → ZMod p) :=
    Hwrong.filter (fun f => 8 * disagreeCount f (relabelTarget π) < p * p)
  have hsplit_sum :
      ∑ f ∈ Hwrong, ENNReal.ofReal (Real.exp (-n_eff * disagreeFrac f (relabelTarget π))) =
        (∑ f ∈ Hfar, ENNReal.ofReal (Real.exp (-n_eff * disagreeFrac f (relabelTarget π)))) +
          (∑ f ∈ Hclose, ENNReal.ofReal (Real.exp (-n_eff * disagreeFrac f (relabelTarget π)))) := by
    have hdisj : Disjoint Hfar Hclose := by
      rw [Finset.disjoint_filter]
      intro f _ h1 h2
      omega
    have hunion : Hfar ∪ Hclose = Hwrong := by
      ext f
      simp only [Finset.mem_union, Hfar, Hclose, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hf
        by_cases h : p * p ≤ 8 * disagreeCount f (relabelTarget π)
        · exact Or.inl ⟨hf, h⟩
        · exact Or.inr ⟨hf, Nat.lt_of_not_ge h⟩
    rw [← hunion, Finset.sum_union hdisj]
  -- Stratum A (`Hfar`): at most `δ / 2`.
  have hfar_bound :
      ∑ f ∈ Hfar, ENNReal.ofReal (Real.exp (-n_eff * disagreeFrac f (relabelTarget π))) ≤
        ENNReal.ofReal (δ / 2) := by
    have hHfar_card : Hfar.card ≤ p ^ p := by
      calc Hfar.card ≤ Hwrong.card := Finset.card_filter_le _ _
        _ ≤ H.card := Finset.card_filter_le _ _
        _ ≤ (Finset.univ : Finset (Equiv.Perm (ZMod p))).card := Finset.card_image_le
        _ = p.factorial := by rw [Finset.card_univ, Fintype.card_perm, ZMod.card]
        _ ≤ p ^ p := factorial_le_pow_self p
    have hterm : ∀ f ∈ Hfar,
        ENNReal.ofReal (Real.exp (-n_eff * disagreeFrac f (relabelTarget π))) ≤
          ENNReal.ofReal (Real.exp (-n_eff / 8)) := by
      intro f hf
      have h8 : p * p ≤ 8 * disagreeCount f (relabelTarget π) := (Finset.mem_filter.mp hf).2
      have hfrac : (1 : ℝ) / 8 ≤ disagreeFrac f (relabelTarget π) := by
        unfold disagreeFrac
        rw [hXcard, Nat.cast_mul, div_le_div_iff₀ (by norm_num) (mul_pos hp_pos hp_pos)]
        have h8R : (p : ℝ) * (p : ℝ) ≤ 8 * (disagreeCount f (relabelTarget π) : ℝ) := by
          exact_mod_cast h8
        linarith
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      nlinarith
    have hexp_le : (p : ℝ) ^ p * Real.exp (-n_eff / 8) ≤ δ / 2 := by
      have hlog_ge : (p : ℝ) * Real.log (p : ℝ) + Real.log (2 / δ) ≤ n_eff / 8 := by
        have h2d : 1 ≤ 2 / δ := (one_le_div hδ0).mpr (by linarith)
        have hlog2d_nn : 0 ≤ Real.log (2 / δ) := Real.log_nonneg h2d
        have hlog_4p : Real.log (p : ℝ) + Real.log (2 / δ) ≤ Real.log (4 * (p : ℝ) / δ) := by
          rw [← Real.log_mul hp_pos.ne' (div_pos (by norm_num) hδ0).ne']
          refine Real.log_le_log (mul_pos hp_pos (div_pos (by norm_num) hδ0)) ?_
          rw [mul_div_assoc', div_le_div_iff₀ hδ0 hδ0]
          nlinarith
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := by linarith
        have h1 : (p : ℝ) * Real.log (p : ℝ) + Real.log (2 / δ) ≤
            (p : ℝ) * (Real.log (p : ℝ) + Real.log (2 / δ)) := by nlinarith
        have h2 : (p : ℝ) * (Real.log (p : ℝ) + Real.log (2 / δ)) ≤
            (p : ℝ) * Real.log (4 * (p : ℝ) / δ) :=
          mul_le_mul_of_nonneg_left hlog_4p hp_pos.le
        linarith
      have hpow_eq : (p : ℝ) ^ p = Real.exp ((p : ℝ) * Real.log (p : ℝ)) := by
        rw [← Real.log_pow, Real.exp_log (pow_pos hp_pos p)]
      rw [hpow_eq, ← Real.exp_add]
      calc Real.exp ((p : ℝ) * Real.log (p : ℝ) + -n_eff / 8)
          ≤ Real.exp (-Real.log (2 / δ)) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (Real.log (2 / δ)))⁻¹ := Real.exp_neg _
        _ = (2 / δ)⁻¹ := by rw [Real.exp_log (div_pos (by norm_num) hδ0)]
        _ = δ / 2 := by field_simp [hδ0.ne']
    calc ∑ f ∈ Hfar, ENNReal.ofReal (Real.exp (-n_eff * disagreeFrac f (relabelTarget π)))
        ≤ ∑ _f ∈ Hfar, ENNReal.ofReal (Real.exp (-n_eff / 8)) := Finset.sum_le_sum hterm
      _ = (Hfar.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-n_eff / 8)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((p ^ p : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-n_eff / 8)) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hHfar_card) zero_le
      _ = ENNReal.ofReal ((p : ℝ) ^ p * Real.exp (-n_eff / 8)) := by
          rw [ENNReal.ofReal_mul (pow_nonneg hp_pos.le p), ← ENNReal.ofReal_natCast, Nat.cast_pow]
      _ ≤ ENNReal.ofReal (δ / 2) := ENNReal.ofReal_le_ofReal hexp_le
  -- Stratum B (`Hclose`): at most `δ / 2`.
  have hclose_bound :
      ∑ f ∈ Hclose, ENNReal.ofReal (Real.exp (-n_eff * disagreeFrac f (relabelTarget π))) ≤
        ENNReal.ofReal (δ / 2) := by
    let stratum : ℕ → Finset (ZMod p × ZMod p → ZMod p) := fun k =>
      (Finset.univ.filter (fun τ : Equiv.Perm (ZMod p) => (movedPoints τ).card = k)).image
        (fun τ => relabelTarget (π * τ.symm))
    have hcover : Hclose ⊆ (Finset.Icc 1 (p / 4)).biUnion stratum := by
      intro f hf
      have hfwrong : f ∈ Hwrong := (Finset.mem_filter.mp hf).1
      have hsmall : 8 * disagreeCount f (relabelTarget π) < p * p := (Finset.mem_filter.mp hf).2
      have hfH : f ∈ H := (Finset.mem_filter.mp hfwrong).1
      have hfne : f ≠ relabelTarget π := (Finset.mem_filter.mp hfwrong).2
      obtain ⟨π', -, rfl⟩ := Finset.mem_image.mp hfH
      let σ : Equiv.Perm (ZMod p) := π.symm * π'
      have hpi' : π * σ = π' := by
        ext x
        simp [σ, Equiv.Perm.mul_apply]
      have hdis : disagreeCount (relabelTarget π') (relabelTarget π) =
          disagreeCount (relabelTarget σ) (relabelTarget 1) := by
        rw [← hpi', disagreeCount_relabel_mul]
      rw [hdis] at hsmall
      have hsmall' : 8 * disagreeCount (relabelTarget (σ.symm).symm) (relabelTarget 1) < p * p := by
        simpa using hsmall
      obtain ⟨u, h4k, htarget⟩ := perm_near_unitMul_of_small_disagree σ.symm hsmall'
      let τ : Equiv.Perm (ZMod p) := (unitMulPerm u)⁻¹ * σ.symm
      have htarget' : relabelTarget (π * τ.symm) = relabelTarget π' := by
        rw [← hpi']
        funext x
        rw [relabelTarget_mul, relabelTarget_mul]
        have h1 : relabelTarget τ.symm = relabelTarget σ := by simpa [τ] using htarget
        rw [h1]
      have hk_pos : 1 ≤ (movedPoints τ).card := by
        by_contra h0
        have hcard0 : (movedPoints τ).card = 0 := by omega
        have htau1 : τ = 1 := by
          ext x
          by_contra hne
          have hmem : x ∈ movedPoints τ := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩
          have hpos := Finset.card_pos.mpr ⟨x, hmem⟩
          omega
        apply hfne
        have hpi1 : π * (1 : Equiv.Perm (ZMod p)).symm = π := by
          ext x; rfl
        rw [← htarget', htau1, hpi1]
      have h4k' : 4 * (movedPoints τ).card < p := h4k
      have hk_le : (movedPoints τ).card ≤ p / 4 := by omega
      refine Finset.mem_biUnion.mpr ⟨(movedPoints τ).card, Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩, ?_⟩
      exact Finset.mem_image.mpr ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ τ, rfl⟩, htarget'⟩
    let r : ℝ := (p : ℝ) * Real.exp (-n_eff / (2 * (p : ℝ)))
    have hr0 : 0 ≤ r := by positivity
    have hr_le : r ≤ δ / 4 := by
      have h2n : 2 * (p : ℝ) * Real.log (4 * (p : ℝ) / δ) ≤ n_eff := by linarith
      have hexp_arg : Real.log (p : ℝ) - n_eff / (2 * (p : ℝ)) ≤ Real.log (δ / 4) := by
        have hdiv : Real.log (4 * (p : ℝ) / δ) ≤ n_eff / (2 * (p : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          linarith
        have hlog_sub : Real.log (p : ℝ) - Real.log (4 * (p : ℝ) / δ) = Real.log (δ / 4) := by
          rw [← Real.log_div hp_pos.ne' (div_pos (by positivity) hδ0).ne']
          congr 1
          field_simp [hp_pos.ne', hδ0.ne']
        linarith
      calc r = Real.exp (Real.log (p : ℝ)) * Real.exp (-n_eff / (2 * (p : ℝ))) := by
            rw [Real.exp_log hp_pos]
        _ = Real.exp (Real.log (p : ℝ) - n_eff / (2 * (p : ℝ))) := by
            rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (Real.log (δ / 4)) := Real.exp_le_exp.mpr hexp_arg
        _ = δ / 4 := Real.exp_log (by positivity)
    have hr_half : r ≤ 1 / 2 := by linarith
    have hstratum_le : ∀ k ∈ Finset.Icc 1 (p / 4),
        ∑ f ∈ stratum k, ENNReal.ofReal (Real.exp (-n_eff * disagreeFrac f (relabelTarget π))) ≤
          ENNReal.ofReal (r ^ k) := by
      intro k hk
      have hk_le : k ≤ p / 4 := (Finset.mem_Icc.mp hk).2
      have hterm : ∀ f ∈ stratum k,
          ENNReal.ofReal (Real.exp (-n_eff * disagreeFrac f (relabelTarget π))) ≤
            ENNReal.ofReal (Real.exp (-n_eff / (2 * (p : ℝ))) ^ k) := by
        intro f hf
        obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hf
        have hτk : (movedPoints τ).card = k := (Finset.mem_filter.mp hτ).2
        have hdis_ge : k * (p - 2 * k) ≤
            disagreeCount (relabelTarget (π * τ.symm)) (relabelTarget π) := by
          rw [disagreeCount_relabel_mul, ← hτk]
          exact disagreement_count_ge_of_movedPoints τ
        have hfrac_ge : (k : ℝ) / (2 * (p : ℝ)) ≤
            disagreeFrac (relabelTarget (π * τ.symm)) (relabelTarget π) := by
          unfold disagreeFrac
          rw [hXcard, Nat.cast_mul, div_le_div_iff₀ (by positivity) (mul_pos hp_pos hp_pos)]
          have hp2k : (p : ℝ) ≤ 2 * ((p - 2 * k : ℕ) : ℝ) := by
            have hnat : p ≤ 2 * (p - 2 * k) := by omega
            exact_mod_cast hnat
          have hdisR : (k : ℝ) * ((p - 2 * k : ℕ) : ℝ) ≤
              (disagreeCount (relabelTarget (π * τ.symm)) (relabelTarget π) : ℝ) := by
            exact_mod_cast hdis_ge
          calc (k : ℝ) * ((p : ℝ) * (p : ℝ))
              = (p : ℝ) * ((k : ℝ) * (p : ℝ)) := by ring
            _ ≤ (p : ℝ) * ((k : ℝ) * (2 * ((p - 2 * k : ℕ) : ℝ))) := by gcongr
            _ = (2 * (p : ℝ)) * ((k : ℝ) * ((p - 2 * k : ℕ) : ℝ)) := by ring
            _ ≤ (2 * (p : ℝ)) *
                  (disagreeCount (relabelTarget (π * τ.symm)) (relabelTarget π) : ℝ) := by gcongr
            _ = (disagreeCount (relabelTarget (π * τ.symm)) (relabelTarget π) : ℝ) *
                  (2 * (p : ℝ)) := by ring
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Real.exp_nat_mul]
        refine Real.exp_le_exp.mpr ?_
        have hmul_eq : (k : ℝ) * (-n_eff / (2 * (p : ℝ))) = -n_eff * ((k : ℝ) / (2 * (p : ℝ))) := by
          ring
        rw [hmul_eq]
        nlinarith
      have hscard : (stratum k).card ≤ p ^ k :=
        (Finset.card_image_le).trans (card_perm_movedPoints_eq_le k)
      calc ∑ f ∈ stratum k, ENNReal.ofReal (Real.exp (-n_eff * disagreeFrac f (relabelTarget π)))
          ≤ ∑ _f ∈ stratum k, ENNReal.ofReal (Real.exp (-n_eff / (2 * (p : ℝ))) ^ k) :=
            Finset.sum_le_sum hterm
        _ = ((stratum k).card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-n_eff / (2 * (p : ℝ))) ^ k) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((p ^ k : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-n_eff / (2 * (p : ℝ))) ^ k) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hscard) zero_le
        _ = ENNReal.ofReal ((p : ℝ) ^ k * Real.exp (-n_eff / (2 * (p : ℝ))) ^ k) := by
            rw [ENNReal.ofReal_mul (pow_nonneg hp_pos.le k), ← ENNReal.ofReal_natCast, Nat.cast_pow]
        _ = ENNReal.ofReal (r ^ k) := by rw [← mul_pow]
    have hbiUnion_le : ∀ (s : Finset ℕ),
        ∑ f ∈ s.biUnion stratum,
          ENNReal.ofReal (Real.exp (-n_eff * disagreeFrac f (relabelTarget π))) ≤
        ∑ k ∈ s, ∑ f ∈ stratum k,
          ENNReal.ofReal (Real.exp (-n_eff * disagreeFrac f (relabelTarget π))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        calc ∑ f ∈ stratum a ∪ t.biUnion stratum,
              ENNReal.ofReal (Real.exp (-n_eff * disagreeFrac f (relabelTarget π)))
            ≤ (∑ f ∈ stratum a ∪ t.biUnion stratum,
                ENNReal.ofReal (Real.exp (-n_eff * disagreeFrac f (relabelTarget π)))) +
              (∑ f ∈ stratum a ∩ t.biUnion stratum,
                ENNReal.ofReal (Real.exp (-n_eff * disagreeFrac f (relabelTarget π)))) :=
              le_add_of_nonneg_right zero_le
          _ = (∑ f ∈ stratum a,
                ENNReal.ofReal (Real.exp (-n_eff * disagreeFrac f (relabelTarget π)))) +
              (∑ f ∈ t.biUnion stratum,
                ENNReal.ofReal (Real.exp (-n_eff * disagreeFrac f (relabelTarget π)))) :=
              Finset.sum_union_inter
          _ ≤ (∑ f ∈ stratum a,
                ENNReal.ofReal (Real.exp (-n_eff * disagreeFrac f (relabelTarget π)))) +
              (∑ k ∈ t, ∑ f ∈ stratum k,
                ENNReal.ofReal (Real.exp (-n_eff * disagreeFrac f (relabelTarget π)))) :=
              add_le_add le_rfl ih
    calc ∑ f ∈ Hclose, ENNReal.ofReal (Real.exp (-n_eff * disagreeFrac f (relabelTarget π)))
        ≤ ∑ f ∈ (Finset.Icc 1 (p / 4)).biUnion stratum,
            ENNReal.ofReal (Real.exp (-n_eff * disagreeFrac f (relabelTarget π))) :=
          Finset.sum_le_sum_of_subset hcover
      _ ≤ ∑ k ∈ Finset.Icc 1 (p / 4),
            ∑ f ∈ stratum k,
              ENNReal.ofReal (Real.exp (-n_eff * disagreeFrac f (relabelTarget π))) :=
          hbiUnion_le _
      _ ≤ ∑ k ∈ Finset.Icc 1 (p / 4), ENNReal.ofReal (r ^ k) :=
          Finset.sum_le_sum hstratum_le
      _ = ENNReal.ofReal (∑ k ∈ Finset.Icc 1 (p / 4), r ^ k) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => pow_nonneg hr0 k)]
      _ ≤ ENNReal.ofReal (2 * r) := ENNReal.ofReal_le_ofReal (geom_sum_Icc_le hr0 hr_half (p / 4))
      _ ≤ ENNReal.ofReal (δ / 2) := ENNReal.ofReal_le_ofReal (by linarith)
  calc ∑ f ∈ Hwrong, ENNReal.ofReal (Real.exp (-n_eff * disagreeFrac f (relabelTarget π)))
      = (∑ f ∈ Hfar, ENNReal.ofReal (Real.exp (-n_eff * disagreeFrac f (relabelTarget π)))) +
          (∑ f ∈ Hclose, ENNReal.ofReal (Real.exp (-n_eff * disagreeFrac f (relabelTarget π)))) :=
        hsplit_sum
    _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := add_le_add hfar_bound hclose_bound
    _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf

end SharedPrimitives

/-! ## Section 2: Regime 2 — `Sampling.IID` (with-replacement uniform sampling) -/

section Regime2IID

variable {p : ℕ} [NeZero p]

/-- One-example population law for relabelled modular addition: uniform input pair
`(a, b) ∈ ZMod p × ZMod p` labelled deterministically by `relabelTask π`. -/
def iidExampleLaw (p : ℕ) [NeZero p] (π : Equiv.Perm (ZMod p)) :
    Measure ((ZMod p × ZMod p) × ZMod p) :=
  dataLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p))) (relabelTask π)

/-- `n`-sample IID dataset law for relabelled modular addition. -/
def iidDatasetLaw (p : ℕ) [NeZero p] (π : Equiv.Perm (ZMod p)) (n : ℕ) :
    Measure (Fin n → (ZMod p × ZMod p) × ZMod p) :=
  StatLean.StatisticalLearning.sampleLaw
    (dataLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p))) (relabelTask π)) n

instance instIsProbabilityMeasureUniformOnPairs :
    IsProbabilityMeasure (uniformOn (Set.univ : Set (ZMod p × ZMod p))) :=
  isProbabilityMeasure_uniformOn (Set.toFinite _) Set.univ_nonempty

instance instIsProbabilityMeasureIidExampleLaw (π : Equiv.Perm (ZMod p)) :
    IsProbabilityMeasure (iidExampleLaw p π) := by
  unfold iidExampleLaw dataLaw
  infer_instance

instance instIsProbabilityMeasureIidDatasetLaw (π : Equiv.Perm (ZMod p)) (n : ℕ) :
    IsProbabilityMeasure (iidDatasetLaw p π n) := by
  unfold iidDatasetLaw StatLean.StatisticalLearning.sampleLaw
  have : IsProbabilityMeasure (dataLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p)))
      (relabelTask π)) := instIsProbabilityMeasureIidExampleLaw π
  infer_instance

/-- The one-example IID law is the pushforward of `uniformOn Set.univ` along
`x ↦ (x, relabelTarget π x)`. -/
theorem iidExampleLaw_eq_map (π : Equiv.Perm (ZMod p)) :
    iidExampleLaw p π =
      (uniformOn (Set.univ : Set (ZMod p × ZMod p))).map (fun x => (x, relabelTarget π x)) := by
  unfold iidExampleLaw dataLaw relabelTask
  exact Measure.compProd_deterministic (measurable_of_countable _)

/-- The `n`-sample IID dataset law is the pushforward of uniform input `n`-tuples along
`x ↦ (i ↦ (x i, relabelTarget π (x i)))`. -/
theorem iidDatasetLaw_eq_map (π : Equiv.Perm (ZMod p)) (n : ℕ) :
    iidDatasetLaw p π n =
      (Measure.pi fun _ : Fin n => uniformOn (Set.univ : Set (ZMod p × ZMod p))).map
        (fun x i => (x i, relabelTarget π (x i))) := by
  unfold iidDatasetLaw StatLean.StatisticalLearning.sampleLaw
  change Measure.pi (fun _ : Fin n => iidExampleLaw p π) = _
  rw [iidExampleLaw_eq_map]
  refine Measure.pi_eq fun s hs => ?_
  have hmeas_map : Measurable (fun (x : Fin n → ZMod p × ZMod p) (i : Fin n) =>
      (x i, relabelTarget π (x i))) := measurable_of_countable _
  rw [Measure.map_apply hmeas_map (.univ_pi hs)]
  have hpre : (fun (x : Fin n → ZMod p × ZMod p) (i : Fin n) =>
        (x i, relabelTarget π (x i))) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i => (fun y : ZMod p × ZMod p => (y, relabelTarget π y)) ⁻¹' s i) := by
    ext x
    simp
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Measure.map_apply (measurable_of_countable _) (hs i)]

/-- On a finite space, the `n`-fold product of `uniformOn Set.univ` is `uniformOn Set.univ` on
all functions `Fin n → ZMod p × ZMod p`. -/
theorem pi_uniformOn_eq_uniformOn (n : ℕ) :
    Measure.pi (fun _ : Fin n => uniformOn (Set.univ : Set (ZMod p × ZMod p))) =
      uniformOn (Set.univ : Set (Fin n → ZMod p × ZMod p)) := by
  have hcard : Fintype.card (ZMod p × ZMod p) = p * p := by
    rw [Fintype.card_prod, ZMod.card]
  have hcard_fun : Fintype.card (Fin n → ZMod p × ZMod p) = (p * p) ^ n := by
    rw [Fintype.card_fun, hcard, Fintype.card_fin]
  refine Measure.ext_of_singleton fun x => ?_
  have hsing : ({x} : Set (Fin n → ZMod p × ZMod p)) = Set.univ.pi (fun i => {x i}) := by
    ext y
    simp [funext_iff]
  rw [hsing, Measure.pi_pi]
  have hcoord : ∀ i : Fin n,
      uniformOn (Set.univ : Set (ZMod p × ZMod p)) {x i} = ((p * p : ℕ) : ℝ≥0∞)⁻¹ := by
    intro i
    rw [uniformOn_univ, Measure.count_singleton' (measurableSet_singleton _), hcard, one_div]
  simp_rw [hcoord, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← hsing, uniformOn_univ, Measure.count_singleton' (measurableSet_singleton _), hcard_fun,
    one_div, Nat.cast_pow, ENNReal.inv_pow]

/-- Exact one-example probability that `f` disagrees with `relabelTarget π`. -/
theorem iidExampleLaw_disagree_eq (π : Equiv.Perm (ZMod p))
    (f : ZMod p × ZMod p → ZMod p) :
    iidExampleLaw p π {z | f z.1 ≠ z.2} = ENNReal.ofReal (disagreeFrac f (relabelTarget π)) := by
  rw [iidExampleLaw_eq_map,
    Measure.map_apply (measurable_of_countable _) (Set.toFinite _).measurableSet]
  have hpre : (fun x : ZMod p × ZMod p => (x, relabelTarget π x)) ⁻¹' {z | f z.1 ≠ z.2} =
      {x | f x ≠ relabelTarget π x} := by
    ext x; simp
  rw [hpre]
  exact taskDist_uniformOn_eq_disagreeFrac f (relabelTarget π)

/-- Exact one-example probability that `f` agrees with `relabelTarget π`. -/
theorem iidExampleLaw_agree_eq (π : Equiv.Perm (ZMod p))
    (f : ZMod p × ZMod p → ZMod p) :
    iidExampleLaw p π {z | f z.1 = z.2} =
      ENNReal.ofReal (1 - disagreeFrac f (relabelTarget π)) := by
  have hcompl : {z : (ZMod p × ZMod p) × ZMod p | f z.1 = z.2} =
      {z : (ZMod p × ZMod p) × ZMod p | f z.1 ≠ z.2}ᶜ := by
    ext z; simp
  rw [hcompl, measure_compl (Set.toFinite _).measurableSet (measure_ne_top _ _), measure_univ,
    iidExampleLaw_disagree_eq, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub 1 (disagreeFrac_nonneg f (relabelTarget π))]

/-- **Exact single-hypothesis IID survival probability:**
`Pr_{d ~ IID}[∀ i, f (d i).1 = (d i).2] = (1 - disagreeFrac f (relabelTarget π)) ^ n`. -/
theorem iid_zero_empErr_eq (π : Equiv.Perm (ZMod p)) (n : ℕ)
    (f : ZMod p × ZMod p → ZMod p) :
    iidDatasetLaw p π n {d | ∀ i, f (d i).1 = (d i).2} =
      ENNReal.ofReal ((1 - disagreeFrac f (relabelTarget π)) ^ n) := by
  have hpi : {d : Fin n → (ZMod p × ZMod p) × ZMod p | ∀ i, f (d i).1 = (d i).2} =
      Set.univ.pi (fun _ : Fin n => {z : (ZMod p × ZMod p) × ZMod p | f z.1 = z.2}) := by
    ext d; simp
  unfold iidDatasetLaw StatLean.StatisticalLearning.sampleLaw
  change Measure.pi (fun _ : Fin n => iidExampleLaw p π) _ = _
  rw [hpi, Measure.pi_pi]
  simp_rw [iidExampleLaw_agree_eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hnn : 0 ≤ 1 - disagreeFrac f (relabelTarget π) :=
    sub_nonneg.mpr (disagreeFrac_le_one f (relabelTarget π))
  rw [ENNReal.ofReal_pow hnn]

/-- Exponential upper bound on single-hypothesis IID survival probability. -/
theorem iid_zero_empErr_le_exp (π : Equiv.Perm (ZMod p)) (n : ℕ)
    (f : ZMod p × ZMod p → ZMod p) :
    iidDatasetLaw p π n {d | ∀ i, f (d i).1 = (d i).2} ≤
      ENNReal.ofReal (Real.exp (-(n : ℝ) * disagreeFrac f (relabelTarget π))) := by
  rw [iid_zero_empErr_eq]
  exact ENNReal.ofReal_le_ofReal
    (pow_one_sub_le_exp (disagreeFrac_le_one f (relabelTarget π)) n)

/-- **Dominance of `WithoutReplacement` over `IID`:** for every hypothesis `f` and sample size
`n ≤ p²`, the without-replacement zero-empirical-error survival probability is at most the
corresponding IID survival probability. -/
theorem withoutReplacement_le_iid_zero_empErr (π : Equiv.Perm (ZMod p)) {n : ℕ} (hn : n ≤ p * p)
    {S : Measure (Fin n → (ZMod p × ZMod p) × ZMod p)}
    (hS : Sampling.WithoutReplacement (relabelTask π) S)
    (f : ZMod p × ZMod p → ZMod p) :
    S {d | ∀ i, f (d i).1 = (d i).2} ≤
      iidDatasetLaw p π n {d | ∀ i, f (d i).1 = (d i).2} := by
  have hXcard : Fintype.card (ZMod p × ZMod p) = p * p := by
    rw [Fintype.card_prod, ZMod.card]
  have hXpos : 0 < Fintype.card (ZMod p × ZMod p) := by
    rw [hXcard]
    have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
    exact Nat.mul_pos hp hp
  have hnX : n ≤ Fintype.card (ZMod p × ZMod p) := hXcard ▸ hn
  rw [withoutReplacement_zero_empRisk_eq hnX (relabelTask_deterministic π) hS f,
    iid_zero_empErr_eq]
  exact ENNReal.ofReal_le_ofReal
    (descFactorial_div_le_pow hXpos (disagreeCount_le_card f (relabelTarget π)) hnX)

/-- **Strict dominance of `WithoutReplacement` over `IID`:** whenever `2 ≤ n ≤ p²` and `f`
disagrees with `relabelTarget π` on at least one and strictly fewer than `p²` pairs,
without-replacement survival is strictly smaller than IID survival. -/
theorem withoutReplacement_lt_iid_zero_empErr (π : Equiv.Perm (ZMod p)) {n : ℕ}
    (hn2 : 2 ≤ n) (hn : n ≤ p * p)
    {S : Measure (Fin n → (ZMod p × ZMod p) × ZMod p)}
    (hS : Sampling.WithoutReplacement (relabelTask π) S)
    (f : ZMod p × ZMod p → ZMod p)
    (hpos_d : 1 ≤ disagreeCount f (relabelTarget π))
    (hlt_d : disagreeCount f (relabelTarget π) < p * p) :
    S {d | ∀ i, f (d i).1 = (d i).2} <
      iidDatasetLaw p π n {d | ∀ i, f (d i).1 = (d i).2} := by
  have hXcard : Fintype.card (ZMod p × ZMod p) = p * p := by
    rw [Fintype.card_prod, ZMod.card]
  have hXpos : 0 < Fintype.card (ZMod p × ZMod p) := by
    rw [hXcard]
    exact lt_of_lt_of_le (by omega) hlt_d.le
  have hnX : n ≤ Fintype.card (ZMod p × ZMod p) := hXcard ▸ hn
  rw [withoutReplacement_zero_empRisk_eq hnX (relabelTask_deterministic π) hS f,
    iid_zero_empErr_eq]
  set N : ℕ := Fintype.card (ZMod p × ZMod p)
  set k : ℕ := disagreeCount f (relabelTarget π)
  have hk_lt : k < N := hXcard.symm ▸ hlt_d
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hXpos
  have hbase_pos : 0 < 1 - (k : ℝ) / (N : ℝ) := by
    rw [sub_pos, div_lt_one hNR]
    exact_mod_cast hk_lt
  have hlt_real : ((N - k).descFactorial n : ℝ) / (N.descFactorial n : ℝ) <
      (1 - (k : ℝ) / (N : ℝ)) ^ n := by
    have hstep : ∀ m : ℕ, 2 ≤ m → m ≤ N →
        ((N - k).descFactorial m : ℝ) / (N.descFactorial m : ℝ) <
          (1 - (k : ℝ) / (N : ℝ)) ^ m := by
      intro m hm2 hmN
      induction m with
      | zero => omega
      | succ j ih =>
        have hjN : j ≤ N := Nat.le_of_succ_le hmN
        have hNj_pos : (0 : ℝ) < ((N - j : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (Nat.sub_pos_of_lt (Nat.lt_of_succ_le hmN))
        rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul,
          mul_div_mul_comm, pow_succ']
        by_cases hj1 : j = 1
        · subst hj1
          have h1eq : ((N - k).descFactorial 1 : ℝ) / (N.descFactorial 1 : ℝ) =
              1 - (k : ℝ) / (N : ℝ) := by
            simp only [Nat.descFactorial_one]
            rw [Nat.cast_sub hk_lt.le, sub_div, div_self hNR.ne']
          rw [h1eq, pow_one]
          refine mul_lt_mul_of_pos_right ?_ hbase_pos
          by_cases h1lt : 1 < N - k
          · rw [div_lt_iff₀ hNj_pos]
            have h1 : ((N - k - 1 : ℕ) : ℝ) = (N : ℝ) - (k : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega), Nat.cast_sub hk_lt.le, Nat.cast_one]
            have h2 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega), Nat.cast_one]
            rw [h1, h2]
            have hmul : (1 - (k : ℝ) / (N : ℝ)) * ((N : ℝ) - 1) =
                (N : ℝ) - (k : ℝ) - 1 + (k : ℝ) / (N : ℝ) := by
              field_simp [hNR.ne']; ring
            rw [hmul]
            have hk_pos : (0 : ℝ) < (k : ℝ) / (N : ℝ) :=
              div_pos (Nat.cast_pos.mpr (by omega)) hNR
            linarith
          · have hz : N - k - 1 = 0 := by omega
            rw [hz, Nat.cast_zero, zero_div]
            exact hbase_pos
        · have hj2 : 2 ≤ j := by omega
          have ih' := ih hj2 hjN
          have hfac_le : ((N - k - j : ℕ) : ℝ) / ((N - j : ℕ) : ℝ) ≤ 1 - (k : ℝ) / (N : ℝ) := by
            by_cases hjk : j < N - k
            · rw [div_le_iff₀ hNj_pos]
              have h1 : ((N - k - j : ℕ) : ℝ) = (N : ℝ) - (k : ℝ) - (j : ℝ) := by
                rw [Nat.cast_sub (Nat.le_of_lt hjk), Nat.cast_sub hk_lt.le]
              have h2 : ((N - j : ℕ) : ℝ) = (N : ℝ) - (j : ℝ) := Nat.cast_sub hjN
              rw [h1, h2]
              have hmul : (1 - (k : ℝ) / (N : ℝ)) * ((N : ℝ) - (j : ℝ)) =
                  (N : ℝ) - (k : ℝ) - (j : ℝ) + ((k : ℝ) * (j : ℝ)) / (N : ℝ) := by
                field_simp [hNR.ne']; ring
              rw [hmul]
              have hnn : 0 ≤ ((k : ℝ) * (j : ℝ)) / (N : ℝ) := by positivity
              linarith
            · have hz : N - k - j = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_lt hjk)
              rw [hz, Nat.cast_zero, zero_div]
              exact hbase_pos.le
          have hfac_nn : 0 ≤ ((N - k - j : ℕ) : ℝ) / ((N - j : ℕ) : ℝ) := by positivity
          calc ((N - k - j : ℕ) : ℝ) / ((N - j : ℕ) : ℝ) *
                (((N - k).descFactorial j : ℝ) / (N.descFactorial j : ℝ))
              ≤ (1 - (k : ℝ) / (N : ℝ)) *
                (((N - k).descFactorial j : ℝ) / (N.descFactorial j : ℝ)) :=
                mul_le_mul_of_nonneg_right hfac_le (by positivity)
            _ < (1 - (k : ℝ) / (N : ℝ)) * (1 - (k : ℝ) / (N : ℝ)) ^ j :=
                mul_lt_mul_of_pos_left ih' hbase_pos
    exact hstep n hn2 hnX
  exact (ENNReal.ofReal_lt_ofReal_iff (pow_pos hbase_pos n)).mpr hlt_real

/-- **Sharp `Θ(p log p)` distance-stratified exact recovery upper bound under `Sampling.IID`:**
for every `p ≥ 2`, `0 < δ ≤ 1`, and `n ≥ 8 * p * log (4 * p / δ)`, the probability under
`iidDatasetLaw p π n` that ANY incorrect hypothesis `f ∈ hypothesisClass p` (`f ≠ relabelTarget π`)
achieves zero empirical error is at most `δ`. -/
theorem iid_distance_stratified_recovery_bound (hp : 2 ≤ p)
    (π : Equiv.Perm (ZMod p)) {n : ℕ}
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsample : 8 * (p : ℝ) * Real.log (4 * (p : ℝ) / δ) ≤ (n : ℝ)) :
    iidDatasetLaw p π n
        {d | ∃ f ∈ hypothesisClass p, f ≠ relabelTarget π ∧ ∀ i, f (d i).1 = (d i).2} ≤
      ENNReal.ofReal δ := by
  let H : Finset (ZMod p × ZMod p → ZMod p) := Finset.univ.image (relabelTarget (p := p))
  let Hwrong : Finset (ZMod p × ZMod p → ZMod p) := H.filter (fun f => f ≠ relabelTarget π)
  have hsub :
      {d : Fin n → (ZMod p × ZMod p) × ZMod p |
          ∃ f ∈ hypothesisClass p, f ≠ relabelTarget π ∧ ∀ i, f (d i).1 = (d i).2} ⊆
        ⋃ f ∈ Hwrong, {d : Fin n → (ZMod p × ZMod p) × ZMod p | ∀ i, f (d i).1 = (d i).2} := by
    rintro d ⟨f, hfH, hfne, hfit⟩
    have hfmem : f ∈ Hwrong := Finset.mem_filter.mpr
      ⟨by simpa [H, hypothesisClass, Set.mem_range] using hfH, hfne⟩
    exact Set.mem_biUnion hfmem hfit
  calc iidDatasetLaw p π n
        {d | ∃ f ∈ hypothesisClass p, f ≠ relabelTarget π ∧ ∀ i, f (d i).1 = (d i).2}
      ≤ iidDatasetLaw p π n (⋃ f ∈ Hwrong, {d | ∀ i, f (d i).1 = (d i).2}) :=
        measure_mono hsub
    _ ≤ ∑ f ∈ Hwrong, iidDatasetLaw p π n {d | ∀ i, f (d i).1 = (d i).2} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ f ∈ Hwrong, ENNReal.ofReal (Real.exp (-(n : ℝ) * disagreeFrac f (relabelTarget π))) :=
        Finset.sum_le_sum fun f _ => iid_zero_empErr_le_exp π n f
    _ ≤ ENNReal.ofReal δ := stratified_exp_sum_le hp π hδ0 hδ1 hsample

/-- **Exact recovery corollary for zero-error ERM under `Sampling.IID`:** any learner returning a
hypothesis `erm d ∈ hypothesisClass p` fitting the training sample recovers `relabelTarget π`
exactly with probability at least `1 - δ` once `n ≥ 8 * p * log (4 * p / δ)`. -/
theorem iid_erm_exact_recovery_bound (hp : 2 ≤ p) (π : Equiv.Perm (ZMod p)) {n : ℕ}
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsample : 8 * (p : ℝ) * Real.log (4 * (p : ℝ) / δ) ≤ (n : ℝ))
    (erm : (Fin n → (ZMod p × ZMod p) × ZMod p) → (ZMod p × ZMod p → ZMod p))
    (herm_mem : ∀ d, erm d ∈ hypothesisClass p)
    (herm_fit : ∀ d, (∀ i, (d i).2 = relabelTarget π (d i).1) →
      ∀ i, erm d (d i).1 = (d i).2) :
    iidDatasetLaw p π n {d | erm d ≠ relabelTarget π} ≤ ENNReal.ofReal δ := by
  have hsub : {d : Fin n → (ZMod p × ZMod p) × ZMod p |
        (∀ i, (d i).2 = relabelTarget π (d i).1) ∧ erm d ≠ relabelTarget π} ⊆
      {d | ∃ f ∈ hypothesisClass p, f ≠ relabelTarget π ∧ ∀ i, f (d i).1 = (d i).2} := by
    rintro d ⟨hreal, hne⟩
    exact ⟨erm d, herm_mem d, hne, herm_fit d hreal⟩
  have hfull : iidDatasetLaw p π n {d | ¬ ∀ i, (d i).2 = relabelTarget π (d i).1} = 0 := by
    rw [iidDatasetLaw_eq_map,
      Measure.map_apply (measurable_of_countable _) (Set.toFinite _).measurableSet]
    have hempty : (fun x : Fin n → ZMod p × ZMod p => fun i => (x i, relabelTarget π (x i))) ⁻¹'
        {d | ¬ ∀ i, (d i).2 = relabelTarget π (d i).1} = ∅ := by
      ext x; simp
    rw [hempty, measure_empty]
  have hcov : {d : Fin n → (ZMod p × ZMod p) × ZMod p | erm d ≠ relabelTarget π} ⊆
      {d | (∀ i, (d i).2 = relabelTarget π (d i).1) ∧ erm d ≠ relabelTarget π} ∪
        {d | ¬ ∀ i, (d i).2 = relabelTarget π (d i).1} := by
    intro d hd
    by_cases hr : ∀ i, (d i).2 = relabelTarget π (d i).1
    · exact Or.inl ⟨hr, hd⟩
    · exact Or.inr hr
  calc iidDatasetLaw p π n {d | erm d ≠ relabelTarget π}
      ≤ iidDatasetLaw p π n ({d | (∀ i, (d i).2 = relabelTarget π (d i).1) ∧ erm d ≠ relabelTarget π} ∪
          {d | ¬ ∀ i, (d i).2 = relabelTarget π (d i).1}) := measure_mono hcov
    _ ≤ iidDatasetLaw p π n {d | (∀ i, (d i).2 = relabelTarget π (d i).1) ∧ erm d ≠ relabelTarget π} +
          iidDatasetLaw p π n {d | ¬ ∀ i, (d i).2 = relabelTarget π (d i).1} := measure_union_le _ _
    _ = iidDatasetLaw p π n {d | (∀ i, (d i).2 = relabelTarget π (d i).1) ∧ erm d ≠ relabelTarget π} := by
        rw [hfull, add_zero]
    _ ≤ iidDatasetLaw p π n
          {d | ∃ f ∈ hypothesisClass p, f ≠ relabelTarget π ∧ ∀ i, f (d i).1 = (d i).2} :=
        measure_mono hsub
    _ ≤ ENNReal.ofReal δ := iid_distance_stratified_recovery_bound hp π hδ0 hδ1 hsample

/-- Exact negative correlation for IID avoiding-touch-set probabilities: for `p ≥ 6`, `t = 3p - 3`,
and `2t - 6 ≤ s ≤ p²`, `(1 - s / p²)^n ≤ ((1 - t / p²)^n)^2`. -/
theorem iid_touchSet_neg_corr {p n s : ℕ} (hp : 6 ≤ p)
    (hs1 : 2 * (3 * p - 3) - 6 ≤ s) (hs2 : s ≤ p * p) :
    (1 - (s : ℝ) / ((p * p : ℕ) : ℝ)) ^ n ≤
      ((1 - ((3 * p - 3 : ℕ) : ℝ) / ((p * p : ℕ) : ℝ)) ^ n) ^ 2 := by
  let N : ℕ := p * p
  let t : ℕ := 3 * p - 3
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
  have hbase_nn : 0 ≤ 1 - (s : ℝ) / (N : ℝ) := by
    rw [sub_nonneg, div_le_one hN_pos]
    exact_mod_cast hs2
  have h1 : 1 - (s : ℝ) / (N : ℝ) ≤ (1 - (t : ℝ) / (N : ℝ)) ^ 2 := by
    have ht_eq : (t : ℝ) = 3 * (p : ℝ) - 3 := by
      have h3p : 3 ≤ 3 * p := by omega
      simpa [t] using Nat.cast_sub (R := ℝ) h3p
    have hsR : 2 * (t : ℝ) - 6 ≤ (s : ℝ) := by
      have hnat : 2 * t ≤ s + 6 := by omega
      have hR : 2 * (t : ℝ) ≤ (s : ℝ) + 6 := by exact_mod_cast hnat
      linarith
    have hN_eq : (N : ℝ) = (p : ℝ) * (p : ℝ) := by exact_mod_cast rfl
    have hp6 : (6 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have h6N : 6 * (N : ℝ) ≤ (t : ℝ) ^ 2 := by
      rw [hN_eq, ht_eq]
      nlinarith
    have hmul : (1 - (s : ℝ) / (N : ℝ)) * (N : ℝ) ^ 2 ≤
        ((1 - (t : ℝ) / (N : ℝ)) ^ 2) * (N : ℝ) ^ 2 := by
      have hL : (1 - (s : ℝ) / (N : ℝ)) * (N : ℝ) ^ 2 = (N : ℝ) ^ 2 - (s : ℝ) * (N : ℝ) := by
        field_simp [hN_pos.ne']
      have hR : ((1 - (t : ℝ) / (N : ℝ)) ^ 2) * (N : ℝ) ^ 2 =
          (N : ℝ) ^ 2 - 2 * (t : ℝ) * (N : ℝ) + (t : ℝ) ^ 2 := by
        field_simp [hN_pos.ne']; ring
      rw [hL, hR]
      nlinarith
    exact le_of_mul_le_mul_right hmul (pow_pos hN_pos 2)
  calc (1 - (s : ℝ) / (N : ℝ)) ^ n
      ≤ ((1 - (t : ℝ) / (N : ℝ)) ^ 2) ^ n := pow_le_pow_left₀ hbase_nn h1 n
    _ = ((1 - (t : ℝ) / (N : ℝ)) ^ n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]

/-- The finite set of symbols in `ZMod p` that never appear in any input coordinate or label of a
dataset `d : Fin n → (ZMod p × ZMod p) × ZMod p`. Depends purely on the observed dataset `d`. -/
def absentTokens {p n : ℕ} [NeZero p] (d : Fin n → (ZMod p × ZMod p) × ZMod p) : Finset (ZMod p) :=
  Finset.univ.filter (fun u => ∀ i : Fin n, (d i).1.1 ≠ u ∧ (d i).1.2 ≠ u ∧ (d i).2 ≠ u)

/-- Under `iidDatasetLaw p π n`, for `p ≥ 17` and `n ≤ (p / 12) * log (p - 1)`, with probability
at least `1 / 2` at least two tokens of `ZMod p` never appear in any training pair or label. -/
theorem iid_absent_tokens_ge_two_prob (hp : 17 ≤ p)
    (π : Equiv.Perm (ZMod p)) {n : ℕ}
    (hn_small : (n : ℝ) ≤ (p : ℝ) / 12 * Real.log ((p - 1 : ℕ) : ℝ)) :
    ENNReal.ofReal (1 / 2) ≤
      iidDatasetLaw p π n {d | 2 ≤ (absentTokens d).card} := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hXcard : Fintype.card (ZMod p × ZMod p) = p * p := by
    rw [Fintype.card_prod, ZMod.card]
  let S0 : Finset (ZMod p) := Finset.univ.erase (π 0)
  have hS0_card : S0.card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  let Ω : Finset (Fin n → ZMod p × ZMod p) := Finset.univ
  have hΩ_card : Ω.card = (p * p) ^ n := by
    rw [Finset.card_univ, Fintype.card_fun, hXcard, Fintype.card_fin]
  have hΩ_pos : (0 : ℝ) < (Ω.card : ℝ) := by
    rw [hΩ_card]
    positivity
  let absent : ZMod p → (Fin n → ZMod p × ZMod p) → Prop :=
    fun u x => ∀ i : Fin n, x i ∉ touchSet π u
  let W : (Fin n → ZMod p × ZMod p) → ℕ :=
    fun x => (S0.filter (fun u => absent u x)).card
  -- Counting functions `Fin n → ZMod p × ZMod p` avoiding a subset `E`.
  have hcard_avoid : ∀ E : Finset (ZMod p × ZMod p),
      (Ω.filter (fun x => ∀ i, x i ∉ E)).card = (p * p - E.card) ^ n := by
    intro E
    have heq : Fintype.card {x : Fin n → ZMod p × ZMod p // ∀ i, x i ∉ E} =
        Fintype.card (Fin n → {a : ZMod p × ZMod p // a ∉ E}) :=
      Fintype.card_congr
        { toFun := fun x => fun i => ⟨x.1 i, x.2 i⟩
          invFun := fun f => ⟨fun i => (f i).1, fun i => (f i).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hsub : Fintype.card {a : ZMod p × ZMod p // a ∉ E} = p * p - E.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, hXcard]
    change (Finset.univ.filter (fun x : Fin n → ZMod p × ZMod p => ∀ i, x i ∉ E)).card = _
    rw [← Fintype.card_subtype, heq, Fintype.card_fun, hsub, Fintype.card_fin]
  have hfrac_avoid : ∀ E : Finset (ZMod p × ZMod p),
      ((Ω.filter (fun x => ∀ i, x i ∉ E)).card : ℝ) / (Ω.card : ℝ) =
        (1 - (E.card : ℝ) / ((p * p : ℕ) : ℝ)) ^ n := by
    intro E
    rw [hcard_avoid E, hΩ_card, Nat.cast_pow, Nat.cast_pow, ← div_pow]
    have hE_le : E.card ≤ p * p := by
      calc E.card ≤ (Finset.univ : Finset (ZMod p × ZMod p)).card := Finset.card_le_univ _
        _ = p * p := by rw [Finset.card_univ, hXcard]
    have hpp_pos : (0 : ℝ) < ((p * p : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
    rw [Nat.cast_sub hE_le, sub_div, div_self hpp_pos.ne']
  let q : ℝ := (1 - ((3 * p - 3 : ℕ) : ℝ) / ((p * p : ℕ) : ℝ)) ^ n
  have hsingle : ∀ u ∈ S0,
      ((Ω.filter (fun x => absent u x)).card : ℝ) / (Ω.card : ℝ) = q := by
    intro u hu
    have hu_ne : u ≠ π 0 := (Finset.mem_erase.mp hu).1
    rw [hfrac_avoid (touchSet π u), card_touchSet_eq π hu_ne]
  have hpair : ∀ u ∈ S0, ∀ v ∈ S0, u ≠ v →
      ((Ω.filter (fun x => absent u x ∧ absent v x)).card : ℝ) / (Ω.card : ℝ) ≤ q ^ 2 := by
    intro u hu v hv huv
    have hu_ne : u ≠ π 0 := (Finset.mem_erase.mp hu).1
    have hv_ne : v ≠ π 0 := (Finset.mem_erase.mp hv).1
    let E : Finset (ZMod p × ZMod p) := touchSet π u ∪ touchSet π v
    have heq : Ω.filter (fun x => absent u x ∧ absent v x) = Ω.filter (fun x => ∀ i, x i ∉ E) := by
      ext x
      simp only [Finset.mem_filter, absent, E, Finset.mem_union, not_or]
      constructor
      · rintro ⟨hx, h1, h2⟩; exact ⟨hx, fun i => ⟨h1 i, h2 i⟩⟩
      · rintro ⟨hx, h⟩; exact ⟨hx, fun i => (h i).1, fun i => (h i).2⟩
    have hE_ge : 2 * (3 * p - 3) - 6 ≤ E.card := by
      have h1 : E.card + (touchSet π u ∩ touchSet π v).card =
          (touchSet π u).card + (touchSet π v).card :=
        Finset.card_union_add_card_inter (touchSet π u) (touchSet π v)
      have h2 := card_touchSet_eq π hu_ne
      have h3 := card_touchSet_eq π hv_ne
      have h4 := card_touchSet_inter_le π huv
      omega
    have hE_le : E.card ≤ p * p := by
      calc E.card ≤ (Finset.univ : Finset (ZMod p × ZMod p)).card := Finset.card_le_univ _
        _ = p * p := by rw [Finset.card_univ, hXcard]
    rw [heq, hfrac_avoid E]
    exact iid_touchSet_neg_corr (by omega) hE_ge hE_le
  -- First and second moments of `W` over `Ω`.
  let μ : ℝ := ((p - 1 : ℕ) : ℝ) * q
  have hsum1 : ∑ x ∈ Ω, (W x : ℝ) = (Ω.card : ℝ) * μ := by
    have h1 : ∑ x ∈ Ω, (W x : ℝ) =
        ∑ u ∈ S0, ((Ω.filter (fun x => absent u x)).card : ℝ) := by
      have hW_ind : ∀ x : Fin n → ZMod p × ZMod p,
          (W x : ℝ) = ∑ u ∈ S0, (if absent u x then (1 : ℝ) else 0) := fun x => by
        dsimp only [W]; rw [Finset.sum_boole]
      simp_rw [hW_ind]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => by rw [Finset.sum_boole]
    rw [h1]
    have hterm : ∀ u ∈ S0, ((Ω.filter (fun x => absent u x)).card : ℝ) = (Ω.card : ℝ) * q := by
      intro u hu
      have hs := hsingle u hu
      rw [div_eq_iff hΩ_pos.ne'] at hs
      linarith
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hS0_card, nsmul_eq_mul]
    ring
  have hsum2 : ∑ x ∈ Ω, ((W x : ℝ) ^ 2) ≤ (Ω.card : ℝ) * (μ + μ ^ 2) := by
    have h2 : ∑ x ∈ Ω, ((W x : ℝ) ^ 2) =
        ∑ u ∈ S0, ∑ v ∈ S0, ((Ω.filter (fun x => absent u x ∧ absent v x)).card : ℝ) := by
      have hWsq : ∀ x : Fin n → ZMod p × ZMod p,
          (W x : ℝ) ^ 2 =
            ∑ u ∈ S0, ∑ v ∈ S0, (if absent u x ∧ absent v x then (1 : ℝ) else 0) := by
        intro x
        have hW_ind : (W x : ℝ) = ∑ u ∈ S0, (if absent u x then (1 : ℝ) else 0) := by
          dsimp only [W]; rw [Finset.sum_boole]
        rw [sq, hW_ind, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hu : absent u x <;> by_cases hv : absent v x <;> simp [hu, hv]
      simp_rw [hWsq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => by rw [Finset.sum_boole]
    rw [h2]
    have hinner : ∀ u ∈ S0,
        ∑ v ∈ S0, ((Ω.filter (fun x => absent u x ∧ absent v x)).card : ℝ) ≤
          (Ω.card : ℝ) * (q + ((p - 1 : ℕ) : ℝ) * q ^ 2) := by
      intro u hu
      have hterm : ∀ v ∈ S0,
          ((Ω.filter (fun x => absent u x ∧ absent v x)).card : ℝ) ≤
            (if v = u then (Ω.card : ℝ) * q else (Ω.card : ℝ) * q ^ 2) := by
        intro v hv
        by_cases hvu : v = u
        · subst hvu
          simp only [↓reduceIte, and_self]
          have hs := hsingle v hv
          rw [div_eq_iff hΩ_pos.ne'] at hs
          linarith
        · simp only [hvu, ↓reduceIte]
          have hpv := hpair u hu v hv (Ne.symm hvu)
          rw [div_le_iff₀ hΩ_pos] at hpv
          linarith
      calc ∑ v ∈ S0, ((Ω.filter (fun x => absent u x ∧ absent v x)).card : ℝ)
          ≤ ∑ v ∈ S0, (if v = u then (Ω.card : ℝ) * q else (Ω.card : ℝ) * q ^ 2) :=
            Finset.sum_le_sum hterm
        _ ≤ ∑ v ∈ S0, ((if v = u then (Ω.card : ℝ) * q else 0) + (Ω.card : ℝ) * q ^ 2) := by
            refine Finset.sum_le_sum fun v _ => ?_
            by_cases hvu : v = u
            · simp only [hvu, ↓reduceIte]
              exact le_add_of_nonneg_right (by positivity)
            · simp only [hvu, ↓reduceIte, zero_add, le_refl]
        _ = (∑ v ∈ S0, if v = u then (Ω.card : ℝ) * q else 0) +
              ∑ _v ∈ S0, (Ω.card : ℝ) * q ^ 2 := Finset.sum_add_distrib
        _ = (Ω.card : ℝ) * q + (S0.card : ℝ) * ((Ω.card : ℝ) * q ^ 2) := by
            rw [Finset.sum_ite_eq' S0 u, ite_eq_left_iff.mpr (fun h => absurd hu h),
              Finset.sum_const, nsmul_eq_mul]
        _ = (Ω.card : ℝ) * (q + ((p - 1 : ℕ) : ℝ) * q ^ 2) := by
            rw [hS0_card]; ring
    calc ∑ u ∈ S0, ∑ v ∈ S0, ((Ω.filter (fun x => absent u x ∧ absent v x)).card : ℝ)
        ≤ ∑ _u ∈ S0, (Ω.card : ℝ) * (q + ((p - 1 : ℕ) : ℝ) * q ^ 2) :=
          Finset.sum_le_sum hinner
      _ = (S0.card : ℝ) * ((Ω.card : ℝ) * (q + ((p - 1 : ℕ) : ℝ) * q ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (Ω.card : ℝ) * (μ + μ ^ 2) := by
          rw [hS0_card]; dsimp only [μ]; ring
  -- Lower bound `μ ≥ 4` from `n ≤ (p / 12) * log (p - 1)` and `p ≥ 17`.
  have hμ_ge4 : 4 ≤ μ := by
    have hq_ge : Real.exp (-6 * (n : ℝ) / (p : ℝ)) ≤ q := by
      have h3p : 3 / (p : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hp_pos (by norm_num)]
        have : (17 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
        linarith
      have hexp1 : Real.exp (-6 / (p : ℝ)) ≤ 1 - 3 / (p : ℝ) := by
        have h := exp_neg_two_mul_le_one_sub (by positivity : 0 ≤ 3 / (p : ℝ)) h3p
        simpa [show -2 * (3 / (p : ℝ)) = -6 / (p : ℝ) by ring] using h
      have h13 : 1 - 3 / (p : ℝ) ≤ 1 - ((3 * p - 3 : ℕ) : ℝ) / ((p * p : ℕ) : ℝ) := by
        have hle : ((3 * p - 3 : ℕ) : ℝ) / ((p * p : ℕ) : ℝ) ≤ 3 / (p : ℝ) := by
          rw [Nat.cast_mul, div_le_div_iff₀ (mul_pos hp_pos hp_pos) hp_pos]
          have hsub : ((3 * p - 3 : ℕ) : ℝ) = 3 * (p : ℝ) - 3 := by
            simpa using Nat.cast_sub (R := ℝ) (show 3 ≤ 3 * p by omega)
          rw [hsub]
          nlinarith
        linarith
      calc Real.exp (-6 * (n : ℝ) / (p : ℝ))
          = (Real.exp (-6 / (p : ℝ))) ^ n := by
            rw [← Real.exp_nat_mul]
            congr 1; ring
        _ ≤ (1 - ((3 * p - 3 : ℕ) : ℝ) / ((p * p : ℕ) : ℝ)) ^ n :=
            pow_le_pow_left₀ (Real.exp_nonneg _) (hexp1.trans h13) n
    have harg : -((1 / 2 : ℝ) * Real.log ((p - 1 : ℕ) : ℝ)) ≤ -6 * (n : ℝ) / (p : ℝ) := by
      have h1 : 6 * (n : ℝ) / (p : ℝ) ≤ (1 / 2 : ℝ) * Real.log ((p - 1 : ℕ) : ℝ) := by
        rw [div_le_iff₀ hp_pos]
        linarith
      have hneg : -6 * (n : ℝ) / (p : ℝ) = -(6 * (n : ℝ) / (p : ℝ)) := by ring
      rw [hneg]
      linarith
    have hq_sqrt : 1 / Real.sqrt ((p - 1 : ℕ) : ℝ) ≤ q := by
      calc 1 / Real.sqrt ((p - 1 : ℕ) : ℝ)
          = Real.exp (-((1 / 2 : ℝ) * Real.log ((p - 1 : ℕ) : ℝ))) := by
            rw [Real.exp_neg, mul_comm (1 / 2 : ℝ), ← Real.rpow_def_of_pos hp1_pos,
              Real.sqrt_eq_rpow, one_div]
        _ ≤ Real.exp (-6 * (n : ℝ) / (p : ℝ)) := Real.exp_le_exp.mpr harg
        _ ≤ q := hq_ge
    have hsqrt_ge4 : (4 : ℝ) ≤ Real.sqrt ((p - 1 : ℕ) : ℝ) := by
      have h16 : (16 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by
        have : 16 ≤ p - 1 := by omega
        exact_mod_cast this
      calc (4 : ℝ) = Real.sqrt (4 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ = Real.sqrt 16 := by norm_num
        _ ≤ Real.sqrt ((p - 1 : ℕ) : ℝ) := Real.sqrt_le_sqrt h16
    calc (4 : ℝ) ≤ Real.sqrt ((p - 1 : ℕ) : ℝ) := hsqrt_ge4
      _ = ((p - 1 : ℕ) : ℝ) * (1 / Real.sqrt ((p - 1 : ℕ) : ℝ)) := by
          have hsq : Real.sqrt ((p - 1 : ℕ) : ℝ) * Real.sqrt ((p - 1 : ℕ) : ℝ) =
              ((p - 1 : ℕ) : ℝ) := Real.mul_self_sqrt hp1_pos.le
          have hspos : 0 < Real.sqrt ((p - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hp1_pos
          field_simp [hspos.ne']
          linarith
      _ ≤ ((p - 1 : ℕ) : ℝ) * q := mul_le_mul_of_nonneg_left hq_sqrt hp1_pos.le
  -- Chebyshev bound: `Ωgood.card / Ω.card ≥ 1 / 2`.
  have hvar : ∑ x ∈ Ω, ((W x : ℝ) - μ) ^ 2 ≤ (Ω.card : ℝ) * μ := by
    have hexpand : ∑ x ∈ Ω, ((W x : ℝ) - μ) ^ 2 =
        (∑ x ∈ Ω, (W x : ℝ) ^ 2) - 2 * μ * (∑ x ∈ Ω, (W x : ℝ)) + (Ω.card : ℝ) * μ ^ 2 := by
      have hpt : ∀ x : Fin n → ZMod p × ZMod p,
          ((W x : ℝ) - μ) ^ 2 = (W x : ℝ) ^ 2 - 2 * μ * (W x : ℝ) + μ ^ 2 := fun x => by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul]
    rw [hexpand, hsum1]
    linarith
  let Ωbad : Finset (Fin n → ZMod p × ZMod p) := Ω.filter (fun x => W x ≤ 1)
  let Ωgood : Finset (Fin n → ZMod p × ZMod p) := Ω.filter (fun x => 2 ≤ W x)
  have hpart_Ω : Ωbad.card + Ωgood.card = Ω.card := by
    have hnot : Ωgood = Ω.filter (fun x => ¬ W x ≤ 1) := by
      ext x
      simp only [Ωgood, Finset.mem_filter]
      constructor
      · rintro ⟨hx, h2⟩; exact ⟨hx, by omega⟩
      · rintro ⟨hx, hnot1⟩; exact ⟨hx, by omega⟩
    rw [hnot]
    exact Finset.card_filter_add_card_filter_not _
  have hcheb : (Ωbad.card : ℝ) * (μ - 1) ^ 2 ≤ (Ω.card : ℝ) * μ := by
    calc (Ωbad.card : ℝ) * (μ - 1) ^ 2
        = ∑ _x ∈ Ωbad, (μ - 1) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ Ωbad, ((W x : ℝ) - μ) ^ 2 := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hw1 : (W x : ℝ) ≤ 1 := by exact_mod_cast (Finset.mem_filter.mp hx).2
          have hdiff : μ - 1 ≤ μ - (W x : ℝ) := by linarith
          have hsq : (μ - 1) ^ 2 ≤ (μ - (W x : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by linarith) hdiff 2
          linarith [show ((W x : ℝ) - μ) ^ 2 = (μ - (W x : ℝ)) ^ 2 by ring]
      _ ≤ ∑ x ∈ Ω, ((W x : ℝ) - μ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => sq_nonneg _)
      _ ≤ (Ω.card : ℝ) * μ := hvar
  have hhalf_good : (1 / 2 : ℝ) ≤ (Ωgood.card : ℝ) / (Ω.card : ℝ) := by
    have h2μ : 2 * μ ≤ (μ - 1) ^ 2 := by nlinarith
    have hbad2 : 2 * (Ωbad.card : ℝ) ≤ (Ω.card : ℝ) := by
      have h1 : (Ωbad.card : ℝ) * (2 * μ) ≤ (Ω.card : ℝ) * μ := by
        calc (Ωbad.card : ℝ) * (2 * μ)
            ≤ (Ωbad.card : ℝ) * (μ - 1) ^ 2 :=
              mul_le_mul_of_nonneg_left h2μ (Nat.cast_nonneg _)
          _ ≤ (Ω.card : ℝ) * μ := hcheb
      have hμ_pos : 0 < μ := by linarith
      nlinarith
    have hpartR : (Ωbad.card : ℝ) + (Ωgood.card : ℝ) = (Ω.card : ℝ) := by exact_mod_cast hpart_Ω
    rw [le_div_iff₀ hΩ_pos]
    linarith
  -- Push down to `iidDatasetLaw p π n`.
  have hpre_sub : {x : Fin n → ZMod p × ZMod p | 2 ≤ W x} ⊆
      (fun x : Fin n → ZMod p × ZMod p => fun i => (x i, relabelTarget π (x i))) ⁻¹'
        {d | 2 ≤ (absentTokens d).card} := by
    intro x hx
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hx ⊢
    have hsub_fin : S0.filter (fun u => absent u x) ⊆
        absentTokens (fun i => (x i, relabelTarget π (x i))) := by
      intro u hu
      have hu_abs : absent u x := (Finset.mem_filter.mp hu).2
      rw [absentTokens, Finset.mem_filter]
      refine ⟨Finset.mem_univ u, fun i => ?_⟩
      have hui := hu_abs i
      simp only [touchSet, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hui
      exact hui
    exact hx.trans (Finset.card_le_card hsub_fin)
  rw [iidDatasetLaw_eq_map, pi_uniformOn_eq_uniformOn,
    Measure.map_apply (measurable_of_countable _) (Set.toFinite _).measurableSet]
  have hprob_good :
      uniformOn (Set.univ : Set (Fin n → ZMod p × ZMod p)) {x | 2 ≤ W x} =
        ENNReal.ofReal ((Ωgood.card : ℝ) / (Ω.card : ℝ)) := by
    have hset : {x : Fin n → ZMod p × ZMod p | 2 ≤ W x} = (Ωgood : Set _) := by
      ext x; simp [Ωgood, Ω]
    rw [uniformOn_univ, hset, Measure.count_apply_finset, Fintype.card_fun, hXcard,
      Fintype.card_fin, ← hΩ_card, ENNReal.ofReal_div_of_pos hΩ_pos, ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast]
  calc ENNReal.ofReal (1 / 2)
      ≤ ENNReal.ofReal ((Ωgood.card : ℝ) / (Ω.card : ℝ)) := ENNReal.ofReal_le_ofReal hhalf_good
    _ = uniformOn (Set.univ : Set (Fin n → ZMod p × ZMod p)) {x | 2 ≤ W x} := hprob_good.symm
    _ ≤ uniformOn (Set.univ : Set (Fin n → ZMod p × ZMod p))
          ((fun x i => (x i, relabelTarget π (x i))) ⁻¹' {d | 2 ≤ (absentTokens d).card}) :=
        measure_mono hpre_sub

/-- **Matching `Ω(p log p)` IID missing-symbol / coupon-collector lower bound:** for `p ≥ 17` and
`n ≤ (p / 12) * log (p - 1)`, with probability at least `1 / 2` under `iidDatasetLaw p π n` there
exists a distinct hypothesis `f ∈ hypothesisClass p` (`f ≠ relabelTarget π`) that agrees 100%
with the observed training sample. -/
theorem iid_recovery_lower_bound_missing_symbol (hp : 17 ≤ p)
    (π : Equiv.Perm (ZMod p)) {n : ℕ}
    (hn_small : (n : ℝ) ≤ (p : ℝ) / 12 * Real.log ((p - 1 : ℕ) : ℝ)) :
    ENNReal.ofReal (1 / 2) ≤
      iidDatasetLaw p π n
        {d | ∃ f ∈ hypothesisClass p, f ≠ relabelTarget π ∧ ∀ i, f (d i).1 = (d i).2} := by
  have hreal_zero : iidDatasetLaw p π n {d | ¬ ∀ i, (d i).2 = relabelTarget π (d i).1} = 0 := by
    rw [iidDatasetLaw_eq_map,
      Measure.map_apply (measurable_of_countable _) (Set.toFinite _).measurableSet]
    have hempty : (fun x : Fin n → ZMod p × ZMod p => fun i => (x i, relabelTarget π (x i))) ⁻¹'
        {d | ¬ ∀ i, (d i).2 = relabelTarget π (d i).1} = ∅ := by
      ext x; simp
    rw [hempty, measure_empty]
  have hsub : {d : Fin n → (ZMod p × ZMod p) × ZMod p |
        2 ≤ (absentTokens d).card ∧ ∀ i, (d i).2 = relabelTarget π (d i).1} ⊆
      {d | ∃ f ∈ hypothesisClass p, f ≠ relabelTarget π ∧ ∀ i, f (d i).1 = (d i).2} := by
    rintro d ⟨h2, hreal⟩
    have h1lt : 1 < (absentTokens d).card := by omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h1lt
    have hu_not : ∀ i : Fin n, (d i).1 ∉ touchSet π u := by
      intro i hmem
      rw [absentTokens, Finset.mem_filter] at hu
      have hu' := hu.2 i
      rw [touchSet, Finset.mem_filter] at hmem
      rcases hmem.2 with h1 | h2 | h3
      · exact hu'.1 h1
      · exact hu'.2.1 h2
      · exact hu'.2.2 ((hreal i).trans h3)
    have hv_not : ∀ i : Fin n, (d i).1 ∉ touchSet π v := by
      intro i hmem
      rw [absentTokens, Finset.mem_filter] at hv
      have hv' := hv.2 i
      rw [touchSet, Finset.mem_filter] at hmem
      rcases hmem.2 with h1 | h2 | h3
      · exact hv'.1 h1
      · exact hv'.2.1 h2
      · exact hv'.2.2 ((hreal i).trans h3)
    refine ⟨relabelTarget (Equiv.swap u v * π), ⟨Equiv.swap u v * π, rfl⟩,
      swap_relabelTarget_ne (by omega) π huv, ?_⟩
    intro i
    rw [hreal i]
    exact swap_agrees_on_missing_symbols π (fun j => (d j).1) hu_not hv_not i
  have hcov : {d : Fin n → (ZMod p × ZMod p) × ZMod p | 2 ≤ (absentTokens d).card} ⊆
      {d | 2 ≤ (absentTokens d).card ∧ ∀ i, (d i).2 = relabelTarget π (d i).1} ∪
        {d | ¬ ∀ i, (d i).2 = relabelTarget π (d i).1} := by
    intro d hd
    by_cases hr : ∀ i, (d i).2 = relabelTarget π (d i).1
    · exact Or.inl ⟨hd, hr⟩
    · exact Or.inr hr
  calc ENNReal.ofReal (1 / 2)
      ≤ iidDatasetLaw p π n {d | 2 ≤ (absentTokens d).card} :=
        iid_absent_tokens_ge_two_prob hp π hn_small
    _ ≤ iidDatasetLaw p π n
          ({d | 2 ≤ (absentTokens d).card ∧ ∀ i, (d i).2 = relabelTarget π (d i).1} ∪
            {d | ¬ ∀ i, (d i).2 = relabelTarget π (d i).1}) := measure_mono hcov
    _ ≤ iidDatasetLaw p π n
            {d | 2 ≤ (absentTokens d).card ∧ ∀ i, (d i).2 = relabelTarget π (d i).1} +
          iidDatasetLaw p π n {d | ¬ ∀ i, (d i).2 = relabelTarget π (d i).1} :=
        measure_union_le _ _
    _ = iidDatasetLaw p π n
          {d | 2 ≤ (absentTokens d).card ∧ ∀ i, (d i).2 = relabelTarget π (d i).1} := by
        rw [hreal_zero, add_zero]
    _ ≤ iidDatasetLaw p π n
          {d | ∃ f ∈ hypothesisClass p, f ≠ relabelTarget π ∧ ∀ i, f (d i).1 = (d i).2} :=
        measure_mono hsub

end Regime2IID

/-! ## Section 3: Regime 3 — `Sampling.Contaminated` (Huber contamination) -/

section Regime3Contaminated

/-! ### 3A: Total variation bounds for Huber mixtures and product dataset laws -/

section ProductTV

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- **Exact 1-sample Huber mixture TV identity:** for probability measures `ρ, Q` and `ε ≤ 1`,
`tvDist ρ ((1 - ε) • ρ + ε • Q) = ε * tvDist ρ Q`. -/
theorem tvDist_huber_mixture_eq (ρ Q : Measure α)
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure Q] {ε : ℝ≥0∞} (hε : ε ≤ 1) :
    Probability.tvDist ρ ((1 - ε) • ρ + ε • Q) = ε * Probability.tvDist ρ Q := by
  have hε_top : ε ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hε
  have h1ε_top : 1 - ε ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hεR : 0 ≤ ε.toReal := ENNReal.toReal_nonneg
  rw [Probability.tvDist, Probability.tvDist, ENNReal.mul_iSup]
  refine iSup_congr fun s => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun hs => ?_
  have hmix : (((1 - ε) • ρ + ε • Q) s).toReal =
      (1 - ε.toReal) * (ρ s).toReal + ε.toReal * (Q s).toReal := by
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_add (ENNReal.mul_ne_top h1ε_top (measure_ne_top ρ s))
        (ENNReal.mul_ne_top hε_top (measure_ne_top Q s)),
      ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_sub_of_le hε ENNReal.one_ne_top, ENNReal.toReal_one]
  have hdiff : (ρ s).toReal - (((1 - ε) • ρ + ε • Q) s).toReal =
      ε.toReal * ((ρ s).toReal - (Q s).toReal) := by
    rw [hmix]; ring
  rw [hdiff, abs_mul, abs_of_nonneg hεR, ENNReal.ofReal_mul hεR, ENNReal.ofReal_toReal hε_top]

/-- **1-sample Huber mixture TV bound:** under `GuardedContaminated ρ Q ε S`, the 1-sample TV
distance between clean law `ρ` and contaminated mixture `(1 - ε) • ρ + ε • Q` is at most `ε`. -/
theorem tvDist_contaminated_one_le {X Y : Type*} {n : ℕ} [MeasurableSpace X] [MeasurableSpace Y]
    {ρ Q : Measure (X × Y)} {ε : ℝ≥0∞} {S : Measure (Fin n → X × Y)}
    (h : GuardedContaminated ρ Q ε S) :
    Probability.tvDist ρ ((1 - ε) • ρ + ε • Q) ≤ ε := by
  have := h.prob_clean
  have := h.prob_noise
  rw [tvDist_huber_mixture_eq ρ Q h.eps_le_one]
  calc ε * Probability.tvDist ρ Q ≤ ε * 1 := mul_le_mul_of_nonneg_left (tvDist_le_one ρ Q) zero_le
    _ = ε := mul_one ε

/-- Product TV bound in the first coordinate: `tvDist (μ₁.prod μ₂) (ν₁.prod μ₂) ≤ tvDist μ₁ ν₁`. -/
private theorem tvDist_prod_left_le (μ₁ ν₁ : Measure α) (μ₂ : Measure β)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁] [IsProbabilityMeasure μ₂] :
    Probability.tvDist (μ₁.prod μ₂) (ν₁.prod μ₂) ≤ Probability.tvDist μ₁ ν₁ := by
  refine iSup₂_le fun s hs => ?_
  let f : α → ℝ := fun x => (μ₂ (Prod.mk x ⁻¹' s)).toReal
  have hf_meas : Measurable f := (measurable_measure_prodMk_left hs).ennreal_toReal
  have hf0 : ∀ x, 0 ≤ f x := fun _ => ENNReal.toReal_nonneg
  have hf1 : ∀ x, f x ≤ 1 := fun x =>
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := μ₂))
  have hprod_toReal : ∀ (P : Measure α) [IsProbabilityMeasure P],
      ((P.prod μ₂) s).toReal = ∫ x, f x ∂P := by
    intro P _
    rw [Measure.prod_apply hs]
    have hint : Integrable f P :=
      Integrable.of_bound hf_meas.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hf0 x)]; exact hf1 x)
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf0)
      hint.aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun x => ?_
    exact (ENNReal.ofReal_toReal (measure_ne_top μ₂ _)).symm
  rw [hprod_toReal μ₁, hprod_toReal ν₁]
  calc ENNReal.ofReal |∫ x, f x ∂μ₁ - ∫ x, f x ∂ν₁|
      ≤ ENNReal.ofReal (Probability.tvDist μ₁ ν₁).toReal :=
        ENNReal.ofReal_le_ofReal (abs_integral_sub_le_tvDist_toReal μ₁ ν₁ hf_meas hf0 hf1)
    _ = Probability.tvDist μ₁ ν₁ := ENNReal.ofReal_toReal (tvDist_ne_top μ₁ ν₁)

/-- **Subadditivity of TV distance for product measures:**
`tvDist (μ₁.prod μ₂) (ν₁.prod ν₂) ≤ tvDist μ₁ ν₁ + tvDist μ₂ ν₂`. -/
theorem tvDist_prod_le (μ₁ ν₁ : Measure α) (μ₂ ν₂ : Measure β)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂] :
    Probability.tvDist (μ₁.prod μ₂) (ν₁.prod ν₂) ≤
      Probability.tvDist μ₁ ν₁ + Probability.tvDist μ₂ ν₂ := by
  have hright : Probability.tvDist (ν₁.prod μ₂) (ν₁.prod ν₂) ≤ Probability.tvDist μ₂ ν₂ := by
    rw [← Measure.prod_swap (μ := μ₂) (ν := ν₁), ← Measure.prod_swap (μ := ν₂) (ν := ν₁)]
    exact (tvDist_map_le (μ₂.prod ν₁) (ν₂.prod ν₁) measurable_swap).trans
      (tvDist_prod_left_le μ₂ ν₂ ν₁)
  exact (Probability.tvDist_triangle (μ₁.prod μ₂) (ν₁.prod μ₂) (ν₁.prod ν₂)).trans
    (add_le_add (tvDist_prod_left_le μ₁ ν₁ μ₂) hright)

/-- **Telescoping product-measure TV inequality:** for any `n` and families of probability measures
`μ, ν : Fin n → Measure α`, `tvDist (Measure.pi μ) (Measure.pi ν) ≤ ∑ i, tvDist (μ i) (ν i)`. -/
theorem tvDist_pi_le_sum {n : ℕ} (μ ν : Fin n → Measure α)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    Probability.tvDist (Measure.pi μ) (Measure.pi ν) ≤
      ∑ i : Fin n, Probability.tvDist (μ i) (ν i) := by
  induction n with
  | zero =>
    have heq : Measure.pi μ = Measure.pi ν := by
      ext s _
      rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
      · simp
      · have huniv : s = Set.univ := Set.eq_univ_of_forall fun y => (Subsingleton.elim y x) ▸ hx
        rw [huniv, measure_univ, measure_univ]
    rw [heq, Probability.tvDist_self]
    simp
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) 0
    have hmpμ := (measurePreserving_piFinSuccAbove μ 0).symm e
    have hmpν := (measurePreserving_piFinSuccAbove ν 0).symm e
    have hmapμ : ((μ 0).prod (Measure.pi fun j : Fin n => μ j.succ)).map e.symm = Measure.pi μ := by
      simpa [e, Fin.succAbove_zero] using hmpμ.map_eq
    have hmapν : ((ν 0).prod (Measure.pi fun j : Fin n => ν j.succ)).map e.symm = Measure.pi ν := by
      simpa [e, Fin.succAbove_zero] using hmpν.map_eq
    have ih' := ih (fun j : Fin n => μ j.succ) (fun j : Fin n => ν j.succ)
    calc Probability.tvDist (Measure.pi μ) (Measure.pi ν)
        = Probability.tvDist (((μ 0).prod (Measure.pi fun j : Fin n => μ j.succ)).map e.symm)
            (((ν 0).prod (Measure.pi fun j : Fin n => ν j.succ)).map e.symm) := by
          rw [hmapμ, hmapν]
      _ ≤ Probability.tvDist ((μ 0).prod (Measure.pi fun j : Fin n => μ j.succ))
            ((ν 0).prod (Measure.pi fun j : Fin n => ν j.succ)) :=
          tvDist_map_le _ _ e.symm.measurable
      _ ≤ Probability.tvDist (μ 0) (ν 0) +
            Probability.tvDist (Measure.pi fun j : Fin n => μ j.succ)
              (Measure.pi fun j : Fin n => ν j.succ) :=
          tvDist_prod_le (μ 0) (ν 0) _ _
      _ ≤ Probability.tvDist (μ 0) (ν 0) +
            ∑ j : Fin n, Probability.tvDist (μ j.succ) (ν j.succ) :=
          add_le_add le_rfl ih'
      _ = ∑ i : Fin (n + 1), Probability.tvDist (μ i) (ν i) :=
          (Fin.sum_univ_succ (fun i : Fin (n + 1) => Probability.tvDist (μ i) (ν i))).symm

/-- **`n`-sample IID product TV bound:** `tvDist (sampleLaw μ n) (sampleLaw ν n) ≤ n * tvDist μ ν`. -/
theorem tvDist_sampleLaw_le (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (n : ℕ) :
    Probability.tvDist (StatLean.StatisticalLearning.sampleLaw μ n)
        (StatLean.StatisticalLearning.sampleLaw ν n) ≤
      (n : ℝ≥0∞) * Probability.tvDist μ ν := by
  unfold StatLean.StatisticalLearning.sampleLaw
  calc Probability.tvDist (Measure.pi fun _ : Fin n => μ) (Measure.pi fun _ : Fin n => ν)
      ≤ ∑ _i : Fin n, Probability.tvDist μ ν := tvDist_pi_le_sum (fun _ => μ) (fun _ => ν)
    _ = (n : ℝ≥0∞) * Probability.tvDist μ ν := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **`n`-sample Huber contamination dataset TV bound:** under `GuardedContaminated ρ Q ε S`,
`tvDist (sampleLaw ρ n) S ≤ n * ε`. -/
theorem tvDist_contaminated_le {X Y : Type*} {n : ℕ} [MeasurableSpace X] [MeasurableSpace Y]
    {ρ Q : Measure (X × Y)} {ε : ℝ≥0∞} {S : Measure (Fin n → X × Y)}
    (h : GuardedContaminated ρ Q ε S) :
    Probability.tvDist (StatLean.StatisticalLearning.sampleLaw ρ n) S ≤ (n : ℝ≥0∞) * ε := by
  have := h.prob_clean
  have := h.isProbabilityMeasure_mixture
  rw [h.contaminated]
  calc Probability.tvDist (StatLean.StatisticalLearning.sampleLaw ρ n)
          (StatLean.StatisticalLearning.sampleLaw ((1 - ε) • ρ + ε • Q) n)
      ≤ (n : ℝ≥0∞) * Probability.tvDist ρ ((1 - ε) • ρ + ε • Q) :=
        tvDist_sampleLaw_le ρ ((1 - ε) • ρ + ε • Q) n
    _ ≤ (n : ℝ≥0∞) * ε := mul_le_mul_of_nonneg_left (tvDist_contaminated_one_le h) zero_le

end ProductTV

/-! ### 3B: Robust minimum-empirical-error recovery upper bound under Huber contamination -/

section ContaminatedUpperBound

variable {p : ℕ} [NeZero p]

/-- Number of empirical 0-1 errors made by hypothesis `f` on dataset `d`. -/
def empErrCount {n : ℕ} (d : Fin n → (ZMod p × ZMod p) × ZMod p)
    (f : ZMod p × ZMod p → ZMod p) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => f (d i).1 ≠ (d i).2)).card

/-- Empirical 0-1 (Hamming) error rate of hypothesis `f` on dataset `d`. -/
def empErrRate {n : ℕ} (d : Fin n → (ZMod p × ZMod p) × ZMod p)
    (f : ZMod p × ZMod p → ZMod p) : ℝ :=
  (empErrCount d f : ℝ) / (n : ℝ)

private theorem log_four_ge : (4 / 3 : ℝ) ≤ Real.log 4 := by
  have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpow4 : (Real.exp 1) ^ 4 < 64 := by
    calc (Real.exp 1) ^ 4 < (2.72 : ℝ) ^ 4 :=
          pow_lt_pow_left₀ he (Real.exp_nonneg 1) (by norm_num)
      _ < 64 := by norm_num
  have hexp3 : (Real.exp (4 / 3 : ℝ)) ^ 3 < (4 : ℝ) ^ 3 := by
    rw [← Real.exp_nat_mul]
    have hmul : (3 : ℕ) * (4 / 3 : ℝ) = (4 : ℕ) * (1 : ℝ) := by norm_num
    rw [hmul, Real.exp_nat_mul]
    simpa [show (4 : ℝ) ^ 3 = 64 by norm_num] using hpow4
  have hexp_le : Real.exp (4 / 3 : ℝ) ≤ 4 := by
    by_contra hgt
    push Not at hgt
    have hge : (4 : ℝ) ^ 3 ≤ (Real.exp (4 / 3 : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) hgt.le 3
    linarith
  have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
  rwa [Real.log_exp] at hlog

private theorem log_four_le : Real.log 4 ≤ (3 / 2 : ℝ) := by
  have he : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hpow3 : (16 : ℝ) < (Real.exp 1) ^ 3 := by
    calc (16 : ℝ) < (2.71 : ℝ) ^ 3 := by norm_num
      _ < (Real.exp 1) ^ 3 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
  have hexp2 : (4 : ℝ) ^ 2 < (Real.exp (3 / 2 : ℝ)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    have hmul : (2 : ℕ) * (3 / 2 : ℝ) = (3 : ℕ) * (1 : ℝ) := by norm_num
    rw [hmul, Real.exp_nat_mul]
    simpa [show (4 : ℝ) ^ 2 = 16 by norm_num] using hpow3
  have hle_exp : (4 : ℝ) ≤ Real.exp (3 / 2 : ℝ) := by
    by_contra hgt
    push Not at hgt
    have hge : (Real.exp (3 / 2 : ℝ)) ^ 2 ≤ (4 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Real.exp_nonneg _) hgt.le 2
    linarith
  have hlog := Real.log_le_log (by norm_num) hle_exp
  rwa [Real.log_exp] at hlog

/-- **Upper multiplicative Chernoff tail** for IID hit counts, derived directly from
`BinomialTail.sampleLaw_count_le` and `ChernoffWitness.binomCdf_le_witness` applied to `Eᶜ`:
for any `t ≥ 1`, `P(count E ≥ k) ≤ (1 - r + r * t) ^ n / t ^ k` where `r = D.real E`. -/
theorem sampleLaw_count_ge_le_chernoff {Z : Type*} [MeasurableSpace Z]
    {D : Measure Z} [IsProbabilityMeasure D] {n k : ℕ} {E : Set Z} (hE : MeasurableSet E)
    {t : ℝ} (ht : 1 ≤ t) :
    StatLean.StatisticalLearning.sampleLaw D n {s | k ≤ OpenTheory.BinomialTail.count E s} ≤
      ENNReal.ofReal ((1 - D.real E + D.real E * t) ^ n / t ^ k) := by
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  by_cases hkn : k ≤ n
  · have hcompl_eq :
        {s : StatLean.StatisticalLearning.Sample Z n |
            k ≤ OpenTheory.BinomialTail.count E s} =
          {s | OpenTheory.BinomialTail.count Eᶜ s ≤ n - k} := by
      ext s
      have hsum : OpenTheory.BinomialTail.count E s + OpenTheory.BinomialTail.count Eᶜ s = n := by
        unfold OpenTheory.BinomialTail.count OpenTheory.BinomialTail.hits
        have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
          (p := fun i => s i ∈ E)
        simpa [Finset.card_univ, Fintype.card_fin] using hpart
      simp only [Set.mem_ofPred_eq]
      omega
    rw [hcompl_eq, OpenTheory.BinomialTail.sampleLaw_count_le hE.compl (n - k)]
    have hc : D.real Eᶜ = 1 - D.real E := by rw [measureReal_compl hE, probReal_univ]
    rw [hc]
    have hp : 1 - D.real E ∈ Set.Icc (0 : ℝ) 1 := by
      have h0 : 0 ≤ D.real E := measureReal_nonneg
      have h1 : D.real E ≤ 1 := measureReal_le_one
      exact ⟨by linarith, by linarith⟩
    have ht' : 1 / t ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one ht_pos).mpr ht⟩
    have hch := binomCdf_le_witness (n := n) (k := n - k) hp ht'
    refine ENNReal.ofReal_le_ofReal (hch.trans_eq ?_)
    set r : ℝ := D.real E
    have hsub : n = (n - k) + k := (Nat.sub_add_cancel hkn).symm
    calc (1 - (1 - r) + (1 - r) * (1 / t)) ^ n / (1 / t) ^ (n - k)
        = ((1 - r + r * t) / t) ^ n / (1 / t) ^ (n - k) := by
            congr 2; field_simp [ht_pos.ne']; ring
      _ = (1 - r + r * t) ^ n / t ^ n * t ^ (n - k) := by
            rw [div_pow, one_div, inv_pow, div_inv_eq_mul]
      _ = (1 - r + r * t) ^ n / t ^ k := by
            have htn : t ^ n = t ^ (n - k) * t ^ k := by
              conv_lhs => rw [hsub, pow_add]
            rw [htn]
            field_simp [ht_pos.ne']
  · have hempty :
        {s : StatLean.StatisticalLearning.Sample Z n |
            k ≤ OpenTheory.BinomialTail.count E s} = ∅ := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_le_of_lt (OpenTheory.BinomialTail.count_le E s) (Nat.lt_of_not_ge hkn)
    rw [hempty, measure_empty]
    exact zero_le

/-- **Sharp `Θ(p log p)` robust recovery upper bound under Huber contamination:**
under `GuardedContaminated (iidExampleLaw p π) Q ε S` with contamination rate
`ε ≤ 1 / (36 * p)` (`p ≥ 2`, `0 < δ ≤ 1`) and sample size `n ≥ 48 * p * log (6 * p / δ)`,
with probability at least `1 - δ` the true target `relabelTarget π` achieves strictly smaller
empirical 0-1 error than EVERY incorrect hypothesis `f ∈ hypothesisClass p \ {relabelTarget π}`. -/
theorem contaminated_minEmpErr_recovery_bound (hp : 2 ≤ p)
    (π : Equiv.Perm (ZMod p)) {n : ℕ}
    {Q : Measure ((ZMod p × ZMod p) × ZMod p)} {ε : ℝ≥0∞}
    {S : Measure (Fin n → (ZMod p × ZMod p) × ZMod p)}
    (hG : GuardedContaminated (iidExampleLaw p π) Q ε S)
    (hε : ε ≤ ENNReal.ofReal (1 / (36 * (p : ℝ))))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsample : 48 * (p : ℝ) * Real.log (6 * (p : ℝ) / δ) ≤ (n : ℝ)) :
    S {d | ∃ f ∈ hypothesisClass p, f ≠ relabelTarget π ∧
        empErrRate d f ≤ empErrRate d (relabelTarget π)} ≤
      ENNReal.ofReal δ := by
  have := hG.prob_clean
  have := hG.prob_noise
  have := hG.isProbabilityMeasure_mixture
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hXcard : Fintype.card (ZMod p × ZMod p) = p * p := by
    rw [Fintype.card_prod, ZMod.card]
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (6 * (p : ℝ) / δ) := by
    have he_le : Real.exp 1 ≤ 6 * (p : ℝ) / δ := by
      have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h12 : (12 : ℝ) ≤ 6 * (p : ℝ) / δ := by
        rw [le_div_iff₀ hδ0]
        nlinarith
      linarith
    have h := Real.log_le_log (Real.exp_pos 1) he_le
    rwa [Real.log_exp] at h
  have hn_pos : (0 : ℝ) < (n : ℝ) := by nlinarith
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) ≤ (n : ℝ) := by nlinarith
    exact_mod_cast this
  set ρ_ε : Measure ((ZMod p × ZMod p) × ZMod p) := (1 - ε) • iidExampleLaw p π + ε • Q
  have hS_eq : S = StatLean.StatisticalLearning.sampleLaw ρ_ε n := hG.contaminated
  set e : ℝ := ε.toReal
  have he_nn : 0 ≤ e := ENNReal.toReal_nonneg
  have he_le : e ≤ 1 / (36 * (p : ℝ)) := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hε
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  have he_top : ε ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hG.eps_le_one
  have h1e_top : 1 - ε ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have h1e_ge : (8 / 9 : ℝ) ≤ 1 - e := by
    have : 1 / (36 * (p : ℝ)) ≤ 1 / 72 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  -- Error-count threshold `m = ⌊n / (12 * p)⌋`.
  let m : ℕ := Nat.floor ((n : ℝ) / (12 * (p : ℝ)))
  have hm_le : (m : ℝ) ≤ (n : ℝ) / (12 * (p : ℝ)) := Nat.floor_le (by positivity)
  have hm_lt : (n : ℝ) / (12 * (p : ℝ)) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  let H : Finset (ZMod p × ZMod p → ZMod p) := Finset.univ.image (relabelTarget (p := p))
  let Hwrong : Finset (ZMod p × ZMod p → ZMod p) := H.filter (fun f => f ≠ relabelTarget π)
  let errSet : (ZMod p × ZMod p → ZMod p) → Set ((ZMod p × ZMod p) × ZMod p) :=
    fun f => {z | f z.1 ≠ z.2}
  have hcount_eq : ∀ (f : ZMod p × ZMod p → ZMod p) (d : Fin n → (ZMod p × ZMod p) × ZMod p),
      empErrCount d f = OpenTheory.BinomialTail.count (errSet f) d := by
    intro f d
    unfold empErrCount OpenTheory.BinomialTail.count OpenTheory.BinomialTail.hits errSet
    congr 1
    ext i
    simp
  -- Split bad event into `{m + 1 ≤ count (errSet f*) d}` and `⋃ f ∈ Hwrong, {count (errSet f) d ≤ m}`.
  have hsub :
      {d : Fin n → (ZMod p × ZMod p) × ZMod p |
          ∃ f ∈ hypothesisClass p, f ≠ relabelTarget π ∧
            empErrRate d f ≤ empErrRate d (relabelTarget π)} ⊆
        {d | m + 1 ≤ OpenTheory.BinomialTail.count (errSet (relabelTarget π)) d} ∪
          ⋃ f ∈ Hwrong, {d | OpenTheory.BinomialTail.count (errSet f) d ≤ m} := by
    rintro d ⟨f, hfH, hfne, hrate⟩
    have hcnt : empErrCount d f ≤ empErrCount d (relabelTarget π) := by
      unfold empErrRate at hrate
      have hmul := (div_le_div_iff_of_pos_right hn_pos).mp hrate
      exact_mod_cast hmul
    rw [hcount_eq, hcount_eq] at hcnt
    by_cases hm_star : m + 1 ≤ OpenTheory.BinomialTail.count (errSet (relabelTarget π)) d
    · exact Or.inl hm_star
    · refine Or.inr ?_
      have hfmem : f ∈ Hwrong := Finset.mem_filter.mpr
        ⟨by simpa [H, hypothesisClass, Set.mem_range] using hfH, hfne⟩
      have hle_m : OpenTheory.BinomialTail.count (errSet f) d ≤ m := by omega
      exact Set.mem_biUnion hfmem hle_m
  -- Part 1: Upper tail bound for `relabelTarget π` (at most `δ / 3`).
  have hstar_bound :
      S {d | m + 1 ≤ OpenTheory.BinomialTail.count (errSet (relabelTarget π)) d} ≤
        ENNReal.ofReal (δ / 3) := by
    rw [hS_eq]
    have hr_star_le : ρ_ε.real (errSet (relabelTarget π)) ≤ e := by
      have hclean0 : iidExampleLaw p π (errSet (relabelTarget π)) = 0 := by
        rw [iidExampleLaw_disagree_eq]
        have h0 : disagreeFrac (relabelTarget π) (relabelTarget π) = 0 := by
          simp [disagreeFrac, disagreeCount, disagreeSet]
        rw [h0, ENNReal.ofReal_zero]
      have hle : ρ_ε (errSet (relabelTarget π)) ≤ ε := by
        simp only [ρ_ε, Measure.add_apply, Measure.smul_apply, smul_eq_mul, hclean0, mul_zero,
          zero_add]
        calc ε * Q (errSet (relabelTarget π)) ≤ ε * 1 :=
              mul_le_mul_of_nonneg_left prob_le_one zero_le
          _ = ε := mul_one ε
      exact ENNReal.toReal_mono he_top hle
    have hch := sampleLaw_count_ge_le_chernoff (D := ρ_ε) (n := n) (k := m + 1)
      (E := errSet (relabelTarget π)) (Set.toFinite _).measurableSet (t := 4) (by norm_num)
    refine hch.trans (ENNReal.ofReal_le_ofReal ?_)
    set r_s : ℝ := ρ_ε.real (errSet (relabelTarget π))
    have hr_s_nn : 0 ≤ r_s := measureReal_nonneg
    have h1r : 1 - r_s + r_s * 4 = 1 + 3 * r_s := by ring
    have hpow_le : (1 + 3 * r_s) ^ n ≤ Real.exp (3 * (n : ℝ) * r_s) := by
      have h1 : 1 + 3 * r_s ≤ Real.exp (3 * r_s) := by linarith [Real.add_one_le_exp (3 * r_s)]
      calc (1 + 3 * r_s) ^ n ≤ (Real.exp (3 * r_s)) ^ n :=
            pow_le_pow_left₀ (by linarith) h1 n
        _ = Real.exp ((n : ℝ) * (3 * r_s)) := (Real.exp_nat_mul _ n).symm
        _ = Real.exp (3 * (n : ℝ) * r_s) := by ring_nf
    have h4pow : (4 : ℝ) ^ (m + 1) = Real.exp (((m : ℝ) + 1) * Real.log 4) := by
      rw [← Nat.cast_add_one, ← Real.log_pow, Real.exp_log (by positivity)]
    have harg_le : 3 * (n : ℝ) * r_s - ((m : ℝ) + 1) * Real.log 4 ≤ -Real.log (3 / δ) := by
      have hlog4 := log_four_ge
      have h1 : 3 * (n : ℝ) * r_s ≤ (n : ℝ) / (12 * (p : ℝ)) := by
        calc 3 * (n : ℝ) * r_s ≤ 3 * (n : ℝ) * (1 / (36 * (p : ℝ))) := by
              nlinarith [hr_star_le, he_le]
          _ = (n : ℝ) / (12 * (p : ℝ)) := by field_simp [hp_pos.ne']; ring
      have h2 : (n : ℝ) / (9 * (p : ℝ)) ≤ ((m : ℝ) + 1) * Real.log 4 := by
        calc (n : ℝ) / (9 * (p : ℝ))
            = ((n : ℝ) / (12 * (p : ℝ))) * (4 / 3) := by field_simp [hp_pos.ne']; ring
          _ ≤ ((m : ℝ) + 1) * Real.log 4 :=
              mul_le_mul hm_lt.le hlog4 (by norm_num) (by positivity)
      have h3 : Real.log (3 / δ) ≤ (n : ℝ) / (36 * (p : ℝ)) := by
        have hlog_cmp : Real.log (3 / δ) ≤ Real.log (6 * (p : ℝ) / δ) := by
          refine Real.log_le_log (div_pos (by norm_num) hδ0) ?_
          rw [div_le_div_iff₀ hδ0 hδ0]
          nlinarith
        have hdiv : Real.log (6 * (p : ℝ) / δ) ≤ (n : ℝ) / (48 * (p : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          linarith
        have h36 : (n : ℝ) / (48 * (p : ℝ)) ≤ (n : ℝ) / (36 * (p : ℝ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith
      have hdiff : (n : ℝ) / (12 * (p : ℝ)) - (n : ℝ) / (9 * (p : ℝ)) =
          -((n : ℝ) / (36 * (p : ℝ))) := by
        field_simp [hp_pos.ne']; ring
      linarith
    calc (1 - r_s + r_s * 4) ^ n / 4 ^ (m + 1)
        = (1 + 3 * r_s) ^ n / Real.exp (((m : ℝ) + 1) * Real.log 4) := by rw [h1r, h4pow]
      _ ≤ Real.exp (3 * (n : ℝ) * r_s) / Real.exp (((m : ℝ) + 1) * Real.log 4) :=
          div_le_div_of_nonneg_right hpow_le (Real.exp_pos _).le
      _ = Real.exp (3 * (n : ℝ) * r_s - ((m : ℝ) + 1) * Real.log 4) := (Real.exp_sub _ _).symm
      _ ≤ Real.exp (-Real.log (3 / δ)) := Real.exp_le_exp.mpr harg_le
      _ = (Real.exp (Real.log (3 / δ)))⁻¹ := Real.exp_neg _
      _ = (3 / δ)⁻¹ := by rw [Real.exp_log (div_pos (by norm_num) hδ0)]
      _ = δ / 3 := by field_simp [hδ0.ne']
  -- Lower bound on `ρ_ε.real (errSet f)` for any hypothesis `f`.
  have hrf_ge : ∀ f : ZMod p × ZMod p → ZMod p,
      (8 / 9 : ℝ) * disagreeFrac f (relabelTarget π) ≤ ρ_ε.real (errSet f) := by
    intro f
    have hle : (1 - ε) * iidExampleLaw p π (errSet f) ≤ ρ_ε (errSet f) := by
      simp only [ρ_ε, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
      exact le_self_add
    have hreal := ENNReal.toReal_mono (measure_ne_top ρ_ε _) hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_sub_of_le hG.eps_le_one ENNReal.one_ne_top,
      ENNReal.toReal_one, iidExampleLaw_disagree_eq,
      ENNReal.toReal_ofReal (disagreeFrac_nonneg f (relabelTarget π))] at hreal
    have hmul : (8 / 9 : ℝ) * disagreeFrac f (relabelTarget π) ≤
        (1 - e) * disagreeFrac f (relabelTarget π) :=
      mul_le_mul_of_nonneg_right h1e_ge (disagreeFrac_nonneg f (relabelTarget π))
    exact hmul.trans hreal
  -- Per-hypothesis lower Chernoff bound with witness `t = 1 / 4`.
  have hlow_chernoff : ∀ f : ZMod p × ZMod p → ZMod p,
      S {d | OpenTheory.BinomialTail.count (errSet f) d ≤ m} ≤
        ENNReal.ofReal
          (Real.exp (-(2 / 3 : ℝ) * (n : ℝ) * disagreeFrac f (relabelTarget π) +
            (n : ℝ) / (8 * (p : ℝ)))) := by
    intro f
    rw [hS_eq, OpenTheory.BinomialTail.sampleLaw_count_le (Set.toFinite _).measurableSet m]
    set rf : ℝ := ρ_ε.real (errSet f)
    have hrf_mem : rf ∈ Set.Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
    have hch := binomCdf_le_witness (n := n) (k := m) hrf_mem
      (t := 1 / 4) ⟨by norm_num, by norm_num⟩
    refine ENNReal.ofReal_le_ofReal (hch.trans ?_)
    have hbase : 1 - rf + rf * (1 / 4) = 1 - (3 / 4 : ℝ) * rf := by ring
    have hpow : (1 - (3 / 4 : ℝ) * rf) ^ n ≤ Real.exp (-(3 / 4 : ℝ) * (n : ℝ) * rf) := by
      have h1 : (1 - (3 / 4 : ℝ) * rf) ^ n ≤ Real.exp (-(n : ℝ) * ((3 / 4 : ℝ) * rf)) :=
        pow_one_sub_le_exp (by linarith [hrf_mem.2]) n
      simpa [show -(n : ℝ) * ((3 / 4 : ℝ) * rf) = -(3 / 4 : ℝ) * (n : ℝ) * rf by ring] using h1
    have h4m : (1 / 4 : ℝ) ^ m = (Real.exp ((m : ℝ) * Real.log 4))⁻¹ := by
      rw [one_div, inv_pow, ← Real.log_pow, Real.exp_log (by positivity)]
    have harg : -(3 / 4 : ℝ) * (n : ℝ) * rf + (m : ℝ) * Real.log 4 ≤
        -(2 / 3 : ℝ) * (n : ℝ) * disagreeFrac f (relabelTarget π) + (n : ℝ) / (8 * (p : ℝ)) := by
      have h1 : -(3 / 4 : ℝ) * (n : ℝ) * rf ≤
          -(2 / 3 : ℝ) * (n : ℝ) * disagreeFrac f (relabelTarget π) := by
        have hrf := hrf_ge f
        nlinarith [hn_pos]
      have h2 : (m : ℝ) * Real.log 4 ≤ (n : ℝ) / (8 * (p : ℝ)) := by
        calc (m : ℝ) * Real.log 4
            ≤ ((n : ℝ) / (12 * (p : ℝ))) * (3 / 2) :=
              mul_le_mul hm_le log_four_le (Real.log_nonneg (by norm_num)) (by positivity)
          _ = (n : ℝ) / (8 * (p : ℝ)) := by field_simp [hp_pos.ne']; ring
      linarith
    calc (1 - rf + rf * (1 / 4)) ^ n / (1 / 4) ^ m
        = (1 - (3 / 4 : ℝ) * rf) ^ n * Real.exp ((m : ℝ) * Real.log 4) := by
            rw [hbase, h4m, div_inv_eq_mul]
      _ ≤ Real.exp (-(3 / 4 : ℝ) * (n : ℝ) * rf) * Real.exp ((m : ℝ) * Real.log 4) :=
            mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
      _ = Real.exp (-(3 / 4 : ℝ) * (n : ℝ) * rf + (m : ℝ) * Real.log 4) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(2 / 3 : ℝ) * (n : ℝ) * disagreeFrac f (relabelTarget π) +
            (n : ℝ) / (8 * (p : ℝ))) := Real.exp_le_exp.mpr harg
  -- Split `Hwrong` into `Hfar` (`disagreeFrac ≥ 1/8`) and `Hclose` (`disagreeFrac < 1/8`).
  let Hfar : Finset (ZMod p × ZMod p → ZMod p) :=
    Hwrong.filter (fun f => p * p ≤ 8 * disagreeCount f (relabelTarget π))
  let Hclose : Finset (ZMod p × ZMod p → ZMod p) :=
    Hwrong.filter (fun f => 8 * disagreeCount f (relabelTarget π) < p * p)
  have hsplit_wrong :
      ∑ f ∈ Hwrong, S {d | OpenTheory.BinomialTail.count (errSet f) d ≤ m} =
        (∑ f ∈ Hfar, S {d | OpenTheory.BinomialTail.count (errSet f) d ≤ m}) +
          (∑ f ∈ Hclose, S {d | OpenTheory.BinomialTail.count (errSet f) d ≤ m}) := by
    have hdisj : Disjoint Hfar Hclose := by
      rw [Finset.disjoint_filter]; intro f _ h1 h2; omega
    have hunion : Hfar ∪ Hclose = Hwrong := by
      ext f
      simp only [Finset.mem_union, Hfar, Hclose, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hf
        by_cases h : p * p ≤ 8 * disagreeCount f (relabelTarget π)
        · exact Or.inl ⟨hf, h⟩
        · exact Or.inr ⟨hf, Nat.lt_of_not_ge h⟩
    rw [← hunion, Finset.sum_union hdisj]
  -- Part 2: `Hfar` bound (at most `δ / 3`).
  have hfar_bound :
      ∑ f ∈ Hfar, S {d | OpenTheory.BinomialTail.count (errSet f) d ≤ m} ≤
        ENNReal.ofReal (δ / 3) := by
    have hHfar_card : Hfar.card ≤ p ^ p := by
      calc Hfar.card ≤ Hwrong.card := Finset.card_filter_le _ _
        _ ≤ H.card := Finset.card_filter_le _ _
        _ ≤ (Finset.univ : Finset (Equiv.Perm (ZMod p))).card := Finset.card_image_le
        _ = p.factorial := by rw [Finset.card_univ, Fintype.card_perm, ZMod.card]
        _ ≤ p ^ p := factorial_le_pow_self p
    have hterm : ∀ f ∈ Hfar,
        S {d | OpenTheory.BinomialTail.count (errSet f) d ≤ m} ≤
          ENNReal.ofReal (Real.exp (-(n : ℝ) / 48)) := by
      intro f hf
      have h8 : p * p ≤ 8 * disagreeCount f (relabelTarget π) := (Finset.mem_filter.mp hf).2
      have hfrac : (1 : ℝ) / 8 ≤ disagreeFrac f (relabelTarget π) := by
        unfold disagreeFrac
        rw [hXcard, Nat.cast_mul, div_le_div_iff₀ (by norm_num) (mul_pos hp_pos hp_pos)]
        have h8R : (p : ℝ) * (p : ℝ) ≤ 8 * (disagreeCount f (relabelTarget π) : ℝ) := by
          exact_mod_cast h8
        linarith
      have h8p : (n : ℝ) / (8 * (p : ℝ)) ≤ (n : ℝ) / 16 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      refine (hlow_chernoff f).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
      nlinarith
    have hexp_le : (p : ℝ) ^ p * Real.exp (-(n : ℝ) / 48) ≤ δ / 3 := by
      have hlog_ge : (p : ℝ) * Real.log (p : ℝ) + Real.log (3 / δ) ≤ (n : ℝ) / 48 := by
        have h3d : 1 ≤ 3 / δ := (one_le_div hδ0).mpr (by linarith)
        have hlog3d_nn : 0 ≤ Real.log (3 / δ) := Real.log_nonneg h3d
        have hlog_6p : Real.log (p : ℝ) + Real.log (3 / δ) ≤ Real.log (6 * (p : ℝ) / δ) := by
          rw [← Real.log_mul hp_pos.ne' (div_pos (by norm_num) hδ0).ne']
          refine Real.log_le_log (mul_pos hp_pos (div_pos (by norm_num) hδ0)) ?_
          rw [mul_div_assoc', div_le_div_iff₀ hδ0 hδ0]
          nlinarith
        have h1 : (p : ℝ) * Real.log (p : ℝ) + Real.log (3 / δ) ≤
            (p : ℝ) * (Real.log (p : ℝ) + Real.log (3 / δ)) := by nlinarith
        have h2 : (p : ℝ) * (Real.log (p : ℝ) + Real.log (3 / δ)) ≤
            (p : ℝ) * Real.log (6 * (p : ℝ) / δ) :=
          mul_le_mul_of_nonneg_left hlog_6p hp_pos.le
        linarith
      have hpow_eq : (p : ℝ) ^ p = Real.exp ((p : ℝ) * Real.log (p : ℝ)) := by
        rw [← Real.log_pow, Real.exp_log (pow_pos hp_pos p)]
      rw [hpow_eq, ← Real.exp_add]
      calc Real.exp ((p : ℝ) * Real.log (p : ℝ) + -(n : ℝ) / 48)
          ≤ Real.exp (-Real.log (3 / δ)) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (Real.log (3 / δ)))⁻¹ := Real.exp_neg _
        _ = (3 / δ)⁻¹ := by rw [Real.exp_log (div_pos (by norm_num) hδ0)]
        _ = δ / 3 := by field_simp [hδ0.ne']
    calc ∑ f ∈ Hfar, S {d | OpenTheory.BinomialTail.count (errSet f) d ≤ m}
        ≤ ∑ _f ∈ Hfar, ENNReal.ofReal (Real.exp (-(n : ℝ) / 48)) := Finset.sum_le_sum hterm
      _ = (Hfar.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(n : ℝ) / 48)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((p ^ p : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(n : ℝ) / 48)) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hHfar_card) zero_le
      _ = ENNReal.ofReal ((p : ℝ) ^ p * Real.exp (-(n : ℝ) / 48)) := by
          rw [ENNReal.ofReal_mul (pow_nonneg hp_pos.le p), ← ENNReal.ofReal_natCast, Nat.cast_pow]
      _ ≤ ENNReal.ofReal (δ / 3) := ENNReal.ofReal_le_ofReal hexp_le
  -- Part 3: `Hclose` bound (at most `δ / 3`) via moved-point strata `k ∈ Icc 1 (p / 4)`.
  have hclose_bound :
      ∑ f ∈ Hclose, S {d | OpenTheory.BinomialTail.count (errSet f) d ≤ m} ≤
        ENNReal.ofReal (δ / 3) := by
    let stratum : ℕ → Finset (ZMod p × ZMod p → ZMod p) := fun k =>
      (Finset.univ.filter (fun τ : Equiv.Perm (ZMod p) => (movedPoints τ).card = k)).image
        (fun τ => relabelTarget (π * τ.symm))
    have hcover : Hclose ⊆ (Finset.Icc 1 (p / 4)).biUnion stratum := by
      intro f hf
      have hfwrong : f ∈ Hwrong := (Finset.mem_filter.mp hf).1
      have hsmall : 8 * disagreeCount f (relabelTarget π) < p * p := (Finset.mem_filter.mp hf).2
      have hfH : f ∈ H := (Finset.mem_filter.mp hfwrong).1
      have hfne : f ≠ relabelTarget π := (Finset.mem_filter.mp hfwrong).2
      obtain ⟨π', -, rfl⟩ := Finset.mem_image.mp hfH
      let σ : Equiv.Perm (ZMod p) := π.symm * π'
      have hpi' : π * σ = π' := by ext x; simp [σ, Equiv.Perm.mul_apply]
      have hdis : disagreeCount (relabelTarget π') (relabelTarget π) =
          disagreeCount (relabelTarget σ) (relabelTarget 1) := by
        rw [← hpi', disagreeCount_relabel_mul]
      rw [hdis] at hsmall
      have hsmall' : 8 * disagreeCount (relabelTarget (σ.symm).symm) (relabelTarget 1) < p * p := by
        simpa using hsmall
      obtain ⟨u, h4k, htarget⟩ := perm_near_unitMul_of_small_disagree σ.symm hsmall'
      let τ : Equiv.Perm (ZMod p) := (unitMulPerm u)⁻¹ * σ.symm
      have htarget' : relabelTarget (π * τ.symm) = relabelTarget π' := by
        rw [← hpi']; funext x; rw [relabelTarget_mul, relabelTarget_mul]
        have h1 : relabelTarget τ.symm = relabelTarget σ := by simpa [τ] using htarget
        rw [h1]
      have hk_pos : 1 ≤ (movedPoints τ).card := by
        by_contra h0
        have hcard0 : (movedPoints τ).card = 0 := by omega
        have htau1 : τ = 1 := by
          ext x; by_contra hne
          have hmem : x ∈ movedPoints τ := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩
          have hpos := Finset.card_pos.mpr ⟨x, hmem⟩
          omega
        apply hfne
        have hpi1 : π * (1 : Equiv.Perm (ZMod p)).symm = π := by ext x; rfl
        rw [← htarget', htau1, hpi1]
      have h4k' : 4 * (movedPoints τ).card < p := h4k
      have hk_le : (movedPoints τ).card ≤ p / 4 := by omega
      refine Finset.mem_biUnion.mpr ⟨(movedPoints τ).card, Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩, ?_⟩
      exact Finset.mem_image.mpr ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ τ, rfl⟩, htarget'⟩
    let r : ℝ := (p : ℝ) * Real.exp (-(5 : ℝ) * (n : ℝ) / (24 * (p : ℝ)))
    have hr0 : 0 ≤ r := by positivity
    have hr_le : r ≤ δ / 6 := by
      have hexp_arg : Real.log (p : ℝ) - (5 : ℝ) * (n : ℝ) / (24 * (p : ℝ)) ≤
          Real.log (δ / 6) := by
        have hdiv : Real.log (6 * (p : ℝ) / δ) ≤ (5 : ℝ) * (n : ℝ) / (24 * (p : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          nlinarith
        have hlog_sub : Real.log (p : ℝ) - Real.log (6 * (p : ℝ) / δ) = Real.log (δ / 6) := by
          rw [← Real.log_div hp_pos.ne' (div_pos (by positivity) hδ0).ne']
          congr 1; field_simp [hp_pos.ne', hδ0.ne']
        linarith
      calc r = Real.exp (Real.log (p : ℝ)) * Real.exp (-(5 : ℝ) * (n : ℝ) / (24 * (p : ℝ))) := by
            rw [Real.exp_log hp_pos]
        _ = Real.exp (Real.log (p : ℝ) - (5 : ℝ) * (n : ℝ) / (24 * (p : ℝ))) := by
            rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (Real.log (δ / 6)) := Real.exp_le_exp.mpr hexp_arg
        _ = δ / 6 := Real.exp_log (by positivity)
    have hr_half : r ≤ 1 / 2 := by linarith
    have hstratum_le : ∀ k ∈ Finset.Icc 1 (p / 4),
        ∑ f ∈ stratum k, S {d | OpenTheory.BinomialTail.count (errSet f) d ≤ m} ≤
          ENNReal.ofReal (r ^ k) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_le : k ≤ p / 4 := (Finset.mem_Icc.mp hk).2
      have hterm : ∀ f ∈ stratum k,
          S {d | OpenTheory.BinomialTail.count (errSet f) d ≤ m} ≤
            ENNReal.ofReal (Real.exp (-(5 : ℝ) * (n : ℝ) / (24 * (p : ℝ))) ^ k) := by
        intro f hf
        obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hf
        have hτk : (movedPoints τ).card = k := (Finset.mem_filter.mp hτ).2
        have hdis_ge : k * (p - 2 * k) ≤
            disagreeCount (relabelTarget (π * τ.symm)) (relabelTarget π) := by
          rw [disagreeCount_relabel_mul, ← hτk]
          exact disagreement_count_ge_of_movedPoints τ
        have hfrac_ge : (k : ℝ) / (2 * (p : ℝ)) ≤
            disagreeFrac (relabelTarget (π * τ.symm)) (relabelTarget π) := by
          unfold disagreeFrac
          rw [hXcard, Nat.cast_mul, div_le_div_iff₀ (by positivity) (mul_pos hp_pos hp_pos)]
          have hp2k : (p : ℝ) ≤ 2 * ((p - 2 * k : ℕ) : ℝ) := by
            have hnat : p ≤ 2 * (p - 2 * k) := by omega
            exact_mod_cast hnat
          have hdisR : (k : ℝ) * ((p - 2 * k : ℕ) : ℝ) ≤
              (disagreeCount (relabelTarget (π * τ.symm)) (relabelTarget π) : ℝ) := by
            exact_mod_cast hdis_ge
          calc (k : ℝ) * ((p : ℝ) * (p : ℝ))
              = (p : ℝ) * ((k : ℝ) * (p : ℝ)) := by ring
            _ ≤ (p : ℝ) * ((k : ℝ) * (2 * ((p - 2 * k : ℕ) : ℝ))) := by gcongr
            _ = (2 * (p : ℝ)) * ((k : ℝ) * ((p - 2 * k : ℕ) : ℝ)) := by ring
            _ ≤ (2 * (p : ℝ)) *
                  (disagreeCount (relabelTarget (π * τ.symm)) (relabelTarget π) : ℝ) := by gcongr
            _ = (disagreeCount (relabelTarget (π * τ.symm)) (relabelTarget π) : ℝ) *
                  (2 * (p : ℝ)) := by ring
        refine (hlow_chernoff _).trans (ENNReal.ofReal_le_ofReal ?_)
        rw [← Real.exp_nat_mul]
        refine Real.exp_le_exp.mpr ?_
        have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        have hstep1 : -(2 / 3 : ℝ) * (n : ℝ) *
              disagreeFrac (relabelTarget (π * τ.symm)) (relabelTarget π) ≤
            -(n : ℝ) * (k : ℝ) / (3 * (p : ℝ)) := by
          calc -(2 / 3 : ℝ) * (n : ℝ) *
                disagreeFrac (relabelTarget (π * τ.symm)) (relabelTarget π)
              ≤ -(2 / 3 : ℝ) * (n : ℝ) * ((k : ℝ) / (2 * (p : ℝ))) := by nlinarith
            _ = -(n : ℝ) * (k : ℝ) / (3 * (p : ℝ)) := by field_simp [hp_pos.ne']
        have hstep2 : -(n : ℝ) * (k : ℝ) / (3 * (p : ℝ)) + (n : ℝ) / (8 * (p : ℝ)) ≤
            (k : ℝ) * (-(5 : ℝ) * (n : ℝ) / (24 * (p : ℝ))) := by
          have heq : (k : ℝ) * (-(5 : ℝ) * (n : ℝ) / (24 * (p : ℝ))) -
              (-(n : ℝ) * (k : ℝ) / (3 * (p : ℝ)) + (n : ℝ) / (8 * (p : ℝ))) =
              ((n : ℝ) / (8 * (p : ℝ))) * ((k : ℝ) - 1) := by
            field_simp [hp_pos.ne']; ring
          have hnn : 0 ≤ ((n : ℝ) / (8 * (p : ℝ))) * ((k : ℝ) - 1) :=
            mul_nonneg (by positivity) (by linarith)
          linarith
        linarith
      have hscard : (stratum k).card ≤ p ^ k :=
        (Finset.card_image_le).trans (card_perm_movedPoints_eq_le k)
      calc ∑ f ∈ stratum k, S {d | OpenTheory.BinomialTail.count (errSet f) d ≤ m}
          ≤ ∑ _f ∈ stratum k,
              ENNReal.ofReal (Real.exp (-(5 : ℝ) * (n : ℝ) / (24 * (p : ℝ))) ^ k) :=
            Finset.sum_le_sum hterm
        _ = ((stratum k).card : ℝ≥0∞) *
              ENNReal.ofReal (Real.exp (-(5 : ℝ) * (n : ℝ) / (24 * (p : ℝ))) ^ k) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((p ^ k : ℕ) : ℝ≥0∞) *
              ENNReal.ofReal (Real.exp (-(5 : ℝ) * (n : ℝ) / (24 * (p : ℝ))) ^ k) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hscard) zero_le
        _ = ENNReal.ofReal
              ((p : ℝ) ^ k * Real.exp (-(5 : ℝ) * (n : ℝ) / (24 * (p : ℝ))) ^ k) := by
            rw [ENNReal.ofReal_mul (pow_nonneg hp_pos.le k), ← ENNReal.ofReal_natCast, Nat.cast_pow]
        _ = ENNReal.ofReal (r ^ k) := by rw [← mul_pow]
    have hbiUnion_le : ∀ (s : Finset ℕ),
        ∑ f ∈ s.biUnion stratum, S {d | OpenTheory.BinomialTail.count (errSet f) d ≤ m} ≤
          ∑ k ∈ s, ∑ f ∈ stratum k, S {d | OpenTheory.BinomialTail.count (errSet f) d ≤ m} := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        calc ∑ f ∈ stratum a ∪ t.biUnion stratum,
              S {d | OpenTheory.BinomialTail.count (errSet f) d ≤ m}
            ≤ (∑ f ∈ stratum a ∪ t.biUnion stratum,
                S {d | OpenTheory.BinomialTail.count (errSet f) d ≤ m}) +
              (∑ f ∈ stratum a ∩ t.biUnion stratum,
                S {d | OpenTheory.BinomialTail.count (errSet f) d ≤ m}) :=
              le_add_of_nonneg_right zero_le
          _ = (∑ f ∈ stratum a, S {d | OpenTheory.BinomialTail.count (errSet f) d ≤ m}) +
              (∑ f ∈ t.biUnion stratum, S {d | OpenTheory.BinomialTail.count (errSet f) d ≤ m}) :=
              Finset.sum_union_inter
          _ ≤ (∑ f ∈ stratum a, S {d | OpenTheory.BinomialTail.count (errSet f) d ≤ m}) +
              (∑ k ∈ t, ∑ f ∈ stratum k, S {d | OpenTheory.BinomialTail.count (errSet f) d ≤ m}) :=
              add_le_add le_rfl ih
    calc ∑ f ∈ Hclose, S {d | OpenTheory.BinomialTail.count (errSet f) d ≤ m}
        ≤ ∑ f ∈ (Finset.Icc 1 (p / 4)).biUnion stratum,
            S {d | OpenTheory.BinomialTail.count (errSet f) d ≤ m} :=
          Finset.sum_le_sum_of_subset hcover
      _ ≤ ∑ k ∈ Finset.Icc 1 (p / 4),
            ∑ f ∈ stratum k, S {d | OpenTheory.BinomialTail.count (errSet f) d ≤ m} :=
          hbiUnion_le _
      _ ≤ ∑ k ∈ Finset.Icc 1 (p / 4), ENNReal.ofReal (r ^ k) :=
          Finset.sum_le_sum hstratum_le
      _ = ENNReal.ofReal (∑ k ∈ Finset.Icc 1 (p / 4), r ^ k) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => pow_nonneg hr0 k)]
      _ ≤ ENNReal.ofReal (2 * r) := ENNReal.ofReal_le_ofReal (geom_sum_Icc_le hr0 hr_half (p / 4))
      _ ≤ ENNReal.ofReal (δ / 3) := ENNReal.ofReal_le_ofReal (by linarith)
  -- Combine all three parts: `δ / 3 + δ / 3 + δ / 3 = δ`.
  calc S {d | ∃ f ∈ hypothesisClass p, f ≠ relabelTarget π ∧
            empErrRate d f ≤ empErrRate d (relabelTarget π)}
      ≤ S ({d | m + 1 ≤ OpenTheory.BinomialTail.count (errSet (relabelTarget π)) d} ∪
            ⋃ f ∈ Hwrong, {d | OpenTheory.BinomialTail.count (errSet f) d ≤ m}) :=
        measure_mono hsub
    _ ≤ S {d | m + 1 ≤ OpenTheory.BinomialTail.count (errSet (relabelTarget π)) d} +
          S (⋃ f ∈ Hwrong, {d | OpenTheory.BinomialTail.count (errSet f) d ≤ m}) :=
        measure_union_le _ _
    _ ≤ S {d | m + 1 ≤ OpenTheory.BinomialTail.count (errSet (relabelTarget π)) d} +
          ∑ f ∈ Hwrong, S {d | OpenTheory.BinomialTail.count (errSet f) d ≤ m} :=
        add_le_add le_rfl (measure_biUnion_finset_le _ _)
    _ = S {d | m + 1 ≤ OpenTheory.BinomialTail.count (errSet (relabelTarget π)) d} +
          ((∑ f ∈ Hfar, S {d | OpenTheory.BinomialTail.count (errSet f) d ≤ m}) +
            (∑ f ∈ Hclose, S {d | OpenTheory.BinomialTail.count (errSet f) d ≤ m})) := by
        rw [hsplit_wrong]
    _ ≤ ENNReal.ofReal (δ / 3) + (ENNReal.ofReal (δ / 3) + ENNReal.ofReal (δ / 3)) :=
        add_le_add hstar_bound (add_le_add hfar_bound hclose_bound)
    _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf

/-- **Exact recovery corollary for minimum-empirical-error ERM under Huber contamination:**
any learner `erm d ∈ hypothesisClass p` minimizing `empErrRate d` over `hypothesisClass p`
recovers `relabelTarget π` exactly with probability at least `1 - δ` whenever
`ε ≤ 1 / (36 * p)` and `n ≥ 48 * p * log (6 * p / δ)`. -/
theorem contaminated_erm_exact_recovery_bound (hp : 2 ≤ p)
    (π : Equiv.Perm (ZMod p)) {n : ℕ}
    {Q : Measure ((ZMod p × ZMod p) × ZMod p)} {ε : ℝ≥0∞}
    {S : Measure (Fin n → (ZMod p × ZMod p) × ZMod p)}
    (hG : GuardedContaminated (iidExampleLaw p π) Q ε S)
    (hε : ε ≤ ENNReal.ofReal (1 / (36 * (p : ℝ))))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsample : 48 * (p : ℝ) * Real.log (6 * (p : ℝ) / δ) ≤ (n : ℝ))
    (erm : (Fin n → (ZMod p × ZMod p) × ZMod p) → (ZMod p × ZMod p → ZMod p))
    (herm_mem : ∀ d, erm d ∈ hypothesisClass p)
    (herm_min : ∀ d, ∀ f ∈ hypothesisClass p, empErrRate d (erm d) ≤ empErrRate d f) :
    S {d | erm d ≠ relabelTarget π} ≤ ENNReal.ofReal δ := by
  have hsub : {d : Fin n → (ZMod p × ZMod p) × ZMod p | erm d ≠ relabelTarget π} ⊆
      {d | ∃ f ∈ hypothesisClass p, f ≠ relabelTarget π ∧
        empErrRate d f ≤ empErrRate d (relabelTarget π)} := fun d hd =>
    ⟨erm d, herm_mem d, hd, herm_min d (relabelTarget π) ⟨π, rfl⟩⟩
  exact (measure_mono hsub).trans
    (contaminated_minEmpErr_recovery_bound hp π hG hε hδ0 hδ1 hsample)

end ContaminatedUpperBound

/-! ### 3C: Matching information-theoretic breakdown lower bound (`ε ≥ 6 / p`) -/

section ContaminatedBreakdown

variable {p : ℕ} [NeZero p]

/-- **Constructive Huber contamination indistinguishability at `ε ≥ 6 / p`:**
for `p ≥ 4`, any permutation `π`, and `6 / p ≤ ε ≤ 1`, there exist explicit probability noise
distributions `Q₁, Q₂` supported entirely on the transposition disagreement set of
`π₂ = π * Equiv.swap 1 2` such that the contaminated 1-sample mixtures coincide identically:
`(1 - ε) • iidExampleLaw p π + ε • Q₁ = (1 - ε) • iidExampleLaw p (π * Equiv.swap 1 2) + ε • Q₂`. -/
theorem contaminated_breakdown_exists_indistinguishable (hp : 4 ≤ p)
    (π : Equiv.Perm (ZMod p)) {ε : ℝ≥0∞}
    (hε_lo : ENNReal.ofReal (6 / (p : ℝ)) ≤ ε) (hε_hi : ε ≤ 1) :
    ∃ Q₁ Q₂ : Measure ((ZMod p × ZMod p) × ZMod p),
      IsProbabilityMeasure Q₁ ∧ IsProbabilityMeasure Q₂ ∧
      Q₁ ((disagreeSet (relabelTarget (π * Equiv.swap 1 2)) (relabelTarget π) :
        Set (ZMod p × ZMod p))ᶜ ×ˢ Set.univ) = 0 ∧
      Q₂ ((disagreeSet (relabelTarget (π * Equiv.swap 1 2)) (relabelTarget π) :
        Set (ZMod p × ZMod p))ᶜ ×ˢ Set.univ) = 0 ∧
      (1 - ε) • iidExampleLaw p π + ε • Q₁ =
        (1 - ε) • iidExampleLaw p (π * Equiv.swap 1 2) + ε • Q₂ := by
  let π₂ : Equiv.Perm (ZMod p) := π * Equiv.swap 1 2
  let D : Finset (ZMod p × ZMod p) := disagreeSet (relabelTarget π₂) (relabelTarget π)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hXcard : Fintype.card (ZMod p × ZMod p) = p * p := by
    rw [Fintype.card_prod, ZMod.card]
  have hne : relabelTarget π₂ ≠ relabelTarget π := by
    intro heq
    have hdis0 : disagreeCount (relabelTarget π₂) (relabelTarget π) = 0 := by
      simp [heq, disagreeCount, disagreeSet]
    rw [disagreeCount_relabel_mul] at hdis0
    apply swap_one_two_ne_target_one hp
    funext x
    by_contra hx
    have hmem : x ∈ disagreeSet (relabelTarget (Equiv.swap (1 : ZMod p) 2)) (relabelTarget 1) := by
      simpa [disagreeSet] using hx
    have hpos := Finset.card_pos.mpr ⟨x, hmem⟩
    exact absurd hdis0 (Nat.ne_of_gt hpos)
  have hD_nonempty : (D : Set (ZMod p × ZMod p)).Nonempty := by
    by_contra hempty
    apply hne
    funext x
    by_contra hx
    exact hempty ⟨x, by simpa [D, disagreeSet] using hx⟩
  have hD_card_pos : 0 < D.card := Finset.card_pos.mpr (Finset.coe_nonempty.mp hD_nonempty)
  have hD_card_ne0 : (D.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD_card_pos)
  have hD_card_top : (D.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top D.card
  let φ₁ : ZMod p × ZMod p → (ZMod p × ZMod p) × ZMod p := fun x => (x, relabelTarget π x)
  let φ₂ : ZMod p × ZMod p → (ZMod p × ZMod p) × ZMod p := fun x => (x, relabelTarget π₂ x)
  have hprob_uD : IsProbabilityMeasure (uniformOn (D : Set (ZMod p × ZMod p))) :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) hD_nonempty
  let μ₁ : Measure ((ZMod p × ZMod p) × ZMod p) := (uniformOn (D : Set _)).map φ₁
  let μ₂ : Measure ((ZMod p × ZMod p) × ZMod p) := (uniformOn (D : Set _)).map φ₂
  have hprob_μ₁ : IsProbabilityMeasure μ₁ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr hprob_uD
  have hprob_μ₂ : IsProbabilityMeasure μ₂ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr hprob_uD
  let δ₀ : ℝ≥0∞ := ENNReal.ofReal (disagreeFrac (relabelTarget π₂) (relabelTarget π))
  have hδ₀_eq : δ₀ = (D.card : ℝ≥0∞) / ((p * p : ℕ) : ℝ≥0∞) := by
    dsimp only [δ₀, disagreeFrac, disagreeCount]
    have hpp_pos : (0 : ℝ) < ((p * p : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
    rw [hXcard, ENNReal.ofReal_div_of_pos hpp_pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  have hδ₀_le : δ₀ ≤ ε := by
    have hfrac : disagreeFrac (relabelTarget π₂) (relabelTarget π) ≤ 6 / (p : ℝ) := by
      unfold disagreeFrac
      rw [disagreeCount_relabel_mul]
      exact transposition_disagreeFrac_le 1 2
    exact (ENNReal.ofReal_le_ofReal hfrac).trans hε_lo
  have hε_ne0 : ε ≠ 0 := by
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (6 / (p : ℝ)) :=
      ENNReal.ofReal_pos.mpr (div_pos (by norm_num) hp_pos)
    exact ne_of_gt (lt_of_lt_of_le hpos hε_lo)
  have hε_top : ε ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hε_hi
  -- Decompose `iidExampleLaw p π` and `iidExampleLaw p π₂` into shared `ρ_agree` + `δ₀ • μᵢ`.
  let ρ_agree : Measure ((ZMod p × ZMod p) × ZMod p) :=
    ((uniformOn (Set.univ : Set (ZMod p × ZMod p))).restrict (D : Set _)ᶜ).map φ₁
  have hdecomp : ∀ (π' : Equiv.Perm (ZMod p))
      (hagree : ∀ x, x ∉ (D : Set (ZMod p × ZMod p)) → relabelTarget π' x = relabelTarget π x),
      iidExampleLaw p π' =
        ρ_agree + δ₀ • (uniformOn (D : Set (ZMod p × ZMod p))).map
          (fun x => (x, relabelTarget π' x)) := by
    intro π' hagree
    let φ' : ZMod p × ZMod p → (ZMod p × ZMod p) × ZMod p := fun x => (x, relabelTarget π' x)
    ext A hA
    rw [iidExampleLaw_eq_map, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.map_apply (measurable_of_countable _) hA,
      Measure.map_apply (measurable_of_countable _) hA,
      Measure.map_apply (measurable_of_countable _) hA,
      Measure.restrict_apply (measurable_of_countable _ hA)]
    have hDmeas : MeasurableSet (D : Set (ZMod p × ZMod p)) := (Set.toFinite _).measurableSet
    have hsplit : uniformOn (Set.univ : Set (ZMod p × ZMod p)) (φ' ⁻¹' A) =
        uniformOn (Set.univ : Set (ZMod p × ZMod p)) (φ' ⁻¹' A ∩ (D : Set _)ᶜ) +
          uniformOn (Set.univ : Set (ZMod p × ZMod p)) (φ' ⁻¹' A ∩ (D : Set _)) := by
      have h := measure_inter_add_sdiff (φ' ⁻¹' A) hDmeas
        (μ := uniformOn (Set.univ : Set (ZMod p × ZMod p)))
      rw [Set.sdiff_eq, add_comm] at h
      exact h.symm
    have hpart1 : φ' ⁻¹' A ∩ (D : Set _)ᶜ = φ₁ ⁻¹' A ∩ (D : Set _)ᶜ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, φ', φ₁]
      constructor
      · rintro ⟨hx, hnotD⟩; exact ⟨by rwa [← hagree x hnotD], hnotD⟩
      · rintro ⟨hx, hnotD⟩; exact ⟨by rwa [hagree x hnotD], hnotD⟩
    have hpart2 : uniformOn (Set.univ : Set (ZMod p × ZMod p)) (φ' ⁻¹' A ∩ (D : Set _)) =
        δ₀ * uniformOn (D : Set (ZMod p × ZMod p)) (φ' ⁻¹' A) := by
      rw [uniformOn_univ, hXcard, hδ₀_eq, uniformOn, cond_apply hDmeas,
        Measure.count_apply_finset, div_eq_mul_inv, div_eq_mul_inv,
        Set.inter_comm (↑D : Set (ZMod p × ZMod p))]
      calc Measure.count (φ' ⁻¹' A ∩ (D : Set _)) * ((p * p : ℕ) : ℝ≥0∞)⁻¹
          = ((D.card : ℝ≥0∞) * (D.card : ℝ≥0∞)⁻¹) *
              (((p * p : ℕ) : ℝ≥0∞)⁻¹ * Measure.count (φ' ⁻¹' A ∩ (D : Set _))) := by
            rw [ENNReal.mul_inv_cancel hD_card_ne0 hD_card_top, one_mul, mul_comm]
        _ = ((D.card : ℝ≥0∞) * ((p * p : ℕ) : ℝ≥0∞)⁻¹) *
              ((D.card : ℝ≥0∞)⁻¹ * Measure.count (φ' ⁻¹' A ∩ (D : Set _))) := by ring
    rw [hsplit, hpart1, hpart2]
  have hρ₁ : iidExampleLaw p π = ρ_agree + δ₀ • μ₁ :=
    hdecomp π (fun _ _ => rfl)
  have hρ₂ : iidExampleLaw p π₂ = ρ_agree + δ₀ • μ₂ :=
    hdecomp π₂ (fun x hx => by
      by_contra hne_x
      exact hx (by simpa [D, disagreeSet] using hne_x))
  -- Construct `Q₁, Q₂` supported on `D ×ˢ univ`.
  let w : ℝ≥0∞ := (1 - ε) * δ₀ / ε
  have hw_le : w ≤ 1 := by
    rw [ENNReal.div_le_iff_le_mul (Or.inl hε_ne0) (Or.inl hε_top), one_mul]
    calc (1 - ε) * δ₀ ≤ 1 * δ₀ := mul_le_mul_of_nonneg_right tsub_le_self zero_le
      _ = δ₀ := one_mul δ₀
      _ ≤ ε := hδ₀_le
  have hεw : ε * w = (1 - ε) * δ₀ := ENNReal.mul_div_cancel hε_ne0 hε_top
  let μ₀ : Measure ((ZMod p × ZMod p) × ZMod p) := (2⁻¹ : ℝ≥0∞) • μ₁ + (2⁻¹ : ℝ≥0∞) • μ₂
  have hprob_μ₀ : IsProbabilityMeasure μ₀ := ⟨by
    simp only [μ₀, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.inv_two_add_inv_two⟩
  let Q₁ : Measure ((ZMod p × ZMod p) × ZMod p) := w • μ₂ + (1 - w) • μ₀
  let Q₂ : Measure ((ZMod p × ZMod p) × ZMod p) := w • μ₁ + (1 - w) • μ₀
  have hprob_Q₁ : IsProbabilityMeasure Q₁ := ⟨by
    simp only [Q₁, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [add_comm, tsub_add_cancel_of_le hw_le]⟩
  have hprob_Q₂ : IsProbabilityMeasure Q₂ := ⟨by
    simp only [Q₂, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [add_comm, tsub_add_cancel_of_le hw_le]⟩
  have hsupp_μ₁ : μ₁ ((D : Set (ZMod p × ZMod p))ᶜ ×ˢ Set.univ) = 0 := by
    rw [Measure.map_apply (measurable_of_countable _) (Set.toFinite _).measurableSet]
    have hpre : φ₁ ⁻¹' ((D : Set (ZMod p × ZMod p))ᶜ ×ˢ Set.univ) = (D : Set _)ᶜ := by
      ext x; simp [φ₁]
    rw [hpre, uniformOn, cond_apply (Set.toFinite _).measurableSet, Set.inter_compl_self,
      measure_empty, mul_zero]
  have hsupp_μ₂ : μ₂ ((D : Set (ZMod p × ZMod p))ᶜ ×ˢ Set.univ) = 0 := by
    rw [Measure.map_apply (measurable_of_countable _) (Set.toFinite _).measurableSet]
    have hpre : φ₂ ⁻¹' ((D : Set (ZMod p × ZMod p))ᶜ ×ˢ Set.univ) = (D : Set _)ᶜ := by
      ext x; simp [φ₂]
    rw [hpre, uniformOn, cond_apply (Set.toFinite _).measurableSet, Set.inter_compl_self,
      measure_empty, mul_zero]
  have hsupp_μ₀ : μ₀ ((D : Set (ZMod p × ZMod p))ᶜ ×ˢ Set.univ) = 0 := by
    simp [μ₀, hsupp_μ₁, hsupp_μ₂]
  have hsupp_Q₁ : Q₁ ((D : Set (ZMod p × ZMod p))ᶜ ×ˢ Set.univ) = 0 := by
    simp [Q₁, hsupp_μ₂, hsupp_μ₀]
  have hsupp_Q₂ : Q₂ ((D : Set (ZMod p × ZMod p))ᶜ ×ˢ Set.univ) = 0 := by
    simp [Q₂, hsupp_μ₁, hsupp_μ₀]
  refine ⟨Q₁, Q₂, hprob_Q₁, hprob_Q₂, hsupp_Q₁, hsupp_Q₂, ?_⟩
  ext A _
  rw [hρ₁, hρ₂]
  simp only [Q₁, Q₂, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  calc (1 - ε) * (ρ_agree A + δ₀ * μ₁ A) + ε * (w * μ₂ A + (1 - w) * μ₀ A)
      = (1 - ε) * ρ_agree A + ((1 - ε) * δ₀) * μ₁ A + (ε * w) * μ₂ A +
          (ε * (1 - w)) * μ₀ A := by ring
    _ = (1 - ε) * ρ_agree A + ((1 - ε) * δ₀) * μ₁ A + ((1 - ε) * δ₀) * μ₂ A +
          (ε * (1 - w)) * μ₀ A := by rw [hεw]
    _ = (1 - ε) * ρ_agree A + ((1 - ε) * δ₀) * μ₂ A + (ε * w) * μ₁ A +
          (ε * (1 - w)) * μ₀ A := by rw [hεw]; ring
    _ = (1 - ε) * (ρ_agree A + δ₀ * μ₂ A) + ε * (w * μ₁ A + (1 - w) * μ₀ A) := by ring

/-- **Matching Huber contamination breakdown minimax lower bound (exact recovery, `ε ≥ 6 / p`):**
for `p ≥ 4`, any permutation `π`, any sample size `n`, and contamination rate `6 / p ≤ ε ≤ 1`,
there exist probability noise laws `Q₁, Q₂` and guarded contaminated dataset laws `S₁, S₂`
with `tvDist S₁ S₂ = 0` such that EVERY estimator `A` suffers worst-case exact-recovery error
at least `1 / 2` (and for `p ≥ 5`, worst-case expected 0-1 risk at least `(p - 4) / p²`). -/
theorem contaminated_breakdown_leCam_lower_bound (hp : 4 ≤ p)
    (π : Equiv.Perm (ZMod p)) (n : ℕ) {ε : ℝ≥0∞}
    (hε_lo : ENNReal.ofReal (6 / (p : ℝ)) ≤ ε) (hε_hi : ε ≤ 1) :
    ∃ (Q₁ Q₂ : Measure ((ZMod p × ZMod p) × ZMod p))
      (S₁ S₂ : Measure (Fin n → (ZMod p × ZMod p) × ZMod p)),
      GuardedContaminated (iidExampleLaw p π) Q₁ ε S₁ ∧
      GuardedContaminated (iidExampleLaw p (π * Equiv.swap 1 2)) Q₂ ε S₂ ∧
      Probability.tvDist S₁ S₂ = 0 ∧
      (∀ A : (Fin n → (ZMod p × ZMod p) × ZMod p) → (ZMod p × ZMod p → ZMod p),
        ENNReal.ofReal (1 / 2) ≤
          max (S₁ {d | A d ≠ relabelTarget π})
              (S₂ {d | A d ≠ relabelTarget (π * Equiv.swap 1 2)})) ∧
      (∀ A : (Fin n → (ZMod p × ZMod p) × ZMod p) → (ZMod p × ZMod p → ZMod p),
        ENNReal.ofReal (((p - 4 : ℕ) : ℝ) / ((p : ℝ) * (p : ℝ))) ≤
          max (∫⁻ d, ENNReal.ofReal (disagreeFrac (A d) (relabelTarget π)) ∂S₁)
              (∫⁻ d, ENNReal.ofReal (disagreeFrac (A d) (relabelTarget (π * Equiv.swap 1 2))) ∂S₂)) := by
  let π₂ : Equiv.Perm (ZMod p) := π * Equiv.swap 1 2
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, _, _, hmix_eq⟩ :=
    contaminated_breakdown_exists_indistinguishable hp π hε_lo hε_hi
  let S₁ := StatLean.StatisticalLearning.sampleLaw ((1 - ε) • iidExampleLaw p π + ε • Q₁) n
  let S₂ := StatLean.StatisticalLearning.sampleLaw ((1 - ε) • iidExampleLaw p π₂ + ε • Q₂) n
  have hG₁ : GuardedContaminated (iidExampleLaw p π) Q₁ ε S₁ :=
    ⟨rfl, instIsProbabilityMeasureIidExampleLaw π, hQ₁, hε_hi⟩
  have hG₂ : GuardedContaminated (iidExampleLaw p π₂) Q₂ ε S₂ :=
    ⟨rfl, instIsProbabilityMeasureIidExampleLaw π₂, hQ₂, hε_hi⟩
  have : IsProbabilityMeasure S₁ := hG₁.isProbabilityMeasure
  have : IsProbabilityMeasure S₂ := hG₂.isProbabilityMeasure
  have hS_eq : S₁ = S₂ := by simp only [S₁, S₂, π₂, hmix_eq]
  have htv0 : Probability.tvDist S₁ S₂ = 0 := by rw [hS_eq, Probability.tvDist_self]
  have hne : relabelTarget π₂ ≠ relabelTarget π := by
    intro heq
    have hdis0 : disagreeCount (relabelTarget π₂) (relabelTarget π) = 0 := by
      simp [heq, disagreeCount, disagreeSet]
    rw [disagreeCount_relabel_mul] at hdis0
    apply swap_one_two_ne_target_one hp
    funext x
    by_contra hx
    have hmem : x ∈ disagreeSet (relabelTarget (Equiv.swap (1 : ZMod p) 2)) (relabelTarget 1) := by
      simpa [disagreeSet] using hx
    have hpos := Finset.card_pos.mpr ⟨x, hmem⟩
    exact absurd hdis0 (Nat.ne_of_gt hpos)
  refine ⟨Q₁, Q₂, S₁, S₂, hG₁, hG₂, htv0, ?_, ?_⟩
  · intro A
    let L₁ : (ZMod p × ZMod p → ZMod p) → ℝ := fun f => if f = relabelTarget π then 0 else 1
    let L₂ : (ZMod p × ZMod p → ZMod p) → ℝ := fun f => if f = relabelTarget π₂ then 0 else 1
    have hsep : ∀ f, (1 : ℝ) ≤ L₁ f + L₂ f := by
      intro f
      dsimp only [L₁, L₂]
      by_cases h1 : f = relabelTarget π
      · simp [h1, hne.symm]
      · split_ifs <;> norm_num
    have hlc := leCam_two_point_tv S₁ S₂ (h := A) (L₁ := L₁) (L₂ := L₂)
      (measurable_of_countable _) (measurable_of_countable _) hsep
    rw [htv0, tsub_zero, mul_one] at hlc
    have hint1 : ∫⁻ d, ENNReal.ofReal (L₁ (A d)) ∂S₁ = S₁ {d | A d ≠ relabelTarget π} := by
      have hind : (fun d => ENNReal.ofReal (L₁ (A d))) =
          ({d | A d ≠ relabelTarget π} : Set _).indicator 1 := by
        funext d
        by_cases h1 : A d = relabelTarget π <;> simp [L₁, h1]
      rw [hind, lintegral_indicator_one (Set.toFinite _).measurableSet]
    have hint2 : ∫⁻ d, ENNReal.ofReal (L₂ (A d)) ∂S₂ = S₂ {d | A d ≠ relabelTarget π₂} := by
      have hind : (fun d => ENNReal.ofReal (L₂ (A d))) =
          ({d | A d ≠ relabelTarget π₂} : Set _).indicator 1 := by
        funext d
        by_cases h2 : A d = relabelTarget π₂ <;> simp [L₂, h2]
      rw [hind, lintegral_indicator_one (Set.toFinite _).measurableSet]
    rwa [hint1, hint2] at hlc
  · intro A
    have h12 : (1 : ZMod p) ≠ 2 := by
      intro h
      have h10 : (1 : ZMod p) = 0 := by
        have := congrArg (fun x : ZMod p => x - 1) h
        simpa [show (2 : ZMod p) - 1 = 1 by ring] using this.symm
      have hval := congrArg ZMod.val h10
      rw [ZMod.val_zero, show (1 : ZMod p).val = 1 by
        simpa using (ZMod.val_natCast 1 (n := p)).trans (Nat.mod_eq_of_lt (by omega))] at hval
      omega
    have hsep_val : 2 * ((p - 4 : ℕ) : ℝ) / ((p : ℝ) * (p : ℝ)) ≤
        disagreeFrac (relabelTarget π) (relabelTarget π₂) := by
      rw [disagreeFrac_symm]
      have hmul : π₂ = Equiv.swap (π 1) (π 2) * π := by
        rw [swap_mul_eq_mul_swap]; simp [π₂]
      rw [hmul]
      exact disagreeFrac_swap_mul_ge π (fun h => h12 (π.injective h))
    have hsep : ∀ f, 2 * ((p - 4 : ℕ) : ℝ) / ((p : ℝ) * (p : ℝ)) ≤
        disagreeFrac f (relabelTarget π) + disagreeFrac f (relabelTarget π₂) := fun f =>
      hsep_val.trans (disagreeFrac_triangle (relabelTarget π) (relabelTarget π₂) f)
    have hlc := leCam_two_point_tv S₁ S₂ (h := A)
      (L₁ := fun f => disagreeFrac f (relabelTarget π))
      (L₂ := fun f => disagreeFrac f (relabelTarget π₂))
      (measurable_of_countable _) (measurable_of_countable _) hsep
    rw [htv0, tsub_zero, mul_one] at hlc
    have hhalf : 2 * ((p - 4 : ℕ) : ℝ) / ((p : ℝ) * (p : ℝ)) / 2 =
        ((p - 4 : ℕ) : ℝ) / ((p : ℝ) * (p : ℝ)) := by ring
    rwa [hhalf] at hlc

end ContaminatedBreakdown

end Regime3Contaminated

/-! ## Section 4: Regime 4 — `Sampling.SelectionBiased` (guarded selection bias) -/

section Regime4SelectionBiased

variable {p : ℕ} [NeZero p]

/-- **Single-hypothesis survival bound under bounded-below selection bias:**
under `GuardedSelectionBiased (iidExampleLaw p π) sel S`, if `sel (x, f*_π x) / Z ≥ c` for all
`x` (`0 < c ≤ 1`), then `S {d | ∀ i, f (d i).1 = (d i).2} ≤ exp (-n * c * disagreeFrac f f*_π)`. -/
theorem selectionBiased_zero_empErr_le_exp (π : Equiv.Perm (ZMod p)) {n : ℕ}
    {sel : (ZMod p × ZMod p) × ZMod p → ℝ≥0∞}
    {S : Measure (Fin n → (ZMod p × ZMod p) × ZMod p)}
    (hG : GuardedSelectionBiased (iidExampleLaw p π) sel S)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hlow : ∀ x : ZMod p × ZMod p,
      ENNReal.ofReal c ≤ sel (x, relabelTarget π x) / ∫⁻ z, sel z ∂iidExampleLaw p π)
    (f : ZMod p × ZMod p → ZMod p) :
    S {d | ∀ i, f (d i).1 = (d i).2} ≤
      ENNReal.ofReal (Real.exp (-(n : ℝ) * c * disagreeFrac f (relabelTarget π))) := by
  let ρ := iidExampleLaw p π
  let Z : ℝ≥0∞ := ∫⁻ z, sel z ∂ρ
  let ρ_sel : Measure ((ZMod p × ZMod p) × ZMod p) := Z⁻¹ • ρ.withDensity sel
  have : IsProbabilityMeasure ρ_sel := hG.isProbabilityMeasure_reweighted
  have hE_ge : ENNReal.ofReal (c * disagreeFrac f (relabelTarget π)) ≤
      ρ_sel {z | f z.1 ≠ z.2} := by
    have hE_meas : MeasurableSet {z : (ZMod p × ZMod p) × ZMod p | f z.1 ≠ z.2} :=
      (Set.toFinite _).measurableSet
    have hZ_ne0 : Z ≠ 0 := hG.integral_ne_zero
    have hZ_top : Z ≠ ⊤ := hG.integral_ne_top
    have h1 : ρ_sel {z | f z.1 ≠ z.2} =
        ∫⁻ z in {z | f z.1 ≠ z.2}, (sel z / Z) ∂ρ := by
      simp only [ρ_sel, Measure.smul_apply, smul_eq_mul, withDensity_apply _ hE_meas]
      rw [← lintegral_const_mul _ (measurable_of_countable _)]
      refine setLIntegral_congr_fun hE_meas fun z _ => ?_
      rw [div_eq_mul_inv, mul_comm]
    rw [h1]
    have hmap : ∫⁻ z in {z | f z.1 ≠ z.2}, (sel z / Z) ∂ρ =
        ∫⁻ x in {x : ZMod p × ZMod p | f x ≠ relabelTarget π x},
          (sel (x, relabelTarget π x) / Z) ∂uniformOn (Set.univ : Set (ZMod p × ZMod p)) := by
      have hpre : (fun x : ZMod p × ZMod p => (x, relabelTarget π x)) ⁻¹' {z | f z.1 ≠ z.2} =
          {x : ZMod p × ZMod p | f x ≠ relabelTarget π x} := by ext x; simp
      dsimp only [ρ]
      rw [iidExampleLaw_eq_map,
        setLIntegral_map hE_meas (measurable_of_countable _) (measurable_of_countable _), hpre]
    rw [hmap]
    calc ENNReal.ofReal (c * disagreeFrac f (relabelTarget π))
        = ENNReal.ofReal c * ENNReal.ofReal (disagreeFrac f (relabelTarget π)) :=
          ENNReal.ofReal_mul hc0.le
      _ = ENNReal.ofReal c *
            uniformOn (Set.univ : Set (ZMod p × ZMod p)) {x | f x ≠ relabelTarget π x} := by
          rw [← taskDist_uniformOn_eq_disagreeFrac f (relabelTarget π), taskDist]
      _ = ∫⁻ _x in {x : ZMod p × ZMod p | f x ≠ relabelTarget π x},
            ENNReal.ofReal c ∂uniformOn (Set.univ : Set (ZMod p × ZMod p)) := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ x in {x : ZMod p × ZMod p | f x ≠ relabelTarget π x},
            (sel (x, relabelTarget π x) / Z) ∂uniformOn (Set.univ : Set (ZMod p × ZMod p)) :=
          setLIntegral_mono (measurable_of_countable _) fun x _ => hlow x
  have hagree_le : ρ_sel {z | f z.1 = z.2} ≤
      ENNReal.ofReal (1 - c * disagreeFrac f (relabelTarget π)) := by
    have hcompl : {z : (ZMod p × ZMod p) × ZMod p | f z.1 = z.2} =
        {z : (ZMod p × ZMod p) × ZMod p | f z.1 ≠ z.2}ᶜ := by ext z; simp
    rw [hcompl, measure_compl (Set.toFinite _).measurableSet (measure_ne_top _ _), measure_univ]
    have hsub := tsub_le_tsub_left hE_ge (1 : ℝ≥0∞)
    have hof : (1 : ℝ≥0∞) - ENNReal.ofReal (c * disagreeFrac f (relabelTarget π)) =
        ENNReal.ofReal (1 - c * disagreeFrac f (relabelTarget π)) := by
      rw [← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub 1 (mul_nonneg hc0.le (disagreeFrac_nonneg f (relabelTarget π)))]
    exact hof ▸ hsub
  have hpi : {d : Fin n → (ZMod p × ZMod p) × ZMod p | ∀ i, f (d i).1 = (d i).2} =
      Set.univ.pi (fun _ : Fin n => {z : (ZMod p × ZMod p) × ZMod p | f z.1 = z.2}) := by
    ext d; simp
  have hS_eq : S = StatLean.StatisticalLearning.sampleLaw ρ_sel n := hG.selectionBiased
  rw [hS_eq]
  unfold StatLean.StatisticalLearning.sampleLaw
  rw [hpi, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcd_le1 : c * disagreeFrac f (relabelTarget π) ≤ 1 := by
    calc c * disagreeFrac f (relabelTarget π) ≤ 1 * 1 :=
          mul_le_mul hc1 (disagreeFrac_le_one f (relabelTarget π))
            (disagreeFrac_nonneg f (relabelTarget π)) zero_le_one
      _ = 1 := one_mul 1
  calc (ρ_sel {z | f z.1 = z.2}) ^ n
      ≤ (ENNReal.ofReal (1 - c * disagreeFrac f (relabelTarget π))) ^ n :=
        pow_le_pow_left' hagree_le n
    _ = ENNReal.ofReal ((1 - c * disagreeFrac f (relabelTarget π)) ^ n) :=
        (ENNReal.ofReal_pow (sub_nonneg.mpr hcd_le1) n).symm
    _ ≤ ENNReal.ofReal (Real.exp (-(n : ℝ) * (c * disagreeFrac f (relabelTarget π)))) :=
        ENNReal.ofReal_le_ofReal (pow_one_sub_le_exp hcd_le1 n)
    _ = ENNReal.ofReal (Real.exp (-(n : ℝ) * c * disagreeFrac f (relabelTarget π))) := by ring_nf

/-- **Effective-sample-size `Θ((p / c) log p)` recovery upper bound under selection bias:**
under `GuardedSelectionBiased (iidExampleLaw p π) sel S`, if `sel (x, f*_π x) / Z ≥ c` (`0 < c ≤ 1`),
then whenever `n ≥ (8 * p / c) * log (4 * p / δ)` (`p ≥ 2`, `0 < δ ≤ 1`), the probability that
ANY incorrect hypothesis `f ∈ hypothesisClass p \ {relabelTarget π}` fits the sample is at most `δ`.
Reduces identically to the `Θ(p log p)` IID bound when `c = 1`. -/
theorem selectionBiased_recovery_bound (hp : 2 ≤ p) (π : Equiv.Perm (ZMod p)) {n : ℕ}
    {sel : (ZMod p × ZMod p) × ZMod p → ℝ≥0∞}
    {S : Measure (Fin n → (ZMod p × ZMod p) × ZMod p)}
    (hG : GuardedSelectionBiased (iidExampleLaw p π) sel S)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hlow : ∀ x : ZMod p × ZMod p,
      ENNReal.ofReal c ≤ sel (x, relabelTarget π x) / ∫⁻ z, sel z ∂iidExampleLaw p π)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsample : (8 * (p : ℝ) / c) * Real.log (4 * (p : ℝ) / δ) ≤ (n : ℝ)) :
    S {d | ∃ f ∈ hypothesisClass p, f ≠ relabelTarget π ∧ ∀ i, f (d i).1 = (d i).2} ≤
      ENNReal.ofReal δ := by
  let H : Finset (ZMod p × ZMod p → ZMod p) := Finset.univ.image (relabelTarget (p := p))
  let Hwrong : Finset (ZMod p × ZMod p → ZMod p) := H.filter (fun f => f ≠ relabelTarget π)
  have hsub :
      {d : Fin n → (ZMod p × ZMod p) × ZMod p |
          ∃ f ∈ hypothesisClass p, f ≠ relabelTarget π ∧ ∀ i, f (d i).1 = (d i).2} ⊆
        ⋃ f ∈ Hwrong, {d : Fin n → (ZMod p × ZMod p) × ZMod p | ∀ i, f (d i).1 = (d i).2} := by
    rintro d ⟨f, hfH, hfne, hfit⟩
    have hfmem : f ∈ Hwrong := Finset.mem_filter.mpr
      ⟨by simpa [H, hypothesisClass, Set.mem_range] using hfH, hfne⟩
    exact Set.mem_biUnion hfmem hfit
  have hneff : 8 * (p : ℝ) * Real.log (4 * (p : ℝ) / δ) ≤ (n : ℝ) * c := by
    have hmul := mul_le_mul_of_nonneg_right hsample hc0.le
    have hcancel : (8 * (p : ℝ) / c) * Real.log (4 * (p : ℝ) / δ) * c =
        8 * (p : ℝ) * Real.log (4 * (p : ℝ) / δ) := by
      field_simp [hc0.ne']
    linarith
  calc S {d | ∃ f ∈ hypothesisClass p, f ≠ relabelTarget π ∧ ∀ i, f (d i).1 = (d i).2}
      ≤ S (⋃ f ∈ Hwrong, {d | ∀ i, f (d i).1 = (d i).2}) := measure_mono hsub
    _ ≤ ∑ f ∈ Hwrong, S {d | ∀ i, f (d i).1 = (d i).2} := measure_biUnion_finset_le _ _
    _ ≤ ∑ f ∈ Hwrong, ENNReal.ofReal (Real.exp (-((n : ℝ) * c) * disagreeFrac f (relabelTarget π))) := by
        refine Finset.sum_le_sum fun f _ => ?_
        have h := selectionBiased_zero_empErr_le_exp π hG hc0 hc1 hlow f
        simpa [show -((n : ℝ) * c) * disagreeFrac f (relabelTarget π) =
          -(n : ℝ) * c * disagreeFrac f (relabelTarget π) by ring] using h
    _ ≤ ENNReal.ofReal δ := stratified_exp_sum_le hp π hδ0 hδ1 hneff

/-- **Blind-spot indistinguishability under selection bias:** if `sel` vanishes on all pairs
touching two distinct symbols `u, v`, then `relabelTarget π` and `relabelTarget (Equiv.swap u v * π)`
induce the exact same reweighted measure and the exact same selection-biased dataset law
(`tvDist S₁ S₂ = 0`). -/
theorem selectionBiased_blindSpot_eq (π : Equiv.Perm (ZMod p)) {n : ℕ}
    {u v : ZMod p} {sel : (ZMod p × ZMod p) × ZMod p → ℝ≥0∞}
    {S₁ S₂ : Measure (Fin n → (ZMod p × ZMod p) × ZMod p)}
    (hblind : ∀ x ∈ touchSet π u ∪ touchSet π v,
      sel (x, relabelTarget π x) = 0 ∧ sel (x, relabelTarget (Equiv.swap u v * π) x) = 0)
    (hG₁ : GuardedSelectionBiased (iidExampleLaw p π) sel S₁)
    (hS₂ : Sampling.SelectionBiased (iidExampleLaw p (Equiv.swap u v * π)) sel S₂) :
    GuardedSelectionBiased (iidExampleLaw p (Equiv.swap u v * π)) sel S₂ ∧
      S₁ = S₂ ∧ Probability.tvDist S₁ S₂ = 0 := by
  let π₂ : Equiv.Perm (ZMod p) := Equiv.swap u v * π
  have hwd_eq : (iidExampleLaw p π).withDensity sel = (iidExampleLaw p π₂).withDensity sel := by
    ext A hA
    rw [withDensity_apply _ hA, withDensity_apply _ hA, iidExampleLaw_eq_map, iidExampleLaw_eq_map,
      setLIntegral_map hA (measurable_of_countable _) (measurable_of_countable _),
      setLIntegral_map hA (measurable_of_countable _) (measurable_of_countable _)]
    rw [← lintegral_indicator (measurable_of_countable _ hA),
      ← lintegral_indicator (measurable_of_countable _ hA)]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ touchSet π u ∪ touchSet π v
    · have h0 := hblind x hx
      simp only [Set.indicator_apply, Set.mem_preimage]
      split_ifs <;> simp [π₂, h0.1, h0.2]
    · rw [Finset.mem_union, not_or] at hx
      have hagree : relabelTarget π₂ x = relabelTarget π x := by
        have h := swap_agrees_on_missing_symbols π (fun _ : Fin 1 => x)
          (fun _ => hx.1) (fun _ => hx.2) ⟨0, Nat.zero_lt_one⟩
        exact h
      simp only [Set.indicator_apply, Set.mem_preimage, hagree]
  have hZ_eq : ∫⁻ z, sel z ∂iidExampleLaw p π = ∫⁻ z, sel z ∂iidExampleLaw p π₂ := by
    have h := congrArg (fun μ : Measure ((ZMod p × ZMod p) × ZMod p) => μ Set.univ) hwd_eq
    simpa [withDensity_apply _ MeasurableSet.univ] using h
  have hG₂ : GuardedSelectionBiased (iidExampleLaw p π₂) sel S₂ :=
    ⟨hS₂, hZ_eq ▸ hG₁.integral_ne_zero, hZ_eq ▸ hG₁.integral_ne_top⟩
  have hS_eq : S₁ = S₂ := by
    rw [hG₁.selectionBiased, hS₂, hZ_eq, hwd_eq]
  exact ⟨hG₂, hS_eq, by rw [hS_eq, Probability.tvDist_self]⟩

/-- **Matching vanishing-weight / blind-spot minimax lower bound under selection bias:**
whenever `p ≥ 5` and `sel` puts zero weight on the touch set of two distinct symbols `u ≠ v`,
`relabelTarget π` and `relabelTarget (Equiv.swap u v * π)` induce identical selection-biased
dataset laws (`tvDist S₁ S₂ = 0`), forcing EVERY estimator `A` to suffer worst-case exact-recovery
error at least `1 / 2` and worst-case expected 0-1 risk at least `(p - 4) / p²`. -/
theorem selectionBiased_blindSpot_lower_bound (hp : 5 ≤ p) (π : Equiv.Perm (ZMod p)) {n : ℕ}
    {u v : ZMod p} (huv : u ≠ v) {sel : (ZMod p × ZMod p) × ZMod p → ℝ≥0∞}
    {S₁ S₂ : Measure (Fin n → (ZMod p × ZMod p) × ZMod p)}
    (hblind : ∀ x ∈ touchSet π u ∪ touchSet π v,
      sel (x, relabelTarget π x) = 0 ∧ sel (x, relabelTarget (Equiv.swap u v * π) x) = 0)
    (hG₁ : GuardedSelectionBiased (iidExampleLaw p π) sel S₁)
    (hS₂ : Sampling.SelectionBiased (iidExampleLaw p (Equiv.swap u v * π)) sel S₂)
    (A : (Fin n → (ZMod p × ZMod p) × ZMod p) → (ZMod p × ZMod p → ZMod p)) :
    ENNReal.ofReal (1 / 2) ≤
      max (S₁ {d | A d ≠ relabelTarget π})
          (S₂ {d | A d ≠ relabelTarget (Equiv.swap u v * π)}) ∧
    ENNReal.ofReal (((p - 4 : ℕ) : ℝ) / ((p : ℝ) * (p : ℝ))) ≤
      max (∫⁻ d, ENNReal.ofReal (disagreeFrac (A d) (relabelTarget π)) ∂S₁)
          (∫⁻ d, ENNReal.ofReal (disagreeFrac (A d) (relabelTarget (Equiv.swap u v * π))) ∂S₂) := by
  let π₂ : Equiv.Perm (ZMod p) := Equiv.swap u v * π
  obtain ⟨hG₂, _, htv0⟩ := selectionBiased_blindSpot_eq π hblind hG₁ hS₂
  have : IsProbabilityMeasure S₁ := hG₁.isProbabilityMeasure
  have : IsProbabilityMeasure S₂ := hG₂.isProbabilityMeasure
  have hne : relabelTarget π₂ ≠ relabelTarget π := swap_relabelTarget_ne hp π huv
  constructor
  · let L₁ : (ZMod p × ZMod p → ZMod p) → ℝ := fun f => if f = relabelTarget π then 0 else 1
    let L₂ : (ZMod p × ZMod p → ZMod p) → ℝ := fun f => if f = relabelTarget π₂ then 0 else 1
    have hsep : ∀ f, (1 : ℝ) ≤ L₁ f + L₂ f := by
      intro f
      dsimp only [L₁, L₂]
      by_cases h1 : f = relabelTarget π
      · simp [h1, hne.symm]
      · split_ifs <;> norm_num
    have hlc := leCam_two_point_tv S₁ S₂ (h := A) (L₁ := L₁) (L₂ := L₂)
      (measurable_of_countable _) (measurable_of_countable _) hsep
    rw [htv0, tsub_zero, mul_one] at hlc
    have hint1 : ∫⁻ d, ENNReal.ofReal (L₁ (A d)) ∂S₁ = S₁ {d | A d ≠ relabelTarget π} := by
      have hind : (fun d => ENNReal.ofReal (L₁ (A d))) =
          ({d | A d ≠ relabelTarget π} : Set _).indicator 1 := by
        funext d
        by_cases h1 : A d = relabelTarget π <;> simp [L₁, h1]
      rw [hind, lintegral_indicator_one (Set.toFinite _).measurableSet]
    have hint2 : ∫⁻ d, ENNReal.ofReal (L₂ (A d)) ∂S₂ = S₂ {d | A d ≠ relabelTarget π₂} := by
      have hind : (fun d => ENNReal.ofReal (L₂ (A d))) =
          ({d | A d ≠ relabelTarget π₂} : Set _).indicator 1 := by
        funext d
        by_cases h2 : A d = relabelTarget π₂ <;> simp [L₂, h2]
      rw [hind, lintegral_indicator_one (Set.toFinite _).measurableSet]
    rwa [hint1, hint2] at hlc
  · have hsep_val : 2 * ((p - 4 : ℕ) : ℝ) / ((p : ℝ) * (p : ℝ)) ≤
        disagreeFrac (relabelTarget π) (relabelTarget π₂) := by
      rw [disagreeFrac_symm]
      exact disagreeFrac_swap_mul_ge π huv
    have hsep : ∀ f, 2 * ((p - 4 : ℕ) : ℝ) / ((p : ℝ) * (p : ℝ)) ≤
        disagreeFrac f (relabelTarget π) + disagreeFrac f (relabelTarget π₂) := fun f =>
      hsep_val.trans (disagreeFrac_triangle (relabelTarget π) (relabelTarget π₂) f)
    have hlc := leCam_two_point_tv S₁ S₂ (h := A)
      (L₁ := fun f => disagreeFrac f (relabelTarget π))
      (L₂ := fun f => disagreeFrac f (relabelTarget π₂))
      (measurable_of_countable _) (measurable_of_countable _) hsep
    rw [htv0, tsub_zero, mul_one] at hlc
    have hhalf : 2 * ((p - 4 : ℕ) : ℝ) / ((p : ℝ) * (p : ℝ)) / 2 =
        ((p - 4 : ℕ) : ℝ) / ((p : ℝ) * (p : ℝ)) := by ring
    rwa [hhalf] at hlc

end Regime4SelectionBiased

/-! ## Section 5: Algorithm-Independent Minimax 0-1 Risk Lower Bound Lifts -/

section MinimaxLift

variable {p : ℕ} [NeZero p]

/-! ### 5A: Two-point transposition TV coupling and `leCam_two_point_tv` minimax risk lifts -/

/-- **General deterministic coupling TV bound:** if two dataset laws are pushforwards of the same
input-tuple distribution `P_X` along `x ↦ (i ↦ (x i, f₁ (x i)))` and
`x ↦ (i ↦ (x i, f₂ (x i)))`, then their total variation distance is bounded above by the
probability that at least one sampled input lies in the disagreement set:
`tvDist S₁ S₂ ≤ 1 - P_X {x | ∀ i, f₁ (x i) = f₂ (x i)}`. -/
theorem tvDist_deterministic_map_le {X Y : Type*} {n : ℕ}
    [MeasurableSpace X] [MeasurableSpace Y]
    (P_X : Measure (Fin n → X)) [IsProbabilityMeasure P_X]
    {f₁ f₂ : X → Y}
    (hφ₁ : Measurable (fun (x : Fin n → X) (i : Fin n) => (x i, f₁ (x i))))
    (hφ₂ : Measurable (fun (x : Fin n → X) (i : Fin n) => (x i, f₂ (x i))))
    (hG : MeasurableSet {x : Fin n → X | ∀ i, f₁ (x i) = f₂ (x i)}) :
    Probability.tvDist (P_X.map (fun x i => (x i, f₁ (x i))))
        (P_X.map (fun x i => (x i, f₂ (x i)))) ≤
      1 - P_X {x : Fin n → X | ∀ i, f₁ (x i) = f₂ (x i)} := by
  let φ₁ : (Fin n → X) → (Fin n → X × Y) := fun x i => (x i, f₁ (x i))
  let φ₂ : (Fin n → X) → (Fin n → X × Y) := fun x i => (x i, f₂ (x i))
  let G : Set (Fin n → X) := {x | ∀ i, f₁ (x i) = f₂ (x i)}
  have h1G : (1 : ℝ≥0∞) - P_X G = P_X Gᶜ := by
    rw [measure_compl hG (measure_ne_top P_X G), measure_univ]
  rw [h1G]
  refine iSup₂_le fun E hE => ?_
  rw [Measure.map_apply hφ₁ hE, Measure.map_apply hφ₂ hE]
  have hEqG : φ₁ ⁻¹' E ∩ G = φ₂ ⁻¹' E ∩ G := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, G, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hx, hagree⟩
      have hφ : φ₁ x = φ₂ x := funext fun i => by simp [φ₁, φ₂, hagree i]
      exact ⟨hφ ▸ hx, hagree⟩
    · rintro ⟨hx, hagree⟩
      have hφ : φ₁ x = φ₂ x := funext fun i => by simp [φ₁, φ₂, hagree i]
      exact ⟨hφ.symm ▸ hx, hagree⟩
  have hsplit₁ : (P_X (φ₁ ⁻¹' E)).toReal =
      (P_X (φ₁ ⁻¹' E ∩ G)).toReal + (P_X (φ₁ ⁻¹' E ∩ Gᶜ)).toReal := by
    have h := measure_inter_add_sdiff (φ₁ ⁻¹' E) hG (μ := P_X)
    rw [Set.sdiff_eq] at h
    rw [← h, ENNReal.toReal_add (measure_ne_top P_X _) (measure_ne_top P_X _)]
  have hsplit₂ : (P_X (φ₂ ⁻¹' E)).toReal =
      (P_X (φ₂ ⁻¹' E ∩ G)).toReal + (P_X (φ₂ ⁻¹' E ∩ Gᶜ)).toReal := by
    have h := measure_inter_add_sdiff (φ₂ ⁻¹' E) hG (μ := P_X)
    rw [Set.sdiff_eq] at h
    rw [← h, ENNReal.toReal_add (measure_ne_top P_X _) (measure_ne_top P_X _)]
  have hsub_eq : (P_X (φ₁ ⁻¹' E)).toReal - (P_X (φ₂ ⁻¹' E)).toReal =
      (P_X (φ₁ ⁻¹' E ∩ Gᶜ)).toReal - (P_X (φ₂ ⁻¹' E ∩ Gᶜ)).toReal := by
    rw [hsplit₁, hsplit₂, hEqG]; ring
  have h1_le : (P_X (φ₁ ⁻¹' E ∩ Gᶜ)).toReal ≤ (P_X Gᶜ).toReal :=
    ENNReal.toReal_mono (measure_ne_top P_X _) (measure_mono Set.inter_subset_right)
  have h2_le : (P_X (φ₂ ⁻¹' E ∩ Gᶜ)).toReal ≤ (P_X Gᶜ).toReal :=
    ENNReal.toReal_mono (measure_ne_top P_X _) (measure_mono Set.inter_subset_right)
  have habs : |(P_X (φ₁ ⁻¹' E)).toReal - (P_X (φ₂ ⁻¹' E)).toReal| ≤ (P_X Gᶜ).toReal := by
    rw [hsub_eq, abs_le]
    have hnn1 : 0 ≤ (P_X (φ₁ ⁻¹' E ∩ Gᶜ)).toReal := ENNReal.toReal_nonneg
    have hnn2 : 0 ≤ (P_X (φ₂ ⁻¹' E ∩ Gᶜ)).toReal := ENNReal.toReal_nonneg
    constructor <;> linarith
  calc ENNReal.ofReal |(P_X (φ₁ ⁻¹' E)).toReal - (P_X (φ₂ ⁻¹' E)).toReal|
      ≤ ENNReal.ofReal (P_X Gᶜ).toReal := ENNReal.ofReal_le_ofReal habs
    _ = P_X Gᶜ := ENNReal.ofReal_toReal (measure_ne_top P_X _)

/-- **Two-point transposition TV upper bound under `Sampling.IID`:**
`tvDist (iidDatasetLaw p π n) (iidDatasetLaw p (Equiv.swap u v * π) n) ≤ 1 - (1 - 6 / p) ^ n`. -/
theorem tvDist_iid_swap_le (hp : 6 ≤ p) (π : Equiv.Perm (ZMod p)) (u v : ZMod p) (n : ℕ) :
    Probability.tvDist (iidDatasetLaw p π n) (iidDatasetLaw p (Equiv.swap u v * π) n) ≤
      1 - ENNReal.ofReal ((1 - 6 / (p : ℝ)) ^ n) := by
  let π₂ := Equiv.swap u v * π
  rw [iidDatasetLaw_eq_map π n, iidDatasetLaw_eq_map π₂ n]
  have htv := tvDist_deterministic_map_le
    (Measure.pi fun _ : Fin n => uniformOn (Set.univ : Set (ZMod p × ZMod p)))
    (f₁ := relabelTarget π) (f₂ := relabelTarget π₂)
    (measurable_of_countable _) (measurable_of_countable _) (Set.toFinite _).measurableSet
  refine htv.trans (tsub_le_tsub_left ?_ 1)
  have hG_eq :
      (Measure.pi fun _ : Fin n => uniformOn (Set.univ : Set (ZMod p × ZMod p)))
          {x | ∀ i, relabelTarget π (x i) = relabelTarget π₂ (x i)} =
        ENNReal.ofReal ((1 - disagreeFrac (relabelTarget π₂) (relabelTarget π)) ^ n) := by
    have hpi : {x : Fin n → ZMod p × ZMod p | ∀ i, relabelTarget π (x i) = relabelTarget π₂ (x i)} =
        Set.univ.pi (fun _ : Fin n => {x : ZMod p × ZMod p | relabelTarget π₂ x = relabelTarget π x}) := by
      ext x; simp [eq_comm]
    rw [hpi, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h1 : uniformOn (Set.univ : Set (ZMod p × ZMod p))
          {x | relabelTarget π₂ x = relabelTarget π x} =
        ENNReal.ofReal (1 - disagreeFrac (relabelTarget π₂) (relabelTarget π)) := by
      have hc : {x : ZMod p × ZMod p | relabelTarget π₂ x = relabelTarget π x} =
          {x : ZMod p × ZMod p | relabelTarget π₂ x ≠ relabelTarget π x}ᶜ := by ext x; simp
      rw [hc, measure_compl (Set.toFinite _).measurableSet (measure_ne_top _ _), measure_univ,
        ← taskDist, taskDist_uniformOn_eq_disagreeFrac, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub 1 (disagreeFrac_nonneg _ _)]
    rw [h1, ENNReal.ofReal_pow (sub_nonneg.mpr (disagreeFrac_le_one _ _))]
  rw [hG_eq]
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have h6p : 6 / (p : ℝ) ≤ 1 := by
    rw [div_le_one hp_pos]; exact_mod_cast hp
  have hdis := disagreeFrac_swap_mul_le π u v
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by linarith) (by linarith) n)

/-- **Two-point `leCam_two_point_tv` minimax expected 0-1 risk lower bound under `Sampling.IID`:**
for `p ≥ 6`, `u ≠ v`, and EVERY estimator `A`,
`((p - 4) / p²) * (1 - 6 / p) ^ n ≤ max (E_{S₁}[risk f₁]) (E_{S₂}[risk f₂])`. -/
theorem iid_twoPoint_minimax_risk_lower_bound (hp : 6 ≤ p) (π : Equiv.Perm (ZMod p))
    {u v : ZMod p} (huv : u ≠ v) (n : ℕ)
    (A : (Fin n → (ZMod p × ZMod p) × ZMod p) → (ZMod p × ZMod p → ZMod p)) :
    ENNReal.ofReal (((p - 4 : ℕ) : ℝ) / ((p : ℝ) * (p : ℝ)) * (1 - 6 / (p : ℝ)) ^ n) ≤
      max (∫⁻ d, ENNReal.ofReal (disagreeFrac (A d) (relabelTarget π)) ∂iidDatasetLaw p π n)
          (∫⁻ d, ENNReal.ofReal (disagreeFrac (A d) (relabelTarget (Equiv.swap u v * π)))
            ∂iidDatasetLaw p (Equiv.swap u v * π) n) := by
  let π₂ := Equiv.swap u v * π
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have h6p : 6 / (p : ℝ) ≤ 1 := by rw [div_le_one hp_pos]; exact_mod_cast hp
  have hsep_val : 2 * ((p - 4 : ℕ) : ℝ) / ((p : ℝ) * (p : ℝ)) ≤
      disagreeFrac (relabelTarget π) (relabelTarget π₂) := by
    rw [disagreeFrac_symm]; exact disagreeFrac_swap_mul_ge π huv
  have hsep : ∀ f, 2 * ((p - 4 : ℕ) : ℝ) / ((p : ℝ) * (p : ℝ)) ≤
      disagreeFrac f (relabelTarget π) + disagreeFrac f (relabelTarget π₂) := fun f =>
    hsep_val.trans (disagreeFrac_triangle (relabelTarget π) (relabelTarget π₂) f)
  have hlc := leCam_two_point_tv (iidDatasetLaw p π n) (iidDatasetLaw p π₂ n) (h := A)
    (L₁ := fun f => disagreeFrac f (relabelTarget π))
    (L₂ := fun f => disagreeFrac f (relabelTarget π₂))
    (measurable_of_countable _) (measurable_of_countable _) hsep
  have h1tv : ENNReal.ofReal ((1 - 6 / (p : ℝ)) ^ n) ≤
      1 - Probability.tvDist (iidDatasetLaw p π n) (iidDatasetLaw p π₂ n) := by
    have h := tvDist_iid_swap_le hp π u v n
    have h6p_nn : (0 : ℝ) ≤ 6 / (p : ℝ) := by positivity
    have hle1 : ENNReal.ofReal ((1 - 6 / (p : ℝ)) ^ n) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (pow_le_one₀ (by linarith) (by linarith))
    have hsub := tsub_le_tsub_left h (1 : ℝ≥0∞)
    have hid : (1 : ℝ≥0∞) - (1 - ENNReal.ofReal ((1 - 6 / (p : ℝ)) ^ n)) =
        ENNReal.ofReal ((1 - 6 / (p : ℝ)) ^ n) :=
      ENNReal.sub_sub_cancel ENNReal.one_ne_top hle1
    rwa [hid] at hsub
  have hhalf : 2 * ((p - 4 : ℕ) : ℝ) / ((p : ℝ) * (p : ℝ)) / 2 =
      ((p - 4 : ℕ) : ℝ) / ((p : ℝ) * (p : ℝ)) := by ring
  calc ENNReal.ofReal (((p - 4 : ℕ) : ℝ) / ((p : ℝ) * (p : ℝ)) * (1 - 6 / (p : ℝ)) ^ n)
      = ENNReal.ofReal (2 * ((p - 4 : ℕ) : ℝ) / ((p : ℝ) * (p : ℝ)) / 2) *
          ENNReal.ofReal ((1 - 6 / (p : ℝ)) ^ n) := by
        rw [hhalf, ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (2 * ((p - 4 : ℕ) : ℝ) / ((p : ℝ) * (p : ℝ)) / 2) *
          (1 - Probability.tvDist (iidDatasetLaw p π n) (iidDatasetLaw p π₂ n)) := by gcongr
    _ ≤ max (∫⁻ d, ENNReal.ofReal (disagreeFrac (A d) (relabelTarget π)) ∂iidDatasetLaw p π n)
            (∫⁻ d, ENNReal.ofReal (disagreeFrac (A d) (relabelTarget π₂))
              ∂iidDatasetLaw p π₂ n) := hlc

/-- **Two-point transposition TV upper bound under `Sampling.WithoutReplacement`:**
for `n ≤ p²`,
`tvDist S₁ S₂ ≤ 1 - ((p² - 6 * p).descFactorial n) / ((p²).descFactorial n)`. -/
theorem tvDist_withoutReplacement_swap_le (π : Equiv.Perm (ZMod p))
    (u v : ZMod p) {n : ℕ} (hn : n ≤ p * p)
    {S₁ S₂ : Measure (Fin n → (ZMod p × ZMod p) × ZMod p)}
    (hS₁ : Sampling.WithoutReplacement (relabelTask π) S₁)
    (hS₂ : Sampling.WithoutReplacement (relabelTask (Equiv.swap u v * π)) S₂) :
    Probability.tvDist S₁ S₂ ≤
      1 - ENNReal.ofReal
        (((p * p - 6 * p).descFactorial n : ℝ) / ((p * p).descFactorial n : ℝ)) := by
  let π₂ := Equiv.swap u v * π
  have hXcard : Fintype.card (ZMod p × ZMod p) = p * p := by
    rw [Fintype.card_prod, ZMod.card]
  have hnX : n ≤ Fintype.card (ZMod p × ZMod p) := hXcard ▸ hn
  have : IsProbabilityMeasure (uniformOn {x : Fin n → ZMod p × ZMod p | Function.Injective x}) :=
    isProbabilityMeasure_uniformOn_injective hnX
  rw [withoutReplacement_deterministic_eq_map (relabelTask_deterministic π) hS₁,
    withoutReplacement_deterministic_eq_map (relabelTask_deterministic π₂) hS₂]
  have htv := tvDist_deterministic_map_le
    (uniformOn {x : Fin n → ZMod p × ZMod p | Function.Injective x})
    (f₁ := relabelTarget π) (f₂ := relabelTarget π₂)
    (measurable_of_countable _) (measurable_of_countable _) (Set.toFinite _).measurableSet
  refine htv.trans (tsub_le_tsub_left ?_ 1)
  have hG_eq :
      uniformOn {x : Fin n → ZMod p × ZMod p | Function.Injective x}
          {x | ∀ i, relabelTarget π (x i) = relabelTarget π₂ (x i)} =
        ENNReal.ofReal
          (((p * p - disagreeCount (relabelTarget π₂) (relabelTarget π)).descFactorial n : ℝ) /
            ((p * p).descFactorial n : ℝ)) := by
    have hset : {x : Fin n → ZMod p × ZMod p | ∀ i, relabelTarget π (x i) = relabelTarget π₂ (x i)} =
        {x | ∀ i, x i ∉ disagreeSet (relabelTarget π₂) (relabelTarget π)} := by
      ext x; simp [disagreeSet, eq_comm]
    rw [hset, uniformOn_injective_avoid_eq hnX, hXcard]; rfl
  rw [hG_eq]
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  have hdis_le : disagreeCount (relabelTarget π₂) (relabelTarget π) ≤ 6 * p :=
    disagreeCount_swap_mul_le π u v
  have hsub_le : p * p - 6 * p ≤ p * p - disagreeCount (relabelTarget π₂) (relabelTarget π) :=
    Nat.sub_le_sub_left hdis_le (p * p)
  exact_mod_cast Nat.descFactorial_le n hsub_le

/-- **Two-point `leCam_two_point_tv` minimax expected 0-1 risk lower bound under
`Sampling.WithoutReplacement`:** for `u ≠ v`, `n ≤ p²`, and EVERY estimator `A`,
`((p - 4) / p²) * ((p² - 6 * p).descFactorial n / (p²).descFactorial n) ≤ max (E_{S₁}[risk f₁]) (E_{S₂}[risk f₂])`. -/
theorem withoutReplacement_twoPoint_minimax_risk_lower_bound
    (π : Equiv.Perm (ZMod p)) {u v : ZMod p} (huv : u ≠ v) {n : ℕ} (hn : n ≤ p * p)
    {S₁ S₂ : Measure (Fin n → (ZMod p × ZMod p) × ZMod p)}
    (hS₁ : Sampling.WithoutReplacement (relabelTask π) S₁)
    (hS₂ : Sampling.WithoutReplacement (relabelTask (Equiv.swap u v * π)) S₂)
    (A : (Fin n → (ZMod p × ZMod p) × ZMod p) → (ZMod p × ZMod p → ZMod p)) :
    ENNReal.ofReal (((p - 4 : ℕ) : ℝ) / ((p : ℝ) * (p : ℝ)) *
        (((p * p - 6 * p).descFactorial n : ℝ) / ((p * p).descFactorial n : ℝ))) ≤
      max (∫⁻ d, ENNReal.ofReal (disagreeFrac (A d) (relabelTarget π)) ∂S₁)
          (∫⁻ d, ENNReal.ofReal (disagreeFrac (A d) (relabelTarget (Equiv.swap u v * π))) ∂S₂) := by
  let π₂ := Equiv.swap u v * π
  have hXcard : Fintype.card (ZMod p × ZMod p) = p * p := by
    rw [Fintype.card_prod, ZMod.card]
  have hnX : n ≤ Fintype.card (ZMod p × ZMod p) := hXcard ▸ hn
  have : IsProbabilityMeasure S₁ := isProbabilityMeasure_withoutReplacement_of_le hnX hS₁
  have : IsProbabilityMeasure S₂ := isProbabilityMeasure_withoutReplacement_of_le hnX hS₂
  have hsep_val : 2 * ((p - 4 : ℕ) : ℝ) / ((p : ℝ) * (p : ℝ)) ≤
      disagreeFrac (relabelTarget π) (relabelTarget π₂) := by
    rw [disagreeFrac_symm]; exact disagreeFrac_swap_mul_ge π huv
  have hsep : ∀ f, 2 * ((p - 4 : ℕ) : ℝ) / ((p : ℝ) * (p : ℝ)) ≤
      disagreeFrac f (relabelTarget π) + disagreeFrac f (relabelTarget π₂) := fun f =>
    hsep_val.trans (disagreeFrac_triangle (relabelTarget π) (relabelTarget π₂) f)
  have hlc := leCam_two_point_tv S₁ S₂ (h := A)
    (L₁ := fun f => disagreeFrac f (relabelTarget π))
    (L₂ := fun f => disagreeFrac f (relabelTarget π₂))
    (measurable_of_countable _) (measurable_of_countable _) hsep
  have hratio_le1 : ((p * p - 6 * p).descFactorial n : ℝ) / ((p * p).descFactorial n : ℝ) ≤ 1 := by
    have hden_pos : (0 : ℝ) < ((p * p).descFactorial n : ℝ) :=
      Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hn)
    rw [div_le_one hden_pos]
    exact_mod_cast Nat.descFactorial_le n (Nat.sub_le _ _)
  have h1tv :
      ENNReal.ofReal (((p * p - 6 * p).descFactorial n : ℝ) / ((p * p).descFactorial n : ℝ)) ≤
        1 - Probability.tvDist S₁ S₂ := by
    have h := tvDist_withoutReplacement_swap_le π u v hn hS₁ hS₂
    have hle1 :
        ENNReal.ofReal (((p * p - 6 * p).descFactorial n : ℝ) / ((p * p).descFactorial n : ℝ)) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hratio_le1
    have hsub := tsub_le_tsub_left h (1 : ℝ≥0∞)
    have hid : (1 : ℝ≥0∞) -
        (1 - ENNReal.ofReal (((p * p - 6 * p).descFactorial n : ℝ) / ((p * p).descFactorial n : ℝ))) =
        ENNReal.ofReal (((p * p - 6 * p).descFactorial n : ℝ) / ((p * p).descFactorial n : ℝ)) :=
      ENNReal.sub_sub_cancel ENNReal.one_ne_top hle1
    rwa [hid] at hsub
  have hhalf : 2 * ((p - 4 : ℕ) : ℝ) / ((p : ℝ) * (p : ℝ)) / 2 =
      ((p - 4 : ℕ) : ℝ) / ((p : ℝ) * (p : ℝ)) := by ring
  calc ENNReal.ofReal (((p - 4 : ℕ) : ℝ) / ((p : ℝ) * (p : ℝ)) *
          (((p * p - 6 * p).descFactorial n : ℝ) / ((p * p).descFactorial n : ℝ)))
      = ENNReal.ofReal (2 * ((p - 4 : ℕ) : ℝ) / ((p : ℝ) * (p : ℝ)) / 2) *
          ENNReal.ofReal (((p * p - 6 * p).descFactorial n : ℝ) / ((p * p).descFactorial n : ℝ)) := by
        rw [hhalf, ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (2 * ((p - 4 : ℕ) : ℝ) / ((p : ℝ) * (p : ℝ)) / 2) *
          (1 - Probability.tvDist S₁ S₂) := by gcongr
    _ ≤ max (∫⁻ d, ENNReal.ofReal (disagreeFrac (A d) (relabelTarget π)) ∂S₁)
            (∫⁻ d, ENNReal.ofReal (disagreeFrac (A d) (relabelTarget π₂)) ∂S₂) := hlc

/-! ### 5B: Full `Ω(p log p)` algorithm-independent minimax lower bounds (WithoutReplacement & IID) -/

/-- **General absent-token involution symmetrization lower bound:**
if a permutation-indexed family of dataset laws `S π` is invariant at every dataset `d` under
swapping any two distinct tokens `u, v ∈ absentTokens d`, if every `S π` leaves at least two
tokens absent with probability at least `c`, and if the loss `L` separates every transposition
neighbor by at least `Δ`, then for EVERY estimator `A`,
`ENNReal.ofReal (Δ / 2) * c ≤ ⨆ π, ∫⁻ d, ENNReal.ofReal (L (A d) π) ∂(S π)`. -/
theorem minimax_lower_bound_of_absent_tokens {n : ℕ}
    (S : Equiv.Perm (ZMod p) → Measure (Fin n → (ZMod p × ZMod p) × ZMod p))
    (hinv : ∀ (π : Equiv.Perm (ZMod p)) (d : Fin n → (ZMod p × ZMod p) × ZMod p)
      {u v : ZMod p}, u ∈ absentTokens d → v ∈ absentTokens d →
      S (Equiv.swap u v * π) {d} = S π {d})
    {c : ℝ≥0∞}
    (hprob : ∀ π : Equiv.Perm (ZMod p), c ≤ S π {d | 2 ≤ (absentTokens d).card})
    {L : (ZMod p × ZMod p → ZMod p) → Equiv.Perm (ZMod p) → ℝ}
    {Δ : ℝ}
    (hsep : ∀ (f : ZMod p × ZMod p → ZMod p) (π : Equiv.Perm (ZMod p)) {u v : ZMod p},
      u ≠ v → Δ ≤ L f π + L f (Equiv.swap u v * π))
    (A : (Fin n → (ZMod p × ZMod p) × ZMod p) → (ZMod p × ZMod p → ZMod p)) :
    ENNReal.ofReal (Δ / 2) * c ≤
      ⨆ π : Equiv.Perm (ZMod p), ∫⁻ d, ENNReal.ofReal (L (A d) π) ∂(S π) := by
  rcases le_or_gt Δ 0 with hΔ | hΔ
  · rw [ENNReal.ofReal_of_nonpos (by linarith), zero_mul]
    exact zero_le
  set M : ℝ≥0∞ := ⨆ π : Equiv.Perm (ZMod p), ∫⁻ d, ENNReal.ofReal (L (A d) π) ∂(S π)
  let Dgood : Finset (Fin n → (ZMod p × ZMod p) × ZMod p) :=
    Finset.univ.filter (fun d => 2 ≤ (absentTokens d).card)
  -- Express finite-space `lintegral` as a finite sum over `d`.
  have hlint_eq : ∀ π : Equiv.Perm (ZMod p),
      ∫⁻ d, ENNReal.ofReal (L (A d) π) ∂(S π) =
        ∑ d : Fin n → (ZMod p × ZMod p) × ZMod p, ENNReal.ofReal (L (A d) π) * S π {d} := by
    intro π
    rw [lintegral_fintype]
  have hmeas_Dgood : ∀ π : Equiv.Perm (ZMod p),
      S π {d | 2 ≤ (absentTokens d).card} = ∑ d ∈ Dgood, S π {d} := by
    intro π
    have hset : {d : Fin n → (ZMod p × ZMod p) × ZMod p | 2 ≤ (absentTokens d).card} =
        ⋃ d ∈ Dgood, ({d} : Set _) := by
      ext d; simp [Dgood]
    rw [hset, measure_biUnion_finset]
    · intro d₁ _ d₂ _ hne
      exact Set.disjoint_singleton.mpr hne
    · intro d _
      exact measurableSet_singleton d
  -- For each `d ∈ Dgood`, pair `π` with `Equiv.swap u v * π`.
  have hpair_d : ∀ d ∈ Dgood,
      ENNReal.ofReal Δ * ∑ π : Equiv.Perm (ZMod p), S π {d} ≤
        2 * ∑ π : Equiv.Perm (ZMod p), ENNReal.ofReal (L (A d) π) * S π {d} := by
    intro d hd
    have h1lt : 1 < (absentTokens d).card := by
      have h2 := (Finset.mem_filter.mp hd).2
      omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h1lt
    let σ : Equiv.Perm (ZMod p) := Equiv.swap u v
    have hbij : ∑ π : Equiv.Perm (ZMod p), ENNReal.ofReal (L (A d) (σ * π)) * S (σ * π) {d} =
        ∑ π : Equiv.Perm (ZMod p), ENNReal.ofReal (L (A d) π) * S π {d} :=
      Equiv.sum_comp (Equiv.mulLeft σ) (fun π => ENNReal.ofReal (L (A d) π) * S π {d})
    calc ENNReal.ofReal Δ * ∑ π : Equiv.Perm (ZMod p), S π {d}
        = ∑ π : Equiv.Perm (ZMod p), ENNReal.ofReal Δ * S π {d} := Finset.mul_sum _ _ _
      _ ≤ ∑ π : Equiv.Perm (ZMod p),
            (ENNReal.ofReal (L (A d) π) + ENNReal.ofReal (L (A d) (σ * π))) * S π {d} := by
          refine Finset.sum_le_sum fun π _ => ?_
          refine mul_le_mul_of_nonneg_right ?_ zero_le
          exact (ENNReal.ofReal_le_ofReal (hsep (A d) π huv)).trans ENNReal.ofReal_add_le
      _ = ∑ π : Equiv.Perm (ZMod p),
            (ENNReal.ofReal (L (A d) π) * S π {d} +
              ENNReal.ofReal (L (A d) (σ * π)) * S (σ * π) {d}) := by
          refine Finset.sum_congr rfl fun π _ => ?_
          rw [add_mul, hinv π d hu hv]
      _ = (∑ π : Equiv.Perm (ZMod p), ENNReal.ofReal (L (A d) π) * S π {d}) +
            (∑ π : Equiv.Perm (ZMod p), ENNReal.ofReal (L (A d) (σ * π)) * S (σ * π) {d}) :=
          Finset.sum_add_distrib
      _ = 2 * ∑ π : Equiv.Perm (ZMod p), ENNReal.ofReal (L (A d) π) * S π {d} := by
          rw [hbij, two_mul]
  -- Sum over `d ∈ Dgood`, swap sums, and divide by `2 * Fintype.card (Equiv.Perm (ZMod p))`.
  let Nperm : ℕ := Fintype.card (Equiv.Perm (ZMod p))
  have hNperm_pos : 0 < Nperm := Fintype.card_pos_iff.mpr ⟨1⟩
  have hNperm_ne0 : (Nperm : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hNperm_pos)
  have hNperm_top : (Nperm : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top Nperm
  have hkey : (2 * (Nperm : ℝ≥0∞)) * (ENNReal.ofReal (Δ / 2) * c) ≤ (2 * (Nperm : ℝ≥0∞)) * M := by
    have h2Δ : 2 * ENNReal.ofReal (Δ / 2) = ENNReal.ofReal Δ := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
      ring_nf
    calc (2 * (Nperm : ℝ≥0∞)) * (ENNReal.ofReal (Δ / 2) * c)
        = ENNReal.ofReal Δ * ((Nperm : ℝ≥0∞) * c) := by
          rw [show (2 * (Nperm : ℝ≥0∞)) * (ENNReal.ofReal (Δ / 2) * c) =
            (2 * ENNReal.ofReal (Δ / 2)) * ((Nperm : ℝ≥0∞) * c) by ring, h2Δ]
      _ = ENNReal.ofReal Δ * ∑ _π : Equiv.Perm (ZMod p), c := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ENNReal.ofReal Δ * ∑ π : Equiv.Perm (ZMod p), S π {d | 2 ≤ (absentTokens d).card} :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun π _ => hprob π) zero_le
      _ = ENNReal.ofReal Δ * ∑ π : Equiv.Perm (ZMod p), ∑ d ∈ Dgood, S π {d} := by
          simp_rw [hmeas_Dgood]
      _ = ∑ d ∈ Dgood, ENNReal.ofReal Δ * ∑ π : Equiv.Perm (ZMod p), S π {d} := by
          rw [Finset.sum_comm, Finset.mul_sum]
      _ ≤ ∑ d ∈ Dgood, 2 * ∑ π : Equiv.Perm (ZMod p), ENNReal.ofReal (L (A d) π) * S π {d} :=
          Finset.sum_le_sum hpair_d
      _ = 2 * ∑ d ∈ Dgood, ∑ π : Equiv.Perm (ZMod p), ENNReal.ofReal (L (A d) π) * S π {d} :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * ∑ d : Fin n → (ZMod p × ZMod p) × ZMod p,
            ∑ π : Equiv.Perm (ZMod p), ENNReal.ofReal (L (A d) π) * S π {d} := by
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          exact Finset.sum_le_sum_of_subset (Finset.subset_univ Dgood)
      _ = 2 * ∑ π : Equiv.Perm (ZMod p), ∫⁻ d, ENNReal.ofReal (L (A d) π) ∂(S π) := by
          rw [Finset.sum_comm]
          simp_rw [hlint_eq]
      _ ≤ 2 * ∑ _π : Equiv.Perm (ZMod p), M := by
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          exact Finset.sum_le_sum fun π _ => le_iSup (fun π => ∫⁻ d, ENNReal.ofReal (L (A d) π) ∂(S π)) π
      _ = (2 * (Nperm : ℝ≥0∞)) * M := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  have h2N_ne0 : 2 * (Nperm : ℝ≥0∞) ≠ 0 := mul_ne_zero two_ne_zero hNperm_ne0
  have h2N_top : 2 * (Nperm : ℝ≥0∞) ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hNperm_top
  exact (ENNReal.mul_le_mul_iff_right h2N_ne0 h2N_top).mp hkey

/-- Under `Sampling.WithoutReplacement`, for `p ≥ 17` and `n ≤ (p / 24) * log (p - 1)`, with
probability at least `1 / 2` at least two tokens of `ZMod p` never appear in the dataset. -/
theorem withoutReplacement_absent_tokens_ge_two_prob (hp : 17 ≤ p)
    (π : Equiv.Perm (ZMod p)) {n : ℕ}
    (hn_small : (n : ℝ) ≤ (p : ℝ) / 24 * Real.log ((p - 1 : ℕ) : ℝ))
    {S : Measure (Fin n → (ZMod p × ZMod p) × ZMod p)}
    (hS : Sampling.WithoutReplacement (relabelTask π) S) :
    ENNReal.ofReal (1 / 2) ≤ S {d | 2 ≤ (absentTokens d).card} := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2n_le : 2 * n ≤ p * p := by
    have hlog_lt : Real.log ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by
      have h1 : ((p - 1 : ℕ) : ℝ) ≤ Real.exp (p : ℝ) := by
        have hle : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) + 1 := by
          have : p - 1 ≤ p + 1 := by omega
          exact_mod_cast this
        exact hle.trans (Real.add_one_le_exp (p : ℝ))
      have h2 := Real.log_le_log hp1_pos h1
      rwa [Real.log_exp] at h2
    have hR : 2 * (n : ℝ) ≤ (p : ℝ) * (p : ℝ) := by nlinarith
    exact_mod_cast hR
  have hn_le : n ≤ p * p := by omega
  have hXcard : Fintype.card (ZMod p × ZMod p) = p * p := by rw [Fintype.card_prod, ZMod.card]
  let S0 : Finset (ZMod p) := Finset.univ.erase (π 0)
  have hS0_card : S0.card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  let Ω : Finset (Fin n → ZMod p × ZMod p) := Finset.univ.filter (fun x => Function.Injective x)
  have hΩ_card : Ω.card = (p * p).descFactorial n := by
    rw [← hXcard]; convert card_injective_fin n
  have hΩ_pos : (0 : ℝ) < (Ω.card : ℝ) := by
    rw [hΩ_card]; exact Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hn_le)
  let absent : ZMod p → (Fin n → ZMod p × ZMod p) → Prop := fun u x => ∀ i : Fin n, x i ∉ touchSet π u
  let W : (Fin n → ZMod p × ZMod p) → ℕ := fun x => (S0.filter (fun u => absent u x)).card
  let q : ℝ := (((p * p - (3 * p - 3)).descFactorial n : ℝ) / ((p * p).descFactorial n : ℝ))
  have hsingle : ∀ u ∈ S0, ((Ω.filter (fun x => absent u x)).card : ℝ) / (Ω.card : ℝ) = q := by
    intro u hu
    have hu_ne : u ≠ π 0 := (Finset.mem_erase.mp hu).1
    have hcnt : (Ω.filter (fun x => absent u x)).card = (p * p - (3 * p - 3)).descFactorial n := by
      have heq : Ω.filter (fun x => absent u x) =
          Finset.univ.filter (fun x : Fin n → ZMod p × ZMod p =>
            Function.Injective x ∧ ∀ i, x i ∉ touchSet π u) := by ext x; simp [Ω, absent]
      rw [heq, ← hXcard, ← card_touchSet_eq π hu_ne]
      convert card_injective_fin_avoid n (touchSet π u)
    rw [hcnt, hΩ_card]
  have hpair : ∀ u ∈ S0, ∀ v ∈ S0, u ≠ v →
      ((Ω.filter (fun x => absent u x ∧ absent v x)).card : ℝ) / (Ω.card : ℝ) ≤ q ^ 2 := by
    intro u hu v hv huv
    have hu_ne : u ≠ π 0 := (Finset.mem_erase.mp hu).1
    have hv_ne : v ≠ π 0 := (Finset.mem_erase.mp hv).1
    let E : Finset (ZMod p × ZMod p) := touchSet π u ∪ touchSet π v
    have hcnt : (Ω.filter (fun x => absent u x ∧ absent v x)).card =
        (p * p - E.card).descFactorial n := by
      have heq : Ω.filter (fun x => absent u x ∧ absent v x) =
          Finset.univ.filter (fun x : Fin n → ZMod p × ZMod p =>
            Function.Injective x ∧ ∀ i, x i ∉ E) := by
        ext x
        simp only [Ω, absent, E, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union, not_or]
        constructor
        · rintro ⟨hinj, h1, h2⟩; exact ⟨hinj, fun i => ⟨h1 i, h2 i⟩⟩
        · rintro ⟨hinj, h⟩; exact ⟨hinj, fun i => (h i).1, fun i => (h i).2⟩
      rw [heq, ← hXcard]; convert card_injective_fin_avoid n E
    have hE_ge : 2 * (3 * p - 3) - 6 ≤ E.card := by
      have h1 : E.card + (touchSet π u ∩ touchSet π v).card =
          (touchSet π u).card + (touchSet π v).card :=
        Finset.card_union_add_card_inter (touchSet π u) (touchSet π v)
      have h2 := card_touchSet_eq π hu_ne
      have h3 := card_touchSet_eq π hv_ne
      have h4 := card_touchSet_inter_le π huv
      omega
    have hE_le : E.card ≤ p * p := by
      calc E.card ≤ (Finset.univ : Finset (ZMod p × ZMod p)).card := Finset.card_le_univ _
        _ = p * p := by rw [Finset.card_univ, hXcard]
    rw [hcnt, hΩ_card]
    exact descFactorial_neg_corr (by omega) hn_le hE_ge hE_le
  let μ : ℝ := ((p - 1 : ℕ) : ℝ) * q
  have hsum1 : ∑ x ∈ Ω, (W x : ℝ) = (Ω.card : ℝ) * μ := by
    have h1 : ∑ x ∈ Ω, (W x : ℝ) = ∑ u ∈ S0, ((Ω.filter (fun x => absent u x)).card : ℝ) := by
      have hW_ind : ∀ x, (W x : ℝ) = ∑ u ∈ S0, (if absent u x then (1 : ℝ) else 0) := fun x => by
        dsimp only [W]; rw [Finset.sum_boole]
      simp_rw [hW_ind]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => by rw [Finset.sum_boole]
    rw [h1]
    have hterm : ∀ u ∈ S0, ((Ω.filter (fun x => absent u x)).card : ℝ) = (Ω.card : ℝ) * q := by
      intro u hu; have hs := hsingle u hu; rw [div_eq_iff hΩ_pos.ne'] at hs; linarith
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hS0_card, nsmul_eq_mul]; ring
  have hsum2 : ∑ x ∈ Ω, ((W x : ℝ) ^ 2) ≤ (Ω.card : ℝ) * (μ + μ ^ 2) := by
    have h2 : ∑ x ∈ Ω, ((W x : ℝ) ^ 2) =
        ∑ u ∈ S0, ∑ v ∈ S0, ((Ω.filter (fun x => absent u x ∧ absent v x)).card : ℝ) := by
      have hWsq : ∀ x, (W x : ℝ) ^ 2 =
          ∑ u ∈ S0, ∑ v ∈ S0, (if absent u x ∧ absent v x then (1 : ℝ) else 0) := by
        intro x
        have hW_ind : (W x : ℝ) = ∑ u ∈ S0, (if absent u x then (1 : ℝ) else 0) := by
          dsimp only [W]; rw [Finset.sum_boole]
        rw [sq, hW_ind, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => by
          by_cases hu : absent u x <;> by_cases hv : absent v x <;> simp [hu, hv]
      simp_rw [hWsq]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => by rw [Finset.sum_boole]
    rw [h2]
    have hinner : ∀ u ∈ S0,
        ∑ v ∈ S0, ((Ω.filter (fun x => absent u x ∧ absent v x)).card : ℝ) ≤
          (Ω.card : ℝ) * (q + ((p - 1 : ℕ) : ℝ) * q ^ 2) := by
      intro u hu
      have hterm : ∀ v ∈ S0,
          ((Ω.filter (fun x => absent u x ∧ absent v x)).card : ℝ) ≤
            (if v = u then (Ω.card : ℝ) * q else (Ω.card : ℝ) * q ^ 2) := by
        intro v hv
        by_cases hvu : v = u
        · subst hvu; simp only [↓reduceIte, and_self]
          have hs := hsingle v hv; rw [div_eq_iff hΩ_pos.ne'] at hs; linarith
        · simp only [hvu, ↓reduceIte]
          have hpv := hpair u hu v hv (Ne.symm hvu); rw [div_le_iff₀ hΩ_pos] at hpv; linarith
      calc ∑ v ∈ S0, ((Ω.filter (fun x => absent u x ∧ absent v x)).card : ℝ)
          ≤ ∑ v ∈ S0, (if v = u then (Ω.card : ℝ) * q else (Ω.card : ℝ) * q ^ 2) :=
            Finset.sum_le_sum hterm
        _ ≤ ∑ v ∈ S0, ((if v = u then (Ω.card : ℝ) * q else 0) + (Ω.card : ℝ) * q ^ 2) := by
            refine Finset.sum_le_sum fun v _ => ?_
            by_cases hvu : v = u
            · simp only [hvu, ↓reduceIte]; exact le_add_of_nonneg_right (by positivity)
            · simp only [hvu, ↓reduceIte, zero_add, le_refl]
        _ = (∑ v ∈ S0, if v = u then (Ω.card : ℝ) * q else 0) +
              ∑ _v ∈ S0, (Ω.card : ℝ) * q ^ 2 := Finset.sum_add_distrib
        _ = (Ω.card : ℝ) * q + (S0.card : ℝ) * ((Ω.card : ℝ) * q ^ 2) := by
            rw [Finset.sum_ite_eq' S0 u, ite_eq_left_iff.mpr (fun h => absurd hu h),
              Finset.sum_const, nsmul_eq_mul]
        _ = (Ω.card : ℝ) * (q + ((p - 1 : ℕ) : ℝ) * q ^ 2) := by rw [hS0_card]; ring
    calc ∑ u ∈ S0, ∑ v ∈ S0, ((Ω.filter (fun x => absent u x ∧ absent v x)).card : ℝ)
        ≤ ∑ _u ∈ S0, (Ω.card : ℝ) * (q + ((p - 1 : ℕ) : ℝ) * q ^ 2) := Finset.sum_le_sum hinner
      _ = (S0.card : ℝ) * ((Ω.card : ℝ) * (q + ((p - 1 : ℕ) : ℝ) * q ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (Ω.card : ℝ) * (μ + μ ^ 2) := by rw [hS0_card]; dsimp only [μ]; ring
  have hμ_ge4 : 4 ≤ μ := by
    have hq_ge : Real.exp (-12 * (n : ℝ) / (p : ℝ)) ≤ q :=
      descFactorial_touchSet_ge_exp (by omega) h2n_le
    have harg : -((1 / 2 : ℝ) * Real.log ((p - 1 : ℕ) : ℝ)) ≤ -12 * (n : ℝ) / (p : ℝ) := by
      have h1 : 12 * (n : ℝ) / (p : ℝ) ≤ (1 / 2 : ℝ) * Real.log ((p - 1 : ℕ) : ℝ) := by
        rw [div_le_iff₀ hp_pos]; linarith
      have hneg : -12 * (n : ℝ) / (p : ℝ) = -(12 * (n : ℝ) / (p : ℝ)) := by ring
      rw [hneg]; linarith
    have hq_sqrt : 1 / Real.sqrt ((p - 1 : ℕ) : ℝ) ≤ q := by
      calc 1 / Real.sqrt ((p - 1 : ℕ) : ℝ)
          = Real.exp (-((1 / 2 : ℝ) * Real.log ((p - 1 : ℕ) : ℝ))) := by
            rw [Real.exp_neg, mul_comm (1 / 2 : ℝ), ← Real.rpow_def_of_pos hp1_pos,
              Real.sqrt_eq_rpow, one_div]
        _ ≤ Real.exp (-12 * (n : ℝ) / (p : ℝ)) := Real.exp_le_exp.mpr harg
        _ ≤ q := hq_ge
    have hsqrt_ge4 : (4 : ℝ) ≤ Real.sqrt ((p - 1 : ℕ) : ℝ) := by
      have h16 : (16 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by
        have : 16 ≤ p - 1 := by omega
        exact_mod_cast this
      calc (4 : ℝ) = Real.sqrt (4 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ = Real.sqrt 16 := by norm_num
        _ ≤ Real.sqrt ((p - 1 : ℕ) : ℝ) := Real.sqrt_le_sqrt h16
    calc (4 : ℝ) ≤ Real.sqrt ((p - 1 : ℕ) : ℝ) := hsqrt_ge4
      _ = ((p - 1 : ℕ) : ℝ) * (1 / Real.sqrt ((p - 1 : ℕ) : ℝ)) := by
          have hsq := Real.mul_self_sqrt hp1_pos.le
          have hspos : 0 < Real.sqrt ((p - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hp1_pos
          field_simp [hspos.ne']; linarith
      _ ≤ ((p - 1 : ℕ) : ℝ) * q := mul_le_mul_of_nonneg_left hq_sqrt hp1_pos.le
  have hvar : ∑ x ∈ Ω, ((W x : ℝ) - μ) ^ 2 ≤ (Ω.card : ℝ) * μ := by
    have hexpand : ∑ x ∈ Ω, ((W x : ℝ) - μ) ^ 2 =
        (∑ x ∈ Ω, (W x : ℝ) ^ 2) - 2 * μ * (∑ x ∈ Ω, (W x : ℝ)) + (Ω.card : ℝ) * μ ^ 2 := by
      have hpt : ∀ x, ((W x : ℝ) - μ) ^ 2 = (W x : ℝ) ^ 2 - 2 * μ * (W x : ℝ) + μ ^ 2 :=
        fun _ => by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul]
    rw [hexpand, hsum1]; linarith
  let Ωbad : Finset (Fin n → ZMod p × ZMod p) := Ω.filter (fun x => W x ≤ 1)
  let Ωgood : Finset (Fin n → ZMod p × ZMod p) := Ω.filter (fun x => 2 ≤ W x)
  have hpart_Ω : Ωbad.card + Ωgood.card = Ω.card := by
    have hnot : Ωgood = Ω.filter (fun x => ¬ W x ≤ 1) := by
      ext x; simp only [Ωgood, Finset.mem_filter]
      exact ⟨fun ⟨hx, h2⟩ => ⟨hx, by omega⟩, fun ⟨hx, h1⟩ => ⟨hx, by omega⟩⟩
    rw [hnot]; exact Finset.card_filter_add_card_filter_not _
  have hcheb : (Ωbad.card : ℝ) * (μ - 1) ^ 2 ≤ (Ω.card : ℝ) * μ := by
    calc (Ωbad.card : ℝ) * (μ - 1) ^ 2
        = ∑ _x ∈ Ωbad, (μ - 1) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ Ωbad, ((W x : ℝ) - μ) ^ 2 := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hw1 : (W x : ℝ) ≤ 1 := by exact_mod_cast (Finset.mem_filter.mp hx).2
          have hsq : (μ - 1) ^ 2 ≤ (μ - (W x : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by linarith) (by linarith) 2
          linarith [show ((W x : ℝ) - μ) ^ 2 = (μ - (W x : ℝ)) ^ 2 by ring]
      _ ≤ ∑ x ∈ Ω, ((W x : ℝ) - μ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
      _ ≤ (Ω.card : ℝ) * μ := hvar
  have hhalf_good : (1 / 2 : ℝ) ≤ (Ωgood.card : ℝ) / (Ω.card : ℝ) := by
    have h2μ : 2 * μ ≤ (μ - 1) ^ 2 := by nlinarith
    have hbad2 : 2 * (Ωbad.card : ℝ) ≤ (Ω.card : ℝ) := by
      have h1 : (Ωbad.card : ℝ) * (2 * μ) ≤ (Ω.card : ℝ) * μ :=
        (mul_le_mul_of_nonneg_left h2μ (Nat.cast_nonneg _)).trans hcheb
      nlinarith
    have hpartR : (Ωbad.card : ℝ) + (Ωgood.card : ℝ) = (Ω.card : ℝ) := by exact_mod_cast hpart_Ω
    rw [le_div_iff₀ hΩ_pos]; linarith
  have hpre_sub : {x : Fin n → ZMod p × ZMod p | 2 ≤ W x} ⊆
      (fun x : Fin n → ZMod p × ZMod p => fun i => (x i, relabelTarget π (x i))) ⁻¹'
        {d | 2 ≤ (absentTokens d).card} := by
    intro x hx
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hx ⊢
    have hsub_fin : S0.filter (fun u => absent u x) ⊆
        absentTokens (fun i => (x i, relabelTarget π (x i))) := by
      intro u hu
      have hu_abs : absent u x := (Finset.mem_filter.mp hu).2
      rw [absentTokens, Finset.mem_filter]
      refine ⟨Finset.mem_univ u, fun i => ?_⟩
      have hui := hu_abs i
      simp only [touchSet, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hui
      exact hui
    exact hx.trans (Finset.card_le_card hsub_fin)
  rw [withoutReplacement_deterministic_eq_map (relabelTask_deterministic π) hS,
    Measure.map_apply (measurable_of_countable _) (Set.toFinite _).measurableSet]
  have hprob_good :
      uniformOn {x : Fin n → ZMod p × ZMod p | Function.Injective x} {x | 2 ≤ W x} =
        ENNReal.ofReal ((Ωgood.card : ℝ) / (Ω.card : ℝ)) := by
    have hΩ_set : {x : Fin n → ZMod p × ZMod p | Function.Injective x} = (Ω : Set _) := by
      ext x; simp [Ω]
    have hInter : {x : Fin n → ZMod p × ZMod p | Function.Injective x} ∩ {x | 2 ≤ W x} =
        (Ωgood : Set _) := by ext x; simp [Ωgood, Ω]
    rw [uniformOn, cond_apply (Set.toFinite _).measurableSet, hInter, hΩ_set,
      Measure.count_apply_finset, Measure.count_apply_finset,
      ENNReal.ofReal_div_of_pos hΩ_pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
      div_eq_mul_inv, mul_comm]
  calc ENNReal.ofReal (1 / 2)
      ≤ ENNReal.ofReal ((Ωgood.card : ℝ) / (Ω.card : ℝ)) := ENNReal.ofReal_le_ofReal hhalf_good
    _ = uniformOn {x : Fin n → ZMod p × ZMod p | Function.Injective x} {x | 2 ≤ W x} :=
        hprob_good.symm
    _ ≤ uniformOn {x : Fin n → ZMod p × ZMod p | Function.Injective x}
          ((fun x i => (x i, relabelTarget π (x i))) ⁻¹' {d | 2 ≤ (absentTokens d).card}) :=
        measure_mono hpre_sub

/-- Singleton invariance of any pushforward dataset law under swapping two tokens absent from `d`. -/
private theorem map_singleton_swap_invariant {n : ℕ}
    (P_X : Measure (Fin n → ZMod p × ZMod p))
    (π : Equiv.Perm (ZMod p)) (d : Fin n → (ZMod p × ZMod p) × ZMod p)
    {u v : ZMod p} (hu : u ∈ absentTokens d) (hv : v ∈ absentTokens d) :
    P_X.map (fun x i => (x i, relabelTarget (Equiv.swap u v * π) (x i))) {d} =
      P_X.map (fun x i => (x i, relabelTarget π (x i))) {d} := by
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton d),
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton d)]
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff]
  rw [absentTokens, Finset.mem_filter] at hu hv
  constructor
  · intro h i
    have hxi : x i = (d i).1 := congrArg Prod.fst (h i)
    have hyi : relabelTarget (Equiv.swap u v * π) (x i) = (d i).2 := congrArg Prod.snd (h i)
    have hu' := hu.2 i
    have hv' := hv.2 i
    refine Prod.ext hxi ?_
    have hnot_u : x i ∉ touchSet (Equiv.swap u v * π) u := by
      rw [touchSet, Finset.mem_filter, not_and_or, not_or, not_or]
      exact Or.inr ⟨hxi ▸ hu'.1, hxi ▸ hu'.2.1, hyi ▸ hu'.2.2⟩
    have hnot_v : x i ∉ touchSet (Equiv.swap u v * π) v := by
      rw [touchSet, Finset.mem_filter, not_and_or, not_or, not_or]
      exact Or.inr ⟨hxi ▸ hv'.1, hxi ▸ hv'.2.1, hyi ▸ hv'.2.2⟩
    have hsw := swap_agrees_on_missing_symbols (Equiv.swap u v * π) (fun _ : Fin 1 => x i)
      (fun _ => hnot_u) (fun _ => hnot_v) ⟨0, Nat.zero_lt_one⟩
    have hinv_swap : Equiv.swap u v * (Equiv.swap u v * π) = π := by
      ext z; simp
    rw [hinv_swap] at hsw
    exact hsw.trans hyi
  · intro h i
    have hxi : x i = (d i).1 := congrArg Prod.fst (h i)
    have hyi : relabelTarget π (x i) = (d i).2 := congrArg Prod.snd (h i)
    have hu' := hu.2 i
    have hv' := hv.2 i
    refine Prod.ext hxi ?_
    have hnot_u : x i ∉ touchSet π u := by
      rw [touchSet, Finset.mem_filter, not_and_or, not_or, not_or]
      exact Or.inr ⟨hxi ▸ hu'.1, hxi ▸ hu'.2.1, hyi ▸ hu'.2.2⟩
    have hnot_v : x i ∉ touchSet π v := by
      rw [touchSet, Finset.mem_filter, not_and_or, not_or, not_or]
      exact Or.inr ⟨hxi ▸ hv'.1, hxi ▸ hv'.2.1, hyi ▸ hv'.2.2⟩
    have hsw := swap_agrees_on_missing_symbols π (fun _ : Fin 1 => x i)
      (fun _ => hnot_u) (fun _ => hnot_v) ⟨0, Nat.zero_lt_one⟩
    exact hsw.trans hyi

/-- **Algorithm-independent `Ω(p log p)` minimax exact-recovery lower bound under `Sampling.IID`:**
for `p ≥ 17` and `n ≤ (p / 12) * log (p - 1)`, EVERY estimator `A` suffers worst-case exact-recovery
error probability at least `1 / 4` across `π : Equiv.Perm (ZMod p)`. -/
theorem iid_minimax_exact_recovery_lower_bound (hp : 17 ≤ p) {n : ℕ}
    (hn_small : (n : ℝ) ≤ (p : ℝ) / 12 * Real.log ((p - 1 : ℕ) : ℝ))
    (A : (Fin n → (ZMod p × ZMod p) × ZMod p) → (ZMod p × ZMod p → ZMod p)) :
    ENNReal.ofReal (1 / 4) ≤
      ⨆ π : Equiv.Perm (ZMod p), iidDatasetLaw p π n {d | A d ≠ relabelTarget π} := by
  let L : (ZMod p × ZMod p → ZMod p) → Equiv.Perm (ZMod p) → ℝ :=
    fun f π => if f = relabelTarget π then 0 else 1
  have hsep : ∀ (f : ZMod p × ZMod p → ZMod p) (π : Equiv.Perm (ZMod p)) {u v : ZMod p},
      u ≠ v → (1 : ℝ) ≤ L f π + L f (Equiv.swap u v * π) := by
    intro f π u v huv
    dsimp only [L]
    have hne : relabelTarget (Equiv.swap u v * π) ≠ relabelTarget π :=
      swap_relabelTarget_ne (by omega) π huv
    by_cases h1 : f = relabelTarget π
    · simp [h1, hne.symm]
    · split_ifs <;> norm_num
  have hinv : ∀ (π : Equiv.Perm (ZMod p)) (d : Fin n → (ZMod p × ZMod p) × ZMod p)
      {u v : ZMod p}, u ∈ absentTokens d → v ∈ absentTokens d →
      iidDatasetLaw p (Equiv.swap u v * π) n {d} = iidDatasetLaw p π n {d} := by
    intro π d u v hu hv
    rw [iidDatasetLaw_eq_map, iidDatasetLaw_eq_map]
    exact map_singleton_swap_invariant _ π d hu hv
  have hbound := minimax_lower_bound_of_absent_tokens
    (fun π => iidDatasetLaw p π n) hinv
    (fun π => iid_absent_tokens_ge_two_prob hp π hn_small) hsep A
  have hlhs : ENNReal.ofReal (1 / 4 : ℝ) = ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
  rw [hlhs]
  refine hbound.trans_eq ?_
  refine iSup_congr fun π => ?_
  have hind : (fun d => ENNReal.ofReal (L (A d) π)) =
      ({d | A d ≠ relabelTarget π} : Set _).indicator 1 := by
    funext d
    by_cases h1 : A d = relabelTarget π <;> simp [L, h1]
  rw [hind, lintegral_indicator_one (Set.toFinite _).measurableSet]

/-- **Algorithm-independent `Ω(p log p)` minimax expected 0-1 excess risk lower bound under
`Sampling.IID`:** for `p ≥ 17` and `n ≤ (p / 12) * log (p - 1)`, EVERY estimator `A` suffers
worst-case expected population 0-1 risk at least `(p - 4) / (2 * p²)`. -/
theorem iid_minimax_risk_lower_bound (hp : 17 ≤ p) {n : ℕ}
    (hn_small : (n : ℝ) ≤ (p : ℝ) / 12 * Real.log ((p - 1 : ℕ) : ℝ))
    (A : (Fin n → (ZMod p × ZMod p) × ZMod p) → (ZMod p × ZMod p → ZMod p)) :
    ENNReal.ofReal (((p - 4 : ℕ) : ℝ) / (2 * ((p : ℝ) * (p : ℝ)))) ≤
      ⨆ π : Equiv.Perm (ZMod p),
        ∫⁻ d, ENNReal.ofReal (disagreeFrac (A d) (relabelTarget π)) ∂iidDatasetLaw p π n := by
  have hsep : ∀ (f : ZMod p × ZMod p → ZMod p) (π : Equiv.Perm (ZMod p)) {u v : ZMod p},
      u ≠ v → 2 * ((p - 4 : ℕ) : ℝ) / ((p : ℝ) * (p : ℝ)) ≤
        disagreeFrac f (relabelTarget π) + disagreeFrac f (relabelTarget (Equiv.swap u v * π)) := by
    intro f π u v huv
    have hge : 2 * ((p - 4 : ℕ) : ℝ) / ((p : ℝ) * (p : ℝ)) ≤
        disagreeFrac (relabelTarget π) (relabelTarget (Equiv.swap u v * π)) := by
      rw [disagreeFrac_symm]; exact disagreeFrac_swap_mul_ge π huv
    exact hge.trans (disagreeFrac_triangle (relabelTarget π) (relabelTarget (Equiv.swap u v * π)) f)
  have hinv : ∀ (π : Equiv.Perm (ZMod p)) (d : Fin n → (ZMod p × ZMod p) × ZMod p)
      {u v : ZMod p}, u ∈ absentTokens d → v ∈ absentTokens d →
      iidDatasetLaw p (Equiv.swap u v * π) n {d} = iidDatasetLaw p π n {d} := by
    intro π d u v hu hv
    rw [iidDatasetLaw_eq_map, iidDatasetLaw_eq_map]
    exact map_singleton_swap_invariant _ π d hu hv
  have hbound := minimax_lower_bound_of_absent_tokens
    (fun π => iidDatasetLaw p π n) hinv
    (fun π => iid_absent_tokens_ge_two_prob hp π hn_small) hsep A
  have hlhs : ENNReal.ofReal (((p - 4 : ℕ) : ℝ) / (2 * ((p : ℝ) * (p : ℝ)))) =
      ENNReal.ofReal (2 * ((p - 4 : ℕ) : ℝ) / ((p : ℝ) * (p : ℝ)) / 2) *
        ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  rw [hlhs]
  exact hbound

/-- **Algorithm-independent `Ω(p log p)` minimax exact-recovery lower bound under
`Sampling.WithoutReplacement`:** for `p ≥ 17`, `n ≤ (p / 24) * log (p - 1)`, and any family
`S π` satisfying `Sampling.WithoutReplacement (relabelTask π) (S π)`, EVERY estimator `A` suffers
worst-case exact-recovery error probability at least `1 / 4`. -/
theorem withoutReplacement_minimax_exact_recovery_lower_bound (hp : 17 ≤ p) {n : ℕ}
    (hn_small : (n : ℝ) ≤ (p : ℝ) / 24 * Real.log ((p - 1 : ℕ) : ℝ))
    (S : Equiv.Perm (ZMod p) → Measure (Fin n → (ZMod p × ZMod p) × ZMod p))
    (hS : ∀ π : Equiv.Perm (ZMod p), Sampling.WithoutReplacement (relabelTask π) (S π))
    (A : (Fin n → (ZMod p × ZMod p) × ZMod p) → (ZMod p × ZMod p → ZMod p)) :
    ENNReal.ofReal (1 / 4) ≤
      ⨆ π : Equiv.Perm (ZMod p), S π {d | A d ≠ relabelTarget π} := by
  let L : (ZMod p × ZMod p → ZMod p) → Equiv.Perm (ZMod p) → ℝ :=
    fun f π => if f = relabelTarget π then 0 else 1
  have hsep : ∀ (f : ZMod p × ZMod p → ZMod p) (π : Equiv.Perm (ZMod p)) {u v : ZMod p},
      u ≠ v → (1 : ℝ) ≤ L f π + L f (Equiv.swap u v * π) := by
    intro f π u v huv
    dsimp only [L]
    have hne : relabelTarget (Equiv.swap u v * π) ≠ relabelTarget π :=
      swap_relabelTarget_ne (by omega) π huv
    by_cases h1 : f = relabelTarget π
    · simp [h1, hne.symm]
    · split_ifs <;> norm_num
  have hinv : ∀ (π : Equiv.Perm (ZMod p)) (d : Fin n → (ZMod p × ZMod p) × ZMod p)
      {u v : ZMod p}, u ∈ absentTokens d → v ∈ absentTokens d →
      S (Equiv.swap u v * π) {d} = S π {d} := by
    intro π d u v hu hv
    rw [withoutReplacement_deterministic_eq_map (relabelTask_deterministic _) (hS _),
      withoutReplacement_deterministic_eq_map (relabelTask_deterministic _) (hS _)]
    exact map_singleton_swap_invariant _ π d hu hv
  have hbound := minimax_lower_bound_of_absent_tokens S hinv
    (fun π => withoutReplacement_absent_tokens_ge_two_prob hp π hn_small (hS π)) hsep A
  have hlhs : ENNReal.ofReal (1 / 4 : ℝ) = ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
  rw [hlhs]
  refine hbound.trans_eq ?_
  refine iSup_congr fun π => ?_
  have hind : (fun d => ENNReal.ofReal (L (A d) π)) =
      ({d | A d ≠ relabelTarget π} : Set _).indicator 1 := by
    funext d
    by_cases h1 : A d = relabelTarget π <;> simp [L, h1]
  rw [hind, lintegral_indicator_one (Set.toFinite _).measurableSet]

/-- **Algorithm-independent `Ω(p log p)` minimax expected 0-1 excess risk lower bound under
`Sampling.WithoutReplacement`:** for `p ≥ 17`, `n ≤ (p / 24) * log (p - 1)`, and any family
`S π` satisfying `Sampling.WithoutReplacement (relabelTask π) (S π)`, EVERY estimator `A` suffers
worst-case expected population 0-1 risk at least `(p - 4) / (2 * p²)`. -/
theorem withoutReplacement_minimax_risk_lower_bound (hp : 17 ≤ p) {n : ℕ}
    (hn_small : (n : ℝ) ≤ (p : ℝ) / 24 * Real.log ((p - 1 : ℕ) : ℝ))
    (S : Equiv.Perm (ZMod p) → Measure (Fin n → (ZMod p × ZMod p) × ZMod p))
    (hS : ∀ π : Equiv.Perm (ZMod p), Sampling.WithoutReplacement (relabelTask π) (S π))
    (A : (Fin n → (ZMod p × ZMod p) × ZMod p) → (ZMod p × ZMod p → ZMod p)) :
    ENNReal.ofReal (((p - 4 : ℕ) : ℝ) / (2 * ((p : ℝ) * (p : ℝ)))) ≤
      ⨆ π : Equiv.Perm (ZMod p),
        ∫⁻ d, ENNReal.ofReal (disagreeFrac (A d) (relabelTarget π)) ∂(S π) := by
  have hsep : ∀ (f : ZMod p × ZMod p → ZMod p) (π : Equiv.Perm (ZMod p)) {u v : ZMod p},
      u ≠ v → 2 * ((p - 4 : ℕ) : ℝ) / ((p : ℝ) * (p : ℝ)) ≤
        disagreeFrac f (relabelTarget π) + disagreeFrac f (relabelTarget (Equiv.swap u v * π)) := by
    intro f π u v huv
    have hge : 2 * ((p - 4 : ℕ) : ℝ) / ((p : ℝ) * (p : ℝ)) ≤
        disagreeFrac (relabelTarget π) (relabelTarget (Equiv.swap u v * π)) := by
      rw [disagreeFrac_symm]; exact disagreeFrac_swap_mul_ge π huv
    exact hge.trans (disagreeFrac_triangle (relabelTarget π) (relabelTarget (Equiv.swap u v * π)) f)
  have hinv : ∀ (π : Equiv.Perm (ZMod p)) (d : Fin n → (ZMod p × ZMod p) × ZMod p)
      {u v : ZMod p}, u ∈ absentTokens d → v ∈ absentTokens d →
      S (Equiv.swap u v * π) {d} = S π {d} := by
    intro π d u v hu hv
    rw [withoutReplacement_deterministic_eq_map (relabelTask_deterministic _) (hS _),
      withoutReplacement_deterministic_eq_map (relabelTask_deterministic _) (hS _)]
    exact map_singleton_swap_invariant _ π d hu hv
  have hbound := minimax_lower_bound_of_absent_tokens S hinv
    (fun π => withoutReplacement_absent_tokens_ge_two_prob hp π hn_small (hS π)) hsep A
  have hlhs : ENNReal.ofReal (((p - 4 : ℕ) : ℝ) / (2 * ((p : ℝ) * (p : ℝ)))) =
      ENNReal.ofReal (2 * ((p - 4 : ℕ) : ℝ) / ((p : ℝ) * (p : ℝ)) / 2) *
        ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  rw [hlhs]
  exact hbound

end MinimaxLift

end OpenTheory.Generative.RelabelledModAddSampling
