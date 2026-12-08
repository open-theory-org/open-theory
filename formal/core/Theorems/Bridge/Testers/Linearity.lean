import Assumptions.World.Task
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Tactic.FinCases

/-!
# The BLR Linearity Test (`Theorems/Bridge/Testers/Linearity.lean`)

Layer 5 (`Theorems.Bridge.Testers.Linearity`) upgrades legacy `Bridge/Linearity.lean` directly
onto `Assumptions.World.Task.IsAddHom`: under the uniform population on a finite abelian group `V`
with `x + x = 0` (such as `𝔽₂ᵈ`), the rejection probability of the Blum–Luby–Rubinfeld check
`f x + f y = f (x + y)` bounds the disagreement of `f` with some additive task (`blr`, constant
`1`); additive tasks are never rejected (`rej_eq_zero_of_isAddHom`). Proof by Fourier analysis on
the dual group.
-/

namespace OpenTheory.Theorems.Bridge.Testers.Linearity

open Finset OpenTheory.Assumptions.World
open scoped BigOperators

noncomputable section

open scoped Classical

variable {V : Type*} [AddCommGroup V] [Fintype V]

/-- The fraction of ordered pairs that fail the additivity test. -/
def rej (f : V → ZMod 2) : ℝ :=
  ((univ.filter fun p : V × V => f p.1 + f p.2 ≠ f (p.1 + p.2)).card : ℝ) /
    (Fintype.card V : ℝ) ^ 2

/-- The fraction of inputs on which two functions disagree. -/
def dist (f g : V → ZMod 2) : ℝ :=
  ((univ.filter fun x => f x ≠ g x).card : ℝ) / Fintype.card V

/-- An additive task passes every test. -/
theorem rej_eq_zero_of_isAddHom {f : V → ZMod 2}
    (hf : Task.IsAddHom f) : rej f = 0 := by
  obtain ⟨g, rfl⟩ := hf
  simp [rej, map_add]

/-- The sign encoding of a bit. -/
private def bitSign (b : ZMod 2) : ℝ := if b = 0 then 1 else -1

/-- The two elements of the bit field. -/
private theorem bit_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by
  fin_cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The sign encoding is injective. -/
private theorem bitSign_injective : Function.Injective bitSign := by
  intro a b h
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;>
    first | rfl | norm_num [bitSign, one_ne_zero] at h

/-- The sign encoding sends addition to multiplication. -/
private theorem bitSign_add (a b : ZMod 2) :
    bitSign (a + b) = bitSign a * bitSign b := by
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl
  all_goals
    try rw [show (1 : ZMod 2) + 1 = 0 by decide]
    norm_num [bitSign, one_ne_zero]

/-- The product of two signs records whether their bits agree. -/
private theorem bitSign_mul (a b : ZMod 2) :
    bitSign a * bitSign b = 1 - 2 * (if a ≠ b then 1 else 0) := by
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;>
    norm_num [bitSign, one_ne_zero, zero_ne_one]

/-- Summing sign products counts agreements minus disagreements. -/
private theorem sum_bitSign_mul {X : Type*} [Fintype X] (a b : X → ZMod 2) :
    ∑ x, bitSign (a x) * bitSign (b x) =
      (Fintype.card X : ℝ) - 2 * ((univ.filter fun x => a x ≠ b x).card : ℝ) := by
  simp_rw [bitSign_mul, sum_sub_distrib, ← mul_sum, ← sum_filter]
  simp

omit [Fintype V] in
/-- Every complex character on a group of exponent dividing two has sign values. -/
private theorem char_sign (hV : ∀ x : V, x + x = 0) (χ : AddChar V ℂ) (x : V) :
    χ x = ((bitSign (if χ x = 1 then 0 else 1)) : ℂ) := by
  classical
  have h : χ x * χ x = 1 := by rw [← χ.map_add_eq_mul, hV, χ.map_zero_eq_one]
  have roots : χ x = 1 ∨ χ x = -1 := by
    have hz : (χ x - 1) * (χ x + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hz with hz | hz
    · left; linear_combination hz
    · right; linear_combination hz
  rcases roots with hx | hx <;> norm_num [hx, bitSign]

/-- Decode a character as an additive map to the two-element field. -/
private def charHom (hV : ∀ x : V, x + x = 0) (χ : AddChar V ℂ) : V →+ ZMod 2 := by
  classical
  refine { toFun := fun x => if χ x = 1 then 0 else 1, map_zero' := ?_, map_add' := ?_ }
  · simp [χ.map_zero_eq_one]
  · intro x y
    apply bitSign_injective
    rw [bitSign_add, ← Complex.ofReal_inj, Complex.ofReal_mul,
      ← char_sign hV, ← char_sign hV, ← char_sign hV, χ.map_add_eq_mul]

omit [Fintype V] in
/-- The real part of a character is the sign of its decoded bit. -/
private theorem re_charHom (hV : ∀ x : V, x + x = 0) (χ : AddChar V ℂ) (x : V) :
    (χ x).re = bitSign (charHom hV χ x) := by
  classical
  exact congrArg Complex.re (char_sign hV χ x)

omit [Fintype V] in
/-- Taking real parts preserves multiplication for characters with real sign values. -/
private theorem re_char_add (hV : ∀ x : V, x + x = 0) (χ : AddChar V ℂ) (x y : V) :
    (χ (x + y)).re = (χ x).re * (χ y).re := by
  rw [re_charHom hV, map_add, bitSign_add, ← re_charHom hV, ← re_charHom hV]

/-- Orthogonality summed over the dual group, expressed in real numbers. -/
private theorem sum_re_char (x : V) :
    ∑ χ : AddChar V ℂ, (χ x).re = if x = 0 then (Fintype.card V : ℝ) else 0 := by
  classical
  simpa [map_sum, apply_ite Complex.re] using
    congrArg Complex.re (AddChar.sum_apply_eq_ite x)

/-- The unnormalized Fourier coefficient of a real-valued function. -/
private def coeff (F : V → ℝ) (χ : AddChar V ℂ) : ℝ := ∑ x, F x * (χ x).re

/-- Parseval's identity for unnormalized coefficients of a sign-valued function. -/
private theorem sum_coeff_sq (hV : ∀ x : V, x + x = 0) (f : V → ZMod 2) :
    ∑ χ, coeff (bitSign ∘ f) χ ^ 2 = (Fintype.card V : ℝ) ^ 2 := by
  classical
  have diagonal (x y : V) : x + y = 0 ↔ y = x :=
    ⟨fun h => add_left_cancel (h.trans (hV x).symm), fun h => h ▸ hV x⟩
  calc
    _ = ∑ χ : AddChar V ℂ, ∑ x : V, ∑ y : V,
          bitSign (f x) * bitSign (f y) * (χ (x + y)).re := by
      apply sum_congr rfl
      intro χ _
      simp only [coeff, Function.comp_apply, pow_two, sum_mul, mul_sum, re_char_add hV]
      congr 1
      ext x
      congr 1
      ext y
      ring
    _ = ∑ x : V, ∑ y : V, bitSign (f x) * bitSign (f y) *
          (∑ χ : AddChar V ℂ, (χ (x + y)).re) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
      simp_rw [mul_sum]
    _ = _ := by
      simp_rw [sum_re_char, diagonal, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true,
        bitSign_mul, ne_self_iff_false, ite_false]
      simp [pow_two]

/-- The third Fourier moment equals the signed sum of the BLR tests times the group size. -/
private theorem sum_coeff_cube (hV : ∀ x : V, x + x = 0) (F : V → ℝ) :
    ∑ χ, coeff F χ ^ 3 =
      (Fintype.card V : ℝ) * ∑ x, ∑ y, F x * F y * F (x + y) := by
  classical
  have diagonal (x y : V) : x + y = 0 ↔ y = x :=
    ⟨fun h => add_left_cancel (h.trans (hV x).symm), fun h => h ▸ hV x⟩
  calc
    _ = ∑ χ : AddChar V ℂ, ∑ x : V, ∑ y : V, ∑ z : V,
          F x * F y * F z * (χ (x + y + z)).re := by
      apply sum_congr rfl
      intro χ _
      rw [pow_succ, pow_two]
      simp only [coeff, sum_mul, mul_sum, re_char_add hV]
      congr 1
      ext x
      congr 1
      ext y
      congr 1
      ext z
      ring
    _ = ∑ x : V, ∑ y : V, ∑ z : V,
          F x * F y * F z * (∑ χ : AddChar V ℂ, (χ (x + y + z)).re) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      rw [sum_comm]
      simp_rw [mul_sum]
    _ = _ := by
      simp_rw [sum_re_char, diagonal, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true,
        mul_sum]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      ring

/-- BLR soundness: a successful local additivity test guarantees a nearby additive task. -/
theorem blr (hV : ∀ x : V, x + x = 0) (f : V → ZMod 2) :
    ∃ g : V →+ ZMod 2, Task.IsAddHom (⇑g) ∧ dist f g ≤ rej f := by
  classical
  let F := bitSign ∘ f
  let N : ℝ := Fintype.card V
  have hN : 0 < N := by dsimp [N]; positivity
  obtain ⟨χ, _, hχ⟩ := exists_max_image univ (coeff F) ⟨0, mem_univ _⟩
  refine ⟨charHom hV χ, ⟨_, rfl⟩, ?_⟩
  have bound : ∑ ψ, coeff F ψ ^ 3 ≤ coeff F χ * N ^ 2 := by
    rw [← sum_coeff_sq hV f, mul_sum]
    apply sum_le_sum
    intro ψ _
    rw [pow_succ, mul_comm (coeff F χ)]
    exact mul_le_mul_of_nonneg_left (hχ ψ (mem_univ _)) (sq_nonneg _)
  have tests :
      (∑ x, ∑ y, F x * F y * F (x + y)) = N ^ 2 - 2 * (rej f * N ^ 2) := by
    have signed := sum_bitSign_mul (fun p : V × V => f p.1 + f p.2)
      (fun p => f (p.1 + p.2))
    rw [Fintype.sum_prod_type] at signed
    simp only [F, Function.comp_apply, bitSign_add] at signed ⊢
    rw [signed]
    simp [rej, N, Fintype.card_prod, Nat.cast_mul, pow_two, hN.ne']
  have agreement : coeff F χ = N - 2 * (dist f (charHom hV χ) * N) := by
    simp only [coeff, F, Function.comp_apply, re_charHom hV]
    rw [sum_bitSign_mul f (charHom hV χ)]
    simp [dist, N, hN.ne']
  rw [sum_coeff_cube hV, tests, agreement] at bound
  change N * _ ≤ _ at bound
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (pow_pos hN 3)
  nlinarith only [bound]

end

end OpenTheory.Theorems.Bridge.Testers.Linearity
