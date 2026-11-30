import Assumptions.Task
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Local-to-global for juntas

Local-to-global for the atlas's quotient task primitive `Task.Junta` (the target depends only on
the coordinates in `J`), the ingredient a bridge tester needs. Inputs are bit vectors
`x : ι → ZMod 2` under the uniform population, labels live in an arbitrary type `B`.

The local check flips one coordinate outside `J`: `flipRej J f` is the probability, over `x`
uniform and `i` uniform in `Jᶜ`, that `f (x ⊕ eᵢ) ≠ f x`.

* Completeness (`flipRej_eq_zero_of_junta`): a junta on `J` is never rejected.
* Soundness (`exists_junta_dist_le`, hybrid argument): some junta `g` on `J` has
  `dist f g ≤ |Jᶜ| / 2 · flipRej J f`. Re-randomizing the coordinates of `Jᶜ` one at a time,
  the step at `i` changes `f` with probability `Inf_i(f) / 2`; summing over `i ∉ J` bounds the
  average distance from `f` to the juntas `x ↦ f (x on J, z off J)`, and the best `z` does at
  least as well as the average.
* `flipRej_eq_zero_iff`: the check accepts with certainty exactly the juntas on `J`.
* `exists_junta_dist_le_card`: the same bound with the constant `|ι| / 2`, independent of `J`.
-/

namespace OpenTheory.Bridge.Junta

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

variable {ι B : Type*} [Fintype ι]

/-- The bit vector `x` with coordinate `i` flipped. -/
def flipAt (i : ι) (x : ι → ZMod 2) : ι → ZMod 2 := Function.update x i (x i + 1)

/-- The rejection probability of the junta check: the fraction of pairs `(x, i)` with
`i ∉ J` such that flipping coordinate `i` of `x` changes the label. It is `0` when `J` is
everything. -/
def flipRej (J : Finset ι) (f : (ι → ZMod 2) → B) : ℝ :=
  (((univ ×ˢ Jᶜ).filter fun p : (ι → ZMod 2) × ι => f (flipAt p.2 p.1) ≠ f p.1).card : ℝ) /
    ((Fintype.card (ι → ZMod 2) : ℝ) * (Jᶜ.card : ℝ))

/-- The fraction of inputs on which two functions disagree. -/
def dist {X : Type*} [Fintype X] (f g : X → B) : ℝ :=
  ((univ.filter fun x => f x ≠ g x).card : ℝ) / Fintype.card X

/-- The vector equal to `z` on `S` and to `x` off `S`. -/
def mix (S : Finset ι) (x z : ι → ZMod 2) : ι → ZMod 2 := fun i => if i ∈ S then z i else x i

/-- The rejection probability is nonnegative. -/
theorem flipRej_nonneg (J : Finset ι) (f : (ι → ZMod 2) → B) : 0 ≤ flipRej J f := by
  unfold flipRej
  positivity

/-- Freezing the coordinates outside `J` to those of `z` yields a junta on `J`. -/
theorem junta_mix (J : Finset ι) (f : (ι → ZMod 2) → B) (z : ι → ZMod 2) :
    Assumptions.Task.Junta J (fun x => f (mix Jᶜ x z)) := by
  intro x x' h
  have hxx : mix Jᶜ x z = mix Jᶜ x' z := by
    funext i
    by_cases hi : i ∈ J
    · simp only [mix, mem_compl, hi, not_true_eq_false, ite_false]
      exact h i hi
    · simp only [mix, mem_compl, hi, not_false_eq_true, ite_true]
  exact congrArg f hxx

/-! ## Completeness -/

/-- A junta on `J` passes every check. -/
theorem flipRej_eq_zero_of_junta {J : Finset ι} {f : (ι → ZMod 2) → B}
    (hf : Assumptions.Task.Junta J f) : flipRej J f = 0 := by
  have hempty :
      ((univ ×ˢ Jᶜ).filter fun p : (ι → ZMod 2) × ι => f (flipAt p.2 p.1) ≠ f p.1) = ∅ := by
    apply filter_false_of_mem
    rintro ⟨x, i⟩ hp
    have hi : i ∉ J := by simpa using (mem_product.mp hp).2
    rw [not_not]
    refine hf _ _ fun j hj => ?_
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    simp [flipAt, Function.update_of_ne hji]
  simp [flipRej, hempty]

/-! ## Soundness -/

/-- The two elements of the bit field. -/
private theorem bit_cases (b c : ZMod 2) : b = c ∨ b = c + 1 := by
  revert b c
  decide

/-- Adding one twice is the identity on bits. -/
private theorem bit_add_one_add_one (c : ZMod 2) : c + 1 + 1 = c := by
  revert c
  decide

omit [Fintype ι] in
/-- Flipping a coordinate is an involution. -/
theorem flipAt_flipAt (i : ι) (x : ι → ZMod 2) : flipAt i (flipAt i x) = x := by
  funext j
  by_cases h : j = i
  · subst h
    simp [flipAt, bit_add_one_add_one]
  · simp [flipAt, Function.update_of_ne h]

/-- One re-randomization step at a fixed point: resampling coordinate `a` of `w` changes `f`
for exactly half of the resamples when flipping `a` changes `f`, and never otherwise. -/
private theorem two_mul_sum_update (f : (ι → ZMod 2) → B) (a : ι) (w : ι → ZMod 2) :
    2 * ∑ u : ι → ZMod 2, (if f w ≠ f (Function.update w a (u a)) then 1 else 0 : ℕ) =
      Fintype.card (ι → ZMod 2) * (if f (flipAt a w) ≠ f w then 1 else 0) := by
  set G : (ι → ZMod 2) → ℕ := fun u => if f w ≠ f (Function.update w a (u a)) then 1 else 0
    with hG
  have hswap : ∑ u, G (flipAt a u) = ∑ u, G u :=
    Equiv.sum_comp (Function.Involutive.toPerm _ (flipAt_flipAt a)) G
  have hpair (u : ι → ZMod 2) :
      G u + G (flipAt a u) = if f (flipAt a w) ≠ f w then 1 else 0 := by
    have hu : flipAt a u a = u a + 1 := by simp [flipAt]
    simp only [hG, hu]
    rcases bit_cases (u a) (w a) with h | h
    · rw [h, Function.update_eq_self]
      simp [flipAt, ne_comm]
    · rw [h, bit_add_one_add_one, Function.update_eq_self]
      simp [flipAt, ne_comm]
  calc 2 * ∑ u, G u = ∑ u, G u + ∑ u, G (flipAt a u) := by rw [hswap]; ring
    _ = ∑ u, (G u + G (flipAt a u)) := by rw [sum_add_distrib]
    _ = _ := by simp_rw [hpair]; simp [sum_const, card_univ]

omit [Fintype ι] in
/-- Swapping `x` and `z` on `T`. -/
private theorem mix_mix (T : Finset ι) (x z : ι → ZMod 2) :
    mix T (mix T x z) (mix T z x) = x := by
  funext i
  by_cases hi : i ∈ T <;> simp [mix, hi]

/-- The measure-preserving swap of `x` and `z` on `T`. -/
private def swapOn (T : Finset ι) :
    (ι → ZMod 2) × (ι → ZMod 2) ≃ (ι → ZMod 2) × (ι → ZMod 2) where
  toFun p := (mix T p.1 p.2, mix T p.2 p.1)
  invFun p := (mix T p.1 p.2, mix T p.2 p.1)
  left_inv p := by simp [mix_mix]
  right_inv p := by simp [mix_mix]

omit [Fintype ι] in
/-- Off `T`, `mix T x z` is `x`. -/
private theorem mix_of_not_mem {T : Finset ι} {a : ι} (ha : a ∉ T) (x z : ι → ZMod 2) :
    mix T x z a = x a := by
  simp [mix, ha]

omit [Fintype ι] in
/-- Re-randomizing one more coordinate. -/
private theorem mix_insert (T : Finset ι) (a : ι) (x z : ι → ZMod 2) :
    mix (insert a T) x z = Function.update (mix T x z) a (z a) := by
  funext i
  by_cases h : i = a
  · subst h
    simp [mix]
  · simp [mix, h]

/-- One hybrid step, summed over `(x, z)`: after re-randomizing `T`, re-randomizing a new
coordinate `a` changes `f` with probability `Inf_a(f) / 2`. -/
private theorem two_mul_sum_step (f : (ι → ZMod 2) → B) (T : Finset ι) (a : ι) (ha : a ∉ T) :
    2 * ∑ p : (ι → ZMod 2) × (ι → ZMod 2),
        (if f (mix T p.1 p.2) ≠ f (Function.update (mix T p.1 p.2) a (p.2 a)) then 1 else 0 : ℕ) =
      Fintype.card (ι → ZMod 2) * ∑ w, (if f (flipAt a w) ≠ f w then 1 else 0 : ℕ) := by
  set G : (ι → ZMod 2) × (ι → ZMod 2) → ℕ :=
    fun p => if f p.1 ≠ f (Function.update p.1 a (p.2 a)) then 1 else 0 with hG
  have hsum : ∑ p : (ι → ZMod 2) × (ι → ZMod 2),
        (if f (mix T p.1 p.2) ≠ f (Function.update (mix T p.1 p.2) a (p.2 a)) then 1 else 0 : ℕ)
      = ∑ p, G p := by
    calc _ = ∑ p, G (swapOn T p) := by
          apply sum_congr rfl
          intro p _
          simp only [hG, swapOn, Equiv.coe_fn_mk, mix_of_not_mem ha]
      _ = ∑ p, G p := Equiv.sum_comp _ _
  rw [hsum, Fintype.sum_prod_type, mul_sum, mul_sum]
  exact sum_congr rfl fun w _ => two_mul_sum_update f a w

/-- The hybrid bound: re-randomizing the coordinates of `S` changes `f` with probability at
most `Σ_{i ∈ S} Inf_i(f) / 2`, in counts. -/
private theorem two_mul_count_mix_le (f : (ι → ZMod 2) → B) (S : Finset ι) :
    2 * ∑ p : (ι → ZMod 2) × (ι → ZMod 2), (if f p.1 ≠ f (mix S p.1 p.2) then 1 else 0 : ℕ) ≤
      Fintype.card (ι → ZMod 2) *
        ∑ i ∈ S, ∑ w, (if f (flipAt i w) ≠ f w then 1 else 0 : ℕ) := by
  induction S using Finset.induction_on with
  | empty =>
    have hmix (x z : ι → ZMod 2) : mix ∅ x z = x := by
      funext i
      simp only [mix, notMem_empty, ite_false]
    simp [hmix]
  | insert a T ha ih =>
    have hpt (p : (ι → ZMod 2) × (ι → ZMod 2)) :
        (if f p.1 ≠ f (mix (insert a T) p.1 p.2) then 1 else 0 : ℕ) ≤
          (if f p.1 ≠ f (mix T p.1 p.2) then 1 else 0) +
            (if f (mix T p.1 p.2) ≠ f (Function.update (mix T p.1 p.2) a (p.2 a))
              then 1 else 0) := by
      rw [mix_insert]
      by_cases h2 : f p.1 = f (mix T p.1 p.2)
      · by_cases h3 : f (mix T p.1 p.2) = f (Function.update (mix T p.1 p.2) a (p.2 a))
        · simp [h2, h3]
        · simp only [h3, h2, ne_eq, not_false_eq_true, ite_true, ite_not]
          omega
      · simp only [h2, ne_eq, not_false_eq_true, ite_true, ite_not]
        split_ifs <;> omega
    have hle := sum_le_sum fun p (_ : p ∈ univ) => hpt p
    rw [sum_add_distrib] at hle
    have hstep := two_mul_sum_step f T a ha
    rw [sum_insert ha, mul_add]
    linarith

/-- How `flipRej` counts: the rejected pairs are the influences summed over `Jᶜ`. -/
private theorem card_flip_filter (J : Finset ι) (f : (ι → ZMod 2) → B) :
    ((univ ×ˢ Jᶜ).filter fun p : (ι → ZMod 2) × ι => f (flipAt p.2 p.1) ≠ f p.1).card =
      ∑ i ∈ Jᶜ, ∑ w, (if f (flipAt i w) ≠ f w then 1 else 0 : ℕ) := by
  rw [card_filter, sum_product, sum_comm]

/-- **Junta test soundness** (hybrid argument): some junta on `J` is within
`|Jᶜ| / 2 · flipRej J f` of `f`. -/
theorem exists_junta_dist_le (J : Finset ι) (f : (ι → ZMod 2) → B) :
    ∃ g : (ι → ZMod 2) → B, Assumptions.Task.Junta J g ∧
      dist f g ≤ (Jᶜ.card : ℝ) / 2 * flipRej J f := by
  let N := Fintype.card (ι → ZMod 2)
  let R := ∑ i ∈ Jᶜ, ∑ w, (if f (flipAt i w) ≠ f w then 1 else 0 : ℕ)
  let D : (ι → ZMod 2) → ℕ := fun z => (univ.filter fun x => f x ≠ f (mix Jᶜ x z)).card
  obtain ⟨z₀, -, hz₀⟩ := exists_min_image univ D univ_nonempty
  refine ⟨fun x => f (mix Jᶜ x z₀), junta_mix J f z₀, ?_⟩
  have hsum : ∑ p : (ι → ZMod 2) × (ι → ZMod 2),
      (if f p.1 ≠ f (mix Jᶜ p.1 p.2) then 1 else 0 : ℕ) = ∑ z, D z := by
    rw [Fintype.sum_prod_type, sum_comm]
    simp [D, card_filter]
  have hmin : N * D z₀ ≤ ∑ z, D z := by
    calc N * D z₀ = ∑ _z : ι → ZMod 2, D z₀ := by simp [N, sum_const, card_univ]
      _ ≤ _ := sum_le_sum fun z _ => hz₀ z (mem_univ _)
  have hkey := two_mul_count_mix_le f Jᶜ
  rw [hsum] at hkey
  have hN : 0 < N := Fintype.card_pos
  have h2 : 2 * D z₀ ≤ R := by
    have : N * (2 * D z₀) ≤ N * R := by
      change 2 * ∑ z, D z ≤ N * R at hkey
      nlinarith
    exact Nat.le_of_mul_le_mul_left this hN
  have hdist : dist f (fun x => f (mix Jᶜ x z₀)) = (D z₀ : ℝ) / N := rfl
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  rcases (Jᶜ).eq_empty_or_nonempty with hJ | hJ
  · have hR : R = 0 := by simp [R, hJ]
    have hD : D z₀ = 0 := by omega
    rw [hdist, hD]
    simp [hJ]
  · have hk : (0 : ℝ) < Jᶜ.card := by exact_mod_cast hJ.card_pos
    have hrej : flipRej J f = (R : ℝ) / (N * Jᶜ.card) := by
      simp only [flipRej, card_flip_filter]
      rfl
    have h2' : 2 * (D z₀ : ℝ) ≤ R := by exact_mod_cast h2
    rw [hdist, hrej, div_le_iff₀ hNR]
    field_simp
    nlinarith

/-- The check accepts with certainty exactly the juntas on `J`. -/
theorem flipRej_eq_zero_iff {J : Finset ι} {f : (ι → ZMod 2) → B} :
    flipRej J f = 0 ↔ Assumptions.Task.Junta J f := by
  refine ⟨fun h => ?_, flipRej_eq_zero_of_junta⟩
  obtain ⟨g, hg, hd⟩ := exists_junta_dist_le J f
  rw [h, mul_zero] at hd
  have hN : (0 : ℝ) < Fintype.card (ι → ZMod 2) := by exact_mod_cast Fintype.card_pos
  have hcard : (univ.filter fun x => f x ≠ g x).card = 0 := by
    have h0 : ((univ.filter fun x => f x ≠ g x).card : ℝ) ≤ 0 := by
      have := (div_le_iff₀ hN).mp hd
      simpa using this
    exact_mod_cast le_antisymm h0 (Nat.cast_nonneg _)
  have hfg : f = g := by
    funext x
    by_contra hx
    have : x ∈ univ.filter fun x => f x ≠ g x := by simp [hx]
    rw [card_eq_zero.mp hcard] at this
    simp at this
  exact hfg ▸ hg

/-- Soundness with a constant independent of `J`: `c = |ι| / 2` (the input dimension over
two). -/
theorem exists_junta_dist_le_card (J : Finset ι) (f : (ι → ZMod 2) → B) :
    ∃ g : (ι → ZMod 2) → B, Assumptions.Task.Junta J g ∧
      dist f g ≤ (Fintype.card ι : ℝ) / 2 * flipRej J f := by
  obtain ⟨g, hg, hd⟩ := exists_junta_dist_le J f
  refine ⟨g, hg, hd.trans (mul_le_mul_of_nonneg_right ?_ (flipRej_nonneg J f))⟩
  have : (Jᶜ.card : ℝ) ≤ Fintype.card ι := by exact_mod_cast card_le_univ _
  linarith

end

end OpenTheory.Bridge.Junta
