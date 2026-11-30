import Assumptions.Instances.ModularAddition
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local additivity over finite groups

Uniform additivity checks turn approximate satisfaction of the atlas task primitive
`Task.IsAddHom` into a nearby exact additive task. The majority correction works for any
abelian target. For modular addition, two extra checks identify the intended group law.
-/

namespace OpenTheory.Bridge.LinearityZMod

open Finset
open scoped Classical

noncomputable section

variable {G A : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup A]

/-- The number of points satisfying a predicate on a finite type. -/
private def count {X : Type*} [Fintype X] (P : X → Prop) : ℕ :=
  (univ.filter P).card

/-- The count agrees with filtering under any choice of decidability. -/
private theorem count_eq_card_filter {X : Type*} [Fintype X] (P : X → Prop)
    [DecidablePred P] : count P = (univ.filter P).card := by
  unfold count
  rw [filter_congr_decidable]

/-- Counting is invariant under a change of variables by an equivalence. -/
private theorem count_equiv {X Y : Type*} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (P : Y → Prop) : count (fun x => P (e x)) = count P :=
  card_bijective e e.bijective (by simp)

/-- Split the count of pairs into the counts of the rows. -/
private theorem count_prod {X Y : Type*} [Fintype X] [Fintype Y] (P : X × Y → Prop) :
    count P = ∑ x : X, count (fun y : Y => P (x, y)) := by
  simp only [count, card_eq_sum_ones, sum_filter, Fintype.sum_prod_type]

/-- The union bound for counting. -/
private theorem count_le_add {X : Type*} [Fintype X] {P Q R : X → Prop}
    (h : ∀ x, P x → Q x ∨ R x) : count P ≤ count Q + count R := by
  unfold count
  exact (card_le_card (by simpa only [subset_iff, mem_filter, mem_univ, true_and, mem_union]
    using h)).trans (card_union_le _ _)

/-- If fewer than all points are bad, some point is good. -/
private theorem exists_good {X : Type*} [Fintype X] {P : X → Prop}
    (h : count P < Fintype.card X) : ∃ x, ¬ P x := by
  by_contra! hn
  simp [count, hn] at h

/-- The fraction of ordered pairs that fail the additivity test. -/
def rej (f : G → A) : ℝ :=
  (count (fun xy : G × G => f xy.1 + f xy.2 ≠ f (xy.1 + xy.2)) : ℝ) /
    (Fintype.card G : ℝ)^2

/-- The fraction of inputs on which two functions disagree. -/
def dist (f g : G → A) : ℝ :=
  (count (fun x => f x ≠ g x) : ℝ) / Fintype.card G

/-- An additive task passes every test. -/
theorem rej_eq_zero_of_isAddHom {f : G → A}
    (hf : Assumptions.Task.IsAddHom f) : rej f = 0 := by
  obtain ⟨g, rfl⟩ := hf
  simp [rej, count, map_add]

/-- The candidate label of `x` obtained by subtracting the label of a random shift. -/
def vote (f : G → A) (x y : G) : A := f (x + y) - f y

/-- The fraction of shifts that give a specified vote. -/
def voteRate (f : G → A) (x : G) (a : A) : ℝ :=
  (count (fun y => vote f x y = a) : ℝ) / Fintype.card G

/-- A label with a strict majority is unique. -/
private theorem majority_unique (f : G → A) (x : G) {a b : A}
    (ha : 1 / 2 < voteRate f x a) (hb : 1 / 2 < voteRate f x b) : a = b := by
  by_contra hn
  have hN : (0 : ℝ) < Fintype.card G := by positivity
  have hd : Disjoint (univ.filter fun y => vote f x y = a)
      (univ.filter fun y => vote f x y = b) := by
    rw [disjoint_left]
    intro y hy hz
    exact hn ((mem_filter.mp hy).2.symm.trans (mem_filter.mp hz).2)
  have hc := card_le_card (subset_univ
    ((univ.filter fun y => vote f x y = a) ∪ (univ.filter fun y => vote f x y = b)))
  rw [card_union_of_disjoint hd, card_univ] at hc
  change count (fun y => vote f x y = a) + count (fun y => vote f x y = b) ≤ _ at hc
  unfold voteRate at ha hb
  rw [lt_div_iff₀ hN] at ha hb
  have hc' : (count (fun y => vote f x y = a) : ℝ) +
        count (fun y => vote f x y = b) ≤ Fintype.card G := by exact_mod_cast hc
  linarith

/-- Majority correction is additive when fewer than one sixth of the tests fail. -/
private theorem correction (f : G → A) (h : rej f < 1 / 6) :
    ∃ g : G →+ A, ∀ x, (count (fun y => vote f x y ≠ g x) : ℝ) ≤
      2 * rej f * Fintype.card G := by
  let N := Fintype.card G
  let fail := fun xy : G × G => f xy.1 + f xy.2 ≠ f (xy.1 + xy.2)
  let R := count fail
  have hN : (0 : ℝ) < N := by dsimp [N]; positivity
  have scale : (R : ℝ) = rej f * (N : ℝ)^2 :=
    (div_mul_cancel₀ _ (pow_ne_zero 2 hN.ne')).symm
  have hv (x : G) : ∃ a : A, count (fun y => vote f x y ≠ a) * N ≤ 2 * R := by
    have pairBound : count (fun yz : G × G => vote f x yz.1 ≠ vote f x (yz.1 + yz.2))
        ≤ 2 * R := by
      have shift : count (fun yz : G × G => fail (x + yz.1, yz.2)) = R := by
        let e : G × G ≃ G × G :=
          { toFun := fun yz => (x + yz.1, yz.2)
            invFun := fun yz => (yz.1 - x, yz.2)
            left_inv := by intro yz; simp [add_comm x]
            right_inv := by intro yz; simp [add_comm x] }
        exact count_equiv e fail
      have hu : count (fun yz : G × G => vote f x yz.1 ≠ vote f x (yz.1 + yz.2)) ≤
          count (fun yz : G × G => fail (x + yz.1, yz.2)) + R := by
        apply count_le_add
        intro ⟨y, z⟩ hne
        by_contra! hh
        simp only [fail, not_not] at hh
        obtain ⟨hxy, hy⟩ := hh
        apply hne
        change vote f x y = vote f x (y + z)
        simp only [vote, ← add_assoc, ← hxy, ← hy]
        abel
      simpa only [shift, two_mul] using hu
    have rows : count (fun yz : G × G => vote f x yz.1 ≠ vote f x (yz.1 + yz.2)) =
        ∑ y : G, count (fun z => vote f x z ≠ vote f x y) := by
      rw [count_prod]
      apply sum_congr rfl
      intro y _
      rw [show (fun z => vote f x y ≠ vote f x (y + z)) =
          (fun z => vote f x (y + z) ≠ vote f x y) from funext fun _ => propext ne_comm]
      let e : G ≃ G :=
        { toFun := fun z => y + z
          invFun := fun z => z - y
          left_inv := by intro z; simp [add_comm y]
          right_inv := by intro z; simp [add_comm y] }
      exact count_equiv e (fun z => vote f x z ≠ vote f x y)
    obtain ⟨y, _, hy⟩ := exists_min_image (univ : Finset G)
      (fun y => count (fun z => vote f x z ≠ vote f x y)) ⟨0, mem_univ _⟩
    refine ⟨vote f x y, ?_⟩
    have hsum := sum_le_sum hy
    rw [sum_const, Nat.nsmul_eq_mul, card_univ, Nat.mul_comm (Fintype.card G), ← rows] at hsum
    exact hsum.trans pairBound
  choose g hg using hv
  have bound (x : G) : (count (fun y => vote f x y ≠ g x) : ℝ) ≤ 2 * rej f * N := by
    have hs : (count (fun y => vote f x y ≠ g x) : ℝ) * N ≤ 2 * R := by exact_mod_cast hg x
    apply le_of_mul_le_mul_right _ hN
    rw [scale] at hs
    simpa [pow_two, mul_assoc] using hs
  have hadd (x z : G) : g (x + z) = g x + g z := by
    let P := fun y => vote f (x + z) y ≠ g (x + z)
    let Q := fun y => vote f x (z + y) ≠ g x
    let S := fun y => vote f z y ≠ g z
    let e : G ≃ G :=
      { toFun := fun y => z + y
        invFun := fun y => y - z
        left_inv := by intro y; simp [add_comm z]
        right_inv := by intro y; simp [add_comm z] }
    have hQ : (count Q : ℝ) ≤ 2 * rej f * N := by
      rw [show count Q = count (fun y => vote f x y ≠ g x) from count_equiv e (fun y => vote f x y ≠ g x)]
      exact bound x
    have hc : count (fun y => P y ∨ Q y ∨ S y) ≤ count P + (count Q + count S) :=
      (count_le_add (fun _ hy => hy)).trans (Nat.add_le_add_left
        (count_le_add (fun _ hy => hy)) _)
    have hc' : (count (fun y => P y ∨ Q y ∨ S y) : ℝ) ≤
        (count P : ℝ) + ((count Q : ℝ) + (count S : ℝ)) := by exact_mod_cast hc
    have hn : count (fun y => P y ∨ Q y ∨ S y) < N := by
      have hp : (count P : ℝ) ≤ 2 * rej f * N := bound (x + z)
      have hs : (count S : ℝ) ≤ 2 * rej f * N := bound z
      have hr := mul_lt_mul_of_pos_right h hN
      exact_mod_cast (show (count (fun y => P y ∨ Q y ∨ S y) : ℝ) < N by linarith)
    obtain ⟨y, hy⟩ := exists_good hn
    dsimp only [P, Q, S] at hy
    push Not at hy
    obtain ⟨hp, hq, hs⟩ := hy
    calc
      g (x + z) = vote f (x + z) y := hp.symm
      _ = vote f x (z + y) + vote f z y := by simp only [vote, add_assoc]; abel
      _ = g x + g z := by rw [hq, hs]
  have hz : g 0 = 0 := by
    have hh := hadd 0 0
    rw [zero_add] at hh
    exact add_left_cancel (by simpa only [add_zero] using hh.symm)
  exact ⟨{ toFun := g, map_zero' := hz, map_add' := hadd }, bound⟩


/-- A repair disagreement forces the corresponding row to reject every majority vote. -/
private theorem initial_bound (f : G → A) (g : G →+ A)
    (hg : ∀ x, (count (fun y => vote f x y ≠ g x) : ℝ) ≤
      2 * rej f * Fintype.card G) :
    dist f g * (1 - 2 * rej f) ≤ rej f := by
  let N : ℝ := Fintype.card G
  have hN : 0 < N := by dsimp [N]; positivity
  let fail := fun x y => f x + f y ≠ f (x + y)
  have row (x : G) :
      (if f x ≠ g x then N * (1 - 2 * rej f) else 0) ≤
        (count (fail x) : ℝ) := by
    split_ifs with hx
    · have hc := card_filter_add_card_filter_not (s := (univ : Finset G))
        (fun y => vote f x y = g x)
      simp only [card_univ, ← count_eq_card_filter] at hc
      have hc' : (count (fun y => vote f x y = g x) : ℝ) +
          count (fun y => vote f x y ≠ g x) = N := by
        dsimp only [N]
        exact_mod_cast hc
      have hi : count (fun y => vote f x y = g x) ≤ count (fail x) := by
        apply card_le_card
        intro y hy
        simp only [mem_filter, mem_univ, true_and] at hy ⊢
        intro he
        apply hx
        calc
          f x = vote f x y := by simp [vote, ← he]
          _ = g x := hy
      have hi' : (count (fun y => vote f x y = g x) : ℝ) ≤ count (fail x) := by
        exact_mod_cast hi
      have hb := hg x
      change _ ≤ 2 * rej f * N at hb
      linarith
    · positivity
  have hs := sum_le_sum (fun x (_ : x ∈ (univ : Finset G)) => row x)
  simp only [← sum_filter, sum_const, nsmul_eq_mul, ← count_eq_card_filter] at hs
  rw [← Nat.cast_sum, ← count_prod (fun xy : G × G => fail xy.1 xy.2)] at hs
  have hr : (count (fun xy : G × G => fail xy.1 xy.2) : ℝ) = rej f * N^2 :=
    (div_mul_cancel₀ _ (pow_ne_zero 2 hN.ne')).symm
  rw [hr] at hs
  apply le_of_mul_le_mul_right _ (pow_pos hN 2)
  unfold dist
  change (_ / N * _) * N^2 ≤ _
  calc
    _ = (count (fun x => f x ≠ g x) : ℝ) * (N * (1 - 2 * rej f)) := by
      field_simp
    _ ≤ _ := hs

/-- Tests with exactly one error give a quadratic lower bound on rejection. -/
private theorem single_error_bound (f : G → A) (g : G →+ A)
    (hd : dist f g ≤ 1 / 4) : 3 * dist f g * (1 - 2 * dist f g) ≤ rej f := by
  let bad := fun x => f x ≠ g x
  let N := Fintype.card G
  let D := count bad
  let fail := fun xy : G × G => f xy.1 + f xy.2 ≠ f (xy.1 + xy.2)
  let P := fun xy : G × G => bad xy.1 ∧ ¬bad xy.2 ∧ ¬bad (xy.1 + xy.2)
  let Q := fun xy : G × G => bad xy.2 ∧ ¬bad xy.1 ∧ ¬bad (xy.1 + xy.2)
  let S := fun xy : G × G => bad (xy.1 + xy.2) ∧ ¬bad xy.1 ∧ ¬bad xy.2
  have hN : (0 : ℝ) < N := by dsimp [N]; positivity
  have hD : 2 * D ≤ N := by
    change (D : ℝ) / N ≤ _ at hd
    rw [div_le_iff₀ hN] at hd
    exact_mod_cast (show (2 : ℝ) * D ≤ N by linarith)
  have row (e : G ≃ G) : N - 2 * D ≤ count (fun y => ¬bad y ∧ ¬bad (e y)) := by
    have hu : count (fun y => bad y ∨ bad (e y)) ≤ 2 * D := by
      simpa only [two_mul, count_equiv e bad] using
        (count_le_add (P := fun y => bad y ∨ bad (e y)) (fun _ hy => hy))
    have hc := card_filter_add_card_filter_not (s := (univ : Finset G))
      (fun y => bad y ∨ bad (e y))
    simp only [not_or, card_univ, ← count_eq_card_filter] at hc
    change count (fun y => bad y ∨ bad (e y)) +
      count (fun y => ¬bad y ∧ ¬bad (e y)) = N at hc
    omega
  have rows (e : G → G ≃ G) : D * (N - 2 * D) ≤
      count (fun xy : G × G => bad xy.1 ∧ ¬bad xy.2 ∧ ¬bad (e xy.1 xy.2)) := by
    rw [count_prod]
    have hrow (x : G) : (if bad x then N - 2 * D else 0) ≤
        count (fun y => bad x ∧ ¬bad y ∧ ¬bad (e x y)) := by
      by_cases hx : bad x
      · simpa only [hx, ite_true, true_and] using row (e x)
      · simp [hx]
    have hs := sum_le_sum (fun x (_ : x ∈ (univ : Finset G)) => hrow x)
    rw [← sum_filter, sum_const, Nat.nsmul_eq_mul, ← count_eq_card_filter] at hs
    exact hs
  have hP : D * (N - 2 * D) ≤ count P := by
    exact rows fun x =>
      { toFun := fun y => x + y
        invFun := fun y => y - x
        left_inv := by intro y; simp [add_comm x]
        right_inv := by intro y; simp [add_comm x] }
  have hQ : D * (N - 2 * D) ≤ count Q := by
    have he : count Q = count P := by
      simpa only [P, Q, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, add_comm] using
        count_equiv (Equiv.prodComm G G) P
    rwa [he]
  have hS : D * (N - 2 * D) ≤ count S := by
    let e : G × G ≃ G × G :=
      { toFun := fun xy => (xy.2, xy.1 - xy.2)
        invFun := fun xy => (xy.1 + xy.2, xy.1)
        left_inv := by intro xy; simp
        right_inv := by intro xy; simp }
    rw [← count_equiv e S]
    simpa only [e, S, Equiv.coe_fn_mk, add_sub_cancel] using rows (fun x =>
      { toFun := fun y => x - y
        invFun := fun y => x - y
        left_inv := by intro y; simp [sub_sub_cancel]
        right_inv := by intro y; simp [sub_sub_cancel] })
  let s := (univ : Finset (G × G)).filter P
  let t := (univ : Finset (G × G)).filter Q
  let u := (univ : Finset (G × G)).filter S
  have hst : Disjoint s t := by
    rw [disjoint_left]
    intro xy hs ht
    exact (mem_filter.mp ht).2.2.1 (mem_filter.mp hs).2.1
  have hstu : Disjoint (s ∪ t) u := by
    rw [disjoint_left]
    intro xy hst hu
    rcases mem_union.mp hst with hs | ht
    · exact (mem_filter.mp hu).2.2.1 (mem_filter.mp hs).2.1
    · exact (mem_filter.mp hu).2.2.2 (mem_filter.mp ht).2.1
  have hin : (s ∪ t) ∪ u ⊆ univ.filter fail := by
    intro ⟨x, y⟩ hm
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    change f x + f y ≠ f (x + y)
    intro hf
    rcases mem_union.mp hm with hm | hm
    · rcases mem_union.mp hm with hm | hm
      · have hh := (mem_filter.mp hm).2
        change bad x ∧ ¬bad y ∧ ¬bad (x + y) at hh
        simp only [bad, not_not] at hh
        exact hh.1 (add_right_cancel (b := f y) (by rw [hf, hh.2.2, map_add, hh.2.1]))
      · have hh := (mem_filter.mp hm).2
        change bad y ∧ ¬bad x ∧ ¬bad (x + y) at hh
        simp only [bad, not_not] at hh
        exact hh.1 (add_left_cancel (a := f x) (by rw [hf, hh.2.2, map_add, hh.2.1]))
    · have hh := (mem_filter.mp hm).2
      change bad (x + y) ∧ ¬bad x ∧ ¬bad y at hh
      simp only [bad, not_not] at hh
      exact hh.1 (by rw [← hf, hh.2.1, hh.2.2, map_add])
  have hc := card_le_card hin
  rw [card_union_of_disjoint hstu, card_union_of_disjoint hst] at hc
  simp only [s, t, u, ← count_eq_card_filter] at hc
  have hn : 3 * (D * (N - 2 * D)) ≤ count fail := by omega
  have hr : (count fail : ℝ) = rej f * (N : ℝ)^2 :=
    (div_mul_cancel₀ _ (pow_ne_zero 2 hN.ne')).symm
  have hb : (3 : ℝ) * (D * (N - 2 * D)) ≤ (count fail : ℝ) := by
    have hn' : ((3 * (D * (N - 2 * D)) : ℕ) : ℝ) ≤ (count fail : ℝ) := by
      exact_mod_cast hn
    simpa only [Nat.cast_mul, Nat.cast_sub hD, Nat.cast_ofNat] using hn'
  apply le_of_mul_le_mul_right _ (pow_pos hN 2)
  change (3 * ((D : ℝ) / N) * (1 - 2 * ((D : ℝ) / N))) * (N : ℝ)^2 ≤ _
  rw [hr] at hb
  calc
    _ = 3 * ((D : ℝ) * (N - 2 * D)) := by field_simp
    _ ≤ _ := hb

/-- The quadratic rejection bound on the low-distance branch implies a uniform linear bound. -/
private theorem linear_bound {d r : ℝ} (hd₀ : 0 ≤ d) (hd : d ≤ 1 / 4)
    (hr : r < 1 / 6) (hq : 3 * d * (1 - 2 * d) ≤ r) :
    d ≤ ((3 - Real.sqrt 5) / 2) * r := by
  let t := Real.sqrt 5
  let b := (3 - t) / 12
  have ht : t ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have ht₀ : 0 < t := Real.sqrt_pos.2 (by norm_num)
  have hb : b < 1 / 4 := by dsimp [b]; linarith
  have hq_b : 3 * b * (1 - 2 * b) = 1 / 6 := by dsimp [b]; nlinarith only [ht]
  have hdb : d ≤ b := by
    by_contra! hn
    have hp := mul_pos (sub_pos.mpr hn) (show 0 < 1 - 2 * (d + b) by linarith)
    nlinarith only [hp, hq_b, hq, hr]
  have hc : 0 ≤ (3 - t) / 2 := by dsimp [b] at hdb; linarith
  have hm := mul_le_mul_of_nonneg_left (show 1 - 2 * b ≤ 1 - 2 * d by linarith)
    (show 0 ≤ 3 * d by positivity)
  have hbound : 3 * d * (1 - 2 * b) ≤ r := hm.trans hq
  have hinv : ((3 - t) / 2) * (3 * (1 - 2 * b)) = 1 := by
    dsimp [b]
    nlinarith only [ht]
  calc
    d = ((3 - t) / 2) * (3 * d * (1 - 2 * b)) := by
      rw [show 3 * d * (1 - 2 * b) = (3 * (1 - 2 * b)) * d by ring,
        ← mul_assoc, hinv, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound hc

/-- Soundness with a uniform majority vote at every input and a distance bound. -/
theorem blr (f : G → A) (h : rej f < 1 / 6) :
    ∃ g : G →+ A, Assumptions.Task.IsAddHom (⇑g) ∧
      (∀ x, 1 / 2 < voteRate f x (g x)) ∧ dist f g ≤ ((3 - Real.sqrt 5) / 2) * rej f := by
  obtain ⟨g, hg⟩ := correction f h
  refine ⟨g, ⟨g, rfl⟩, ?_, ?_⟩
  · intro x
    have hN : (0 : ℝ) < Fintype.card G := by positivity
    have hc := card_filter_add_card_filter_not (s := (univ : Finset G))
      (fun y => vote f x y = g x)
    rw [card_univ] at hc
    have hc' : (count (fun y => vote f x y = g x) : ℝ) +
        count (fun y => vote f x y ≠ g x) = Fintype.card G := by
      unfold count
      exact_mod_cast hc
    rw [voteRate, lt_div_iff₀ hN]
    have hb := hg x
    have hr := mul_lt_mul_of_pos_right h hN
    linarith
  · have hi := initial_bound f g hg
    have hd : 0 ≤ dist f g := by unfold dist; positivity
    have hm := mul_le_mul_of_nonneg_left (show (2 / 3 : ℝ) ≤ 1 - 2 * rej f by linarith) hd
    have hsmall : dist f g ≤ 1 / 4 := by linarith
    exact linear_bound hd hsmall h (single_error_bound f g hsmall)

/-- The modular addition group law passes every local additivity test. -/
theorem modularAddition_complete (p : ℕ) [NeZero p] :
    rej (Assumptions.Instances.ModularAddition.target p) = 0 :=
  rej_eq_zero_of_isAddHom (Assumptions.Instances.ModularAddition.target_isAddHom p)

/-- The two generator labels identify the modular group law among additive repairs. -/
private theorem groupLaw_of_generators {p : ℕ} [NeZero p]
    (g : ZMod p × ZMod p →+ ZMod p) (h₁ : g (1, 0) = 1) (h₂ : g (0, 1) = 1) :
    Assumptions.Task.GroupLaw (⇑g) := by
  funext ⟨a, b⟩
  have ha : g (a, 0) = a := by
    simpa [nsmul_eq_mul, h₁, ZMod.natCast_zmod_val] using g.map_nsmul a.val (1, 0)
  have hb : g (0, b) = b := by
    simpa [nsmul_eq_mul, h₂, ZMod.natCast_zmod_val] using g.map_nsmul b.val (0, 1)
  have hh := g.map_add (a, 0) (0, b)
  simpa [ha, hb] using hh

/-- A low rejection rate and majority votes of one on both generators certify proximity
to the modular addition group law. -/
theorem modularAddition_sound {p : ℕ} [NeZero p] (f : ZMod p × ZMod p → ZMod p)
    (h : rej f < 1 / 6) (h₁ : 1 / 2 < voteRate f (1, 0) 1)
    (h₂ : 1 / 2 < voteRate f (0, 1) 1) :
    ∃ g : ZMod p × ZMod p →+ ZMod p, Assumptions.Task.GroupLaw (⇑g) ∧
      dist f g ≤ ((3 - Real.sqrt 5) / 2) * rej f := by
  obtain ⟨g, -, hg, hd⟩ := blr f h
  exact ⟨g, groupLaw_of_generators g (majority_unique f _ (hg _) h₁)
    (majority_unique f _ (hg _) h₂), hd⟩



end

end OpenTheory.Bridge.LinearityZMod
