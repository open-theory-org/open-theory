import Assumptions.Instances.RelabelledModularAddition
import Assumptions.Instances.FoldedModularAddition
import Theory.Instances.ModArith.RelabelledModAddNeural
import Theory.Instances.ModArith.ModArithSOTAArchs

/-! # Modular-Addition Assumption-Minimality Drop-One Countermodels

Layer-3 Modular Addition drop-one countermodels split from
`Theory.Generative.MinimalityCountermodels`, sealing subset minimality for Task 1/2
identifiability, carry-seam aperiodicity/non-additivity, and `CircularConvNet` relabelling
impossibility.
-/

noncomputable section

open OpenTheory.Assumptions
open OpenTheory.Generative

namespace OpenTheory.Instances.ModArith.MinimalityCountermodels

/-- **Drop `q < p` from `nseq_folded_not_isAddHom`**: for primes `p = 3, q = 3` (`¬ (3 < 3)`),
`foldMod 3 3 = id` and `foldedModAdd 3 3` is exact addition on `ZMod 3`, which IS an `AddHom`. -/
theorem cm_folded_not_isAddHom_drop_q_lt_p :
    ∃ (p q : ℕ) (_ : NeZero p) (_ : NeZero q),
      Nat.Prime p ∧ Nat.Prime q ∧ ¬ (q < p) ∧
      Task.IsAddHom (Assumptions.Instances.FoldedModularAddition.foldedModAdd p q) := by
  refine ⟨3, 3, inferInstance, inferInstance, by decide, by decide, by omega, ?_⟩
  refine ⟨{
    toFun := fun x => x.1 + x.2
    map_zero' := by simp
    map_add' := fun a b => by simp only [Prod.fst_add, Prod.snd_add]; abel
  }, ?_⟩
  funext x
  have hfold : ∀ s : ZMod 3,
      Assumptions.Instances.FoldedModularAddition.foldMod 3 3 s = s := by
    intro s
    unfold Assumptions.Instances.FoldedModularAddition.foldMod
    exact ZMod.natCast_zmod_val s
  unfold Assumptions.Instances.FoldedModularAddition.foldedModAdd
  exact (hfold (x.1 + x.2)).symm

/-- **Drop `3 ≤ p` from `nseq_relabel_not_identifiable_perm`**: at `p = 2`, the only two
permutations on `ZMod 2` (`1` and `Equiv.swap 0 1`) induce distinct `relabelTarget` functions
(`relabelTarget 1 (0, 0) = 0 ≠ 1 = relabelTarget (swap 0 1) (0, 0)`). -/
theorem cm_relabel_not_identifiable_perm_drop_ge3 :
    ∃ (p : ℕ) (_ : NeZero p),
      ¬ (3 ≤ p) ∧
      ¬ (∃ π₁ π₂ : Equiv.Perm (ZMod p), π₁ ≠ π₂ ∧
        Assumptions.Instances.RelabelledModularAddition.relabelTarget π₁ =
          Assumptions.Instances.RelabelledModularAddition.relabelTarget π₂) := by
  refine ⟨2, inferInstance, by omega, ?_⟩
  rintro ⟨π₁, π₂, hne, heq⟩
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z => by
    fin_cases z
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hcase : ∀ π : Equiv.Perm (ZMod 2), π = 1 ∨ π = Equiv.swap (0 : ZMod 2) 1 := by
    intro π
    by_cases h0 : π 0 = 0
    · left
      ext x
      fin_cases x
      · exact h0
      · have h1 : π 1 ≠ 0 := fun h => absurd (π.injective (h.trans h0.symm)) (by decide)
        change π 1 = 1
        rcases hz2 (π 1) with h | h
        · exact absurd h h1
        · exact h
    · right
      have h0' : π 0 = 1 := by
        rcases hz2 (π 0) with h | h
        · exact absurd h h0
        · exact h
      ext x
      fin_cases x
      · change π 0 = (Equiv.swap (0 : ZMod 2) 1) 0
        rw [h0', Equiv.swap_apply_left]
      · have h1 : π 1 ≠ 1 := fun h => absurd (π.injective (h.trans h0'.symm)) (by decide)
        have h1' : π 1 = 0 := by
          rcases hz2 (π 1) with h | h
          · exact h
          · exact absurd h h1
        change π 1 = (Equiv.swap (0 : ZMod 2) 1) 1
        rw [h1', Equiv.swap_apply_right]
  have hval := congrFun heq (0, 0)
  have h1_00 : Assumptions.Instances.RelabelledModularAddition.relabelTarget
      (1 : Equiv.Perm (ZMod 2)) (0, 0) = 0 := by
    unfold Assumptions.Instances.RelabelledModularAddition.relabelTarget
    decide
  have hsw_00 : Assumptions.Instances.RelabelledModularAddition.relabelTarget
      (Equiv.swap (0 : ZMod 2) 1) (0, 0) = 1 := by
    unfold Assumptions.Instances.RelabelledModularAddition.relabelTarget
    simp only [Equiv.symm_swap, Equiv.swap_apply_left]
    decide
  rcases hcase π₁ with rfl | rfl <;> rcases hcase π₂ with rfl | rfl
  · exact hne rfl
  · rw [h1_00, hsw_00] at hval; exact absurd hval (by decide)
  · rw [hsw_00, h1_00] at hval; exact absurd hval (by decide)
  · exact hne rfl

/-- **Drop `¬ q ∣ p` from `nseq_folded_aperiodic`**: for `p = 6, q = 3` (`3 ∣ 6`), the nonzero
shift `d = 3 : ZMod 6` satisfies `∀ s, foldMod 6 3 (s + 3) = foldMod 6 3 s`, refuting the
aperiodicity equivalence `∀ d, (∀ s, foldMod p q (s + d) = foldMod p q s) ↔ d = 0`. -/
theorem cm_folded_aperiodic_drop_not_dvd :
    ∃ (p q : ℕ) (_ : NeZero p) (_ : NeZero q),
      q ∣ p ∧
      ¬ (∀ d : ZMod p,
          (∀ s : ZMod p, Assumptions.Instances.FoldedModularAddition.foldMod p q (s + d) =
            Assumptions.Instances.FoldedModularAddition.foldMod p q s) ↔ d = 0) := by
  refine ⟨6, 3, inferInstance, inferInstance, by decide, ?_⟩
  intro haper
  have hshift : ∀ s : ZMod 6,
      Assumptions.Instances.FoldedModularAddition.foldMod 6 3 (s + (3 : ZMod 6)) =
        Assumptions.Instances.FoldedModularAddition.foldMod 6 3 s := by
    intro s
    fin_cases s <;> decide
  have hzero : (3 : ZMod 6) = 0 := (haper (3 : ZMod 6)).mp hshift
  exact absurd hzero (by decide)

/-- **Drop `4 ≤ p` from `nseq_sota_circularConv_cannot_relabel`**: at `p = 2` (`¬ 4 ≤ 2`),
BOTH permutations on `ZMod 2` (`1` and `Equiv.swap 0 1`) are solved with strict argmax margin by
an explicit `CircularConvNet 2` (filter `oneHot 0` for `1`, filter `oneHot 1` for `swap 0 1`). -/
theorem cm_circularConv_relabel_drop_ge4 :
    ∃ (p : ℕ) (_ : NeZero p),
      ¬ (4 ≤ p) ∧
      ¬ (∃ π : Equiv.Perm (ZMod p),
        ∀ θ : ModArithSOTAArchs.CircularConvNet p,
          ¬ (∀ a b c : ZMod p,
            c ≠ Assumptions.Instances.RelabelledModularAddition.relabelTarget π (a, b) →
            ModArithSOTAArchs.circConvNetLogits θ (a, b) c <
              ModArithSOTAArchs.circConvNetLogits θ (a, b)
                (Assumptions.Instances.RelabelledModularAddition.relabelTarget π (a, b)))) := by
  refine ⟨2, inferInstance, by omega, ?_⟩
  rintro ⟨π, hno⟩
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z => by
    fin_cases z
    · exact Or.inl rfl
    · exact Or.inr rfl
  by_cases h0 : π 0 = 0
  · have hπ : π = 1 := by
      ext x; fin_cases x
      · exact h0
      · have h1 : π 1 ≠ 0 := fun h => absurd (π.injective (h.trans h0.symm)) (by decide)
        change π 1 = 1
        rcases hz2 (π 1) with h | h
        · exact absurd h h1
        · exact h
    subst hπ
    apply hno (ModArithSOTAArchs.canonicalConvNet 2)
    intro a b c hc
    rw [ModArithSOTAArchs.circularConvNet_exact_task1, ModArithSOTAArchs.circularConvNet_exact_task1]
    have hrel : Assumptions.Instances.RelabelledModularAddition.relabelTarget
        (1 : Equiv.Perm (ZMod 2)) (a, b) =
        Assumptions.Instances.FoldedModularAddition.addMod 2 (a, b) := rfl
    rw [hrel] at hc ⊢
    simp [hc]
  · have hπ : π = Equiv.swap (0 : ZMod 2) 1 := by
      have h0' : π 0 = 1 := by
        rcases hz2 (π 0) with h | h
        · exact absurd h h0
        · exact h
      ext x; fin_cases x
      · change π 0 = (Equiv.swap (0 : ZMod 2) 1) 0
        rw [h0', Equiv.swap_apply_left]
      · have h1 : π 1 ≠ 1 := fun h => absurd (π.injective (h.trans h0'.symm)) (by decide)
        have h1' : π 1 = 0 := by
          rcases hz2 (π 1) with h | h
          · exact h
          · exact absurd h h1
        change π 1 = (Equiv.swap (0 : ZMod 2) 1) 1
        rw [h1', Equiv.swap_apply_right]
    subst hπ
    let θ_sw : ModArithSOTAArchs.CircularConvNet 2 :=
      { filter := RelabelledModAddNeural.oneHot (1 : ZMod 2) }
    have hsw_eq : ∀ a b : ZMod 2,
        Assumptions.Instances.RelabelledModularAddition.relabelTarget
          (Equiv.swap (0 : ZMod 2) 1) (a, b) = a + b + 1 := by
      intro a b
      fin_cases a <;> fin_cases b <;>
        simp [Assumptions.Instances.RelabelledModularAddition.relabelTarget] <;> decide
    apply hno θ_sw
    intro a b c hc
    rw [hsw_eq] at hc ⊢
    rw [ModArithSOTAArchs.circConvNetLogits_eq, ModArithSOTAArchs.circConvNetLogits_eq]
    have hsub1 : (a + b + 1) - (a + b) = (1 : ZMod 2) := by ring
    have hsubc : c - (a + b) ≠ (1 : ZMod 2) := by
      intro heq
      apply hc
      calc c = (c - (a + b)) + (a + b) := by ring
        _ = 1 + (a + b) := by rw [heq]
        _ = a + b + 1 := by ring
    simp [θ_sw, RelabelledModAddNeural.oneHot, hsub1, hsubc]

end OpenTheory.Instances.ModArith.MinimalityCountermodels
