import Objects.Architecture.Syntax

/-! # Scans: changing the representation of the recurrent state

The grammar's `scan` threads its state as a pack of tensors, while TorchLean's recurrent
specifications thread a tensor (`rnnSequenceSpec`) or a structure (`lstmSequenceSpec`). The
lemma `mapAccum_map` says that `Sequence.mapAccum` commutes with any map of states that
commutes with one step, so the two traversals compute the same outputs. -/

open Spec TorchLean

namespace OpenTheory.Objects.Architecture

/-- The loop behind `Sequence.mapAccum` commutes with a step-compatible map of states. -/
theorem mapAccumLoop_map {S₁ S₂ R : Type} (n : ℕ) (e : S₁ → S₂)
    (step₁ : Fin n → S₁ → S₁ × R) (step₂ : Fin n → S₂ → S₂ × R)
    (h : ∀ i s, step₂ i (e s) = (e (step₁ i s).1, (step₁ i s).2)) :
    ∀ (k i : ℕ) (hi : i ≤ n) (s : S₁) (acc : Array R) (hacc : acc.size = i), n - i = k →
      Sequence.Internal.mapAccumLoop n step₂ i hi (e s) acc hacc =
        (e (Sequence.Internal.mapAccumLoop n step₁ i hi s acc hacc).1,
          (Sequence.Internal.mapAccumLoop n step₁ i hi s acc hacc).2) := by
  intro k
  induction k with
  | zero =>
    intro i hi s acc hacc hk
    have hni : ¬ i < n := by omega
    rw [Sequence.Internal.mapAccumLoop, Sequence.Internal.mapAccumLoop]
    simp [hni]
  | succ k ih =>
    intro i hi s acc hacc hk
    have hni : i < n := by omega
    rw [Sequence.Internal.mapAccumLoop, Sequence.Internal.mapAccumLoop]
    simp only [hni, dite_true, h]
    exact ih (i + 1) hni _ _ _ (by omega)

/-- `Sequence.mapAccum` commutes with a map of states that commutes with each step. -/
theorem mapAccum_map {S₁ S₂ R : Type} [TorchLean.Storage R] (n : ℕ) (e : S₁ → S₂) (s : S₁)
    (step₁ : Fin n → S₁ → S₁ × R) (step₂ : Fin n → S₂ → S₂ × R)
    (h : ∀ i s, step₂ i (e s) = (e (step₁ i s).1, (step₁ i s).2)) :
    Sequence.mapAccum n (e s) step₂ =
      (e (Sequence.mapAccum n s step₁).1, (Sequence.mapAccum n s step₁).2) := by
  unfold Sequence.mapAccum
  rw [mapAccumLoop_map n e step₁ step₂ h n 0 (Nat.zero_le n) s #[] rfl (by omega)]

end OpenTheory.Objects.Architecture
