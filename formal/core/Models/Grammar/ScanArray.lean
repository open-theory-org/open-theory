import NN.Spec.Core.Sequence
import NN.Spec.Layers.SelectiveScan
import NN.Tensor.Reductions

/-! # Array and tensor traversals

These model-layer lemmas connect the grammar's recurrent and reduction traversals
to TorchLean's sequence specifications for use in architecture proofs in the atlas. -/

open Spec TorchLean

namespace OpenTheory.Grammar

/-- The sequence loop and the array fold loop agree on the remaining indices. -/
private theorem mapAccumLoop_eq_arrayFold {S X R : Type} (n : ℕ) (step : S → X → S × R)
    (xs : Fin n → X) (i : ℕ) (hi : i ≤ n) (s : S) (acc : Array R) (hacc : acc.size = i) :
    let result := Sequence.Internal.mapAccumLoop n (fun j state => step state (xs j))
      i hi s acc hacc
    (result.1, result.2.val) =
      Array.foldlM.loop (m := Id)
        (fun pair x => pure ((step pair.1 x).1, pair.2.push (step pair.1 x).2))
        (Array.ofFn xs) n (by simp) (n - i) i (s, acc) := by
  dsimp only
  generalize hk : n - i = k
  induction k generalizing i s acc with
  | zero =>
    have hni : ¬ i < n := by omega
    rw [Sequence.Internal.mapAccumLoop, Array.foldlM.loop]
    simp only [hni, dite_false]
    rfl
  | succ k ih =>
    have hni : i < n := by omega
    rw [Sequence.Internal.mapAccumLoop, Array.foldlM.loop]
    simp only [hni, dite_true, Array.getElem_ofFn]
    rcases step s (xs ⟨i, hni⟩) with ⟨next, result⟩
    exact ih (i + 1) hni next (acc.push result) (by simp [hacc]) (by omega)

/-- `Spec.scanArray` over `Array.ofFn xs` is `Sequence.mapAccum` with the same step. -/
theorem scanArray_ofFn {S X R : Type} [TorchLean.Storage R] (n : ℕ) (step : S → X → S × R)
    (s₀ : S) (xs : Fin n → X) :
    Spec.scanArray step s₀ (Array.ofFn xs) =
      ((Sequence.mapAccum n s₀ fun i s => step s (xs i)).1,
        Array.ofFn fun i => (Sequence.mapAccum n s₀ fun i s => step s (xs i)).2.getScalar i) := by
  have h := mapAccumLoop_eq_arrayFold n step xs 0 (Nat.zero_le n) s₀ #[] rfl
  unfold Spec.scanArray Spec.scanArrayFrom Array.foldl Array.foldlM Sequence.mapAccum
  simp only [Array.size_ofFn, Nat.le_refl, dite_true, Nat.sub_zero]
  change _ = _ at h
  simp only [Nat.sub_zero] at h
  change Array.foldlM.loop (m := Id) _ _ n _ n 0 (s₀, #[]) = _
  rw [← h]
  generalize Sequence.Internal.mapAccumLoop n (fun i s => step s (xs i)) 0
    (Nat.zero_le n) s₀ #[] rfl = result
  obtain ⟨state, values, hsize⟩ := result
  simp only [Tensor.getScalar_ofFn]
  congr 1
  apply Array.ext
  · simp [hsize]
  · intro i hi _
    simp

/-- Folding a vector-shaped tensor is folding the list of its entries. -/
theorem tensor_foldl_vec {β γ : Type} [TorchLean.Storage β] {L : ℕ} (step : γ → β → γ) (init : γ)
    (t : Tensor β [L]) :
    Tensor.foldl step init t = List.foldl step init (List.ofFn fun i => t.getScalar i) := by
  rw [Tensor.foldl, Tensor.Internal.Rep.foldl_eq_data_foldl, ← Array.foldl_toList]
  suffices h : Tensor.Internal.Rep.data t = Array.ofFn (fun i => t.getScalar i) by
    rw [h, Array.toList_ofFn]
  apply Array.ext
  · simp [Tensor.Internal.Shape.size_cons, Tensor.Internal.Shape.size_nil]
  · intro i hi hj
    let j : Fin L := ⟨i, by simpa using hj⟩
    rw [Array.getElem_ofFn, Tensor.getScalar_eq_apply]
    change _ = Tensor.Internal.Rep.get t (j, PUnit.unit)
    rw [Tensor.Internal.Rep.get, ← Tensor.Internal.Rep.data_getFlat]
    congr 1
    have hzero := Fin.eq_zero (Tensor.Internal.Coord.linearize (s := []) PUnit.unit)
    simpa [hzero, j] using
      (Tensor.Internal.Coord.linearize_cons_val (s := []) j PUnit.unit).symm

end OpenTheory.Grammar
