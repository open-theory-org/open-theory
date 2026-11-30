import Specs.Basic

/-!
# Inapplicable cells of the specification space

The cells of the specification space whose target is `False` (`Spec.Target` falls through to
`False`): a mean, rate or quantile over a region or a pair, and a gap or ratio over a single domain
or over a pair containing a region. `specs/coverage.md` marks these cells `n/a` and cites the
lemmas below (`tests/regression/check_specs.py`).
-/

open MeasureTheory

namespace OpenTheory

private theorem mean_region {M X : Type*} (o : Observable M X) (m : M) (R : Set X) :
    o.mean m (.region R) = none := rfl

private theorem mean_pair {M X : Type*} (o : Observable M X) (m : M) (d₁ d₂ : Domain X) :
    o.mean m (.pair d₁ d₂) = none := rfl

private theorem excess_region {M X : Type*} (o : Observable M X) (m : M) (t : ℝ) (R : Set X) :
    o.excess m t (.region R) = none := rfl

private theorem excess_pair {M X : Type*} (o : Observable M X) (m : M) (t : ℝ) (d₁ d₂ : Domain X) :
    o.excess m t (.pair d₁ d₂) = none := rfl

/-- A region has no mean, so `meanLe` over a region has target `False`. -/
theorem Spec.not_target_meanLe_region {M X : Type*} (o : Observable M X) (R : Set X) (a : ℝ)
    (m : M) : ¬ (⟨o, .region R, .meanLe a⟩ : Spec M X).Target m := by
  simp [Spec.Target, mean_region]

/-- A pair of domains has no single mean, so `meanLe` over a pair has target `False`. -/
theorem Spec.not_target_meanLe_pair {M X : Type*} (o : Observable M X) (d₁ d₂ : Domain X) (a : ℝ)
    (m : M) : ¬ (⟨o, .pair d₁ d₂, .meanLe a⟩ : Spec M X).Target m := by
  simp [Spec.Target, mean_pair]

/-- A region has no mean, so `meanGe` over a region has target `False`. -/
theorem Spec.not_target_meanGe_region {M X : Type*} (o : Observable M X) (R : Set X) (a : ℝ)
    (m : M) : ¬ (⟨o, .region R, .meanGe a⟩ : Spec M X).Target m := by
  simp [Spec.Target, mean_region]

/-- A pair of domains has no single mean, so `meanGe` over a pair has target `False`. -/
theorem Spec.not_target_meanGe_pair {M X : Type*} (o : Observable M X) (d₁ d₂ : Domain X) (a : ℝ)
    (m : M) : ¬ (⟨o, .pair d₁ d₂, .meanGe a⟩ : Spec M X).Target m := by
  simp [Spec.Target, mean_pair]

/-- A region has no quantile, so `quantileLe` over a region has target `False`. -/
theorem Spec.not_target_quantileLe_region {M X : Type*} (o : Observable M X) (R : Set X) (α t : ℝ)
    (m : M) : ¬ (⟨o, .region R, .quantileLe α t⟩ : Spec M X).Target m := by
  simp [Spec.Target, excess_region]

/-- A pair of domains has no single quantile, so `quantileLe` over a pair has target `False`. -/
theorem Spec.not_target_quantileLe_pair {M X : Type*} (o : Observable M X) (d₁ d₂ : Domain X)
    (α t : ℝ) (m : M) : ¬ (⟨o, .pair d₁ d₂, .quantileLe α t⟩ : Spec M X).Target m := by
  simp [Spec.Target, excess_pair]

/-- A gap compares two domains, so `gapLe` over a region has target `False`. -/
theorem Spec.not_target_gapLe_region {M X : Type*} (o : Observable M X) (R : Set X) (ε : ℝ)
    (m : M) : ¬ (⟨o, .region R, .gapLe ε⟩ : Spec M X).Target m := by
  simp [Spec.Target]

/-- A gap compares two domains, so `gapLe` over a single pool has target `False`. -/
theorem Spec.not_target_gapLe_pool {M X : Type*} (o : Observable M X) (N : ℕ) (item : Fin N → X)
    (ε : ℝ) (m : M) : ¬ (⟨o, .pool N item, .gapLe ε⟩ : Spec M X).Target m := by
  simp [Spec.Target]

/-- A gap compares two domains, so `gapLe` over a single distribution has target `False`. -/
theorem Spec.not_target_gapLe_distribution {M X : Type*} [σ : MeasurableSpace X]
    (o : Observable M X) (D : Measure X) (ε : ℝ) (m : M) :
    ¬ (⟨o, .distribution σ D, .gapLe ε⟩ : Spec M X).Target m := by
  simp [Spec.Target]

/-- A ratio compares two domains, so `ratioGe` over a region has target `False`. -/
theorem Spec.not_target_ratioGe_region {M X : Type*} (o : Observable M X) (R : Set X) (c : ℝ)
    (m : M) : ¬ (⟨o, .region R, .ratioGe c⟩ : Spec M X).Target m := by
  simp [Spec.Target]

/-- A ratio compares two domains, so `ratioGe` over a single pool has target `False`. -/
theorem Spec.not_target_ratioGe_pool {M X : Type*} (o : Observable M X) (N : ℕ) (item : Fin N → X)
    (c : ℝ) (m : M) : ¬ (⟨o, .pool N item, .ratioGe c⟩ : Spec M X).Target m := by
  simp [Spec.Target]

/-- A ratio compares two domains, so `ratioGe` over a single distribution has target `False`. -/
theorem Spec.not_target_ratioGe_distribution {M X : Type*} [σ : MeasurableSpace X]
    (o : Observable M X) (D : Measure X) (c : ℝ) (m : M) :
    ¬ (⟨o, .distribution σ D, .ratioGe c⟩ : Spec M X).Target m := by
  simp [Spec.Target]

/-- A region has no mean, so `gapLe` on a pair whose left domain is a region has target `False`. -/
theorem Spec.not_target_gapLe_pair_region_left {M X : Type*} (o : Observable M X) (R : Set X)
    (d : Domain X) (ε : ℝ) (m : M) :
    ¬ (⟨o, .pair (.region R) d, .gapLe ε⟩ : Spec M X).Target m := by
  simp [Spec.Target, mean_region]

/-- A region has no mean, so `gapLe` on a pair whose right domain is a region has target `False`. -/
theorem Spec.not_target_gapLe_pair_region_right {M X : Type*} (o : Observable M X) (d : Domain X)
    (R : Set X) (ε : ℝ) (m : M) :
    ¬ (⟨o, .pair d (.region R), .gapLe ε⟩ : Spec M X).Target m := by
  simp [Spec.Target, mean_region]

/-- A region has no mean, so `ratioGe` on a pair whose left domain is a region has target `False`. -/
theorem Spec.not_target_ratioGe_pair_region_left {M X : Type*} (o : Observable M X) (R : Set X)
    (d : Domain X) (c : ℝ) (m : M) :
    ¬ (⟨o, .pair (.region R) d, .ratioGe c⟩ : Spec M X).Target m := by
  simp [Spec.Target, mean_region]

/-- A region has no mean, so `ratioGe` on a pair whose right domain is a region has target `False`. -/
theorem Spec.not_target_ratioGe_pair_region_right {M X : Type*} (o : Observable M X) (d : Domain X)
    (R : Set X) (c : ℝ) (m : M) :
    ¬ (⟨o, .pair d (.region R), .ratioGe c⟩ : Spec M X).Target m := by
  simp [Spec.Target, mean_region]

end OpenTheory
