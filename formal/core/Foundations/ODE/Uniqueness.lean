import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Uniqueness for `C¹` autonomous ODEs on finite-dimensional spaces

Pure Layer 1 (`Foundations.ODE`) uniqueness theorems for autonomous ordinary differential
equations `ẋ = v x` with a `C¹` vector field `v : E → E` on a finite-dimensional real normed space
`E`. No a priori bound on the solutions is needed: on any compact interval `[a, b]`, continuous
solutions stay in a closed ball on which `v` is Lipschitz.

Extracted cleanly into `Foundations/` with zero `Theory/` imports so Riccati and plateau ODE
modules remain strictly acyclic.
-/

noncomputable section

open Set

namespace OpenTheory.Foundations.ODE

/-- Two solutions of `ẋ = v x` on `[a, b]` with the same initial value agree whenever `v` is `C¹`
on a finite-dimensional real normed space. No a priori bound is needed because both trajectories
are bounded on the compact interval `[a, b]`. -/
theorem unique_of_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {v : E → E} (hv : ContDiff ℝ 1 v) {f g : ℝ → E} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hf' : ∀ t ∈ Ico a b, HasDerivWithinAt f (v (f t)) (Ici t) t)
    (hg : ContinuousOn g (Icc a b)) (hg' : ∀ t ∈ Ico a b, HasDerivWithinAt g (v (g t)) (Ici t) t)
    (ha : f a = g a) : EqOn f g (Icc a b) := by
  obtain ⟨Rf, hRf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  obtain ⟨Rg, hRg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  set R := max Rf Rg
  obtain ⟨K, hK⟩ := (hv.contDiffOn (s := Metric.closedBall (0 : E) R)).exists_lipschitzOnWith
    one_ne_zero (convex_closedBall _ _) (isCompact_closedBall _ _)
  refine ODE_solution_unique_of_mem_Icc_right (s := fun _ => Metric.closedBall 0 R)
    (fun _ _ => hK) hf hf' (fun t ht => ?_) hg hg' (fun t ht => ?_) ha
  · exact mem_closedBall_zero_iff.2 ((hRf t (Ico_subset_Icc_self ht)).trans (le_max_left _ _))
  · exact mem_closedBall_zero_iff.2 ((hRg t (Ico_subset_Icc_self ht)).trans (le_max_right _ _))

/-- Uniqueness corollary when both solutions satisfy `HasDerivAt` at every point of `[a, b]`. -/
theorem unique_of_contDiff_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {v : E → E} (hv : ContDiff ℝ 1 v) {f g : ℝ → E} {a b : ℝ}
    (hf' : ∀ t ∈ Icc a b, HasDerivAt f (v (f t)) t)
    (hg' : ∀ t ∈ Icc a b, HasDerivAt g (v (g t)) t)
    (ha : f a = g a) : EqOn f g (Icc a b) :=
  unique_of_contDiff hv
    (fun t ht => (hf' t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hf' t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => (hg' t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hg' t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    ha

/-- Global forward uniqueness on `[a, ∞)` for `C¹` autonomous ODEs. -/
theorem unique_of_contDiff_Ici {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {v : E → E} (hv : ContDiff ℝ 1 v) {f g : ℝ → E} {a : ℝ}
    (hf : ContinuousOn f (Ici a)) (hf' : ∀ t ∈ Ici a, HasDerivWithinAt f (v (f t)) (Ici t) t)
    (hg : ContinuousOn g (Ici a)) (hg' : ∀ t ∈ Ici a, HasDerivWithinAt g (v (g t)) (Ici t) t)
    (ha : f a = g a) : EqOn f g (Ici a) := by
  intro t ht
  exact unique_of_contDiff hv
    (hf.mono Icc_subset_Ici_self)
    (fun s hs => hf' s hs.1)
    (hg.mono Icc_subset_Ici_self)
    (fun s hs => hg' s hs.1)
    ha ⟨ht, le_rfl⟩

end OpenTheory.Foundations.ODE
