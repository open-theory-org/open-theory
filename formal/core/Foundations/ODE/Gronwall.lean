import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One-Dimensional Differential Grönwall Inequality

Pure Layer 1 (`Foundations.ODE`) exponential comparison theorems for differentiable scalar
trajectories `f : ℝ → ℝ` satisfying a linear differential inequality `f'(s) ≤ -c (f(s) - floor)`:

* `gronwall_exponential_decay_Icc`: finite-horizon decay on `[0, T]`;
* `gronwall_exponential_decay`: global decay for all `t ≥ 0`;
* `gronwall_exponential_decay_from`: decay from an arbitrary start time `t₀ ≤ t`;
* `gronwall_exponential_bound`: general linear differential inequality `f'(s) ≤ a * f(s)` yielding
  `f(t) ≤ exp (a * (t - t₀)) * f(t₀)` for all `t₀ ≤ t`.
-/

namespace OpenTheory.Foundations.ODE

/-- **Finite-horizon 1D Grönwall decay** on `[t₀, T]`: if `f` has derivative `f' s` on `[t₀, T]`
and satisfies `f' s ≤ -c * (f s - floor)` on `[t₀, T)`, then
`f t ≤ floor + exp (-c * (t - t₀)) * (f t₀ - floor)` for every `t ∈ [t₀, T]`. -/
theorem gronwall_exponential_decay_Icc {f f' : ℝ → ℝ} {t₀ T floor c : ℝ}
    (hderiv : ∀ s ∈ Set.Icc t₀ T, HasDerivAt f (f' s) s)
    (hrate : ∀ s ∈ Set.Ico t₀ T, f' s ≤ -c * (f s - floor)) :
    ∀ t ∈ Set.Icc t₀ T,
      f t ≤ floor + Real.exp (-c * (t - t₀)) * (f t₀ - floor) := by
  intro t ht
  let g : ℝ → ℝ := fun s => Real.exp (c * (s - t₀)) * (f s - floor)
  let g' : ℝ → ℝ := fun s =>
    Real.exp (c * (s - t₀)) * c * (f s - floor) + Real.exp (c * (s - t₀)) * f' s
  have hg_deriv : ∀ s ∈ Set.Icc t₀ t, HasDerivAt g (g' s) s := by
    intro s hs
    have hsT : s ∈ Set.Icc t₀ T := ⟨hs.1, hs.2.trans ht.2⟩
    have hexp : HasDerivAt (fun x => Real.exp (c * (x - t₀)))
        (Real.exp (c * (s - t₀)) * c) s := by
      have hlin : HasDerivAt (fun x : ℝ => c * (x - t₀)) c s := by
        simpa using ((hasDerivAt_id s).sub_const t₀).const_mul c
      exact hlin.exp
    have hf : HasDerivAt (fun x => f x - floor) (f' s) s :=
      (hderiv s hsT).sub_const floor
    exact hexp.mul hf
  have hg_cont : ContinuousOn g (Set.Icc t₀ t) :=
    fun s hs => (hg_deriv s hs).continuousAt.continuousWithinAt
  have hg_right : ∀ s ∈ Set.Ico t₀ t, HasDerivWithinAt g (g' s) (Set.Ici s) s :=
    fun s hs => (hg_deriv s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt
  have hB_cont : ContinuousOn (fun _ : ℝ => g t₀) (Set.Icc t₀ t) := continuousOn_const
  have hB_right : ∀ s ∈ Set.Ico t₀ t,
      HasDerivWithinAt (fun _ : ℝ => g t₀) ((fun _ : ℝ => (0 : ℝ)) s) (Set.Ici s) s :=
    fun s _ => hasDerivWithinAt_const s (Set.Ici s) (g t₀)
  have hbound : ∀ s ∈ Set.Ico t₀ t, g' s ≤ 0 := by
    intro s hs
    have hr := hrate s ⟨hs.1, hs.2.trans_le ht.2⟩
    have hexp_pos : 0 ≤ Real.exp (c * (s - t₀)) := (Real.exp_pos _).le
    have hsum : c * (f s - floor) + f' s ≤ 0 := by linarith
    have hprod : Real.exp (c * (s - t₀)) * (c * (f s - floor) + f' s) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hexp_pos hsum
    dsimp [g']
    linarith
  have hle : g t ≤ g t₀ :=
    image_le_of_deriv_right_le_deriv_boundary (B := fun _ => g t₀) (B' := fun _ => 0)
      hg_cont hg_right le_rfl hB_cont hB_right hbound ⟨ht.1, le_rfl⟩
  have hg0 : g t₀ = f t₀ - floor := by simp [g]
  rw [hg0] at hle
  have hmul : Real.exp (-c * (t - t₀)) * g t ≤
      Real.exp (-c * (t - t₀)) * (f t₀ - floor) :=
    mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
  have hexp_cancel : Real.exp (-c * (t - t₀)) * g t = f t - floor := by
    dsimp [g]
    rw [← mul_assoc, ← Real.exp_add]
    have hzero : -c * (t - t₀) + c * (t - t₀) = 0 := by ring
    rw [hzero, Real.exp_zero, one_mul]
  rw [hexp_cancel] at hmul
  linarith

/-- **Global 1D Grönwall decay from `t₀`**: if `f` has derivative `f' s` for all `s` and
`f' s ≤ -c * (f s - floor)`, then `f t ≤ floor + exp (-c * (t - t₀)) * (f t₀ - floor)`
for every `t ≥ t₀`. -/
theorem gronwall_exponential_decay_from {f f' : ℝ → ℝ} (t₀ floor c : ℝ)
    (hderiv : ∀ s, HasDerivAt f (f' s) s)
    (hrate : ∀ s, f' s ≤ -c * (f s - floor)) :
    ∀ t, t₀ ≤ t → f t ≤ floor + Real.exp (-c * (t - t₀)) * (f t₀ - floor) := by
  intro t ht
  exact gronwall_exponential_decay_Icc (T := t)
    (fun s _ => hderiv s) (fun s _ => hrate s) t ⟨ht, le_rfl⟩

/-- **Global 1D Grönwall decay from `0`**: if `f` has derivative `f' s` for all `s` and
`f' s ≤ -c * (f s - floor)`, then `f t ≤ floor + exp (-c * t) * (f 0 - floor)` for all `t ≥ 0`. -/
theorem gronwall_exponential_decay {f f' : ℝ → ℝ} (floor c : ℝ)
    (hderiv : ∀ s, HasDerivAt f (f' s) s)
    (hrate : ∀ s, f' s ≤ -c * (f s - floor)) :
    ∀ t, 0 ≤ t → f t ≤ floor + Real.exp (-c * t) * (f 0 - floor) := by
  intro t ht
  simpa using gronwall_exponential_decay_from 0 floor c hderiv hrate t ht

/-- **General 1D linear Grönwall bound** (`f' s ≤ a * f s`): covers both exponential growth (`a > 0`)
and decay (`a < 0`) from an arbitrary starting time `t₀`. -/
theorem gronwall_exponential_bound {f f' : ℝ → ℝ} (t₀ a : ℝ)
    (hderiv : ∀ s, HasDerivAt f (f' s) s)
    (hrate : ∀ s, f' s ≤ a * f s) :
    ∀ t, t₀ ≤ t → f t ≤ Real.exp (a * (t - t₀)) * f t₀ := by
  intro t ht
  have h := gronwall_exponential_decay_from t₀ 0 (-a) hderiv
    (fun s => by simpa using hrate s) t ht
  simpa using h

end OpenTheory.Foundations.ODE
