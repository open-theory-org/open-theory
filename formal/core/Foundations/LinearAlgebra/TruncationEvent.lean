import Foundations.LinearAlgebra.SpectralCount
import SLT.MatrixInfra.Perturb

/-!
# Weyl Spectral Gap Event for Rank Truncation

Pure Layer 1 (`Foundations.LinearAlgebra`) spectral-gap consequences of Weyl's inequality, built
directly on `Foundations.LinearAlgebra.SpectralCount` and `SLT.MatrixInfra.Perturb`:

If `‖C Cᵀ - W Wᵀ‖ ≤ h` and every nonzero eigenvalue of `W Wᵀ` is `≥ s2`, then every eigenvalue of
`C Cᵀ` lies in `(-∞, h] ∪ [s2 - h, ∞)` (`eigen_split`). For any threshold `h < τ < s2 - h`:

* `count_eq_of_close`: the number of eigenvalues `≥ τ` of `C Cᵀ` equals the rank count of `W`;
* `eigenvalue_split`: any eigenvector of `C Cᵀ` with eigenvalue `μ` satisfies `μ ≥ s2 - h` if
  `μ ≥ τ` and `μ ≤ h` if `μ < τ`;
* `spectralProjection_of_eigen_mem`, `spectralProjection_of_eigen_not_mem`: action of spectral
  projections on arbitrary eigenvectors.
-/

noncomputable section
open scoped RealInnerProductSpace
open OpenTheory.HilbertSchmidt OpenTheory.RankTruncation OpenTheory.Perturbation

namespace OpenTheory.Foundations.LinearAlgebra

section SpectralProjectionEigen

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : E →ₗ[ℝ] E} {n : ℕ}

/-- Spectral projection of an arbitrary eigenvector: kept if its eigenvalue is selected. -/
theorem spectralProjection_of_eigen_mem (hA : A.IsSymmetric) (hn : Module.finrank ℝ E = n)
    {S : Set ℝ} {μ : ℝ} (hμ : μ ∈ S) {w : E} (hw : A w = μ • w) :
    hA.spectralProjection hn S w = w := by
  simp only [LinearMap.IsSymmetric.spectralProjection, ContinuousLinearMap.coe_coe]
  exact Submodule.starProjection_eq_self_iff.2 (mem_spectralSubspace_of_eigen hA hn hμ hw)

/-- Spectral projection of an arbitrary eigenvector: annihilated if its eigenvalue is excluded. -/
theorem spectralProjection_of_eigen_not_mem (hA : A.IsSymmetric) (hn : Module.finrank ℝ E = n)
    {S : Set ℝ} {μ : ℝ} (hμ : μ ∉ S) {w : E} (hw : A w = μ • w) :
    hA.spectralProjection hn S w = 0 := by
  simp only [LinearMap.IsSymmetric.spectralProjection, ContinuousLinearMap.coe_coe]
  rw [Submodule.starProjection_apply_eq_zero_iff, ← spectralSubspace_compl hA hn S]
  exact mem_spectralSubspace_of_eigen hA hn (Set.mem_compl hμ) hw

end SpectralProjectionEigen

section WeylSplit

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
variable {p : ℕ} (hF : Module.finrank ℝ F = p)

/-- **Weyl split.** Every eigenvalue of `C Cᵀ` is `≤ h` or `≥ s2 - h`. -/
theorem eigen_split {C W : E →ₗ[ℝ] F} {s2 h : ℝ}
    (hWL : ∀ i, (gramL_isSymmetric W).eigenvalues hF i ∉ Set.Ici s2 →
      (gramL_isSymmetric W).eigenvalues hF i = 0)
    (hh : opn (gramL C - gramL W) ≤ h) (i : Fin p) :
    (gramL_isSymmetric C).eigenvalues hF i ≤ h ∨
      s2 - h ≤ (gramL_isSymmetric C).eigenvalues hF i := by
  have hw := (gramL_isSymmetric C).abs_eigenvalues_sub_le_opNorm (gramL_isSymmetric W) hF i
  have hw' : |(gramL_isSymmetric C).eigenvalues hF i - (gramL_isSymmetric W).eigenvalues hF i|
      ≤ h := hw.trans hh
  rw [abs_le] at hw'
  by_cases hi : (gramL_isSymmetric W).eigenvalues hF i ∈ Set.Ici s2
  · right; have := Set.mem_Ici.1 hi; linarith
  · left; have := hWL i hi; linarith

/-- The number of eigenvalues `≥ τ` of `C Cᵀ` equals the rank count of `W`, for `h < τ < s2 - h`. -/
theorem count_eq_of_close {C W : E →ₗ[ℝ] F} {s2 h τ : ℝ}
    (hWL : ∀ i, (gramL_isSymmetric W).eigenvalues hF i ∉ Set.Ici s2 →
      (gramL_isSymmetric W).eigenvalues hF i = 0)
    (hh : opn (gramL C - gramL W) ≤ h) (h1 : h < τ) (h2 : τ < s2 - h) :
    countIn (gramL_isSymmetric C) hF (Set.Ici τ) =
      countIn (gramL_isSymmetric W) hF (Set.Ici s2) := by
  classical
  unfold countIn
  congr 1
  refine Finset.filter_congr fun i _ => ?_
  have hw := (gramL_isSymmetric C).abs_eigenvalues_sub_le_opNorm (gramL_isSymmetric W) hF i
  have hw' : |(gramL_isSymmetric C).eigenvalues hF i - (gramL_isSymmetric W).eigenvalues hF i|
      ≤ h := hw.trans hh
  rw [abs_le] at hw'
  simp only [Set.mem_Ici]
  constructor
  · intro hC
    by_contra hW
    have := hWL i (by simpa using hW)
    linarith
  · intro hW; linarith

/-- **Eigenvalue split for any eigenvector** of `C Cᵀ` under `h < τ < s2 - h`. -/
theorem eigenvalue_split {C W : E →ₗ[ℝ] F} {s2 h τ μ : ℝ}
    (hWL : ∀ i, (gramL_isSymmetric W).eigenvalues hF i ∉ Set.Ici s2 →
      (gramL_isSymmetric W).eigenvalues hF i = 0)
    (hh : opn (gramL C - gramL W) ≤ h) (h1 : h < τ) (h2 : τ < s2 - h)
    {u : F} (hu : u ≠ 0) (hμ : gramL C u = μ • u) :
    (τ ≤ μ → s2 - h ≤ μ) ∧ (μ < τ → μ ≤ h) := by
  have hpos : 0 < ‖u‖ ^ 2 := by positivity
  have hAu : ⟪gramL C u, u⟫ = μ * ‖u‖ ^ 2 := by
    rw [hμ, real_inner_smul_left, real_inner_self_eq_norm_sq]
  constructor
  · intro hτμ
    have hmem := mem_spectralSubspace_of_eigen (gramL_isSymmetric C) hF
      (Set.mem_Ici.2 hτμ) hμ
    have := le_inner_of_mem_spectralSubspace (gramL_isSymmetric C) hF (a := s2 - h) (fun i hi => by
      rcases eigen_split hF hWL hh i with h' | h'
      · exact absurd (lt_of_le_of_lt h' h1) (not_lt.2 (Set.mem_Ici.1 hi))
      · exact h') hmem
    rw [hAu] at this
    exact le_of_mul_le_mul_right this hpos
  · intro hμτ
    have hmem := mem_spectralSubspace_of_eigen (gramL_isSymmetric C) hF
      (S := (Set.Ici τ)ᶜ) (by simpa using hμτ) hμ
    have := inner_le_of_mem_spectralSubspace (gramL_isSymmetric C) hF (b := h) (fun i hi => by
      rcases eigen_split hF hWL hh i with h' | h'
      · exact h'
      · have : (gramL_isSymmetric C).eigenvalues hF i < τ := by simpa using hi
        linarith) hmem
    rw [hAu] at this
    exact le_of_mul_le_mul_right this hpos

end WeylSplit

end OpenTheory.Foundations.LinearAlgebra
