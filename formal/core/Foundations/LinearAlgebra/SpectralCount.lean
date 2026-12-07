import Foundations.LinearAlgebra.Perturbation

/-!
# Spectral eigenvalue counting and Rayleigh bounds

Pure Layer 1 (`Foundations.LinearAlgebra`) spectral-counting infrastructure for symmetric linear
operators on finite-dimensional real inner product spaces:

* `countIn`: number of eigenvalues (with multiplicity) of a symmetric operator `A` in `S : Set ℝ`;
* `finrank_spectralSubspace`: `Module.finrank ℝ (hA.spectralSubspace hn S) = countIn hA hn S`;
* `sum_norm_sq_spectralProjection`: Hilbert–Schmidt mass of a spectral projection equals `countIn`;
* `countIn_compl_nat`, `countIn_compl`, `countIn_mono`, `countIn_le_dim`;
* `inner_eq_sum_eigen`, `le_inner_of_mem_spectralSubspace`, `inner_le_of_mem_spectralSubspace`,
  `le_inner_of_mem`, and `card_le_count`.

Extracted cleanly into `Foundations/` with zero `Theory/` imports so singular-learning and
matrix-perturbation modules stay strictly acyclic.
-/

noncomputable section

open scoped RealInnerProductSpace
open OpenTheory.HilbertSchmidt OpenTheory.RankTruncation OpenTheory.Perturbation

namespace OpenTheory.Foundations.LinearAlgebra

section SpectralCount

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : E →ₗ[ℝ] E} {n : ℕ}

open Classical in
/-- The number of eigenvalues of a symmetric operator `A` lying in `S : Set ℝ`
(counted with multiplicity). -/
def countIn (hA : A.IsSymmetric) (hn : Module.finrank ℝ E = n) (S : Set ℝ) : ℕ :=
  (Finset.univ.filter fun i => hA.eigenvalues hn i ∈ S).card

theorem countIn_le_dim (hA : A.IsSymmetric) (hn : Module.finrank ℝ E = n) (S : Set ℝ) :
    countIn hA hn S ≤ n := by
  classical
  simpa [countIn] using Finset.card_filter_le (Finset.univ : Finset (Fin n))
    (fun i => hA.eigenvalues hn i ∈ S)

theorem countIn_mono (hA : A.IsSymmetric) (hn : Module.finrank ℝ E = n) {S T : Set ℝ}
    (hST : S ⊆ T) : countIn hA hn S ≤ countIn hA hn T := by
  classical
  refine Finset.card_le_card fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hST hi

theorem countIn_compl_nat (hA : A.IsSymmetric) (hn : Module.finrank ℝ E = n) (S : Set ℝ) :
    countIn hA hn S + countIn hA hn Sᶜ = n := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i : Fin n => hA.eigenvalues hn i ∈ S)
  simpa only [countIn, Set.mem_compl_iff, Finset.card_univ, Fintype.card_fin] using h

theorem countIn_compl (hA : A.IsSymmetric) (hn : Module.finrank ℝ E = n) (S : Set ℝ) :
    (countIn hA hn Sᶜ : ℝ) = n - countIn hA hn S := by
  have h := countIn_compl_nat hA hn S
  rw [eq_sub_iff_add_eq, ← Nat.cast_add, add_comm]
  exact_mod_cast h

theorem spectralProjection_eigen_of_mem (hA : A.IsSymmetric) (hn : Module.finrank ℝ E = n)
    {S : Set ℝ} {i : Fin n} (hi : hA.eigenvalues hn i ∈ S) :
    hA.spectralProjection hn S (hA.eigenvectorBasis hn i) = hA.eigenvectorBasis hn i := by
  simp only [LinearMap.IsSymmetric.spectralProjection, ContinuousLinearMap.coe_coe]
  exact Submodule.starProjection_eq_self_iff.2 (hA.eigenvectorBasis_mem_spectralSubspace hn hi)

theorem spectralProjection_eigen_of_not_mem (hA : A.IsSymmetric) (hn : Module.finrank ℝ E = n)
    {S : Set ℝ} {i : Fin n} (hi : hA.eigenvalues hn i ∉ S) :
    hA.spectralProjection hn S (hA.eigenvectorBasis hn i) = 0 := by
  simp only [LinearMap.IsSymmetric.spectralProjection, ContinuousLinearMap.coe_coe]
  rw [Submodule.starProjection_apply_eq_zero_iff, ← spectralSubspace_compl hA hn S]
  exact hA.eigenvectorBasis_mem_spectralSubspace hn hi

/-- The Hilbert–Schmidt mass of a spectral projection equals the number of selected eigenvalues,
in any orthonormal basis. -/
theorem sum_norm_sq_spectralProjection (hA : A.IsSymmetric) (hn : Module.finrank ℝ E = n)
    (S : Set ℝ) {κ : Type*} [Fintype κ] (c : OrthonormalBasis κ ℝ E) :
    ∑ k, ‖hA.spectralProjection hn S (c k)‖ ^ 2 = countIn hA hn S := by
  classical
  have hsym := spectralProjection_isSymmetric hA hn S
  rw [← hs_sq, hs_sq_adjoint c (hA.eigenvectorBasis hn), hsym.adjoint_eq, hs_sq, countIn,
    Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : hA.eigenvalues hn i ∈ S
  · rw [spectralProjection_eigen_of_mem hA hn hi, (hA.eigenvectorBasis hn).norm_eq_one]; simp [hi]
  · rw [spectralProjection_eigen_of_not_mem hA hn hi]; simp [hi]

/-- The dimension (`finrank`) of a spectral subspace equals the eigenvalue count `countIn`. -/
theorem finrank_spectralSubspace (hA : A.IsSymmetric) (hn : Module.finrank ℝ E = n)
    (S : Set ℝ) : Module.finrank ℝ (hA.spectralSubspace hn S) = countIn hA hn S := by
  classical
  rw [LinearMap.IsSymmetric.spectralSubspace, finrank_span_eq_card, countIn,
    Fintype.card_subtype]
  exact (hA.eigenvectorBasis hn).orthonormal.linearIndependent.comp _ Subtype.val_injective

/-- Spectral expansion of the quadratic form `⟪A x, x⟫` in the eigenbasis of `A`. -/
theorem inner_eq_sum_eigen (hA : A.IsSymmetric) (hn : Module.finrank ℝ E = n) (x : E) :
    ⟪A x, x⟫ = ∑ i, hA.eigenvalues hn i * ⟪hA.eigenvectorBasis hn i, x⟫ ^ 2 := by
  set v := hA.eigenvectorBasis hn
  rw [← v.sum_inner_mul_inner (A x) x]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ⟪A x, v i⟫ = hA.eigenvalues hn i * ⟪v i, x⟫ := by
    rw [hA x (v i), hA.apply_eigenvectorBasis hn i, RCLike.ofReal_real_eq_id, id_eq,
      real_inner_smul_right, real_inner_comm]
  rw [h1]; ring

/-- Lower Rayleigh bound on a spectral subspace. -/
theorem le_inner_of_mem_spectralSubspace (hA : A.IsSymmetric) (hn : Module.finrank ℝ E = n)
    {S : Set ℝ} {a : ℝ} (ha : ∀ i, hA.eigenvalues hn i ∈ S → a ≤ hA.eigenvalues hn i)
    {x : E} (hx : x ∈ hA.spectralSubspace hn S) : a * ‖x‖ ^ 2 ≤ ⟪A x, x⟫ := by
  rw [inner_eq_sum_eigen hA hn, norm_sq_eq_sum (hA.eigenvectorBasis hn), Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : hA.eigenvalues hn i ∈ S
  · exact mul_le_mul_of_nonneg_right (ha i hi) (sq_nonneg _)
  · have h0 := hA.eigenvectorBasis_repr_eq_zero_of_mem_spectralSubspace hn hi hx
    rw [OrthonormalBasis.repr_apply_apply] at h0
    simp [h0]

/-- Upper Rayleigh bound on a spectral subspace. -/
theorem inner_le_of_mem_spectralSubspace (hA : A.IsSymmetric) (hn : Module.finrank ℝ E = n)
    {S : Set ℝ} {b : ℝ} (hb : ∀ i, hA.eigenvalues hn i ∈ S → hA.eigenvalues hn i ≤ b)
    {x : E} (hx : x ∈ hA.spectralSubspace hn S) : ⟪A x, x⟫ ≤ b * ‖x‖ ^ 2 := by
  rw [inner_eq_sum_eigen hA hn, norm_sq_eq_sum (hA.eigenvectorBasis hn), Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : hA.eigenvalues hn i ∈ S
  · exact mul_le_mul_of_nonneg_right (hb i hi) (sq_nonneg _)
  · have h0 := hA.eigenvectorBasis_repr_eq_zero_of_mem_spectralSubspace hn hi hx
    rw [OrthonormalBasis.repr_apply_apply] at h0
    simp [h0]

/-- On the spectral subspace of `[s, ∞)`, `⟪A x, x⟫ ≥ s ‖x‖²`. -/
theorem le_inner_of_mem (hA : A.IsSymmetric) (hn : Module.finrank ℝ E = n) {s : ℝ} {x : E}
    (hx : x ∈ hA.spectralSubspace hn (Set.Ici s)) : s * ‖x‖ ^ 2 ≤ ⟪A x, x⟫ :=
  le_inner_of_mem_spectralSubspace hA hn (fun _ hi => hi) hx

/-- At most `countIn hA hn S` orthonormal vectors lie in the spectral subspace of `S`. -/
theorem card_le_count (hA : A.IsSymmetric) (hn : Module.finrank ℝ E = n) (S : Set ℝ) {k : ℕ}
    {v : Fin k → E} (hv : Orthonormal ℝ v) (hmem : ∀ j, v j ∈ hA.spectralSubspace hn S) :
    k ≤ countIn hA hn S := by
  rw [← finrank_spectralSubspace]
  let w : Fin k → hA.spectralSubspace hn S := fun j => ⟨v j, hmem j⟩
  have hw : LinearIndependent ℝ w :=
    LinearIndependent.of_comp (hA.spectralSubspace hn S).subtype hv.linearIndependent
  simpa using hw.fintype_card_le_finrank

end SpectralCount

end OpenTheory.Foundations.LinearAlgebra
