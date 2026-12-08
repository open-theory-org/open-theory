import Theorems.Generalization.TruncationRisk
import Foundations.LinearAlgebra.SpectralCount
import Objects.Protocol
import Assumptions.Lattice
import Problems.Taxonomy
import Problems.Guarantees
import Problems.Dominance

/-!
# Asymptotic Risk Equals the Rank-`r` Manifold Dimension `r (M + N - r)` (`Theorems/Generalization/TruncationRank.lean`)

Layer 5 (`Theorems.Generalization.TruncationRank`) specializes `Theorems.Generalization.TruncationRisk`
to i.i.d. `N(0, 1)` Gaussian matrix entries via `Objects.Protocol.GaussianMatrixProtocol` and
`Foundations.LinearAlgebra.SpectralCount`:

  `∑ₐ ‖P_T(Φ gₐ)‖²_HS = M N - (N - r)(M - r) = r (M + N - r)`,

where `r = countIn (gramL_isSymmetric W) hF (Set.Ici s2) = countIn (gramR_isSymmetric W) hE (Set.Ici s2)`
(`rankL_eq_rankR`).

Main exports:
- `rankL_eq_rankR`: left and right singular-value threshold counts agree;
- `iidGaussianMatrixProtocol`: canonical `Objects.Protocol.GaussianMatrixProtocol` for i.i.d.
  `N(0, 1)` matrix entries in orthonormal bases `(bE, bF)`;
- `sum_hs_sq_tangent_noise`: `tangentRiskLimit = r (M + N - r)`;
- `tendsto_risk_iid`: `n · E ‖trunc τ (W + n^{-1/2} Z) - W‖²_HS → r (M + N - r)`;
- `truncationRank_theoremFamily` & `truncationRankSignal_theoremFamily`: first-class
  `Problems.TheoremFamily` exports;
- **Kernel-checked Dominance (`TruncationRisk ⪰ TruncationRank`)**:
  `truncationRisk_dominates_truncationRank`, `truncationRisk_strictlyDominates_truncationRank`,
  and cross-type pullback `truncationRisk_dominatesVia_truncationRank`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace
open OpenTheory.HilbertSchmidt OpenTheory.RankTruncation OpenTheory.Perturbation
open OpenTheory.Foundations.LinearAlgebra
open OpenTheory.Objects OpenTheory.Assumptions.Lattice OpenTheory.Problems
open OpenTheory.Theorems.Generalization.TruncationRisk

namespace OpenTheory.Theorems.Generalization.TruncationRank

/-! ### Left and right singular-value threshold counts agree -/

section Rank

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
variable {m p : ℕ} (hE : Module.finrank ℝ E = m) (hF : Module.finrank ℝ F = p)

/-- `Cᵀ` maps the spectral subspace of `C Cᵀ` for `S` into that of `Cᵀ C`. -/
theorem map_spectralSubspace_adjoint (C : E →ₗ[ℝ] F) (S : Set ℝ) {y : F}
    (hy : y ∈ (gramL_isSymmetric C).spectralSubspace hF S) :
    LinearMap.adjoint C y ∈ (gramR_isSymmetric C).spectralSubspace hE S := by
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨i, hi⟩, rfl⟩ := hz
    apply mem_spectralSubspace_of_eigen _ hE hi
    set e := (gramL_isSymmetric C).eigenvectorBasis hF i
    have h : C (LinearMap.adjoint C e) = ((gramL_isSymmetric C).eigenvalues hF i : ℝ) • e := by
      have := (gramL_isSymmetric C).apply_eigenvectorBasis hF i
      rw [RCLike.ofReal_real_eq_id, id_eq] at this
      exact this
    dsimp only
    show LinearMap.adjoint C (C (LinearMap.adjoint C e)) = _
    rw [h, map_smul]
  | zero => simp
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul a y _ hy => rw [map_smul]; exact Submodule.smul_mem _ a hy

/-- The number of squared singular values `≥ s` is identical for `C Cᵀ` and `Cᵀ C`. -/
theorem rankL_eq_rankR (C : E →ₗ[ℝ] F) {s : ℝ} (hs : 0 < s) :
    countIn (gramL_isSymmetric C) hF (Set.Ici s) = countIn (gramR_isSymmetric C) hE (Set.Ici s) := by
  rw [← finrank_spectralSubspace, ← finrank_spectralSubspace]
  set KL := (gramL_isSymmetric C).spectralSubspace hF (Set.Ici s)
  set KR := (gramR_isSymmetric C).spectralSubspace hE (Set.Ici s)
  apply le_antisymm
  · let f : KL →ₗ[ℝ] KR := (LinearMap.adjoint C).restrict
      (fun y hy => map_spectralSubspace_adjoint hE hF C _ hy)
    refine LinearMap.finrank_le_finrank_of_injective (f := f) fun y y' hyy => ?_
    rw [← sub_eq_zero] at hyy ⊢
    rw [← map_sub] at hyy
    set z := y - y'
    have hz0 : LinearMap.adjoint C (z : F) = 0 := by
      have := congrArg Subtype.val hyy; simpa [f] using this
    have hle := le_inner_of_mem (gramL_isSymmetric C) hF z.2
    have : ⟪gramL C z, (z : F)⟫ = 0 := by
      simp only [gramL, LinearMap.comp_apply, hz0, map_zero, inner_zero_left]
    rw [this] at hle
    have : ‖(z : F)‖ ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg ‖(z : F)‖]) (sq_nonneg _)
    exact Subtype.ext (by simpa using this)
  · let f : KR →ₗ[ℝ] KL := C.restrict (fun x hx => map_spectralSubspace hE hF C _ hx)
    refine LinearMap.finrank_le_finrank_of_injective (f := f) fun x x' hxx => ?_
    rw [← sub_eq_zero] at hxx ⊢
    rw [← map_sub] at hxx
    set z := x - x'
    have hz0 : C (z : E) = 0 := by
      have := congrArg Subtype.val hxx; simpa [f] using this
    have hle := le_inner_of_mem (gramR_isSymmetric C) hE z.2
    have : ⟪gramR C z, (z : E)⟫ = 0 := by
      simp only [gramR, LinearMap.comp_apply, hz0, map_zero, inner_zero_left]
    rw [this] at hle
    have : ‖(z : E)‖ ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg ‖(z : E)‖]) (sq_nonneg _)
    exact Subtype.ext (by simpa using this)

end Rank

/-! ### Rank-one maps and tangent projection norm -/

section RankOne

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
variable {m p : ℕ} (hE : Module.finrank ℝ E = m) (hF : Module.finrank ℝ F = p)
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The rank-one operator `f eᵀ : y ↦ ⟪e, y⟫ f`. -/
def rk (f : F) (e : E) : E →ₗ[ℝ] F where
  toFun y := ⟪e, y⟫ • f
  map_add' y y' := by simp [inner_add_right, add_smul]
  map_smul' c y := by simp [real_inner_smul_right, smul_smul]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem hs_sq_rk_sub (b : OrthonormalBasis ι ℝ E) (u u' : F) (v v' : E) :
    hs b (rk u v - rk u' v') ^ 2 =
      ‖v‖ ^ 2 * ‖u‖ ^ 2 - 2 * (⟪v, v'⟫ * ⟪u, u'⟫) + ‖v'‖ ^ 2 * ‖u'‖ ^ 2 := by
  rw [hs_sq]
  simp only [LinearMap.sub_apply, rk, LinearMap.coe_mk, AddHom.coe_mk]
  simp_rw [norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    real_inner_smul_left, real_inner_smul_right]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  have h1 : ∀ w : E, ∑ i, ⟪w, b i⟫ ^ 2 = ‖w‖ ^ 2 := fun w => by
    rw [norm_sq_eq_sum b]; simp_rw [real_inner_comm]
  have h2 : ∑ i, 2 * (⟪v, b i⟫ * (⟪v', b i⟫ * ⟪u, u'⟫)) = 2 * (⟪v, v'⟫ * ⟪u, u'⟫) := by
    rw [← b.sum_inner_mul_inner v v', Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm (b i) v']; ring
  rw [h1, h1, h2]

/-- Symmetric idempotents satisfy `⟪u, P u⟫ = ‖P u‖²`. -/
theorem inner_self_proj {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {P : G →ₗ[ℝ] G} (hP : P.IsSymmetric) (hPP : ∀ y, P (P y) = P y) (u : G) :
    ⟪u, P u⟫ = ‖P u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, hP u (P u), hPP]

theorem Qbot_idem (C : E →ₗ[ℝ] F) (τ : ℝ) (x : E) :
    Qbot hE C τ (Qbot hE C τ x) = Qbot hE C τ x := by
  simp only [Qbot, projR, LinearMap.IsSymmetric.spectralProjection, ContinuousLinearMap.coe_coe]
  exact Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ _)

theorem tangent_rk (W : E →ₗ[ℝ] F) (s2 : ℝ) (f : F) (e : E) :
    tangent hE hF W s2 (rk f e) = rk f e - rk (Pbot hF W s2 f) (Qbot hE W s2 e) := by
  have sQ : (Qbot hE W s2).IsSymmetric :=
    spectralProjection_isSymmetric (gramR_isSymmetric W) hE _
  ext y
  simp only [tangent, rk, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.coe_mk,
    AddHom.coe_mk, map_smul, sQ e y]

/-- For unit `f, e`: `‖P_T(f eᵀ)‖² = 1 - ‖P⊥ f‖² ‖Q⊥ e‖²`. -/
theorem hs_sq_tangent_rk (b : OrthonormalBasis ι ℝ E) (W : E →ₗ[ℝ] F) (s2 : ℝ) {f : F} {e : E}
    (hf : ‖f‖ = 1) (he : ‖e‖ = 1) :
    hs b (tangent hE hF W s2 (rk f e)) ^ 2 =
      1 - ‖Pbot hF W s2 f‖ ^ 2 * ‖Qbot hE W s2 e‖ ^ 2 := by
  have sP : (Pbot hF W s2).IsSymmetric :=
    spectralProjection_isSymmetric (gramL_isSymmetric W) hF _
  have sQ : (Qbot hE W s2).IsSymmetric :=
    spectralProjection_isSymmetric (gramR_isSymmetric W) hE _
  rw [tangent_rk, hs_sq_rk_sub, inner_self_proj sP (Pbot_idem hF W s2),
    inner_self_proj sQ (Qbot_idem hE W s2), hf, he]
  ring

end RankOne

/-! ### i.i.d. Gaussian Matrix Protocol & Kernel-Checked Dominance -/

section IID

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
variable {m p : ℕ} (hE : Module.finrank ℝ E = m) (hF : Module.finrank ℝ F = p)
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The i.i.d. noise matrix operator with entries `x (k, l)` in the bases `bF`, `bE`. -/
def noiseOp (bE : OrthonormalBasis ι ℝ E) (bF : OrthonormalBasis κ ℝ F) :
    EuclideanSpace ℝ (κ × ι) →ₗ[ℝ] (E →ₗ[ℝ] F) where
  toFun x := ∑ a, x a • rk (bF a.1) (bE a.2)
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [smul_smul, Finset.smul_sum]

/-- Canonical `Objects.Protocol.GaussianMatrixProtocol` for i.i.d. `N(0, 1)` matrix entries. -/
def iidGaussianMatrixProtocol (bE : OrthonormalBasis ι ℝ E) (bF : OrthonormalBasis κ ℝ F)
    (W : E →ₗ[ℝ] F) : GaussianMatrixProtocol E F (EuclideanSpace ℝ (κ × ι)) where
  signal := W
  noiseMap := noiseOp bE bF

/-- Dimension `r (M + N - r)` of the rank-`r` matrix manifold, with `r` the spectral rank count
of `W` above threshold `s2`. -/
def rankManifoldDim (W : E →ₗ[ℝ] F) (s2 : ℝ) (m p : ℕ) : ℝ :=
  (countIn (gramL_isSymmetric W) hF (Set.Ici s2) : ℝ) *
    (m + p - countIn (gramL_isSymmetric W) hF (Set.Ici s2))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem noiseOp_basisFun (bE : OrthonormalBasis ι ℝ E) (bF : OrthonormalBasis κ ℝ F)
    (a : κ × ι) :
    noiseOp bE bF (EuclideanSpace.basisFun (κ × ι) ℝ a) = rk (bF a.1) (bE a.2) := by
  simp [noiseOp, EuclideanSpace.basisFun_apply, PiLp.single_apply]

/-- **The limit value**: `∑ₐ ‖P_T(Φ gₐ)‖² = r (M + N - r)`, where `r` is the number of squared
singular values `≥ s2`. -/
theorem sum_hs_sq_tangent_noise (bE : OrthonormalBasis ι ℝ E) (bF : OrthonormalBasis κ ℝ F)
    (W : E →ₗ[ℝ] F) {s2 : ℝ} (hs2 : 0 < s2) :
    ∑ a, hs bE (tangent hE hF W s2 (noiseOp bE bF (EuclideanSpace.basisFun (κ × ι) ℝ a))) ^ 2 =
      rankManifoldDim hF W s2 m p := by
  simp_rw [noiseOp_basisFun]
  simp_rw [hs_sq_tangent_rk hE hF bE W s2 (bF.norm_eq_one _) (bE.norm_eq_one _)]
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, ← Finset.sum_mul]
  have hP : ∑ k, ‖Pbot hF W s2 (bF k)‖ ^ 2 = p - countIn (gramL_isSymmetric W) hF (Set.Ici s2) := by
    rw [← countIn_compl]; exact sum_norm_sq_spectralProjection _ hF _ bF
  have hQ : ∑ l, ‖Qbot hE W s2 (bE l)‖ ^ 2 = m - countIn (gramL_isSymmetric W) hF (Set.Ici s2) := by
    rw [rankL_eq_rankR hE hF W hs2, ← countIn_compl]
    exact sum_norm_sq_spectralProjection _ hE _ bE
  have hκ : (Fintype.card κ : ℝ) = p := by
    rw [← hF, Module.finrank_eq_card_basis bF.toBasis]
  have hι : (Fintype.card ι : ℝ) = m := by
    rw [← hE, Module.finrank_eq_card_basis bE.toBasis]
  simp only [Finset.card_univ, nsmul_eq_mul, mul_one, rankManifoldDim]
  rw [hP, hQ, hκ, hι]
  ring

/-- **Main theorem (`GaussianMatrixProtocol` form).** Under i.i.d. `N(0, 1)` matrix entries,
`n · E ‖trunc τ (Ĉ_n) - W‖²_HS → r (M + N - r)`. -/
theorem tendsto_risk_iid_protocol (bE : OrthonormalBasis ι ℝ E) (bF : OrthonormalBasis κ ℝ F)
    {W : E →ₗ[ℝ] F} {s2 τ : ℝ} (hτ : 0 < τ) (hτs : τ < s2)
    (hfloor : HasSpectralFloor hE hF W s2) :
    Tendsto (scaledTruncationRisk hF bE (iidGaussianMatrixProtocol bE bF W) τ) atTop
      (𝓝 (ENNReal.ofReal (rankManifoldDim hF W s2 m p))) := by
  have heq : tangentRiskLimit hE hF bE (EuclideanSpace.basisFun (κ × ι) ℝ)
      (iidGaussianMatrixProtocol bE bF W) s2 = rankManifoldDim hF W s2 m p :=
    sum_hs_sq_tangent_noise hE hF bE bF W (hτ.trans hτs)
  rw [← heq]
  exact tendsto_risk_protocol hE hF bE (EuclideanSpace.basisFun (κ × ι) ℝ)
    (iidGaussianMatrixProtocol bE bF W) hτ hτs hfloor

/-- **Main theorem (explicit form).** Truncated SVD under i.i.d. `N(0, 1)` noise of size
`n^{-1/2}` achieves asymptotic scaled HS risk `r (M + N - r)`. -/
theorem tendsto_risk_iid (bE : OrthonormalBasis ι ℝ E) (bF : OrthonormalBasis κ ℝ F)
    {W : E →ₗ[ℝ] F} {s2 τ : ℝ} (hτ : 0 < τ) (hτs : τ < s2)
    (hWL : ∀ i, (gramL_isSymmetric W).eigenvalues hF i ∉ Set.Ici s2 →
      (gramL_isSymmetric W).eigenvalues hF i = 0)
    (hWR : ∀ i, (gramR_isSymmetric W).eigenvalues hE i ∉ Set.Ici s2 →
      (gramR_isSymmetric W).eigenvalues hE i = 0) :
    Tendsto (fun n : ℕ => ∫⁻ x, ENNReal.ofReal
        (n * hs bE (trunc hF (W + (Real.sqrt n)⁻¹ • noiseOp bE bF x) τ - W) ^ 2)
          ∂(stdGaussian (EuclideanSpace ℝ (κ × ι))))
      atTop (𝓝 (ENNReal.ofReal ((countIn (gramL_isSymmetric W) hF (Set.Ici s2) : ℝ) *
        (m + p - countIn (gramL_isSymmetric W) hF (Set.Ici s2))))) :=
  tendsto_risk_iid_protocol hE hF bE bF hτ hτs ⟨hWL, hWR⟩

/-! ### First-Class `Problems.TheoremFamily` Exports & Kernel-Checked `Dominates` (`TruncationRisk ⪰ TruncationRank`) -/

/-- `Problems.TheoremFamily` for i.i.d. Gaussian truncated-SVD risk on the shared
`GaussianMatrixProtocol E F (EuclideanSpace ℝ (κ × ι)) × ℝ × ℝ` carrier. -/
def truncationRank_theoremFamily (bE : OrthonormalBasis ι ℝ E) (bF : OrthonormalBasis κ ℝ F) :
    TheoremFamily (GaussianMatrixProtocol E F (EuclideanSpace ℝ (κ × ι)) × ℝ × ℝ) where
  region := {q | q.1.noiseMap = noiseOp bE bF ∧ 0 < q.2.2 ∧ q.2.2 < q.2.1 ∧
    HasSpectralFloor hE hF q.1.signal q.2.1}
  conclusion := fun q =>
    Tendsto (scaledTruncationRisk hF bE q.1 q.2.2) atTop
      (𝓝 (ENNReal.ofReal (rankManifoldDim hF q.1.signal q.2.1 m p)))
  family := .generalization
  signature := truncationRiskSignature
  proved := fun q hq => by
    rcases q with ⟨⟨W, Φ⟩, s2, τ⟩
    obtain ⟨hΦ, hτ, hτs, hfl⟩ := hq
    simp only at hΦ hτ hτs hfl
    subst hΦ
    exact tendsto_risk_iid_protocol hE hF bE bF hτ hτs hfl

/-- Signal-only `Problems.TheoremFamily` for i.i.d. Gaussian truncated-SVD risk over
`(W, s2, τ)`. -/
def truncationRankSignal_theoremFamily (bE : OrthonormalBasis ι ℝ E) (bF : OrthonormalBasis κ ℝ F) :
    TheoremFamily ((E →ₗ[ℝ] F) × ℝ × ℝ) where
  region := {q | 0 < q.2.2 ∧ q.2.2 < q.2.1 ∧ HasSpectralFloor hE hF q.1 q.2.1}
  conclusion := fun q =>
    Tendsto (scaledTruncationRisk hF bE (iidGaussianMatrixProtocol bE bF q.1) q.2.2) atTop
      (𝓝 (ENNReal.ofReal (rankManifoldDim hF q.1 q.2.1 m p)))
  family := .generalization
  signature := truncationRiskSignature
  proved := fun _ hq => tendsto_risk_iid_protocol hE hF bE bF hq.1 hq.2.1 hq.2.2

/-- **Kernel-checked Dominance (`TruncationRisk ⪰ TruncationRank` on noise generality `Φ`)**:
general `truncationRisk_theoremFamily` (arbitrary linear noise map `Φ`) dominates
`truncationRank_theoremFamily` (`Φ = noiseOp bE bF`) on the shared `GaussianMatrixProtocol` space. -/
theorem truncationRisk_dominates_truncationRank (bE : OrthonormalBasis ι ℝ E)
    (bF : OrthonormalBasis κ ℝ F) :
    Dominates
      (truncationRisk_theoremFamily hE hF bE (EuclideanSpace.basisFun (κ × ι) ℝ)).toClaimSpec
      (truncationRank_theoremFamily hE hF bE bF).toClaimSpec := by
  refine ⟨fun _ hq => hq.2, fun q hq hlim => ?_⟩
  rcases q with ⟨⟨W, Φ⟩, s2, τ⟩
  obtain ⟨hΦ, hτ, hτs, -⟩ := hq
  dsimp only [truncationRisk_theoremFamily, truncationRank_theoremFamily] at hΦ hτ hτs hlim ⊢
  subst hΦ
  have heq : tangentRiskLimit hE hF bE (EuclideanSpace.basisFun (κ × ι) ℝ)
      (iidGaussianMatrixProtocol bE bF W) s2 = rankManifoldDim hF W s2 m p :=
    sum_hs_sq_tangent_noise hE hF bE bF W (hτ.trans hτs)
  rw [show tangentRiskLimit hE hF bE (EuclideanSpace.basisFun (κ × ι) ℝ) ⟨W, noiseOp bE bF⟩ s2 =
    rankManifoldDim hF W s2 m p from heq] at hlim
  exact hlim

/-- **Kernel-checked Strict Dominance (`TruncationRisk ≻ TruncationRank`)**: whenever `ι` and `κ`
are nonempty (`m, p ≥ 1`), general `truncationRisk_theoremFamily` strictly dominates
`truncationRank_theoremFamily` (witnessed by zero-noise protocol `Φ = 0 ≠ noiseOp bE bF`). -/
theorem truncationRisk_strictlyDominates_truncationRank [Nonempty ι] [Nonempty κ]
    (bE : OrthonormalBasis ι ℝ E) (bF : OrthonormalBasis κ ℝ F) :
    StrictlyDominates
      (truncationRisk_theoremFamily hE hF bE (EuclideanSpace.basisFun (κ × ι) ℝ)).toClaimSpec
      (truncationRank_theoremFamily hE hF bE bF).toClaimSpec := by
  refine ⟨truncationRisk_dominates_truncationRank hE hF bE bF, fun hrev => ?_⟩
  have hne : (0 : EuclideanSpace ℝ (κ × ι) →ₗ[ℝ] (E →ₗ[ℝ] F)) ≠ noiseOp bE bF := by
    intro heq
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    obtain ⟨k₀⟩ := ‹Nonempty κ›
    have hval := congrArg (fun L => L (EuclideanSpace.basisFun (κ × ι) ℝ (k₀, i₀)) (bE i₀)) heq
    simp only [LinearMap.zero_apply, noiseOp_basisFun, rk, LinearMap.coe_mk, AddHom.coe_mk,
      real_inner_self_eq_norm_sq, bE.norm_eq_one, one_pow, one_smul] at hval
    exact bF.orthonormal.ne_zero k₀ hval.symm
  have hsd := truncationRisk_strictlyDominates_fixedNoise hE hF bE
    (EuclideanSpace.basisFun (κ × ι) ℝ) (noiseOp bE bF) 0 hne
  exact hsd.2 ⟨hrev.1, fun q hq h => h⟩

/-- **Cross-type Pullback Dominance (`DominatesVia`)**: `truncationRisk_theoremFamily` pulls back
along `W ↦ iidGaussianMatrixProtocol bE bF W` to dominate `truncationRankSignal_theoremFamily`. -/
theorem truncationRisk_dominatesVia_truncationRank (bE : OrthonormalBasis ι ℝ E)
    (bF : OrthonormalBasis κ ℝ F) :
    DominatesVia
      (fun q : (E →ₗ[ℝ] F) × ℝ × ℝ => (iidGaussianMatrixProtocol bE bF q.1, q.2.1, q.2.2))
      (truncationRisk_theoremFamily hE hF bE (EuclideanSpace.basisFun (κ × ι) ℝ)).toClaimSpec
      (truncationRankSignal_theoremFamily hE hF bE bF).toClaimSpec := by
  refine ⟨fun q hq => hq, fun q hq hlim => ?_⟩
  dsimp only [truncationRisk_theoremFamily, truncationRankSignal_theoremFamily] at hq hlim ⊢
  have heq : tangentRiskLimit hE hF bE (EuclideanSpace.basisFun (κ × ι) ℝ)
      (iidGaussianMatrixProtocol bE bF q.1) q.2.1 = rankManifoldDim hF q.1 q.2.1 m p :=
    sum_hs_sq_tangent_noise hE hF bE bF q.1 (hq.1.trans hq.2.1)
  rwa [heq] at hlim

end IID

end OpenTheory.Theorems.Generalization.TruncationRank
