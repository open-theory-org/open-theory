import Objects.Protocol
import Foundations.Analysis.BooleanFourier
import Problems.Guarantees
import Problems.Dominance
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# General Orthonormal Fixed-Feature and CSQ Query-Complexity Lower Bounds

Layer 5 (`Theorems.Limits.CSQAndFixedFeature`) upward lift of fixed-feature / lazy-kernel
dimension lower bounds and Correlational Statistical Query (`Objects.Protocol.CSQOracle`,
`S2-GAP-7`) query-complexity lower bounds from `k`-parity to **arbitrary finite orthonormal
concept families** on arbitrary real inner product spaces `E` and arbitrary measure spaces
`(X, P)` (zero `[Fintype X]` required):

1. **Abstract Hilbert-Space Fixed-Feature Dimension Lower Bounds (`1 - M / |ℱ|`):**
   - `orthonormal_subspace_avg_dist_sq_lower_bound`: for any finite nonempty orthonormal family
     `{φ s : s ∈ ℱ}` in a real inner product space `E` and any `M`-dimensional subspace `V`,
     every (even oracle-chosen!) approximation `y s ∈ V` incurs average squared error at least
     `1 - M / |ℱ|`;
   - `orthonormal_subspace_exists_hard_concept`: existential worst-case concept `s ∈ ℱ` whose
     squared distance to the entire subspace `V` is at least `1 - M / |ℱ|`;
   - `orthonormal_fixed_feature_avg_lower_bound` and `orthonormal_fixed_feature_exists_hard`:
     explicit `M`-feature map `ψ : Fin M → E` specialization.
2. **General Measure-Space `L²(P)` Fixed-Feature & `Objects.Protocol.CSQOracle` Lower Bounds:**
   - `L2_bessel_orthonormal`: Bessel's inequality `∑ s ∈ ℱ, (∫ q * φ s ∂P)² ≤ ∫ q² ∂P` for any
     `L²(P)`-orthonormal family `(ℱ, φ)` on an arbitrary measure space `(X, P)`;
   - `L2_fixed_feature_avg_mse_lower_bound` & `L2_fixed_feature_exists_hard`: `1 - M / |ℱ|`
     fixed-feature MSE lower bound on ANY measure space `(X, P)`;
   - `csq_query_complexity_lower_bound`: for ANY `o : Objects.Protocol.CSQOracle X` and ANY
     `Q < o.tolerance² * |ℱ|` unit-variance `L²(P)` queries, there exists an adversarial concept
     `s ∈ ℱ` with `|∫ q_t * φ_s ∂P| < o.tolerance` AND `o.ValidAnswer P (φ s) (q t) 0` for
     EVERY query `t : Fin Q` simultaneously;
   - `csq_budget_lower_bound_of_distinguishing`: contrapositive `o.tolerance² * |ℱ| ≤ o.queryBudget`.
3. **Walsh–Fourier `k`-Parity Specialization & Kernel-Checked `DominatesVia` Edges:**
   - `walsh_fixed_feature_avg_mse_lower_bound`, `walsh_fixed_feature_exists_hard`, and
     `walsh_csq_query_complexity_lower_bound` recovering the exact `1 - M / C(d, k)` and
     `Q < τ² * C(d, k)` bounds via `Foundations.Analysis.BooleanFourier`;
   - `TheoremFamily` exports (`orthonormal_fixed_feature_family`, `orthonormal_csq_family`,
     `walsh_fixed_feature_family`, `walsh_csq_family`) and kernel-checked `DominatesVia` edges.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open OpenTheory.Objects
open OpenTheory.Assumptions.Lattice
open OpenTheory.Problems
open OpenTheory.Foundations.Analysis.BooleanFourier
open scoped BigOperators Classical ENNReal

namespace OpenTheory.Theorems.Limits.CSQAndFixedFeature

/-! ## Section 1: Abstract Hilbert-Space Fixed-Feature Dimension Lower Bounds -/

section HilbertFixedFeature

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Exact Average Squared Distance Lower Bound for Orthonormal Concepts vs. an `M`-Dimensional
Subspace (`1 - M / |ℱ|`):** for any nonempty finite orthonormal family `{φ s : s ∈ ℱ}` in a real
inner product space `E`, any finite-dimensional subspace `V` with `finrank V ≤ M`, and any
(even concept-dependent!) approximations `y s ∈ V`,
`1 - M / |ℱ| ≤ |ℱ|⁻¹ * ∑ s ∈ ℱ, ‖y s - φ s‖²`. -/
theorem orthonormal_subspace_avg_dist_sq_lower_bound
    (ℱ : Finset ι) (hℱ : ℱ.Nonempty) (φ : ι → E)
    (hnorm : ∀ s ∈ ℱ, inner ℝ (φ s) (φ s) = 1)
    (horth : ∀ s ∈ ℱ, ∀ t ∈ ℱ, s ≠ t → inner ℝ (φ s) (φ t) = 0)
    (V : Submodule ℝ E) [FiniteDimensional ℝ V] {M : ℕ} (hM : Module.finrank ℝ V ≤ M)
    (y : ι → E) (hy : ∀ s ∈ ℱ, y s ∈ V) :
    1 - (M : ℝ) / (ℱ.card : ℝ) ≤
      (ℱ.card : ℝ)⁻¹ * ∑ s ∈ ℱ, ‖y s - φ s‖ ^ 2 := by
  let b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V := stdOrthonormalBasis ℝ V
  have hcard_pos : (0 : ℝ) < (ℱ.card : ℝ) := Nat.cast_pos.mpr hℱ.card_pos
  have hpt : ∀ s ∈ ℱ,
      1 - ∑ r : Fin (Module.finrank ℝ V), (inner ℝ (b r : E) (φ s)) ^ 2 ≤ ‖y s - φ s‖ ^ 2 := by
    intro s hs
    have hsub := subspace_dist_sq_lower_bound V b (y s) (hy s hs) (φ s)
    have hφ_norm : ‖φ s‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hnorm s hs]
    rwa [hφ_norm] at hsub
  have hbessel : ∀ r : Fin (Module.finrank ℝ V),
      ∑ s ∈ ℱ, (inner ℝ (b r : E) (φ s)) ^ 2 ≤ 1 := by
    intro r
    have h1 := bessel_orthonormal_finset (b r : E) ℱ φ hnorm horth
    have hbr : ‖(b r : E)‖ ^ 2 = 1 := by
      have hn : ‖(b r : E)‖ = 1 := b.orthonormal.1 r
      rw [hn, one_pow]
    rwa [hbr] at h1
  have hsum_proj :
      ∑ s ∈ ℱ, ∑ r : Fin (Module.finrank ℝ V), (inner ℝ (b r : E) (φ s)) ^ 2 ≤ (M : ℝ) := by
    rw [Finset.sum_comm]
    calc ∑ r : Fin (Module.finrank ℝ V), ∑ s ∈ ℱ, (inner ℝ (b r : E) (φ s)) ^ 2
        ≤ ∑ _r : Fin (Module.finrank ℝ V), (1 : ℝ) := Finset.sum_le_sum fun r _ => hbessel r
      _ = (Module.finrank ℝ V : ℝ) := by simp
      _ ≤ (M : ℝ) := by exact_mod_cast hM
  have hsum_err : (ℱ.card : ℝ) - (M : ℝ) ≤ ∑ s ∈ ℱ, ‖y s - φ s‖ ^ 2 := by
    calc (ℱ.card : ℝ) - (M : ℝ)
        ≤ (ℱ.card : ℝ) -
            ∑ s ∈ ℱ, ∑ r : Fin (Module.finrank ℝ V), (inner ℝ (b r : E) (φ s)) ^ 2 := by
          linarith
      _ = ∑ s ∈ ℱ, (1 - ∑ r : Fin (Module.finrank ℝ V), (inner ℝ (b r : E) (φ s)) ^ 2) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ s ∈ ℱ, ‖y s - φ s‖ ^ 2 := Finset.sum_le_sum hpt
  have hdiv := mul_le_mul_of_nonneg_left hsum_err (inv_nonneg.mpr hcard_pos.le)
  have hlhs : (ℱ.card : ℝ)⁻¹ * ((ℱ.card : ℝ) - (M : ℝ)) = 1 - (M : ℝ) / (ℱ.card : ℝ) := by
    field_simp [hcard_pos.ne']
  rwa [hlhs] at hdiv

/-- **Worst-Case Hard Orthonormal Concept Against Any `M`-Dimensional Subspace:**
there exists a concept `s ∈ ℱ` whose squared distance to EVERY `y ∈ V` is at least `1 - M / |ℱ|`. -/
theorem orthonormal_subspace_exists_hard_concept
    (ℱ : Finset ι) (hℱ : ℱ.Nonempty) (φ : ι → E)
    (hnorm : ∀ s ∈ ℱ, inner ℝ (φ s) (φ s) = 1)
    (horth : ∀ s ∈ ℱ, ∀ t ∈ ℱ, s ≠ t → inner ℝ (φ s) (φ t) = 0)
    (V : Submodule ℝ E) [FiniteDimensional ℝ V] {M : ℕ} (hM : Module.finrank ℝ V ≤ M) :
    ∃ s ∈ ℱ, ∀ y ∈ V, 1 - (M : ℝ) / (ℱ.card : ℝ) ≤ ‖y - φ s‖ ^ 2 := by
  let b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V := stdOrthonormalBasis ℝ V
  let proj : ι → E := fun s =>
    ∑ r : Fin (Module.finrank ℝ V), inner ℝ (b r : E) (φ s) • (b r : E)
  have hproj_mem : ∀ s ∈ ℱ, proj s ∈ V := fun s _ =>
    Submodule.sum_mem V fun r _ => Submodule.smul_mem V _ (b r).2
  have havg := orthonormal_subspace_avg_dist_sq_lower_bound ℱ hℱ φ hnorm horth V hM proj hproj_mem
  have hcard_pos : (0 : ℝ) < (ℱ.card : ℝ) := Nat.cast_pos.mpr hℱ.card_pos
  have hex : ∃ s ∈ ℱ, 1 - (M : ℝ) / (ℱ.card : ℝ) ≤ ‖proj s - φ s‖ ^ 2 := by
    by_contra hnot
    push Not at hnot
    have hlt : ∑ s ∈ ℱ, ‖proj s - φ s‖ ^ 2 < ∑ _s ∈ ℱ, (1 - (M : ℝ) / (ℱ.card : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty hℱ hnot
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    have hmul : (ℱ.card : ℝ)⁻¹ * ∑ s ∈ ℱ, ‖proj s - φ s‖ ^ 2 <
        (ℱ.card : ℝ)⁻¹ * ((ℱ.card : ℝ) * (1 - (M : ℝ) / (ℱ.card : ℝ))) :=
      mul_lt_mul_of_pos_left hlt (inv_pos.mpr hcard_pos)
    have hcancel : (ℱ.card : ℝ)⁻¹ * ((ℱ.card : ℝ) * (1 - (M : ℝ) / (ℱ.card : ℝ))) =
        1 - (M : ℝ) / (ℱ.card : ℝ) := by
      field_simp [hcard_pos.ne']
    rw [hcancel] at hmul
    linarith
  obtain ⟨s, hs, hle⟩ := hex
  refine ⟨s, hs, fun y hy => ?_⟩
  have hproj_dist : ‖proj s - φ s‖ ^ 2 =
      1 - ∑ r : Fin (Module.finrank ℝ V), (inner ℝ (b r : E) (φ s)) ^ 2 := by
    have hup : inner ℝ (φ s) (proj s) =
        ∑ r : Fin (Module.finrank ℝ V), (inner ℝ (b r : E) (φ s)) ^ 2 := by
      dsimp only [proj]; rw [inner_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [real_inner_smul_right, real_inner_comm (φ s) (b r : E), sq]
    have hpp : inner ℝ (proj s) (proj s) =
        ∑ r : Fin (Module.finrank ℝ V), (inner ℝ (b r : E) (φ s)) ^ 2 := by
      dsimp only [proj]; rw [sum_inner]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [real_inner_smul_left, inner_sum]
      have h1 : ∑ j : Fin (Module.finrank ℝ V),
          inner ℝ (b r : E) (inner ℝ (b j : E) (φ s) • (b j : E)) =
          inner ℝ (b r : E) (φ s) := by
        rw [Finset.sum_eq_single r]
        · have hnormb : ‖(b r : E)‖ = 1 := b.orthonormal.1 r
          rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hnormb, one_pow, mul_one]
        · intro j _ hjr
          rw [real_inner_smul_right]
          have h0 : inner ℝ (b r : E) (b j : E) = 0 := by simpa using b.orthonormal.2 (Ne.symm hjr)
          rw [h0, mul_zero]
        · intro hr; exact absurd (Finset.mem_univ r) hr
      rw [h1, sq]
    have hφ_norm : ‖φ s‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, hnorm s hs]
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq (proj s), hpp,
      real_inner_comm (φ s) (proj s), hup, hφ_norm]
    ring
  have hsub := subspace_dist_sq_lower_bound V b y hy (φ s)
  have hφ_norm : ‖φ s‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, hnorm s hs]
  rw [hφ_norm] at hsub
  linarith

/-- **Explicit `M`-Feature Fixed-Feature Average Lower Bound in Any Real Inner Product Space:**
for any `M` fixed features `ψ : Fin M → E` and any concept-dependent linear readout weights
`W : ι → Fin M → ℝ`, the average squared error over `{φ s : s ∈ ℱ}` is at least `1 - M / |ℱ|`. -/
theorem orthonormal_fixed_feature_avg_lower_bound
    (ℱ : Finset ι) (hℱ : ℱ.Nonempty) (φ : ι → E)
    (hnorm : ∀ s ∈ ℱ, inner ℝ (φ s) (φ s) = 1)
    (horth : ∀ s ∈ ℱ, ∀ t ∈ ℱ, s ≠ t → inner ℝ (φ s) (φ t) = 0)
    {M : ℕ} (ψ : Fin M → E) (W : ι → Fin M → ℝ) :
    1 - (M : ℝ) / (ℱ.card : ℝ) ≤
      (ℱ.card : ℝ)⁻¹ * ∑ s ∈ ℱ, ‖(∑ j : Fin M, W s j • ψ j) - φ s‖ ^ 2 := by
  let V : Submodule ℝ E := Submodule.span ℝ (Set.range ψ)
  have hfin : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range ψ)
  have hfinrank : Module.finrank ℝ V ≤ M := by
    have h1 := finrank_span_le_card (R := ℝ) (s := Set.range ψ)
    rw [Set.toFinset_card] at h1
    have h2 : Fintype.card (Set.range ψ) ≤ M := by
      simpa [Fintype.card_fin] using Fintype.card_range_le ψ
    exact h1.trans h2
  refine orthonormal_subspace_avg_dist_sq_lower_bound ℱ hℱ φ hnorm horth V hfinrank
    (fun s => ∑ j : Fin M, W s j • ψ j) (fun s _ => ?_)
  exact Submodule.sum_mem V fun j _ =>
    Submodule.smul_mem V _ (Submodule.subset_span ⟨j, rfl⟩)

/-- **Explicit `M`-Feature Worst-Case Hard Concept Lower Bound:** for any `M` fixed features
`ψ : Fin M → E`, there exists `s ∈ ℱ` that cannot be approximated to squared error `< 1 - M / |ℱ|`
by ANY linear readout `∑ j, w j • ψ j`. -/
theorem orthonormal_fixed_feature_exists_hard
    (ℱ : Finset ι) (hℱ : ℱ.Nonempty) (φ : ι → E)
    (hnorm : ∀ s ∈ ℱ, inner ℝ (φ s) (φ s) = 1)
    (horth : ∀ s ∈ ℱ, ∀ t ∈ ℱ, s ≠ t → inner ℝ (φ s) (φ t) = 0)
    {M : ℕ} (ψ : Fin M → E) :
    ∃ s ∈ ℱ, ∀ w : Fin M → ℝ,
      1 - (M : ℝ) / (ℱ.card : ℝ) ≤ ‖(∑ j : Fin M, w j • ψ j) - φ s‖ ^ 2 := by
  let V : Submodule ℝ E := Submodule.span ℝ (Set.range ψ)
  have hfin : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range ψ)
  have hfinrank : Module.finrank ℝ V ≤ M := by
    have h1 := finrank_span_le_card (R := ℝ) (s := Set.range ψ)
    rw [Set.toFinset_card] at h1
    have h2 : Fintype.card (Set.range ψ) ≤ M := by
      simpa [Fintype.card_fin] using Fintype.card_range_le ψ
    exact h1.trans h2
  obtain ⟨s, hs, hhard⟩ :=
    orthonormal_subspace_exists_hard_concept ℱ hℱ φ hnorm horth V hfinrank
  refine ⟨s, hs, fun w => hhard _ ?_⟩
  exact Submodule.sum_mem V fun j _ =>
    Submodule.smul_mem V _ (Submodule.subset_span ⟨j, rfl⟩)

end HilbertFixedFeature

/-! ## Section 2: General Measure-Space `L²(P)` Fixed-Feature & `CSQOracle` Lower Bounds -/

section MeasureSpaceCSQAndFixedFeature

variable {X ι : Type*} [MeasurableSpace X]

/-- `L²(P)`-orthonormality of a finite concept family `{φ s : s ∈ ℱ}` on an arbitrary measure
space `(X, P)` (zero `[Fintype X]` required). -/
structure L2Orthonormal (P : Measure X) (ℱ : Finset ι) (φ : ι → X → ℝ) : Prop where
  memLp : ∀ s ∈ ℱ, MemLp (φ s) 2 P
  norm_sq_eq_one : ∀ s ∈ ℱ, ∫ x, (φ s x) ^ 2 ∂P = 1
  orth : ∀ s ∈ ℱ, ∀ t ∈ ℱ, s ≠ t → ∫ x, φ s x * φ t x ∂P = 0

private lemma inner_toLp_eq_integral {P : Measure X} {f g : X → ℝ}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, f x * g x ∂P := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
  rw [RCLike.inner_apply, hfx, hgx]
  simp [mul_comm]

private lemma norm_sq_toLp_eq_integral {P : Measure X} {f : X → ℝ} (hf : MemLp f 2 P) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂P := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp_eq_integral hf hf]
  simp_rw [sq]

private lemma toLp_linComb_sub {P : Measure X} {M : ℕ} {ψ : Fin M → X → ℝ}
    (hψ : ∀ j, MemLp (ψ j) 2 P) (w : Fin M → ℝ) {g : X → ℝ} (hg : MemLp g 2 P) :
    ‖(∑ j : Fin M, w j • (hψ j).toLp (ψ j)) - hg.toLp g‖ ^ 2 =
      ∫ x, ((∑ j : Fin M, w j * ψ j x) - g x) ^ 2 ∂P := by
  have hsum_mem : MemLp (fun x => ∑ j : Fin M, w j * ψ j x) 2 P :=
    memLp_finsetSum Finset.univ fun j _ => (hψ j).const_mul (w j)
  have hdiff_mem : MemLp (fun x => (∑ j : Fin M, w j * ψ j x) - g x) 2 P := hsum_mem.sub hg
  have heq : (∑ j : Fin M, w j • (hψ j).toLp (ψ j)) - hg.toLp g =
      hdiff_mem.toLp (fun x => (∑ j : Fin M, w j * ψ j x) - g x) := by
    apply Lp.ext
    have hsum_ae : ∀ (s : Finset (Fin M)),
        (∑ j ∈ s, w j • (hψ j).toLp (ψ j) : Lp ℝ 2 P) =ᵐ[P]
          fun x => ∑ j ∈ s, w j * ψ j x := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        filter_upwards [Lp.coeFn_zero ℝ 2 P] with x hx
        simpa using hx
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        have ha_ae : (w a • (hψ a).toLp (ψ a) : Lp ℝ 2 P) =ᵐ[P] fun x => w a * ψ a x :=
          (Lp.coeFn_smul (w a) ((hψ a).toLp (ψ a))).trans
            ((hψ a).coeFn_toLp.mono fun x hx => by simp [hx])
        filter_upwards [Lp.coeFn_add (w a • (hψ a).toLp (ψ a)) (∑ j ∈ s, w j • (hψ j).toLp (ψ j)),
          ha_ae, ih] with x hadd ha' ih'
        rw [hadd, Pi.add_apply, ha', ih', Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_sub (∑ j : Fin M, w j • (hψ j).toLp (ψ j)) (hg.toLp g),
      hsum_ae Finset.univ, hg.coeFn_toLp, hdiff_mem.coeFn_toLp] with x hsub h1 h2 h3
    rw [hsub, Pi.sub_apply, h1, h2, h3]
  rw [heq, norm_sq_toLp_eq_integral hdiff_mem]

/-- **General `L²(P)` Bessel Inequality** on any measure space `(X, P)`:
for any `q ∈ L²(P)` and any finite `L²(P)`-orthonormal family `(ℱ, φ)`,
`∑ s ∈ ℱ, (∫ q * φ s ∂P)² ≤ ∫ q² ∂P`. -/
theorem L2_bessel_orthonormal {P : Measure X} {ℱ : Finset ι} {φ : ι → X → ℝ}
    (hφ : L2Orthonormal P ℱ φ) {q : X → ℝ} (hq : MemLp q 2 P) :
    ∑ s ∈ ℱ, (∫ x, q x * φ s x ∂P) ^ 2 ≤ ∫ x, (q x) ^ 2 ∂P := by
  let e : ι → Lp ℝ 2 P := fun s =>
    if hs : s ∈ ℱ then (hφ.memLp s hs).toLp (φ s) else 0
  have hnorm : ∀ s ∈ ℱ, inner ℝ (e s) (e s) = 1 := by
    intro s hs
    simp only [e, hs, ↓reduceDIte]
    rw [inner_toLp_eq_integral (hφ.memLp s hs) (hφ.memLp s hs)]
    simpa [sq] using hφ.norm_sq_eq_one s hs
  have horth : ∀ s ∈ ℱ, ∀ t ∈ ℱ, s ≠ t → inner ℝ (e s) (e t) = 0 := by
    intro s hs t ht hst
    simp only [e, hs, ht, ↓reduceDIte]
    rw [inner_toLp_eq_integral (hφ.memLp s hs) (hφ.memLp t ht)]
    exact hφ.orth s hs t ht hst
  have hbes := bessel_orthonormal_finset (hq.toLp q) ℱ e hnorm horth
  rw [norm_sq_toLp_eq_integral hq] at hbes
  have hsum : ∑ s ∈ ℱ, (inner ℝ (hq.toLp q) (e s)) ^ 2 =
      ∑ s ∈ ℱ, (∫ x, q x * φ s x ∂P) ^ 2 := by
    refine Finset.sum_congr rfl fun s hs => ?_
    simp only [e, hs, ↓reduceDIte]
    rw [inner_toLp_eq_integral hq (hφ.memLp s hs)]
  rwa [hsum] at hbes

/-- **General Measure-Space `L²(P)` Fixed-Feature Average MSE Lower Bound (`1 - M / |ℱ|`):**
on ANY measure space `(X, P)` with ANY `L²(P)`-orthonormal concept family `(ℱ, φ)` and ANY `M`
fixed `L²(P)` features `ψ : Fin M → X → ℝ`, every concept-dependent linear readout `W` incurs
average population MSE at least `1 - M / |ℱ|`. -/
theorem L2_fixed_feature_avg_mse_lower_bound {P : Measure X}
    {ℱ : Finset ι} (hℱ : ℱ.Nonempty) {φ : ι → X → ℝ} (hφ : L2Orthonormal P ℱ φ)
    {M : ℕ} {ψ : Fin M → X → ℝ} (hψ : ∀ j, MemLp (ψ j) 2 P) (W : ι → Fin M → ℝ) :
    1 - (M : ℝ) / (ℱ.card : ℝ) ≤
      (ℱ.card : ℝ)⁻¹ * ∑ s ∈ ℱ, ∫ x, ((∑ j : Fin M, W s j * ψ j x) - φ s x) ^ 2 ∂P := by
  let e : ι → Lp ℝ 2 P := fun s =>
    if hs : s ∈ ℱ then (hφ.memLp s hs).toLp (φ s) else 0
  have hnorm : ∀ s ∈ ℱ, inner ℝ (e s) (e s) = 1 := by
    intro s hs
    simp only [e, hs, ↓reduceDIte]
    rw [inner_toLp_eq_integral (hφ.memLp s hs) (hφ.memLp s hs)]
    simpa [sq] using hφ.norm_sq_eq_one s hs
  have horth : ∀ s ∈ ℱ, ∀ t ∈ ℱ, s ≠ t → inner ℝ (e s) (e t) = 0 := by
    intro s hs t ht hst
    simp only [e, hs, ht, ↓reduceDIte]
    rw [inner_toLp_eq_integral (hφ.memLp s hs) (hφ.memLp t ht)]
    exact hφ.orth s hs t ht hst
  have havg := orthonormal_fixed_feature_avg_lower_bound ℱ hℱ e hnorm horth
    (fun j => (hψ j).toLp (ψ j)) W
  have hsum : ∑ s ∈ ℱ, ‖(∑ j : Fin M, W s j • (hψ j).toLp (ψ j)) - e s‖ ^ 2 =
      ∑ s ∈ ℱ, ∫ x, ((∑ j : Fin M, W s j * ψ j x) - φ s x) ^ 2 ∂P := by
    refine Finset.sum_congr rfl fun s hs => ?_
    simp only [e, hs, ↓reduceDIte]
    exact toLp_linComb_sub hψ (W s) (hφ.memLp s hs)
  rwa [hsum] at havg

/-- **General Measure-Space `L²(P)` Fixed-Feature Worst-Case Hard Concept:**
for ANY `M` fixed `L²(P)` features `ψ : Fin M → X → ℝ`, there exists `s ∈ ℱ` whose population
MSE against EVERY linear readout `∑ j, w j * ψ j` is at least `1 - M / |ℱ|`. -/
theorem L2_fixed_feature_exists_hard {P : Measure X}
    {ℱ : Finset ι} (hℱ : ℱ.Nonempty) {φ : ι → X → ℝ} (hφ : L2Orthonormal P ℱ φ)
    {M : ℕ} {ψ : Fin M → X → ℝ} (hψ : ∀ j, MemLp (ψ j) 2 P) :
    ∃ s ∈ ℱ, ∀ w : Fin M → ℝ,
      1 - (M : ℝ) / (ℱ.card : ℝ) ≤ ∫ x, ((∑ j : Fin M, w j * ψ j x) - φ s x) ^ 2 ∂P := by
  let e : ι → Lp ℝ 2 P := fun s =>
    if hs : s ∈ ℱ then (hφ.memLp s hs).toLp (φ s) else 0
  have hnorm : ∀ s ∈ ℱ, inner ℝ (e s) (e s) = 1 := by
    intro s hs
    simp only [e, hs, ↓reduceDIte]
    rw [inner_toLp_eq_integral (hφ.memLp s hs) (hφ.memLp s hs)]
    simpa [sq] using hφ.norm_sq_eq_one s hs
  have horth : ∀ s ∈ ℱ, ∀ t ∈ ℱ, s ≠ t → inner ℝ (e s) (e t) = 0 := by
    intro s hs t ht hst
    simp only [e, hs, ht, ↓reduceDIte]
    rw [inner_toLp_eq_integral (hφ.memLp s hs) (hφ.memLp t ht)]
    exact hφ.orth s hs t ht hst
  obtain ⟨s, hs, hhard⟩ :=
    orthonormal_fixed_feature_exists_hard ℱ hℱ e hnorm horth (fun j => (hψ j).toLp (ψ j))
  refine ⟨s, hs, fun w => ?_⟩
  have hw := hhard w
  simp only [e, hs, ↓reduceDIte] at hw
  rwa [toLp_linComb_sub hψ w (hφ.memLp s hs)] at hw

/-- **General Correlational Statistical Query (`Objects.Protocol.CSQOracle`) Lower Bound:**
for ANY measure space `(X, P)`, ANY `o : CSQOracle X` (`o.tolerance > 0`), ANY finite
`L²(P)`-orthonormal concept family `(ℱ, φ)`, and ANY `Q` unit-variance `L²(P)` queries
`queries : Fin Q → X → ℝ`, whenever `Q < o.tolerance² * |ℱ|` there EXISTS an adversarial
concept `s ∈ ℱ` such that:
1. `|∫ x, queries t x * φ s x ∂P| < o.tolerance` for EVERY query `t : Fin Q`, AND
2. `0` is a valid `CSQOracle.ValidAnswer` for EVERY query `t : Fin Q` simultaneously. -/
theorem csq_query_complexity_lower_bound {P : Measure X} (o : CSQOracle X)
    {ℱ : Finset ι} {φ : ι → X → ℝ} (hφ : L2Orthonormal P ℱ φ)
    {Q : ℕ} (queries : Fin Q → X → ℝ)
    (hmem : ∀ t : Fin Q, MemLp (queries t) 2 P)
    (hunit : ∀ t : Fin Q, CSQOracle.UnitVariance P (queries t))
    (hQ : (Q : ℝ) < o.tolerance ^ 2 * (ℱ.card : ℝ)) :
    ∃ s ∈ ℱ,
      (∀ t : Fin Q, |∫ x, queries t x * φ s x ∂P| < o.tolerance) ∧
      (∀ t : Fin Q, o.ValidAnswer P (φ s) (queries t) 0) := by
  let hit : Fin Q → Finset ι := fun t =>
    ℱ.filter fun s => o.tolerance ≤ |∫ x, queries t x * φ s x ∂P|
  have hhit_card : ∀ t : Fin Q, ((hit t).card : ℝ) * o.tolerance ^ 2 ≤ 1 := by
    intro t
    have hsub_hit : hit t ⊆ ℱ := Finset.filter_subset _ _
    have hφ_hit : L2Orthonormal P (hit t) φ :=
      ⟨fun s hs => hφ.memLp s (hsub_hit hs),
       fun s hs => hφ.norm_sq_eq_one s (hsub_hit hs),
       fun s hs u hu hsu => hφ.orth s (hsub_hit hs) u (hsub_hit hu) hsu⟩
    have hbes := L2_bessel_orthonormal hφ_hit (hmem t)
    have hlow : ((hit t).card : ℝ) * o.tolerance ^ 2 ≤
        ∑ s ∈ hit t, (∫ x, queries t x * φ s x ∂P) ^ 2 := by
      calc ((hit t).card : ℝ) * o.tolerance ^ 2
          = ∑ _s ∈ hit t, o.tolerance ^ 2 := by simp
        _ ≤ ∑ s ∈ hit t, (∫ x, queries t x * φ s x ∂P) ^ 2 := by
            refine Finset.sum_le_sum fun s hs => ?_
            rw [← sq_abs (∫ x, queries t x * φ s x ∂P)]
            exact pow_le_pow_left₀ o.htol.le (Finset.mem_filter.mp hs).2 2
    exact hlow.trans (hbes.trans (hunit t))
  let allHits : Finset ι := Finset.univ.biUnion hit
  have hall_le : (allHits.card : ℝ) * o.tolerance ^ 2 ≤ (Q : ℝ) := by
    have hcard_union : (allHits.card : ℝ) ≤ ∑ t : Fin Q, ((hit t).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    calc (allHits.card : ℝ) * o.tolerance ^ 2
        ≤ (∑ t : Fin Q, ((hit t).card : ℝ)) * o.tolerance ^ 2 :=
          mul_le_mul_of_nonneg_right hcard_union (sq_nonneg o.tolerance)
      _ = ∑ t : Fin Q, ((hit t).card : ℝ) * o.tolerance ^ 2 := Finset.sum_mul _ _ _
      _ ≤ ∑ _t : Fin Q, (1 : ℝ) := Finset.sum_le_sum fun t _ => hhit_card t
      _ = (Q : ℝ) := by simp
  have hlt_real : (allHits.card : ℝ) < (ℱ.card : ℝ) := by
    have hτ2 : 0 < o.tolerance ^ 2 := sq_pos_of_pos o.htol
    have hprod : (allHits.card : ℝ) * o.tolerance ^ 2 < (ℱ.card : ℝ) * o.tolerance ^ 2 := by
      linarith
    exact lt_of_mul_lt_mul_right hprod hτ2.le
  have hlt_nat : allHits.card < ℱ.card := by exact_mod_cast hlt_real
  have hsub : allHits ⊆ ℱ := by
    intro s hs
    obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hs
    exact (Finset.mem_filter.mp ht).1
  have hnonempty : (ℱ \ allHits).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    omega
  obtain ⟨s, hs⟩ := hnonempty
  obtain ⟨hsℱ, hsnot⟩ := Finset.mem_sdiff.mp hs
  have hsmall : ∀ t : Fin Q, |∫ x, queries t x * φ s x ∂P| < o.tolerance := by
    intro t
    by_contra hge
    push Not at hge
    have hmem_hit : s ∈ hit t := Finset.mem_filter.mpr ⟨hsℱ, hge⟩
    exact hsnot (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, hmem_hit⟩)
  exact ⟨s, hsℱ, hsmall, fun t => o.zero_valid_of_small_corr P (φ s) (queries t) (hunit t) (hsmall t)⟩

/-- **Explicit CSQ Budget Lower Bound (`o.tolerance² * |ℱ| ≤ o.queryBudget`):**
any non-adaptive CSQ query suite of budget `o.queryBudget` that breaks the all-zero oracle on
every concept `s ∈ ℱ` requires at least `o.tolerance² * |ℱ|` queries. -/
theorem csq_budget_lower_bound_of_distinguishing {P : Measure X} (o : CSQOracle X)
    {ℱ : Finset ι} {φ : ι → X → ℝ} (hφ : L2Orthonormal P ℱ φ)
    (queries : Fin o.queryBudget → X → ℝ)
    (hmem : ∀ t : Fin o.queryBudget, MemLp (queries t) 2 P)
    (hunit : ∀ t : Fin o.queryBudget, CSQOracle.UnitVariance P (queries t))
    (hdist : ∀ s ∈ ℱ, ∃ t : Fin o.queryBudget, ¬ o.ValidAnswer P (φ s) (queries t) 0) :
    o.tolerance ^ 2 * (ℱ.card : ℝ) ≤ (o.queryBudget : ℝ) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨s, hs, _, hvalid⟩ :=
    csq_query_complexity_lower_bound o hφ queries hmem hunit hlt
  obtain ⟨t, hnot⟩ := hdist s hs
  exact hnot (hvalid t)

end MeasureSpaceCSQAndFixedFeature

/-! ## Section 3: Walsh–Fourier `k`-Parity Specialization, `TheoremFamily` & `DominatesVia` -/

section WalshSpecialization

variable {d : ℕ}

/-- Every function on the finite hypercube `Fin d → ZMod 2` lies in `L²(unifCube d)`. -/
theorem memLp_unifCube (f : (Fin d → ZMod 2) → ℝ) : MemLp f 2 (unifCube d) := by
  have hfin : IsFiniteMeasure (unifCube d) := by
    unfold unifCube; infer_instance
  refine MemLp.of_bound (measurable_of_countable f).aestronglyMeasurable
    (∑ x : Fin d → ZMod 2, |f x|) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun y _ => abs_nonneg (f y)) (Finset.mem_univ x)

/-- The Walsh–Fourier characters `{walshChar S : S ∈ ℱ}` form an `L²(unifCube d)`-orthonormal
family for every subset collection `ℱ`. -/
theorem walshChar_l2Orthonormal (ℱ : Finset (Finset (Fin d))) :
    L2Orthonormal (unifCube d) ℱ (walshChar (d := d)) where
  memLp := fun S _ => memLp_unifCube (walshChar S)
  norm_sq_eq_one := fun S _ => by
    simp_rw [sq]
    rw [integral_walshChar_mul S S]
    simp
  orth := fun S _ T _ hST => by
    rw [integral_walshChar_mul S T]
    simp [hST]

/-- **Walsh `k`-Parity Fixed-Feature Average MSE Lower Bound (`1 - M / C(d, k)`):**
immediate specialization of `L2_fixed_feature_avg_mse_lower_bound`. -/
theorem walsh_fixed_feature_avg_mse_lower_bound {M k : ℕ} (hk : k ≤ d)
    (Φ : (Fin d → ZMod 2) → Fin M → ℝ) (W : Finset (Fin d) → Fin M → ℝ) :
    1 - (M : ℝ) / (d.choose k : ℝ) ≤
      (d.choose k : ℝ)⁻¹ *
        ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin d)),
          cubeMSE (fun x => ∑ j : Fin M, W S j * Φ x j) (walshChar S) := by
  let ℱ : Finset (Finset (Fin d)) := Finset.powersetCard k (Finset.univ : Finset (Fin d))
  have hcard : ℱ.card = d.choose k := by simp [ℱ]
  have hne : ℱ.Nonempty := Finset.card_pos.mp (hcard.symm ▸ Nat.choose_pos hk)
  have h := L2_fixed_feature_avg_mse_lower_bound hne (walshChar_l2Orthonormal ℱ)
    (ψ := fun j x => Φ x j) (fun j => memLp_unifCube _) W
  rw [hcard] at h
  have hsum : ∑ S ∈ ℱ, ∫ x, ((∑ j : Fin M, W S j * Φ x j) - walshChar S x) ^ 2 ∂(unifCube d) =
      ∑ S ∈ ℱ, cubeMSE (fun x => ∑ j : Fin M, W S j * Φ x j) (walshChar S) := by
    refine Finset.sum_congr rfl fun S _ => ?_
    exact integral_unifCube_eq_cubeExpect _
  rwa [hsum] at h

/-- **Walsh `k`-Parity Fixed-Feature Worst-Case Hard Parity:**
immediate specialization of `L2_fixed_feature_exists_hard`. -/
theorem walsh_fixed_feature_exists_hard {M k : ℕ} (hk : k ≤ d)
    (Φ : (Fin d → ZMod 2) → Fin M → ℝ) :
    ∃ S : Finset (Fin d), S.card = k ∧
      ∀ weights : Fin M → ℝ,
        1 - (M : ℝ) / (d.choose k : ℝ) ≤
          cubeMSE (fun x => ∑ j : Fin M, weights j * Φ x j) (walshChar S) := by
  let ℱ : Finset (Finset (Fin d)) := Finset.powersetCard k (Finset.univ : Finset (Fin d))
  have hcard : ℱ.card = d.choose k := by simp [ℱ]
  have hne : ℱ.Nonempty := Finset.card_pos.mp (hcard.symm ▸ Nat.choose_pos hk)
  obtain ⟨S, hS, hhard⟩ := L2_fixed_feature_exists_hard hne (walshChar_l2Orthonormal ℱ)
    (ψ := fun j x => Φ x j) (fun j => memLp_unifCube _)
  refine ⟨S, (Finset.mem_powersetCard.mp hS).2, fun weights => ?_⟩
  have hw := hhard weights
  rw [hcard, integral_unifCube_eq_cubeExpect] at hw
  exact hw

/-- **Walsh `k`-Parity `CSQOracle` Lower Bound (`Q < o.tolerance² * C(d, k)`):**
immediate specialization of `csq_query_complexity_lower_bound`. -/
theorem walsh_csq_query_complexity_lower_bound (o : CSQOracle (Fin d → ZMod 2))
    {Q k : ℕ} (queries : Fin Q → (Fin d → ZMod 2) → ℝ)
    (hunit : ∀ t : Fin Q, CSQOracle.UnitVariance (unifCube d) (queries t))
    (hQ : (Q : ℝ) < o.tolerance ^ 2 * (d.choose k : ℝ)) :
    ∃ S : Finset (Fin d), S.card = k ∧
      (∀ t : Fin Q, |cubeExpect (fun x => queries t x * walshChar S x)| < o.tolerance) ∧
      (∀ t : Fin Q, o.ValidAnswer (unifCube d) (walshChar S) (queries t) 0) := by
  let ℱ : Finset (Finset (Fin d)) := Finset.powersetCard k (Finset.univ : Finset (Fin d))
  have hcard : ℱ.card = d.choose k := by simp [ℱ]
  have hQ' : (Q : ℝ) < o.tolerance ^ 2 * (ℱ.card : ℝ) := by rwa [hcard]
  obtain ⟨S, hS, hsmall, hvalid⟩ := csq_query_complexity_lower_bound o
    (walshChar_l2Orthonormal ℱ) queries (fun t => memLp_unifCube (queries t)) hunit hQ'
  refine ⟨S, (Finset.mem_powersetCard.mp hS).2, fun t => ?_, hvalid⟩
  have ht := hsmall t
  rwa [integral_unifCube_eq_cubeExpect] at ht

/-! ### `TheoremFamily` Exports & Kernel-Checked `DominatesVia` Edges -/

/-- Bundled general `L²(P)` CSQ lower-bound instance. -/
structure OrthonormalCSQInstance (X ι : Type*) [MeasurableSpace X] (Q : ℕ) where
  pop : Measure X
  oracle : CSQOracle X
  concepts : Finset ι
  family : ι → X → ℝ
  queries : Fin Q → X → ℝ

/-- Bundled Walsh `k`-parity CSQ lower-bound instance on `{±1}^d`. -/
structure WalshCSQInstance (d k Q : ℕ) where
  oracle : CSQOracle (Fin d → ZMod 2)
  queries : Fin Q → (Fin d → ZMod 2) → ℝ

/-- Canonical embedding of a Walsh `k`-parity CSQ instance into the general orthonormal CSQ
instance space. -/
def walshCSQToOrthonormal {d k Q : ℕ} (w : WalshCSQInstance d k Q) :
    OrthonormalCSQInstance (Fin d → ZMod 2) (Finset (Fin d)) Q where
  pop := unifCube d
  oracle := w.oracle
  concepts := Finset.powersetCard k (Finset.univ : Finset (Fin d))
  family := walshChar (d := d)
  queries := w.queries

/-- `TheoremFamily`: general `L²(P)`-orthonormal `CSQOracle` query-complexity lower bound. -/
def orthonormal_csq_family (X ι : Type*) [MeasurableSpace X] (Q : ℕ) :
    TheoremFamily (OrthonormalCSQInstance X ι Q) where
  region := {I | L2Orthonormal I.pop I.concepts I.family ∧
    (∀ t : Fin Q, MemLp (I.queries t) 2 I.pop) ∧
    (∀ t : Fin Q, CSQOracle.UnitVariance I.pop (I.queries t)) ∧
    (Q : ℝ) < I.oracle.tolerance ^ 2 * (I.concepts.card : ℝ)}
  conclusion := fun I =>
    ∃ s ∈ I.concepts, ∀ t : Fin Q, I.oracle.ValidAnswer I.pop (I.family s) (I.queries t) 0
  family := .limits
  signature := {
    observable := .sampleOrQueryComplexity
    operator := .valueBound
    quantifier := .minimax
    modality := .lower
  }
  proved := fun I ⟨hφ, hmem, hunit, hQ⟩ => by
    obtain ⟨s, hs, _, hvalid⟩ :=
      csq_query_complexity_lower_bound I.oracle hφ I.queries hmem hunit hQ
    exact ⟨s, hs, hvalid⟩

/-- `TheoremFamily`: Walsh `k`-parity `CSQOracle` query-complexity lower bound. -/
def walsh_csq_family (d k Q : ℕ) : TheoremFamily (WalshCSQInstance d k Q) where
  region := {w | (∀ t : Fin Q, CSQOracle.UnitVariance (unifCube d) (w.queries t)) ∧
    (Q : ℝ) < w.oracle.tolerance ^ 2 * (d.choose k : ℝ)}
  conclusion := fun w =>
    ∃ S : Finset (Fin d), S.card = k ∧
      ∀ t : Fin Q, w.oracle.ValidAnswer (unifCube d) (walshChar S) (w.queries t) 0
  family := .limits
  signature := {
    observable := .sampleOrQueryComplexity
    operator := .valueBound
    quantifier := .minimax
    modality := .lower
  }
  proved := fun w ⟨hunit, hQ⟩ => by
    obtain ⟨S, hS, _, hvalid⟩ := walsh_csq_query_complexity_lower_bound w.oracle w.queries hunit hQ
    exact ⟨S, hS, hvalid⟩

/-- **Kernel-checked pullback dominance (`DominatesVia`):** the general `L²(P)`-orthonormal
`CSQOracle` lower bound strictly generalizes and dominates the Walsh `k`-parity CSQ lower bound. -/
theorem orthonormal_csq_dominatesVia_walsh (d k Q : ℕ) :
    DominatesVia (walshCSQToOrthonormal (d := d) (k := k) (Q := Q))
      (orthonormal_csq_family (Fin d → ZMod 2) (Finset (Fin d)) Q).toClaimSpec
      (walsh_csq_family d k Q).toClaimSpec := by
  refine ⟨?_, ?_⟩
  · rintro w ⟨hunit, hQ⟩
    refine ⟨walshChar_l2Orthonormal _, fun t => memLp_unifCube (w.queries t), hunit, ?_⟩
    simpa [walshCSQToOrthonormal] using hQ
  · rintro w _ ⟨S, hS, hvalid⟩
    exact ⟨S, (Finset.mem_powersetCard.mp hS).2, hvalid⟩

/-- Bundled general `L²(P)` fixed-feature lower-bound instance. -/
structure OrthonormalFixedFeatureInstance (X ι : Type*) [MeasurableSpace X] (M : ℕ) where
  pop : Measure X
  concepts : Finset ι
  family : ι → X → ℝ
  features : Fin M → X → ℝ

/-- `TheoremFamily`: general `L²(P)`-orthonormal fixed-feature MSE lower bound (`1 - M / |ℱ|`). -/
def orthonormal_fixed_feature_family (X ι : Type*) [MeasurableSpace X] (M : ℕ) :
    TheoremFamily (OrthonormalFixedFeatureInstance X ι M) where
  region := {I | I.concepts.Nonempty ∧ L2Orthonormal I.pop I.concepts I.family ∧
    ∀ j : Fin M, MemLp (I.features j) 2 I.pop}
  conclusion := fun I =>
    ∃ s ∈ I.concepts, ∀ w : Fin M → ℝ,
      1 - (M : ℝ) / (I.concepts.card : ℝ) ≤
        ∫ x, ((∑ j : Fin M, w j * I.features j x) - I.family s x) ^ 2 ∂I.pop
  family := .limits
  signature := {
    observable := .approximation
    operator := .valueBound
    quantifier := .minimax
    modality := .lower
  }
  proved := fun _ ⟨hne, hφ, hψ⟩ => L2_fixed_feature_exists_hard hne hφ hψ

end WalshSpecialization

end OpenTheory.Theorems.Limits.CSQAndFixedFeature
