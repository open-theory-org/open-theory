import Foundations.MeasureTheory.BoxProduct
import Objects.Derived
import Assumptions.Joint
import Assumptions.Lattice
import Problems.Taxonomy
import Problems.Guarantees
import Problems.Dominance
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The Learning Coefficient and Free Energy of a Normal-Crossing Model (`Theorems/Landscape/NormalCrossing.lean`)

Layer 5 (`Theorems.Landscape.NormalCrossing`) grounds the exact normal-crossing monomial RLCT,
zeta function, Laplace partition lower bound, and Bayesian free-energy upper bound directly onto
Layer 1–4 abstractions:
- `Foundations.MeasureTheory.lintegral_fin_prod_eq_prod` (Box Tonelli);
- `Objects.Derived.{zetaIntegral, IsRLCT, partitionFn, freeEnergy, IsProperPosterior}`;
- `Assumptions.Joint.{NormalCrossingSingularity, HasFiniteRLCT}`;
- `Problems.{TheoremFamily, Dominates, StrictlyDominates}`.

On the open unit cube `(0, 1)^d` with normal-crossing loss `K(y) = ∏ yᵢ^{2kᵢ}` and prior density
`φ(y) = ∏ yᵢ^{hᵢ}`:
- `monomialLoss_normalCrossingSingularity`: certifies `NormalCrossingSingularity (monomialLoss k) (cube d) k`;
- `isRLCT_monomial` / `hasFiniteRLCT_monomial`: `λ = minᵢ (hᵢ + 1) / (2kᵢ)` over `{i | kᵢ > 0}`;
- `zeta_monomial`: `∫ K^z φ = ∏ᵢ 1 / (2kᵢ z + hᵢ + 1)` right of all poles;
- `isProperPosterior_monomial`, `partition_lower`, `freeEnergy_le`, `derived_freeEnergy_le`:
  proper Gibbs posterior with `-log Z(n) ≤ λ log n + 1 + ∑ᵢ log(hᵢ + 1)` directly on
  `Objects.Derived.freeEnergy`;
- `isRLCT_toy` / `hasFiniteRLCT_toy`: the singular toy model `K(a, b) = a² b^{2k}` has `λ = 1/(2k)`;
- `normalCrossingRLCT_theoremFamily`, `toyModelRLCT_theoremFamily`,
  `normalCrossingFreeEnergy_theoremFamily`, and kernel-proved
  `normalCrossingRLCT_strictlyDominates_toyModel`.
-/

noncomputable section
open MeasureTheory Set Real Filter
open OpenTheory.Foundations.MeasureTheory
open OpenTheory.Objects.Derived
open OpenTheory.Assumptions.Joint OpenTheory.Assumptions.Lattice
open OpenTheory.Problems
open scoped ENNReal

namespace OpenTheory.Theorems.Landscape.NormalCrossing

/-! ### One-variable box integrals -/

theorem lintegral_Ioo_rpow_lt_top_iff (a : ℝ) :
    ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ a) < ⊤ ↔ -1 < a := by
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun x : ℝ => x ^ a := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact rpow_nonneg hx.1.le a
  rw [← hasFiniteIntegral_iff_ofReal hnn, ← intervalIntegral.integrableOn_Ioo_rpow_iff one_pos]
  exact ⟨fun h => ⟨(measurable_id.pow_const a).aestronglyMeasurable, h⟩, fun h => h.2⟩

theorem lintegral_Ioo_rpow_pos (a : ℝ) : 0 < ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ a) := by
  rw [lintegral_pos_iff_support (by fun_prop), Measure.restrict_apply' measurableSet_Ioo]
  have hsub : Ioo (0 : ℝ) 1 ⊆ Function.support (fun x : ℝ => ENNReal.ofReal (x ^ a)) ∩ Ioo 0 1 :=
    fun x hx => ⟨by simp [Function.mem_support, rpow_pos_of_pos hx.1], hx⟩
  exact lt_of_lt_of_le (by simp) (measure_mono hsub)

theorem integral_Ioo_rpow {a : ℝ} (ha : -1 < a) : ∫ x in Ioo (0 : ℝ) 1, x ^ a = 1 / (a + 1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl ha), one_rpow, zero_rpow (by linarith)]
  ring

theorem lintegral_Ioo_pow (t : ℝ) (ht : 0 ≤ t) (h : ℕ) :
    ∫⁻ x in Ioo (0 : ℝ) t, ENNReal.ofReal (x ^ h) = ENNReal.ofReal (t ^ (h + 1) / (h + 1)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht, integral_pow]
    simp
  · exact (continuous_pow h).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact pow_nonneg hx.1.le h

/-! ### The normal-crossing monomial model on the unit cube -/

/-- The open unit cube `(0, 1)^d`. -/
def cube (d : ℕ) : Set (Fin d → ℝ) := univ.pi fun _ => Ioo 0 1

theorem measurableSet_cube (d : ℕ) : MeasurableSet (cube d) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioo

theorem restrict_cube (d : ℕ) :
    (volume : Measure (Fin d → ℝ)).restrict (cube d) =
      Measure.pi fun _ => volume.restrict (Ioo (0 : ℝ) 1) := by
  rw [cube, volume_pi, Measure.restrict_pi_pi]

/-- The loss in normal-crossing form, `K(y) = ∏ yᵢ^{2kᵢ}`. -/
def monomialLoss {d : ℕ} (k : Fin d → ℕ) (y : Fin d → ℝ) : ℝ := ∏ i, y i ^ (2 * k i)

/-- The prior density in normal-crossing form, `φ(y) = ∏ yᵢ^{hᵢ}`. -/
def monomialPrior {d : ℕ} (h : Fin d → ℕ) (y : Fin d → ℝ) : ℝ := ∏ i, y i ^ h i

/-- The monomial prior measure `φ(y) dy` restricted to the open unit cube `(0, 1)^d`. -/
def monomialPriorMeasure {d : ℕ} (h : Fin d → ℕ) : Measure (Fin d → ℝ) :=
  (volume.restrict (cube d)).withDensity (fun y => ENNReal.ofReal (monomialPrior h y))

theorem measurable_monomialLoss {d : ℕ} (k : Fin d → ℕ) : Measurable (monomialLoss k) :=
  Finset.measurable_prod _ fun i _ => (measurable_pi_apply i).pow_const _

theorem measurable_monomialPrior {d : ℕ} (h : Fin d → ℕ) : Measurable (monomialPrior h) :=
  Finset.measurable_prod _ fun i _ => (measurable_pi_apply i).pow_const _

/-- Grounding onto Layer 3: `monomialLoss k` satisfies `Assumptions.Joint.NormalCrossingSingularity`
on `(0, 1)^d` (in fact globally on `Set.univ`). -/
theorem monomialLoss_normalCrossingSingularity {d : ℕ} (k : Fin d → ℕ) :
    NormalCrossingSingularity (monomialLoss k) (cube d) k := by
  intro w _
  exact ⟨1, zero_lt_one, by simp [monomialLoss]⟩

/-- On the cube, `K^z φ = ∏ yᵢ^{hᵢ + 2kᵢz}`. -/
theorem monomialLoss_rpow_mul {d : ℕ} (k h : Fin d → ℕ) (z : ℝ) {y : Fin d → ℝ}
    (hy : y ∈ cube d) :
    monomialLoss k y ^ z * monomialPrior h y = ∏ i, y i ^ ((h i : ℝ) + 2 * k i * z) := by
  have hy0 : ∀ i, 0 < y i := fun i => (hy i (mem_univ i)).1
  rw [monomialLoss, monomialPrior, ← Real.finsetProd_rpow _ _
    (fun i _ => pow_nonneg (hy0 i).le _), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← rpow_natCast, ← rpow_natCast, ← rpow_mul (hy0 i).le, ← rpow_add (hy0 i), add_comm]
  push_cast
  ring_nf

/-- On the cube, the zeta factor equals a product of one-variable powers. -/
theorem zetaFactor_eq_prod {d : ℕ} (k h : Fin d → ℕ) (s : ℝ) {y : Fin d → ℝ}
    (hy : y ∈ cube d) :
    ENNReal.ofReal (monomialLoss k y) ^ (-s) * ENNReal.ofReal (monomialPrior h y) =
      ∏ i, ENNReal.ofReal (y i ^ ((h i : ℝ) - 2 * k i * s)) := by
  have hy0 : ∀ i, 0 < y i := fun i => (hy i (mem_univ i)).1
  have hK : 0 < monomialLoss k y := Finset.prod_pos fun i _ => pow_pos (hy0 i) _
  have hφ : 0 ≤ monomialPrior h y := Finset.prod_nonneg fun i _ => pow_nonneg (hy0 i).le _
  rw [ENNReal.ofReal_rpow_of_pos hK, ← ENNReal.ofReal_mul (rpow_nonneg hK.le _),
    monomialLoss_rpow_mul k h (-s) hy,
    ENNReal.ofReal_prod_of_nonneg fun i _ => rpow_nonneg (hy0 i).le _]
  refine Finset.prod_congr rfl fun i _ => ?_
  ring_nf

/-- The canonical `Objects.Derived.zetaIntegral` of the monomial model factorizes over coordinates. -/
theorem zetaIntegral_monomial {d : ℕ} (k h : Fin d → ℕ) (s : ℝ) :
    zetaIntegral (monomialLoss k) (monomialPrior h) (volume.restrict (cube d)) s =
      ∏ i, ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ ((h i : ℝ) - 2 * k i * s)) := by
  rw [zetaIntegral, setLIntegral_congr_fun (measurableSet_cube d)
    (fun y hy => zetaFactor_eq_prod k h s hy), restrict_cube]
  exact lintegral_fin_prod_eq_prod (fun i x => ENNReal.ofReal (x ^ ((h i : ℝ) - 2 * k i * s)))
    fun i => (measurable_id.pow_const _).ennreal_ofReal

/-- **The RLCT of a normal-crossing model** is `λ = minᵢ (hᵢ + 1) / (2kᵢ)` over coordinates with
`kᵢ > 0`, stated directly via `Objects.Derived.IsRLCT`. -/
theorem isRLCT_monomial {d : ℕ} (k h : Fin d → ℕ) {lam : ℝ}
    (hatt : ∃ i, 0 < k i ∧ lam = (h i + 1) / (2 * k i))
    (hmin : ∀ i, 0 < k i → lam ≤ (h i + 1) / (2 * k i)) :
    IsRLCT (monomialLoss k) (monomialPrior h) (volume.restrict (cube d)) lam := by
  intro s _
  rw [zetaIntegral_monomial]
  set F : Fin d → ℝ≥0∞ := fun i =>
    ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ ((h i : ℝ) - 2 * k i * s))
  have hprod : ∏ i, F i < ⊤ ↔ ∀ i, F i < ⊤ := by
    refine ⟨fun hlt i => lt_top_iff_ne_top.2 fun hi => ?_, fun h => ENNReal.prod_lt_top
      fun i _ => h i⟩
    exact hlt.ne (WithTop.prod_eq_top (Finset.mem_univ i) hi
      fun j _ => (lintegral_Ioo_rpow_pos _).ne')
  rw [hprod]
  simp only [F, lintegral_Ioo_rpow_lt_top_iff]
  constructor
  · intro hall
    obtain ⟨i, hk, rfl⟩ := hatt
    have hk' : (0 : ℝ) < 2 * k i := by positivity
    rw [lt_div_iff₀ hk']
    linarith [hall i]
  · intro hs i
    rcases Nat.eq_zero_or_pos (k i) with hk | hk
    · simp only [hk, CharP.cast_eq_zero, mul_zero, zero_mul, sub_zero]
      linarith [(Nat.cast_nonneg (h i) : (0 : ℝ) ≤ h i)]
    · have hk' : (0 : ℝ) < 2 * k i := by positivity
      have := (lt_div_iff₀ hk').1 (hs.trans_le (hmin i hk))
      linarith

/-- Layer 3 `Assumptions.Joint.HasFiniteRLCT` certificate for a normal-crossing monomial model. -/
theorem hasFiniteRLCT_monomial {d : ℕ} (k h : Fin d → ℕ) {lam : ℝ}
    (hatt : ∃ i, 0 < k i ∧ lam = (h i + 1) / (2 * k i))
    (hmin : ∀ i, 0 < k i → lam ≤ (h i + 1) / (2 * k i)) :
    HasFiniteRLCT (monomialLoss k) (monomialPrior h) (volume.restrict (cube d)) lam := by
  refine ⟨?_, isRLCT_monomial k h hatt hmin⟩
  obtain ⟨i, hk, rfl⟩ := hatt
  have hk' : (0 : ℝ) < 2 * k i := by positivity
  positivity

/-- **The zeta function of a normal-crossing model**: for real `z` right of every pole,
`∫ K^z φ = ∏ᵢ 1 / (2kᵢ z + hᵢ + 1)`. -/
theorem zeta_monomial {d : ℕ} (k h : Fin d → ℕ) {z : ℝ}
    (hz : ∀ i, -1 < (h i : ℝ) + 2 * k i * z) :
    ∫ y in cube d, monomialLoss k y ^ z * monomialPrior h y =
      ∏ i, 1 / (2 * k i * z + h i + 1) := by
  rw [setIntegral_congr_fun (measurableSet_cube d) fun y hy => monomialLoss_rpow_mul k h z hy,
    restrict_cube, integral_fintype_prod_eq_prod (𝕜 := ℝ)
      (fun i x => x ^ ((h i : ℝ) + 2 * k i * z))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [integral_Ioo_rpow (hz i)]
  ring_nf

/-! ### Proper Gibbs posterior, partition function, and `Objects.Derived.freeEnergy` -/

/-- Exact bridge between `Objects.Derived.partitionFn` under `monomialPriorMeasure h` and the
Lebesgue integral over `(0, 1)^d`. -/
theorem partitionFn_monomial_eq {d : ℕ} (k h : Fin d → ℕ) (n : ℝ) :
    partitionFn (monomialLoss k) (monomialPriorMeasure h) n =
      ∫⁻ y in cube d, ENNReal.ofReal (exp (-(n * monomialLoss k y)) * monomialPrior h y) := by
  unfold partitionFn monomialPriorMeasure
  rw [lintegral_withDensity_eq_lintegral_mul₀
    (measurable_monomialPrior h).ennreal_ofReal.aemeasurable
    (((measurable_monomialLoss k).const_mul (-n)).exp.ennreal_ofReal.aemeasurable)]
  refine setLIntegral_congr_fun (measurableSet_cube d) fun y hy => ?_
  have hy0 : ∀ i, 0 < y i := fun i => (hy i (mem_univ i)).1
  have hφ0 : 0 ≤ monomialPrior h y := Finset.prod_nonneg fun i _ => pow_nonneg (hy0 i).le _
  simp only [Pi.mul_apply]
  rw [mul_comm, ← ENNReal.ofReal_mul (exp_pos _).le, neg_mul]

/-- The monomial prior measure has positive finite total mass `∏ᵢ 1 / (hᵢ + 1)`. -/
theorem monomialPriorMeasure_univ {d : ℕ} (h : Fin d → ℕ) :
    monomialPriorMeasure h Set.univ = ENNReal.ofReal (∏ i, 1 / ((h i : ℝ) + 1)) := by
  unfold monomialPriorMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hcongr : EqOn (fun y => ENNReal.ofReal (monomialPrior h y))
      (fun y => ∏ i, ENNReal.ofReal (y i ^ h i)) (cube d) := fun y hy =>
    ENNReal.ofReal_prod_of_nonneg fun i _ => pow_nonneg (hy i (mem_univ i)).1.le _
  rw [setLIntegral_congr_fun (measurableSet_cube d) hcongr, restrict_cube,
    lintegral_fin_prod_eq_prod (fun i x => ENNReal.ofReal (x ^ h i))
      fun i => (measurable_id.pow_const _).ennreal_ofReal]
  have h1 : ∀ i : Fin d,
      ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ h i) = ENNReal.ofReal (1 / ((h i : ℝ) + 1)) := by
    intro i
    simpa [one_pow] using lintegral_Ioo_pow 1 zero_le_one (h i)
  simp_rw [h1]
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => by positivity]

/-- `monomialPriorMeasure h` is nonzero and yields a genuine `Objects.Derived.IsProperPosterior`
for every inverse temperature `n ≥ 0`. -/
theorem isProperPosterior_monomial {d : ℕ} (k h : Fin d → ℕ) {n : ℝ} (hn : 0 ≤ n) :
    IsProperPosterior (monomialLoss k) (monomialPriorMeasure h) n := by
  have hmass_pos : 0 < ∏ i : Fin d, 1 / ((h i : ℝ) + 1) :=
    Finset.prod_pos fun i _ => by positivity
  have hne : NeZero (monomialPriorMeasure h) := by
    refine ⟨fun hzero => ?_⟩
    have hu := monomialPriorMeasure_univ h
    rw [hzero, Measure.coe_zero, Pi.zero_apply] at hu
    exact (ENNReal.ofReal_pos.mpr hmass_pos).ne' hu.symm
  have hfin : IsFiniteMeasure (monomialPriorMeasure h) := by
    constructor
    rw [monomialPriorMeasure_univ]
    exact ENNReal.ofReal_lt_top
  refine ⟨hne, ?_⟩
  refine Integrable.of_bound
    (((measurable_monomialLoss k).const_mul (-n)).exp).aestronglyMeasurable 1
    (Eventually.of_forall fun y => ?_)
  have hK0 : 0 ≤ monomialLoss k y := by
    refine Finset.prod_nonneg fun i _ => ?_
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg (y i)) (k i)
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  exact exp_le_one_iff.mpr (by nlinarith)

/-- **Laplace lower bound.** If coordinate `i₀` has `k_{i₀} > 0`, then for `n ≥ 1` the canonical
`Objects.Derived.partitionFn` satisfies
`Z(n) ≥ e⁻¹ (∏ᵢ 1/(hᵢ+1)) n^{-(h_{i₀}+1)/(2k_{i₀})}`. -/
theorem partition_lower {d : ℕ} (k h : Fin d → ℕ) {i₀ : Fin d} (hk : 0 < k i₀) {n : ℝ}
    (hn : 1 ≤ n) :
    ENNReal.ofReal (exp (-1) * (∏ i, 1 / ((h i : ℝ) + 1)) *
        n ^ (-(((h i₀ : ℝ) + 1) / (2 * k i₀)))) ≤
      partitionFn (monomialLoss k) (monomialPriorMeasure h) n := by
  rw [partitionFn_monomial_eq]
  have hn0 : 0 < n := by linarith
  have hk0 : (k i₀ : ℝ) ≠ 0 := by positivity
  set t : ℝ := n ^ (-(1 / (2 * (k i₀ : ℝ)))) with ht_def
  have ht0 : 0 < t := rpow_pos_of_pos hn0 _
  have ht1 : t ≤ 1 := rpow_le_one_of_one_le_of_nonpos hn (by simp only [neg_nonpos]; positivity)
  have htk : t ^ (2 * k i₀) = n⁻¹ := by
    rw [ht_def, ← rpow_natCast, ← rpow_mul hn0.le,
      show -(1 / (2 * (k i₀ : ℝ))) * ((2 * k i₀ : ℕ) : ℝ) = -1 by push_cast; field_simp,
      rpow_neg_one]
  set b : Fin d → ℝ := Function.update (fun _ => (1 : ℝ)) i₀ t with hb_def
  have hb0 : ∀ i, 0 ≤ b i := fun i => by
    simp only [b, Function.update_apply]; split_ifs <;> positivity
  have hb1 : ∀ i, b i ≤ 1 := fun i => by
    simp only [b, Function.update_apply]; split_ifs <;> linarith
  obtain ⟨B, hB⟩ : ∃ B : Set (Fin d → ℝ), B = univ.pi fun i => Ioo 0 (b i) := ⟨_, rfl⟩
  have hBmem : ∀ y ∈ B, ∀ i, y i ∈ Ioo 0 (b i) := fun y hy i => by
    rw [hB] at hy; exact hy i (mem_univ i)
  have hBsub : B ⊆ cube d := fun y hy i _ =>
    ⟨(hBmem y hy i).1, (hBmem y hy i).2.trans_le (hb1 i)⟩
  have hbound : ∀ y ∈ B, ENNReal.ofReal (exp (-1)) * ENNReal.ofReal (monomialPrior h y) ≤
      ENNReal.ofReal (exp (-(n * monomialLoss k y)) * monomialPrior h y) := by
    intro y hy
    have hy0 : ∀ i, 0 < y i := fun i => (hBmem y hy i).1
    have hy1 : ∀ i, y i < 1 := fun i => (hBmem y hy i).2.trans_le (hb1 i)
    rw [← ENNReal.ofReal_mul (exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_
      (Finset.prod_nonneg fun i _ => pow_nonneg (hy0 i).le _))
    refine exp_le_exp.2 (neg_le_neg ?_)
    have hle : monomialLoss k y ≤ y i₀ ^ (2 * k i₀) := by
      rw [monomialLoss, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
      refine mul_le_of_le_one_right (pow_nonneg (hy0 i₀).le _) ?_
      exact Finset.prod_le_one₀ (fun i _ => pow_nonneg (hy0 i).le _)
        fun i _ => pow_le_one₀ (hy0 i).le (hy1 i).le
    have hyt : y i₀ < t := by simpa [b] using (hBmem y hy i₀).2
    have : y i₀ ^ (2 * k i₀) ≤ n⁻¹ := htk ▸ pow_le_pow_left₀ (hy0 i₀).le hyt.le _
    calc n * monomialLoss k y ≤ n * n⁻¹ := mul_le_mul_of_nonneg_left (hle.trans this) hn0.le
      _ = 1 := mul_inv_cancel₀ hn0.ne'
  have hbox : ∫⁻ y in B, ENNReal.ofReal (monomialPrior h y) =
      ∏ i, ENNReal.ofReal (b i ^ (h i + 1) / (h i + 1)) := by
    have hcongr : EqOn (fun y => ENNReal.ofReal (monomialPrior h y))
        (fun y => ∏ i, ENNReal.ofReal (y i ^ h i)) B := fun y hy =>
      ENNReal.ofReal_prod_of_nonneg fun i _ => pow_nonneg (hBmem y hy i).1.le _
    rw [setLIntegral_congr_fun (hB ▸ MeasurableSet.univ_pi fun _ => measurableSet_Ioo) hcongr,
      hB, volume_pi, Measure.restrict_pi_pi,
      lintegral_fin_prod_eq_prod (fun i x => ENNReal.ofReal (x ^ h i))
        fun i => (measurable_id.pow_const _).ennreal_ofReal]
    exact Finset.prod_congr rfl fun i _ => lintegral_Ioo_pow (b i) (hb0 i) (h i)
  have hprod : ∏ i, b i ^ (h i + 1) / ((h i : ℝ) + 1) =
      (∏ i, 1 / ((h i : ℝ) + 1)) * n ^ (-(((h i₀ : ℝ) + 1) / (2 * k i₀))) := by
    have : ∀ i, b i ^ (h i + 1) / ((h i : ℝ) + 1) =
        1 / ((h i : ℝ) + 1) * (if i₀ = i then t ^ (h i₀ + 1) else 1) := by
      intro i
      by_cases hi : i₀ = i
      · subst hi; simp [b]; ring
      · simp [b, hi, Ne.symm hi]
    rw [Finset.prod_congr rfl fun i _ => this i, Finset.prod_mul_distrib, Finset.prod_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
    congr 1
    rw [ht_def, ← rpow_natCast, ← rpow_mul hn0.le]
    push_cast
    congr 1
    field_simp
  calc ENNReal.ofReal (exp (-1) * (∏ i, 1 / ((h i : ℝ) + 1)) *
          n ^ (-(((h i₀ : ℝ) + 1) / (2 * k i₀))))
        = ENNReal.ofReal (exp (-1)) * ∫⁻ y in B, ENNReal.ofReal (monomialPrior h y) := by
          rw [hbox, ← ENNReal.ofReal_prod_of_nonneg
              fun i _ => div_nonneg (pow_nonneg (hb0 i) _) (by positivity),
            hprod, ← ENNReal.ofReal_mul (exp_pos _).le, mul_assoc]
      _ = ∫⁻ y in B, ENNReal.ofReal (exp (-1)) * ENNReal.ofReal (monomialPrior h y) :=
          (lintegral_const_mul _ (measurable_monomialPrior h).ennreal_ofReal).symm
      _ ≤ ∫⁻ y in B, ENNReal.ofReal (exp (-(n * monomialLoss k y)) * monomialPrior h y) :=
          setLIntegral_mono (((measurable_const.mul (measurable_monomialLoss k)).neg.exp.mul
            (measurable_monomialPrior h)).ennreal_ofReal) hbound
      _ ≤ _ := lintegral_mono_set hBsub

/-- The real-valued partition function `Z(n) = ∫_{(0,1)^d} e^{-nK} φ` of the monomial model. -/
def partition {d : ℕ} (k h : Fin d → ℕ) (n : ℝ) : ℝ :=
  ∫ y in cube d, exp (-(n * monomialLoss k y)) * monomialPrior h y

theorem partitionFn_monomial_toReal_eq {d : ℕ} (k h : Fin d → ℕ) (n : ℝ) :
    (partitionFn (monomialLoss k) (monomialPriorMeasure h) n).toReal = partition k h n := by
  rw [partitionFn_monomial_eq, partition]
  have hmeas : Measurable fun y => exp (-(n * monomialLoss k y)) * monomialPrior h y :=
    (measurable_const.mul (measurable_monomialLoss k)).neg.exp.mul (measurable_monomialPrior h)
  have hnn : 0 ≤ᵐ[volume.restrict (cube d)]
      fun y => exp (-(n * monomialLoss k y)) * monomialPrior h y := by
    filter_upwards [ae_restrict_mem (measurableSet_cube d)] with y hy
    exact mul_nonneg (exp_pos _).le
      (Finset.prod_nonneg fun i _ => pow_nonneg (hy i (mem_univ i)).1.le _)
  exact (integral_eq_lintegral_of_nonneg_ae hnn hmeas.aestronglyMeasurable).symm

/-- **Free energy upper bound (real form)** for a normal-crossing model:
`-log Z(n) ≤ ((h_{i₀} + 1) / (2 k_{i₀})) log n + 1 + ∑ᵢ log(hᵢ + 1)`. -/
theorem freeEnergy_le {d : ℕ} (k h : Fin d → ℕ) {i₀ : Fin d} (hk : 0 < k i₀) {n : ℝ}
    (hn : 1 ≤ n) :
    -log (partition k h n) ≤
      ((h i₀ : ℝ) + 1) / (2 * k i₀) * log n + 1 + ∑ i, log ((h i : ℝ) + 1) := by
  have hn0 : 0 < n := by linarith
  set c : ℝ := exp (-1) * (∏ i, 1 / ((h i : ℝ) + 1)) * n ^ (-(((h i₀ : ℝ) + 1) / (2 * k i₀)))
  have hc : 0 < c := by
    have : 0 < ∏ i, 1 / ((h i : ℝ) + 1) := Finset.prod_pos fun i _ => by positivity
    positivity
  have hfin : partitionFn (monomialLoss k) (monomialPriorMeasure h) n ≠ ⊤ :=
    (partitionFn_lt_top_of_isProperPosterior (isProperPosterior_monomial k h hn0.le)).ne
  have hZ : c ≤ partition k h n := by
    rw [← partitionFn_monomial_toReal_eq]
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 (partition_lower k h hk hn)
  have hlog : log c ≤ log (partition k h n) := log_le_log hc hZ
  have hcl : log c = -1 - ∑ i, log ((h i : ℝ) + 1) -
      ((h i₀ : ℝ) + 1) / (2 * k i₀) * log n := by
    have hpos : ∀ i ∈ Finset.univ, (1 / ((h i : ℝ) + 1)) ≠ 0 := fun i _ => by positivity
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity)
        (Finset.prod_pos fun i _ => by positivity).ne', log_exp, log_prod hpos,
      log_rpow hn0]
    simp only [one_div, log_inv, Finset.sum_neg_distrib]
    ring
  linarith

/-- **Canonical `Objects.Derived.freeEnergy` upper bound** for a normal-crossing model in `EReal`. -/
theorem derived_freeEnergy_le {d : ℕ} (k h : Fin d → ℕ) {i₀ : Fin d} (hk : 0 < k i₀) {n : ℝ}
    (hn : 1 ≤ n) :
    freeEnergy (monomialLoss k) (monomialPriorMeasure h) n ≤
      ((((h i₀ : ℝ) + 1) / (2 * k i₀) * log n + 1 + ∑ i, log ((h i : ℝ) + 1) : ℝ) : EReal) := by
  have hprop := isProperPosterior_monomial k h (by linarith : (0 : ℝ) ≤ n)
  rw [freeEnergy_eq_neg_log_of_isProperPosterior hprop, partitionFn_monomial_toReal_eq]
  exact EReal.coe_le_coe_iff.mpr (freeEnergy_le k h hk hn)

/-! ### The singular toy model `y = a bᵏ x` -/

/-- **RLCT of the toy model**: `K(a, b) = a² b^{2k}` with uniform prior on `(0, 1)²` has
`λ = 1 / (2k)` for `k ≥ 1`. -/
theorem isRLCT_toy {k : ℕ} (hk : 1 ≤ k) :
    IsRLCT (monomialLoss ![1, k]) (monomialPrior ![0, 0]) (volume.restrict (cube 2))
      (1 / (2 * k)) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine isRLCT_monomial _ _ ⟨1, by simp; omega, by simp⟩ ?_
  intro i _
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, CharP.cast_eq_zero, zero_add,
      Nat.cast_one, mul_one]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  · simp

/-- `Assumptions.Joint.HasFiniteRLCT` form of the singular toy model `K(a, b) = a² b^{2k}`. -/
theorem hasFiniteRLCT_toy {k : ℕ} (hk : 1 ≤ k) :
    HasFiniteRLCT (monomialLoss ![1, k]) (monomialPrior ![0, 0]) (volume.restrict (cube 2))
      (1 / (2 * k)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  exact ⟨by positivity, isRLCT_toy hk⟩

/-! ### First-Class `Problems.TheoremFamily` Exports & Kernel-Checked Dominance -/

/-- Exact landscape signature for RLCT evaluation theorems. -/
def rlctExactSignature : GuaranteeSignature where
  observable := .landscapeGeometry
  operator := .valueBound
  quantifier := .deterministic
  modality := .exact

/-- Upper-bound landscape signature for Bayesian free-energy bounds. -/
def freeEnergyUpperSignature : GuaranteeSignature where
  observable := .landscapeGeometry
  operator := .valueBound
  quantifier := .deterministic
  modality := .upper

/-- `TheoremFamily` for exact normal-crossing RLCT evaluation on `(0, 1)^d`. -/
def normalCrossingRLCT_theoremFamily (d : ℕ) :
    TheoremFamily ((Fin d → ℕ) × (Fin d → ℕ) × ℝ) where
  region := {p | (∃ i, 0 < p.1 i ∧ p.2.2 = ((p.2.1 i : ℝ) + 1) / (2 * p.1 i)) ∧
    ∀ i, 0 < p.1 i → p.2.2 ≤ ((p.2.1 i : ℝ) + 1) / (2 * p.1 i)}
  conclusion := fun p =>
    HasFiniteRLCT (monomialLoss p.1) (monomialPrior p.2.1) (volume.restrict (cube d)) p.2.2 ∧
      NormalCrossingSingularity (monomialLoss p.1) (cube d) p.1
  family := .landscape
  signature := rlctExactSignature
  proved := fun p hp =>
    ⟨hasFiniteRLCT_monomial p.1 p.2.1 hp.1 hp.2, monomialLoss_normalCrossingSingularity p.1⟩

/-- `TheoremFamily` for the 2D singular toy model `K(a, b) = a² b^{2k}` (`k ≥ 1`). -/
def toyModelRLCT_theoremFamily :
    TheoremFamily ((Fin 2 → ℕ) × (Fin 2 → ℕ) × ℝ) where
  region := {p | ∃ m : ℕ, 1 ≤ m ∧ p.1 = ![1, m] ∧ p.2.1 = ![0, 0] ∧ p.2.2 = 1 / (2 * (m : ℝ))}
  conclusion := fun p =>
    HasFiniteRLCT (monomialLoss p.1) (monomialPrior p.2.1) (volume.restrict (cube 2)) p.2.2 ∧
      NormalCrossingSingularity (monomialLoss p.1) (cube 2) p.1
  family := .landscape
  signature := rlctExactSignature
  proved := fun p hp => by
    obtain ⟨m, hm, hk, hh, hlam⟩ := hp
    rw [hk, hh, hlam]
    exact ⟨hasFiniteRLCT_toy hm, monomialLoss_normalCrossingSingularity ![1, m]⟩

/-- **Kernel-checked Dominance**: general normal-crossing RLCT strictly dominates the 2D toy model
`K(a, b) = a² b^{2k}` on the shared `(Fin 2 → ℕ) × (Fin 2 → ℕ) × ℝ` carrier. -/
theorem normalCrossingRLCT_dominates_toyModel :
    Dominates (normalCrossingRLCT_theoremFamily 2).toClaimSpec
      toyModelRLCT_theoremFamily.toClaimSpec := by
  refine ⟨?_, fun _ _ h => h⟩
  rintro ⟨k, h, lam⟩ ⟨m, hm, rfl, rfl, rfl⟩
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨⟨1, by simp; omega, by simp⟩, fun i _ => ?_⟩
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, CharP.cast_eq_zero, zero_add,
      Nat.cast_one, mul_one]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  · simp

/-- **Kernel-checked Strict Dominance**: general normal-crossing RLCT strictly dominates the 2D toy
model (witnessed by nontrivial prior exponents `h = ![1, 1]`). -/
theorem normalCrossingRLCT_strictlyDominates_toyModel :
    StrictlyDominates (normalCrossingRLCT_theoremFamily 2).toClaimSpec
      toyModelRLCT_theoremFamily.toClaimSpec := by
  refine ⟨normalCrossingRLCT_dominates_toyModel, fun hrev => ?_⟩
  let p : (Fin 2 → ℕ) × (Fin 2 → ℕ) × ℝ := (![1, 1], ![1, 1], 1)
  have hp : p ∈ (normalCrossingRLCT_theoremFamily 2).region := by
    refine ⟨⟨0, by simp [p], by norm_num [p]⟩, fun i _ => ?_⟩
    fin_cases i <;> norm_num [p]
  obtain ⟨m, -, -, hh, -⟩ := hrev.1 hp
  have h0 := congrFun hh 0
  simp [p] at h0

/-- `TheoremFamily` for the Laplace free-energy upper bound on `Objects.Derived.freeEnergy`. -/
def normalCrossingFreeEnergy_theoremFamily (d : ℕ) :
    TheoremFamily ((Fin d → ℕ) × (Fin d → ℕ) × Fin d × ℝ) where
  region := {p | 0 < p.1 p.2.2.1 ∧ 1 ≤ p.2.2.2}
  conclusion := fun p =>
    freeEnergy (monomialLoss p.1) (monomialPriorMeasure p.2.1) p.2.2.2 ≤
      ((((p.2.1 p.2.2.1 : ℝ) + 1) / (2 * p.1 p.2.2.1) * log p.2.2.2 + 1 +
        ∑ i, log ((p.2.1 i : ℝ) + 1) : ℝ) : EReal)
  family := .landscape
  signature := freeEnergyUpperSignature
  proved := fun p hp => derived_freeEnergy_le p.1 p.2.1 hp.1 hp.2

end OpenTheory.Theorems.Landscape.NormalCrossing
