import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.UniformOn

/-!
# Boolean Hypercube Walsh–Fourier Analysis

Pure Layer 1 (`Foundations.Analysis.BooleanFourier`) harmonic analysis on the `d`-dimensional
Boolean hypercube `{±1}^d`, shared across sparse-parity feature learning, depth-separation
hierarchical barriers, and CSQ / fixed-feature lower bounds:

* **Hypercube Walsh characters (`Fin d → ZMod 2`)**: `bitToSign`, `embedBool`, `walshChar`,
  `unifCube`, `cubeExpect`, `cubeMSE`, `flipBit`, exact character multiplication
  (`walshChar_mul`), exact sums (`sum_walshChar_eq`), and exact orthonormality
  (`walshChar_orthonormal`, `integral_walshChar_mul`).
* **Low-degree polynomial & additive orthogonality**: `oddSupport`, `monomial_eval_eq_walshChar`,
  `walshChar_orth_mvPolynomial_lt`, `mvPolynomial_lt_parity_mse_lower_bound`,
  `degree_lt_kernel_parity_mse_lower_bound`, `additive_model_orth_walsh_ge_two`,
  `additive_model_parity_mse_lower_bound`.
* **`L²({±1}^d)` geometry, Bessel's inequality & degree projections**: `toL2`, `inner_toL2`,
  `bessel_orthonormal_finset` (for arbitrary orthonormal families), `bessel_walsh_subsets`,
  `subspace_dist_sq_lower_bound`, `walshDegProj`, `walshDegProj_orth_residual`,
  `walshDegProj_orth_lower_walsh`.
* **`Bool`-indexed hypercube bridge (`Fin N → Bool`)**: `pm1`, `boolEquivZMod2`, `boolCubeEquiv`,
  `walshCharBool`, `hypercubeMean`, `unifBoolCube`, transferring multiplication, zero-sum,
  orthonormality, and integral identities cleanly to `Fin N → Bool`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Classical ENNReal

namespace OpenTheory.Foundations.Analysis.BooleanFourier

/-! ## Section 1: Boolean Hypercube (`Fin d → ZMod 2`) & Walsh Characters -/

section ZModHypercube

variable {d : ℕ}

/-- Map a single bit `ZMod 2` to `{+1, -1} ⊂ ℝ`: `0 ↦ 1`, `1 ↦ -1`. -/
def bitToSign (b : ZMod 2) : ℝ :=
  if b = 0 then 1 else -1

/-- Embed a Boolean vector `Fin d → ZMod 2` into `{±1}^d ⊂ (Fin d → ℝ)`. -/
def embedBool (x : Fin d → ZMod 2) : Fin d → ℝ :=
  fun j => bitToSign (x j)

/-- The Walsh–Fourier parity character `χ_S(x) = ∏_{i ∈ S} embedBool x i` on `{±1}^d`. -/
def walshChar (S : Finset (Fin d)) (x : Fin d → ZMod 2) : ℝ :=
  ∏ i ∈ S, embedBool x i

/-- Uniform probability measure on the `d`-dimensional Boolean hypercube (`2^d` points). -/
def unifCube (d : ℕ) : Measure (Fin d → ZMod 2) :=
  ProbabilityTheory.uniformOn (Set.univ : Set (Fin d → ZMod 2))

/-- Exact combinatorial expectation over the uniform Boolean hypercube `{±1}^d`. -/
def cubeExpect (f : (Fin d → ZMod 2) → ℝ) : ℝ :=
  ((2 ^ d : ℕ) : ℝ)⁻¹ * ∑ x : Fin d → ZMod 2, f x

/-- Population mean-squared error on the uniform Boolean hypercube. -/
def cubeMSE (f g : (Fin d → ZMod 2) → ℝ) : ℝ :=
  cubeExpect (fun x => (f x - g x) ^ 2)

theorem zmod2_eq_zero_or_one (b : ZMod 2) : b = 0 ∨ b = 1 := by
  fin_cases b
  · left; rfl
  · right; rfl

theorem bitToSign_zero : bitToSign 0 = 1 := by
  simp [bitToSign]

theorem bitToSign_one : bitToSign 1 = -1 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp [bitToSign, h10]

theorem bitToSign_sq (b : ZMod 2) : bitToSign b ^ 2 = 1 := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl
  · rw [bitToSign_zero]; norm_num
  · rw [bitToSign_one]; norm_num

theorem abs_bitToSign (b : ZMod 2) : |bitToSign b| = 1 := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl
  · rw [bitToSign_zero]; norm_num
  · rw [bitToSign_one]; norm_num

theorem bitToSign_add (a b : ZMod 2) : bitToSign (a + b) = bitToSign a * bitToSign b := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl
  · simp [bitToSign_zero]
  · simp [bitToSign_zero, bitToSign_one]
  · simp [bitToSign_zero, bitToSign_one]
  · rw [h11, bitToSign_zero, bitToSign_one]; norm_num

theorem bitToSign_add_one (b : ZMod 2) : bitToSign (b + 1) = -bitToSign b := by
  rw [bitToSign_add, bitToSign_one]
  ring

theorem bitToSign_pow_eq (b : ZMod 2) (e : ℕ) :
    bitToSign b ^ e = if Odd e then bitToSign b else 1 := by
  rcases Nat.even_or_odd e with hev | hodd
  · obtain ⟨q, rfl⟩ := hev
    have hno : ¬Odd (q + q) := Nat.not_odd_iff_even.mpr ⟨q, rfl⟩
    rw [ite_eq_right (fun h => hno h), ← two_mul, pow_mul, bitToSign_sq, one_pow]
  · obtain ⟨q, rfl⟩ := hodd
    have ho : Odd (2 * q + 1) := ⟨q, rfl⟩
    rw [ite_eq_left ho, pow_succ, pow_mul, bitToSign_sq, one_pow, one_mul]

theorem embedBool_sq (x : Fin d → ZMod 2) (j : Fin d) : embedBool x j ^ 2 = 1 :=
  bitToSign_sq (x j)

theorem abs_embedBool (x : Fin d → ZMod 2) (j : Fin d) : |embedBool x j| = 1 :=
  abs_bitToSign (x j)

/-- Exact additive-to-multiplicative character identity:
`walshChar S x = bitToSign (∑ i ∈ S, x i)`. -/
theorem walshChar_eq_bitToSign_sum (S : Finset (Fin d)) (x : Fin d → ZMod 2) :
    walshChar S x = bitToSign (∑ i ∈ S, x i) := by
  unfold walshChar
  induction S using Finset.induction_on with
  | empty => simp [bitToSign_zero]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, bitToSign_add, ← ih]
    rfl

theorem walshChar_empty (x : Fin d → ZMod 2) : walshChar (∅ : Finset (Fin d)) x = 1 := by
  simp [walshChar]

theorem walshChar_singleton (j : Fin d) (x : Fin d → ZMod 2) :
    walshChar ({j} : Finset (Fin d)) x = embedBool x j := by
  simp [walshChar]

theorem walshChar_sq (S : Finset (Fin d)) (x : Fin d → ZMod 2) : walshChar S x ^ 2 = 1 := by
  rw [walshChar_eq_bitToSign_sum]
  exact bitToSign_sq _

theorem abs_walshChar (S : Finset (Fin d)) (x : Fin d → ZMod 2) : |walshChar S x| = 1 := by
  rw [walshChar_eq_bitToSign_sum]
  exact abs_bitToSign _

theorem walshChar_mul (S T : Finset (Fin d)) (x : Fin d → ZMod 2) :
    walshChar S x * walshChar T x = walshChar (symmDiff S T) x := by
  have h1 : walshChar S x = walshChar (S \ T) x * walshChar (S ∩ T) x := by
    unfold walshChar
    conv_lhs => rw [← Finset.sdiff_union_inter S T]
    exact Finset.prod_union (Finset.disjoint_sdiff_inter S T)
  have h2 : walshChar T x = walshChar (T \ S) x * walshChar (S ∩ T) x := by
    unfold walshChar
    conv_lhs => rw [← Finset.sdiff_union_inter T S]
    rw [Finset.prod_union (Finset.disjoint_sdiff_inter T S), Finset.inter_comm]
  have hsd : symmDiff S T = (S \ T) ∪ (T \ S) := Finset.symmDiff_def S T
  have hdisj : Disjoint (S \ T) (T \ S) := disjoint_sdiff_sdiff
  rw [h1, h2]
  calc
    (walshChar (S \ T) x * walshChar (S ∩ T) x) * (walshChar (T \ S) x * walshChar (S ∩ T) x)
        = (walshChar (S \ T) x * walshChar (T \ S) x) * (walshChar (S ∩ T) x ^ 2) := by ring
    _ = walshChar (S \ T) x * walshChar (T \ S) x := by rw [walshChar_sq, mul_one]
    _ = walshChar ((S \ T) ∪ (T \ S)) x := by
          unfold walshChar
          exact (Finset.prod_union hdisj).symm
    _ = walshChar (symmDiff S T) x := by rw [hsd]

instance instIsProbabilityMeasureUnifCube (d : ℕ) : IsProbabilityMeasure (unifCube d) := by
  unfold unifCube
  exact ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

theorem card_boolCube (d : ℕ) : Fintype.card (Fin d → ZMod 2) = 2 ^ d := by
  simp [ZMod.card]

theorem unifCube_singleton (x : Fin d → ZMod 2) :
    unifCube d {x} = ((2 ^ d : ℕ) : ENNReal)⁻¹ := by
  unfold unifCube ProbabilityTheory.uniformOn
  rw [ProbabilityTheory.cond_apply Set.finite_univ.measurableSet, Set.univ_inter,
    Measure.count_singleton' (measurableSet_singleton x), Measure.count_univ,
    ENat.card_eq_coe_fintype_card, card_boolCube, ENat.toENNReal_coe, mul_one]

theorem integral_unifCube_eq_cubeExpect (f : (Fin d → ZMod 2) → ℝ) :
    ∫ x, f x ∂(unifCube d) = cubeExpect f := by
  rw [MeasureTheory.integral_fintype (Integrable.of_finite)]
  unfold cubeExpect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [MeasureTheory.measureReal_def, unifCube_singleton, smul_eq_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]

theorem cubeExpect_const (c : ℝ) : cubeExpect (fun _ : Fin d → ZMod 2 => c) = c := by
  unfold cubeExpect
  rw [Finset.sum_const, Finset.card_univ, card_boolCube, nsmul_eq_mul]
  have hpos : ((2 ^ d : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hpos]

theorem cubeExpect_add (f g : (Fin d → ZMod 2) → ℝ) :
    cubeExpect (fun x => f x + g x) = cubeExpect f + cubeExpect g := by
  unfold cubeExpect
  rw [Finset.sum_add_distrib, mul_add]

theorem cubeExpect_sub (f g : (Fin d → ZMod 2) → ℝ) :
    cubeExpect (fun x => f x - g x) = cubeExpect f - cubeExpect g := by
  unfold cubeExpect
  rw [Finset.sum_sub_distrib, mul_sub]

theorem cubeExpect_mul_const (c : ℝ) (f : (Fin d → ZMod 2) → ℝ) :
    cubeExpect (fun x => c * f x) = c * cubeExpect f := by
  unfold cubeExpect
  rw [← Finset.mul_sum]
  ring

theorem cubeExpect_nonneg {f : (Fin d → ZMod 2) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ cubeExpect f := by
  unfold cubeExpect
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => hf x)

theorem cubeExpect_mono {f g : (Fin d → ZMod 2) → ℝ} (h : ∀ x, f x ≤ g x) :
    cubeExpect f ≤ cubeExpect g := by
  unfold cubeExpect
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => h x) (by positivity)

theorem cubeExpect_sum {ι : Type*} (s : Finset ι) (f : ι → (Fin d → ZMod 2) → ℝ) :
    cubeExpect (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, cubeExpect (f i) := by
  unfold cubeExpect
  rw [Finset.sum_comm, Finset.mul_sum]

theorem cubeMSE_nonneg (f g : (Fin d → ZMod 2) → ℝ) : 0 ≤ cubeMSE f g :=
  cubeExpect_nonneg fun _ => sq_nonneg _

/-- Flip coordinate `j` of a Boolean vector `x : Fin d → ZMod 2`. -/
def flipBit (j : Fin d) : Equiv.Perm (Fin d → ZMod 2) where
  toFun x := Function.update x j (x j + 1)
  invFun x := Function.update x j (x j + 1)
  left_inv x := by
    funext i
    by_cases hi : i = j
    · subst hi
      simp only [Function.update_self]
      have h2 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [add_assoc, h2, add_zero]
    · simp [Function.update_of_ne hi]
  right_inv x := by
    funext i
    by_cases hi : i = j
    · subst hi
      simp only [Function.update_self]
      have h2 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [add_assoc, h2, add_zero]
    · simp [Function.update_of_ne hi]

theorem walshChar_flipBit_of_mem {S : Finset (Fin d)} {j : Fin d} (hj : j ∈ S)
    (x : Fin d → ZMod 2) :
    walshChar S (flipBit j x) = -walshChar S x := by
  unfold walshChar
  rw [← Finset.mul_prod_erase S _ hj, ← Finset.mul_prod_erase S _ hj]
  have hjval : embedBool (flipBit j x) j = -embedBool x j := by
    simp [embedBool, flipBit, bitToSign_add_one]
  have hrest : ∏ i ∈ S.erase j, embedBool (flipBit j x) i =
      ∏ i ∈ S.erase j, embedBool x i := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hne : i ≠ j := Finset.ne_of_mem_erase hi
    simp [embedBool, flipBit, Function.update_of_ne hne]
  rw [hjval, hrest, neg_mul]

/-- Exact sum of a Walsh character over the Boolean hypercube `{±1}^d`. -/
theorem sum_walshChar_eq (S : Finset (Fin d)) :
    ∑ x : Fin d → ZMod 2, walshChar S x = if S = ∅ then ((2 ^ d : ℕ) : ℝ) else 0 := by
  by_cases hS : S = ∅
  · subst hS
    simp [walshChar_empty]
  · rw [ite_eq_right (fun h => absurd h hS)]
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    have hbi : ∑ x : Fin d → ZMod 2, walshChar S (flipBit j x) =
        ∑ x : Fin d → ZMod 2, walshChar S x :=
      Equiv.sum_comp (flipBit j) (walshChar S)
    have hneg : ∑ x : Fin d → ZMod 2, walshChar S (flipBit j x) =
        -∑ x : Fin d → ZMod 2, walshChar S x := by
      simp_rw [walshChar_flipBit_of_mem hj, Finset.sum_neg_distrib]
    linarith

/-- Exact expectation of a Walsh character over `{±1}^d`. -/
theorem cubeExpect_walshChar (S : Finset (Fin d)) :
    cubeExpect (walshChar S) = if S = ∅ then 1 else 0 := by
  unfold cubeExpect
  rw [sum_walshChar_eq]
  split_ifs
  · have hpos : ((2 ^ d : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hpos]
  · simp

/-- **Walsh–Fourier Orthonormality on `{±1}^d`**:
`E_{x ~ Unif({±1}^d)}[χ_S(x) χ_T(x)] = 1` if `S = T`, and `0` otherwise. -/
theorem walshChar_orthonormal (S T : Finset (Fin d)) :
    cubeExpect (fun x => walshChar S x * walshChar T x) = if S = T then 1 else 0 := by
  simp_rw [walshChar_mul]
  rw [cubeExpect_walshChar]
  have hiff : symmDiff S T = ∅ ↔ S = T := symmDiff_eq_bot
  by_cases h : S = T
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun hs => h (hiff.mp hs)), ite_eq_right h]

theorem integral_walshChar_mul (S T : Finset (Fin d)) :
    ∫ x, walshChar S x * walshChar T x ∂(unifCube d) = if S = T then 1 else 0 := by
  rw [integral_unifCube_eq_cubeExpect]
  exact walshChar_orthonormal S T

/-! ## Section 2: Low-Degree Polynomial & Additive Orthogonality -/

/-- Coordinates appearing with an odd exponent in a monomial `m : Fin d →₀ ℕ`. -/
def oddSupport (m : Fin d →₀ ℕ) : Finset (Fin d) :=
  m.support.filter fun j => Odd (m j)

theorem oddSupport_card_le_sum (m : Fin d →₀ ℕ) :
    (oddSupport m).card ≤ m.sum fun _ e => e := by
  calc
    (oddSupport m).card ≤ m.support.card := Finset.card_filter_le _ _
    _ = ∑ _j ∈ m.support, (1 : ℕ) := by simp
    _ ≤ ∑ j ∈ m.support, m j := by
          refine Finset.sum_le_sum fun j hj => ?_
          exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
    _ = m.sum fun _ e => e := rfl

/-- Every monomial evaluated on `{±1}^d` collapses identically to the Walsh character of its
odd-exponent coordinate subset `oddSupport m`. -/
theorem monomial_eval_eq_walshChar (m : Fin d →₀ ℕ) (x : Fin d → ZMod 2) :
    (m.prod fun j e => embedBool x j ^ e) = walshChar (oddSupport m) x := by
  unfold Finsupp.prod walshChar oddSupport
  rw [← Finset.prod_filter_mul_prod_filter_not m.support (fun j => Odd (m j))]
  have hodd_part : ∏ j ∈ m.support.filter (fun j => Odd (m j)), embedBool x j ^ m j =
      ∏ j ∈ m.support.filter (fun j => Odd (m j)), embedBool x j := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have ho : Odd (m j) := (Finset.mem_filter.mp hj).2
    simpa [embedBool, ho] using bitToSign_pow_eq (x j) (m j)
  have heven_part : ∏ j ∈ m.support.filter (fun j => ¬Odd (m j)), embedBool x j ^ m j = 1 := by
    refine Finset.prod_eq_one fun j hj => ?_
    have hno : ¬Odd (m j) := (Finset.mem_filter.mp hj).2
    simpa [embedBool, hno] using bitToSign_pow_eq (x j) (m j)
  rw [hodd_part, heven_part, mul_one]

/-- **Walsh–Fourier Orthogonality to ALL Degree-`< |S|` Multivariate Polynomials**:
for any `S ⊆ Fin d` and any `p : MvPolynomial (Fin d) ℝ` with `p.totalDegree < S.card`,
`E_{x ~ Unif({±1}^d)}[χ_S(x) * p(x)] = 0`. -/
theorem walshChar_orth_mvPolynomial_lt (S : Finset (Fin d)) (p : MvPolynomial (Fin d) ℝ)
    (hdeg : p.totalDegree < S.card) :
    cubeExpect (fun x => walshChar S x * MvPolynomial.eval (embedBool x) p) = 0 := by
  have hrew : ∀ x : Fin d → ZMod 2,
      walshChar S x * MvPolynomial.eval (embedBool x) p =
        ∑ m ∈ p.support, p.coeff m * (walshChar S x * walshChar (oddSupport m) x) := by
    intro x
    rw [MvPolynomial.eval_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hprod_eq : (∏ i : Fin d, embedBool x i ^ m i) = walshChar (oddSupport m) x := by
      have hsub : (∏ i ∈ m.support, embedBool x i ^ m i) = ∏ i : Fin d, embedBool x i ^ m i :=
        Finset.prod_subset (Finset.subset_univ _) fun i _ hi => by
          rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
      rw [← hsub]
      exact monomial_eval_eq_walshChar m x
    rw [hprod_eq]
    ring
  simp_rw [hrew]
  rw [cubeExpect_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [cubeExpect_mul_const, walshChar_orthonormal]
  have hlt : (oddSupport m).card < S.card :=
    (oddSupport_card_le_sum m).trans_lt ((MvPolynomial.le_totalDegree hm).trans_lt hdeg)
  have hne : S ≠ oddSupport m := by
    intro heq
    rw [heq] at hlt
    exact Nat.lt_irrefl _ hlt
  simp [hne]

/-- **Degree-`< |S|` Polynomial MSE Lower Bound on `χ_S`**:
every multivariate polynomial of total degree `< |S|` has exact MSE `E[p(x)²] + 1 ≥ 1`. -/
theorem mvPolynomial_lt_parity_mse_lower_bound (S : Finset (Fin d)) (p : MvPolynomial (Fin d) ℝ)
    (hdeg : p.totalDegree < S.card) :
    cubeMSE (fun x => MvPolynomial.eval (embedBool x) p) (walshChar S) =
      cubeExpect (fun x => (MvPolynomial.eval (embedBool x) p) ^ 2) + 1 ∧
    1 ≤ cubeMSE (fun x => MvPolynomial.eval (embedBool x) p) (walshChar S) := by
  have hsq : ∀ x : Fin d → ZMod 2,
      (MvPolynomial.eval (embedBool x) p - walshChar S x) ^ 2 =
        (MvPolynomial.eval (embedBool x) p) ^ 2 -
          2 * (walshChar S x * MvPolynomial.eval (embedBool x) p) + 1 := by
    intro x
    have h1 := walshChar_sq S x
    nlinarith
  have heq : cubeMSE (fun x => MvPolynomial.eval (embedBool x) p) (walshChar S) =
      cubeExpect (fun x => (MvPolynomial.eval (embedBool x) p) ^ 2) + 1 := by
    unfold cubeMSE
    simp_rw [hsq]
    rw [cubeExpect_add, cubeExpect_sub, cubeExpect_mul_const, cubeExpect_const,
      walshChar_orth_mvPolynomial_lt S p hdeg]
    ring
  have hnn : 0 ≤ cubeExpect (fun x => (MvPolynomial.eval (embedBool x) p) ^ 2) :=
    cubeExpect_nonneg fun _ => sq_nonneg _
  exact ⟨heq, by linarith⟩

/-- **Degree-`< |S|` Kernel / Linear-Span Lower Bound**: any finite linear combination of
polynomial features of total degree `< |S|` suffers MSE `≥ 1` on `χ_S`. -/
theorem degree_lt_kernel_parity_mse_lower_bound {ι : Type*} (S : Finset (Fin d))
    (U : Finset ι) (c : ι → ℝ) (K : ι → MvPolynomial (Fin d) ℝ)
    (hdeg : ∀ u ∈ U, (K u).totalDegree < S.card) :
    1 ≤ cubeMSE (fun x => ∑ u ∈ U, c u * MvPolynomial.eval (embedBool x) (K u)) (walshChar S) := by
  rcases U.eq_empty_or_nonempty with rfl | hne
  · unfold cubeMSE
    simp only [Finset.sum_empty, zero_sub, neg_sq, walshChar_sq, cubeExpect_const, le_refl]
  · let p : MvPolynomial (Fin d) ℝ := ∑ u ∈ U, MvPolynomial.C (c u) * K u
    have hp_eval : ∀ x : Fin d → ZMod 2,
        (∑ u ∈ U, c u * MvPolynomial.eval (embedBool x) (K u)) = MvPolynomial.eval (embedBool x) p := by
      intro x
      simp [p, map_sum, map_mul, MvPolynomial.eval_C]
    have hp_deg : p.totalDegree < S.card := by
      have hle : p.totalDegree ≤ U.sup fun u => (MvPolynomial.C (c u) * K u).totalDegree :=
        MvPolynomial.totalDegree_finsetSum U (fun u => MvPolynomial.C (c u) * K u)
      refine lt_of_le_of_lt hle ?_
      obtain ⟨u₀, hu₀⟩ := hne
      rw [Finset.sup_lt_iff ((Nat.zero_le _).trans_lt (hdeg u₀ hu₀))]
      intro u hu
      have hmul : (MvPolynomial.C (c u) * K u).totalDegree ≤ (K u).totalDegree := by
        simpa [MvPolynomial.totalDegree_C] using
          MvPolynomial.totalDegree_mul (MvPolynomial.C (c u)) (K u)
      exact hmul.trans_lt (hdeg u hu)
    have hfun : (fun x => ∑ u ∈ U, c u * MvPolynomial.eval (embedBool x) (K u)) =
        fun x => MvPolynomial.eval (embedBool x) p := funext hp_eval
    rw [hfun]
    exact (mvPolynomial_lt_parity_mse_lower_bound S p hp_deg).2

/-- Every univariate function `g : ZMod 2 → ℝ` on a Boolean coordinate is affine in `bitToSign`. -/
theorem univariate_bool_eq_affine (g : ZMod 2 → ℝ) (b : ZMod 2) :
    g b = (g 0 + g 1) / 2 + ((g 0 - g 1) / 2) * bitToSign b := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl
  · rw [bitToSign_zero]; ring
  · rw [bitToSign_one]; ring

/-- Every additive model `b + ∑ j, g j (x j)` on `{±1}^d` is orthogonal to every Walsh character
of degree `≥ 2`. -/
theorem additive_model_orth_walsh_ge_two (S : Finset (Fin d)) (hS : 2 ≤ S.card)
    (b : ℝ) (g : Fin d → ZMod 2 → ℝ) :
    cubeExpect (fun x => (b + ∑ j : Fin d, g j (x j)) * walshChar S x) = 0 := by
  have haff : ∀ x : Fin d → ZMod 2,
      (b + ∑ j : Fin d, g j (x j)) * walshChar S x =
        (b + ∑ j : Fin d, (g j 0 + g j 1) / 2) * (walshChar ∅ x * walshChar S x) +
        ∑ j : Fin d, ((g j 0 - g j 1) / 2) * (walshChar {j} x * walshChar S x) := by
    intro x
    have hg : (∑ j : Fin d, g j (x j)) =
        (∑ j : Fin d, (g j 0 + g j 1) / 2) +
        ∑ j : Fin d, ((g j 0 - g j 1) / 2) * embedBool x j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => univariate_bool_eq_affine (g j) (x j)
    rw [hg, walshChar_empty, one_mul, ← add_assoc, add_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by rw [walshChar_singleton]; ring
  simp_rw [haff]
  rw [cubeExpect_add, cubeExpect_mul_const, walshChar_orthonormal, cubeExpect_sum]
  have hne0 : (∅ : Finset (Fin d)) ≠ S := by
    intro h
    have hc := congrArg Finset.card h
    simp at hc
    omega
  rw [ite_eq_right (fun h => hne0 h), mul_zero, zero_add]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [cubeExpect_mul_const, walshChar_orthonormal]
  have hne1 : ({j} : Finset (Fin d)) ≠ S := by
    intro h
    have hc := congrArg Finset.card h
    simp at hc
    omega
  simp [hne1]

/-- **Additive / Linear Model MSE Lower Bound on `k`-Sparse Parity (`k ≥ 2`)**. -/
theorem additive_model_parity_mse_lower_bound (S : Finset (Fin d)) (hS : 2 ≤ S.card)
    (b : ℝ) (g : Fin d → ZMod 2 → ℝ) :
    1 ≤ cubeMSE (fun x => b + ∑ j : Fin d, g j (x j)) (walshChar S) := by
  have hsq : ∀ x : Fin d → ZMod 2,
      ((b + ∑ j : Fin d, g j (x j)) - walshChar S x) ^ 2 =
        (b + ∑ j : Fin d, g j (x j)) ^ 2 -
          2 * ((b + ∑ j : Fin d, g j (x j)) * walshChar S x) + 1 := by
    intro x
    have h1 := walshChar_sq S x
    nlinarith
  unfold cubeMSE
  simp_rw [hsq]
  rw [cubeExpect_add, cubeExpect_sub, cubeExpect_mul_const, cubeExpect_const,
    additive_model_orth_walsh_ge_two S hS b g]
  have hnn : 0 ≤ cubeExpect (fun x => (b + ∑ j : Fin d, g j (x j)) ^ 2) :=
    cubeExpect_nonneg fun _ => sq_nonneg _
  linarith

/-! ## Section 3: `L²({±1}^d)` Geometry, Bessel's Inequality & Degree Projections -/

/-- **General Finite Bessel Inequality** in any real inner product space: for any orthonormal
family `{e s : s ∈ ℱ}`, `∑ s ∈ ℱ, ⟪v, e s⟫² ≤ ‖v‖²`. -/
theorem bessel_orthonormal_finset {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) (ℱ : Finset ι) (e : ι → E)
    (hnorm : ∀ s ∈ ℱ, inner ℝ (e s) (e s) = 1)
    (horth : ∀ s ∈ ℱ, ∀ t ∈ ℱ, s ≠ t → inner ℝ (e s) (e t) = 0) :
    ∑ s ∈ ℱ, (inner ℝ v (e s)) ^ 2 ≤ ‖v‖ ^ 2 := by
  let p : E := ∑ s ∈ ℱ, inner ℝ v (e s) • e s
  have hvp : inner ℝ v p = ∑ s ∈ ℱ, (inner ℝ v (e s)) ^ 2 := by
    dsimp only [p]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [real_inner_smul_right, sq]
  have hpp : inner ℝ p p = ∑ s ∈ ℱ, (inner ℝ v (e s)) ^ 2 := by
    dsimp only [p]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [real_inner_smul_left, inner_sum]
    have hinner : (∑ t ∈ ℱ, inner ℝ (e s) (inner ℝ v (e t) • e t)) = inner ℝ v (e s) := by
      rw [Finset.sum_eq_single s]
      · rw [real_inner_smul_right, hnorm s hs, mul_one]
      · intro t ht hts
        rw [real_inner_smul_right, horth s hs t ht (Ne.symm hts), mul_zero]
      · intro hnot
        exact absurd hs hnot
    rw [hinner, sq]
  have hnn : 0 ≤ ‖v - p‖ ^ 2 := sq_nonneg _
  have hexp : ‖v - p‖ ^ 2 = ‖v‖ ^ 2 - ∑ s ∈ ℱ, (inner ℝ v (e s)) ^ 2 := by
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq p, hvp, hpp]
    ring
  linarith

/-- **General Subspace Projection Residual Lower Bound**: for any finite-dimensional subspace `V`
of a real inner product space `E` with orthonormal basis `b`, every `y ∈ V` satisfies
`‖u‖² - ∑ r, ⟪b r, u⟫² ≤ ‖y - u‖²`. -/
theorem subspace_dist_sq_lower_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (V : Submodule ℝ E) [FiniteDimensional ℝ V]
    (b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V)
    (y : E) (hy : y ∈ V) (u : E) :
    ‖u‖ ^ 2 - ∑ r : Fin (Module.finrank ℝ V), (inner ℝ (b r : E) u) ^ 2 ≤ ‖y - u‖ ^ 2 := by
  let proj : E :=
    ∑ r : Fin (Module.finrank ℝ V), inner ℝ (b r : E) u • (b r : E)
  have hproj_mem : proj ∈ V := Submodule.sum_mem V fun r _ => Submodule.smul_mem V _ (b r).2
  have horth_basis : ∀ r : Fin (Module.finrank ℝ V), inner ℝ (b r : E) (u - proj) = 0 := by
    intro r
    rw [inner_sub_right]
    have hsum : inner ℝ (b r : E) proj = inner ℝ (b r : E) u := by
      dsimp only [proj]
      rw [inner_sum, Finset.sum_eq_single r]
      · rw [real_inner_smul_right]
        have h1 : inner ℝ (b r : E) (b r : E) = 1 := by
          rw [real_inner_self_eq_norm_sq]
          have hnorm : ‖(b r : E)‖ = 1 := b.orthonormal.1 r
          rw [hnorm, one_pow]
        rw [h1, mul_one]
      · intro j _ hjr
        rw [real_inner_smul_right]
        have h0 : inner ℝ (b r : E) (b j : E) = 0 := by
          simpa using b.orthonormal.2 (Ne.symm hjr)
        rw [h0, mul_zero]
      · intro hr
        exact absurd (Finset.mem_univ r) hr
    linarith
  have horth_V : ∀ z ∈ V, inner ℝ z (u - proj) = 0 := by
    intro z hz
    have hrep : (⟨z, hz⟩ : V) =
        ∑ r : Fin (Module.finrank ℝ V), inner ℝ (b r) (⟨z, hz⟩ : V) • b r :=
      (b.sum_repr' ⟨z, hz⟩).symm
    have hz_eq : z = ∑ r : Fin (Module.finrank ℝ V),
        inner ℝ (b r) (⟨z, hz⟩ : V) • (b r : E) := by
      have hcoe := congrArg (fun v : V => (v : E)) hrep
      simpa using hcoe
    rw [hz_eq, sum_inner]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [real_inner_smul_left, horth_basis r, mul_zero]
  have hpyth : ‖y - u‖ ^ 2 = ‖y - proj‖ ^ 2 + ‖u - proj‖ ^ 2 := by
    have hsplit : y - u = (y - proj) - (u - proj) := by abel
    rw [hsplit, norm_sub_sq_real, horth_V (y - proj) (Submodule.sub_mem V hy hproj_mem)]
    ring
  have hres : ‖u - proj‖ ^ 2 =
      ‖u‖ ^ 2 - ∑ r : Fin (Module.finrank ℝ V), (inner ℝ (b r : E) u) ^ 2 := by
    have hup : inner ℝ u proj =
        ∑ r : Fin (Module.finrank ℝ V), (inner ℝ (b r : E) u) ^ 2 := by
      dsimp only [proj]
      rw [inner_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [real_inner_smul_right, real_inner_comm u (b r : E), sq]
    have hpp : ‖proj‖ ^ 2 =
        ∑ r : Fin (Module.finrank ℝ V), (inner ℝ (b r : E) u) ^ 2 := by
      have hzero := horth_V proj hproj_mem
      rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm u proj] at hzero
      linarith
    rw [norm_sub_sq_real, hup, hpp]
    ring
  linarith [sq_nonneg ‖y - proj‖]

/-- Isometric embedding `L²(Unif({±1}^d)) → EuclideanSpace ℝ (Fin d → ZMod 2)` scaling by `2^(-d/2)`. -/
def toL2 (f : (Fin d → ZMod 2) → ℝ) : EuclideanSpace ℝ (Fin d → ZMod 2) :=
  WithLp.toLp 2 fun x => (Real.sqrt ((2 ^ d : ℕ) : ℝ))⁻¹ * f x

theorem inner_toL2 (f g : (Fin d → ZMod 2) → ℝ) :
    inner ℝ (toL2 f) (toL2 g) = cubeExpect (fun x => f x * g x) := by
  rw [PiLp.inner_apply]
  unfold toL2 cubeExpect
  simp only [Real.inner_apply]
  have hsq : ((Real.sqrt ((2 ^ d : ℕ) : ℝ))⁻¹) * ((Real.sqrt ((2 ^ d : ℕ) : ℝ))⁻¹) =
      ((2 ^ d : ℕ) : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  calc
    ∑ x : Fin d → ZMod 2,
        ((Real.sqrt ((2 ^ d : ℕ) : ℝ))⁻¹ * f x) * ((Real.sqrt ((2 ^ d : ℕ) : ℝ))⁻¹ * g x)
        = ∑ x : Fin d → ZMod 2,
            (((Real.sqrt ((2 ^ d : ℕ) : ℝ))⁻¹) * ((Real.sqrt ((2 ^ d : ℕ) : ℝ))⁻¹)) *
              (f x * g x) := by
          refine Finset.sum_congr rfl fun x _ => by ring
    _ = ((2 ^ d : ℕ) : ℝ)⁻¹ * ∑ x : Fin d → ZMod 2, f x * g x := by
          rw [hsq, ← Finset.mul_sum]

theorem toL2_sub (f g : (Fin d → ZMod 2) → ℝ) :
    toL2 f - toL2 g = toL2 (fun x => f x - g x) := by
  ext x
  simp [toL2, mul_sub]

theorem toL2_smul (c : ℝ) (f : (Fin d → ZMod 2) → ℝ) :
    c • toL2 f = toL2 (fun x => c * f x) := by
  ext x
  simp [toL2]
  ring

theorem toL2_sum {ι : Type*} (s : Finset ι) (f : ι → (Fin d → ZMod 2) → ℝ) :
    (∑ i ∈ s, toL2 (f i)) = toL2 (fun x => ∑ i ∈ s, f i x) := by
  ext x
  simp [toL2, Finset.mul_sum]

theorem norm_sq_toL2 (f : (Fin d → ZMod 2) → ℝ) :
    ‖toL2 f‖ ^ 2 = cubeExpect (fun x => f x ^ 2) := by
  rw [← real_inner_self_eq_norm_sq, inner_toL2]
  simp_rw [sq]

theorem norm_sq_toL2_sub (f g : (Fin d → ZMod 2) → ℝ) :
    ‖toL2 f - toL2 g‖ ^ 2 = cubeMSE f g := by
  rw [toL2_sub, norm_sq_toL2]
  rfl

/-- **Bessel's Inequality for Walsh Characters**: for any `v ∈ EuclideanSpace ℝ (Fin d → ZMod 2)`
and any family `ℱ` of coordinate subsets, `∑_{S ∈ ℱ} ⟪v, toL2 (χ_S)⟫² ≤ ‖v‖²`. -/
theorem bessel_walsh_subsets (v : EuclideanSpace ℝ (Fin d → ZMod 2))
    (ℱ : Finset (Finset (Fin d))) :
    ∑ S ∈ ℱ, (inner ℝ v (toL2 (walshChar S))) ^ 2 ≤ ‖v‖ ^ 2 := by
  refine bessel_orthonormal_finset v ℱ (fun S => toL2 (walshChar S)) ?_ ?_
  · intro S _
    rw [inner_toL2, walshChar_orthonormal]
    simp
  · intro S _ T _ hST
    rw [inner_toL2, walshChar_orthonormal]
    simp [hST]

/-- Degree-`k` Walsh projection of a function `f : (Fin d → ZMod 2) → ℝ`. -/
def walshDegProj (k : ℕ) (f : (Fin d → ZMod 2) → ℝ) (x : Fin d → ZMod 2) : ℝ :=
  ∑ T ∈ Finset.powersetCard k (Finset.univ : Finset (Fin d)),
    cubeExpect (fun z => f z * walshChar T z) * walshChar T x

theorem walshDegProj_orth_residual (k : ℕ) (f : (Fin d → ZMod 2) → ℝ)
    {S : Finset (Fin d)} (hS : S.card = k) :
    cubeExpect (fun x => (f x - walshDegProj k f x) * walshChar S x) = 0 := by
  have hSmem : S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin d)) :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS⟩
  have hproj : cubeExpect (fun x => walshDegProj k f x * walshChar S x) =
      cubeExpect (fun z => f z * walshChar S z) := by
    unfold walshDegProj
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [cubeExpect_sum]
    rw [Finset.sum_eq_single S]
    · rw [cubeExpect_mul_const, walshChar_orthonormal]
      simp
    · intro T _ hTS
      rw [cubeExpect_mul_const, walshChar_orthonormal]
      simp [hTS]
    · intro hnot
      exact absurd hSmem hnot
  have hsub : ∀ x, (f x - walshDegProj k f x) * walshChar S x =
      f x * walshChar S x - walshDegProj k f x * walshChar S x := fun x => by ring
  simp_rw [hsub]
  rw [cubeExpect_sub, hproj, sub_self]

theorem walshDegProj_orth_lower_walsh (k : ℕ) (f : (Fin d → ZMod 2) → ℝ)
    {U : Finset (Fin d)} (hU : U.card < k) :
    cubeExpect (fun x => walshDegProj k f x * walshChar U x) = 0 := by
  unfold walshDegProj
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [cubeExpect_sum]
  refine Finset.sum_eq_zero fun T hT => ?_
  rw [cubeExpect_mul_const, walshChar_orthonormal]
  have hTcard : T.card = k := (Finset.mem_powersetCard.mp hT).2
  have hne : T ≠ U := by
    intro h
    rw [h] at hTcard
    omega
  simp [hne]

end ZModHypercube

/-! ## Section 4: `Bool`-Indexed Hypercube Bridge (`Fin N → Bool`) -/

section BoolHypercube

/-- Sign map `{true, false} → {+1, -1} ⊂ ℝ`. -/
def pm1 : Bool → ℝ := fun b => if b then 1 else -1

/-- Canonical bijection `Bool ≃ ZMod 2` identifying `true ↦ 0` (`+1`) and `false ↦ 1` (`-1`). -/
def boolEquivZMod2 : Bool ≃ ZMod 2 where
  toFun b := if b then 0 else 1
  invFun z := decide (z = 0)
  left_inv b := by
    cases b
    · have h : (1 : ZMod 2) ≠ 0 := by decide
      simp [h]
    · simp
  right_inv z := by
    rcases zmod2_eq_zero_or_one z with rfl | rfl
    · simp
    · have h : (1 : ZMod 2) ≠ 0 := by decide
      simp [h]

/-- Coordinatewise equivalence `(Fin N → Bool) ≃ (Fin N → ZMod 2)`. -/
def boolCubeEquiv (N : ℕ) : (Fin N → Bool) ≃ (Fin N → ZMod 2) :=
  Equiv.arrowCongr (Equiv.refl (Fin N)) boolEquivZMod2

/-- Walsh–Fourier character `χ_S(x) = ∏_{i ∈ S} pm1 (x i)` on `Fin N → Bool`. -/
def walshCharBool {N : ℕ} (S : Finset (Fin N)) (x : Fin N → Bool) : ℝ :=
  ∏ i ∈ S, pm1 (x i)

/-- Uniform expectation over the `Bool`-indexed hypercube `Fin N → Bool`. -/
def hypercubeMean {N : ℕ} (f : (Fin N → Bool) → ℝ) : ℝ :=
  (∑ x : Fin N → Bool, f x) / (Fintype.card (Fin N → Bool) : ℝ)

/-- Uniform probability measure on `Fin N → Bool`. -/
def unifBoolCube (N : ℕ) : Measure (Fin N → Bool) :=
  ProbabilityTheory.uniformOn (Set.univ : Set (Fin N → Bool))

theorem pm1_eq_bitToSign (b : Bool) : pm1 b = bitToSign (boolEquivZMod2 b) := by
  cases b
  · rw [pm1, boolEquivZMod2]; simp [bitToSign_one]
  · rw [pm1, boolEquivZMod2]; simp [bitToSign_zero]

theorem pm1_eq_pos_or_neg (b : Bool) : pm1 b = 1 ∨ pm1 b = -1 := by
  cases b
  · right; simp [pm1]
  · left; simp [pm1]

theorem pm1_sq (b : Bool) : pm1 b * pm1 b = 1 := by
  cases b
  · simp [pm1]
  · simp [pm1]

theorem pm1_not (b : Bool) : pm1 (!b) = -pm1 b := by
  cases b
  · simp [pm1]
  · simp [pm1]

theorem walshCharBool_eq_walshChar {N : ℕ} (S : Finset (Fin N)) (x : Fin N → Bool) :
    walshCharBool S x = walshChar S (boolCubeEquiv N x) := by
  unfold walshCharBool walshChar embedBool
  refine Finset.prod_congr rfl fun i _ => ?_
  simpa [boolCubeEquiv] using pm1_eq_bitToSign (x i)

theorem walshCharBool_eq_pos_or_neg {N : ℕ} (S : Finset (Fin N)) (x : Fin N → Bool) :
    walshCharBool S x = 1 ∨ walshCharBool S x = -1 := by
  rw [walshCharBool_eq_walshChar, walshChar_eq_bitToSign_sum]
  rcases zmod2_eq_zero_or_one (∑ i ∈ S, boolCubeEquiv N x i) with h | h
  · left; rw [h, bitToSign_zero]
  · right; rw [h, bitToSign_one]

theorem walshCharBool_sq {N : ℕ} (S : Finset (Fin N)) (x : Fin N → Bool) :
    walshCharBool S x * walshCharBool S x = 1 := by
  rw [walshCharBool_eq_walshChar, ← sq]
  exact walshChar_sq S (boolCubeEquiv N x)

theorem walshCharBool_mul {N : ℕ} (S T : Finset (Fin N)) (x : Fin N → Bool) :
    walshCharBool S x * walshCharBool T x = walshCharBool (symmDiff S T) x := by
  rw [walshCharBool_eq_walshChar, walshCharBool_eq_walshChar, walshCharBool_eq_walshChar]
  exact walshChar_mul S T (boolCubeEquiv N x)

theorem hypercubeMean_eq_cubeExpect {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    hypercubeMean f = cubeExpect (fun z => f ((boolCubeEquiv N).symm z)) := by
  unfold hypercubeMean cubeExpect
  have hcard : Fintype.card (Fin N → Bool) = 2 ^ N := by simp
  rw [hcard, div_eq_inv_mul]
  congr 1
  exact (Equiv.sum_comp (boolCubeEquiv N).symm f).symm

theorem sum_walshCharBool_eq {N : ℕ} (S : Finset (Fin N)) :
    ∑ x : Fin N → Bool, walshCharBool S x = if S = ∅ then ((2 ^ N : ℕ) : ℝ) else 0 := by
  have heq : ∑ x : Fin N → Bool, walshCharBool S x =
      ∑ z : Fin N → ZMod 2, walshChar S z := by
    simp_rw [walshCharBool_eq_walshChar]
    exact Equiv.sum_comp (boolCubeEquiv N) (walshChar S)
  rw [heq]
  exact sum_walshChar_eq S

theorem sum_walshCharBool_eq_zero {N : ℕ} {T : Finset (Fin N)} (hT : T.Nonempty) :
    ∑ x : Fin N → Bool, walshCharBool T x = 0 := by
  rw [sum_walshCharBool_eq, ite_eq_right (Finset.nonempty_iff_ne_empty.mp hT)]

theorem walshCharBool_orthonormal {N : ℕ} (S T : Finset (Fin N)) :
    hypercubeMean (fun x => walshCharBool S x * walshCharBool T x) = if S = T then 1 else 0 := by
  rw [hypercubeMean_eq_cubeExpect]
  have hfun : (fun z : Fin N → ZMod 2 =>
      walshCharBool S ((boolCubeEquiv N).symm z) * walshCharBool T ((boolCubeEquiv N).symm z)) =
      fun z => walshChar S z * walshChar T z := by
    funext z
    simp [walshCharBool_eq_walshChar]
  rw [hfun]
  exact walshChar_orthonormal S T

theorem walshCharBool_orthogonal {N : ℕ} {S T : Finset (Fin N)} (hne : S ≠ T) :
    hypercubeMean (fun x => walshCharBool S x * walshCharBool T x) = 0 := by
  rw [walshCharBool_orthonormal, ite_eq_right hne]

theorem hypercubeMean_const {N : ℕ} (c : ℝ) :
    hypercubeMean (fun _ : Fin N → Bool => c) = c := by
  rw [hypercubeMean_eq_cubeExpect]
  exact cubeExpect_const c

theorem hypercubeMean_add {N : ℕ} (f g : (Fin N → Bool) → ℝ) :
    hypercubeMean (fun x => f x + g x) = hypercubeMean f + hypercubeMean g := by
  rw [hypercubeMean_eq_cubeExpect, hypercubeMean_eq_cubeExpect, hypercubeMean_eq_cubeExpect]
  exact cubeExpect_add _ _

theorem hypercubeMean_sub {N : ℕ} (f g : (Fin N → Bool) → ℝ) :
    hypercubeMean (fun x => f x - g x) = hypercubeMean f - hypercubeMean g := by
  rw [hypercubeMean_eq_cubeExpect, hypercubeMean_eq_cubeExpect, hypercubeMean_eq_cubeExpect]
  exact cubeExpect_sub _ _

theorem hypercubeMean_smul {N : ℕ} (α : ℝ) (f : (Fin N → Bool) → ℝ) :
    hypercubeMean (fun x => α * f x) = α * hypercubeMean f := by
  rw [hypercubeMean_eq_cubeExpect, hypercubeMean_eq_cubeExpect]
  exact cubeExpect_mul_const α _

theorem hypercubeMean_nonneg {N : ℕ} {f : (Fin N → Bool) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ hypercubeMean f := by
  rw [hypercubeMean_eq_cubeExpect]
  exact cubeExpect_nonneg fun z => hf _

theorem hypercubeMean_sum {N : ℕ} {ι : Type*} (s : Finset ι) (f : ι → (Fin N → Bool) → ℝ) :
    hypercubeMean (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, hypercubeMean (f i) := by
  simp_rw [hypercubeMean_eq_cubeExpect]
  exact cubeExpect_sum s fun i z => f i ((boolCubeEquiv N).symm z)

instance instIsProbabilityMeasureUnifBoolCube (N : ℕ) :
    IsProbabilityMeasure (unifBoolCube N) := by
  unfold unifBoolCube
  exact ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

theorem unifBoolCube_singleton {N : ℕ} (x : Fin N → Bool) :
    unifBoolCube N {x} = ((2 ^ N : ℕ) : ENNReal)⁻¹ := by
  unfold unifBoolCube ProbabilityTheory.uniformOn
  rw [ProbabilityTheory.cond_apply Set.finite_univ.measurableSet, Set.univ_inter,
    Measure.count_singleton' (measurableSet_singleton x), Measure.count_univ,
    ENat.card_eq_coe_fintype_card]
  simp

theorem integral_unifBoolCube_eq_hypercubeMean {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    ∫ x, f x ∂(unifBoolCube N) = hypercubeMean f := by
  rw [MeasureTheory.integral_fintype (Integrable.of_finite)]
  unfold hypercubeMean
  have hcard : Fintype.card (Fin N → Bool) = 2 ^ N := by simp
  rw [hcard, div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [MeasureTheory.measureReal_def, unifBoolCube_singleton, smul_eq_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]

end BoolHypercube

end OpenTheory.Foundations.Analysis.BooleanFourier
