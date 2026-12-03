import Assumptions.Instances.Parity
import Models.Basic
import Theory.Learning.FiniteClass
import Theory.Representation.FeatureLearningAdvantage
import Theory.Training.Dynamics.FeatureStep
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Probability.UniformOn

/-! # End-to-End S-Blind Finite-Sample Neural Feature Learning on Sparse & Staircase Parity

This module proves OpenTheory's first end-to-end, support-blind, finite-sample neural
feature-learning and generalization theory on the high-dimensional Boolean hypercube `{±1}^d`,
paired with matching degree-`<k` polynomial, additive, fixed-feature (`1 - M / C(d, k)`), and
Correlational Statistical Query (CSQ) lower bounds, a concrete non-vacuous `d = 32, k = 3`
separation witness, and a formally typed Open Frontier conjecture for unrestricted random-init
SGD on pure `k`-parity (`k ≥ 2`).

## Main Results

1. **Hypercube Walsh–Fourier Calculus & Bridge to `Assumptions.Instances.Parity`:**
   * `walshChar_eq_parity_target`: exact equivalence between real `{±1}`-valued `k`-sparse parity
     `walshChar S x = ∏ i ∈ S, embedBool x i` and `Assumptions.Instances.Parity.target`.
   * `walshChar_orthonormal` & `integral_walshChar_mul`: exact Walsh–Fourier orthonormality under
     the uniform probability measure `unifCube d` (`Assumptions.Population.Uniform (unifCube d)`).
   * `staircaseAct`: globally differentiable, globally `2`-Lipschitz smooth activation
     `σ(z) = sin z - cos z` (a genuine `OpenTheory.ActivationFunction`) whose derivative and value
     on `{0, π/2}`-supported weight rows evaluate *identically* to signed Walsh characters on all
     `2^d` Boolean inputs (`staircaseAct_deriv_supportWeights`, `staircaseAct_val_supportWeights`).
2. **Exact `HasDerivAt` Empirical Gradients & Formal S-Blindness Certificate:**
   * `empLoss_hasDerivAt_W1` & `empLoss_hasDerivAt_W2`: genuine calculus partial derivatives of
     the finite-sample empirical half-squared loss of `OpenTheory.TwoLayerNet`, reusing
     `FeatureStep.loss_hasDerivAt_entry` and the width-independent `featureLearningRate`.
   * `trainedStaircaseNet_permute_equivariant`: unconditional coordinate-permutation equivariance
     of the entire learning algorithm (zero-initialized first layer, `k` empirical gradient feature
     discovery steps, and 1-step empirical readout GD), certifying 100% S-blindness.
3. **Finite-Sample Hoeffding Concentration & End-to-End Generalization:**
   * `uniform_hoeffding_bounded`: two-sided uniform Hoeffding bound for arbitrary bounded
     `[-M, M]`-valued families, derived directly from `StatLean.StatisticalLearning`.
   * `raw_oneStep_gd_support_separation`: a single raw un-thresholded empirical GD step on a
     degree-1-correlated `k`-sparse function strictly separates all `j ∈ S` from all `j ∉ S`.
   * `staircase_end_to_end_feature_learning_tail`, `staircase_end_to_end_generalization_prob`,
     and `staircase_sample_complexity_generalization`: for the Abbe–Boix-Adserà–Misiakiewicz
     leap-1 staircase `f_{s,α}(x) = ∑_{r<k} α_r ∏_{t≤r} x_{s_t}`, `trainedStaircaseNet` recovers
     the exact ordered support, achieves population MSE `≤ ε`, exact `0-1` classification risk `0`
     (on margin-separated staircases and on the extracted pure `k`-sparse parity `χ_S`), with
     probability `≥ 1 - δ` at sample size `O((B_f²/α_min²) log(kd/δ) + (k B_f²/ε) log(k/δ))`,
     completely independent of `2^d`.
4. **Matching Lower Bounds (Feature Learning vs. Lazy / Additive / Fixed-Feature / CSQ):**
   * `walshChar_orth_mvPolynomial_lt`, `mvPolynomial_lt_parity_mse_lower_bound`,
     `additive_model_parity_mse_lower_bound`, `additive_model_staircase_mse_lower_bound`, and
     `degree_lt_kernel_parity_mse_lower_bound`: exact orthogonality of `χ_S` (`|S| = k`) to every
     multivariate polynomial of total degree `< k` (`MvPolynomial`), every additive model, and every
     degree-`<k` kernel, forcing population MSE `≥ 1` on `χ_S` and `≥ ∑_{r≥1} α_r²` on the staircase.
   * `fixed_feature_parity_avg_mse_lower_bound`, `fixed_feature_parity_worstCase_mse_lower_bound`,
     and `fixed_feature_staircase_worstCase_mse_lower_bound`: any fixed S-blind `M`-dimensional
     feature map suffers worst-case population MSE `≥ 1 - M / C(d, k)` over all `k`-subsets on
     pure `k`-parity and `≥ α_{k-1}² (1 - M / C(d, k))` on the leap-1 staircase class.
   * `csq_query_complexity_lower_bound`: any `Q < τ² C(d, k)` unit-variance CSQ queries leave
     an adversarial `k`-subset `S` with `|E[q_t χ_S]| < τ` simultaneously for every query.
5. **Concrete Non-Vacuous Witness (`d = 32, k = 3`) & Typed Open Frontier:**
   * `witness_d32_k3_feature_learning_vs_lazy_separation`: explicit `d = 32, k = 3, n = 6000,
     δ = 1/100, ε = 1/10, M = 2480, Q = 49` simultaneous separation witness.
   * `OpenFrontier_UnrestrictedRandomInitSGD_PureSparseParity`: formally typed `Prop` conjecture
     for unrestricted random-init SGD on pure `k`-parity (`k ≥ 2`). -/

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Classical ENNReal

namespace OpenTheory.Generative.SparseParityFeatureLearning

open OpenTheory.Assumptions
open OpenTheory.FeatureStep
open OpenTheory.FeatureLearningAdvantage
open StatLean.StatisticalLearning

/-! ## Section 1: Boolean Hypercube `{±1}^d`, Uniform Measure & Walsh–Fourier Calculus -/

section HypercubeWalsh

variable {d : ℕ}

/-- Map a single bit `ZMod 2` to `{+1, -1} ⊂ ℝ`: `0 ↦ 1`, `1 ↦ -1`. -/
def bitToSign (b : ZMod 2) : ℝ :=
  if b = 0 then 1 else -1

/-- Embed a Boolean vector `Fin d → ZMod 2` into `{±1}^d ⊂ (Fin d → ℝ)`. -/
def embedBool (x : Fin d → ZMod 2) : Fin d → ℝ :=
  fun j => bitToSign (x j)

/-- The Walsh–Fourier parity character `χ_S(x) = ∏_{i ∈ S} x_i` on `{±1}^d`. -/
def walshChar (S : Finset (Fin d)) (x : Fin d → ZMod 2) : ℝ :=
  ∏ i ∈ S, embedBool x i

/-- Uniform probability measure on the `d`-dimensional Boolean hypercube (`2^d` points). -/
def unifCube (d : ℕ) : Measure (Fin d → ZMod 2) :=
  ProbabilityTheory.uniformOn (Set.univ : Set (Fin d → ZMod 2))

/-- Exact combinatorial expectation over the uniform Boolean hypercube `{±1}^d`. -/
def cubeExpect (f : (Fin d → ZMod 2) → ℝ) : ℝ :=
  ((2 ^ d : ℕ) : ℝ)⁻¹ * ∑ x : Fin d → ZMod 2, f x

/-- Population mean-squared error on the uniform Boolean hypercube. -/
def popMSE (f g : (Fin d → ZMod 2) → ℝ) : ℝ :=
  cubeExpect (fun x => (f x - g x) ^ 2)

/-- Population 0-1 sign classification error on the uniform Boolean hypercube. -/
def popZeroOneRisk (f g : (Fin d → ZMod 2) → ℝ) : ℝ :=
  cubeExpect (fun x => if (0 ≤ f x ↔ 0 ≤ g x) then 0 else 1)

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

theorem embedBool_sq (x : Fin d → ZMod 2) (j : Fin d) : embedBool x j ^ 2 = 1 :=
  bitToSign_sq (x j)

theorem abs_embedBool (x : Fin d → ZMod 2) (j : Fin d) : |embedBool x j| = 1 :=
  abs_bitToSign (x j)

theorem inputEnergy_embedBool (x : Fin d → ZMod 2) :
    FeatureStep.inputEnergy (embedBool x) = (d : ℝ) := by
  unfold FeatureStep.inputEnergy
  simp [embedBool_sq]

/-- Direct bridge to `OpenTheory.Assumptions.Instances.Parity.target`:
    the real-valued Walsh character `χ_S(x)` is `bitToSign` of the `ZMod 2` parity target. -/
theorem walshChar_eq_parity_target (S : Finset (Fin d)) (x : Fin d → ZMod 2) :
    walshChar S x = bitToSign (Assumptions.Instances.Parity.target d S x) := by
  unfold walshChar Assumptions.Instances.Parity.target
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
  rw [walshChar_eq_parity_target]
  exact bitToSign_sq _

theorem abs_walshChar (S : Finset (Fin d)) (x : Fin d → ZMod 2) : |walshChar S x| = 1 := by
  rw [walshChar_eq_parity_target]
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

theorem unifCube_isUniform (d : ℕ) : Population.Uniform (unifCube d) := rfl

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

theorem popMSE_nonneg (f g : (Fin d → ZMod 2) → ℝ) : 0 ≤ popMSE f g :=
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

/-! ## Section 2: Smooth Activation `σ(z) = sin z - cos z`, Exact Character Identity & Staircase Task -/

/-- Smooth, globally `2`-Lipschitz activation `σ(z) = sin z - cos z` (a genuine
    `OpenTheory.ActivationFunction`), whose derivative `σ'(z) = cos z + sin z` and value `σ(z)`
    evaluate identically to signed Walsh characters on `{0, π/2}`-supported weight rows. -/
def staircaseAct : ActivationFunction where
  σ := fun z => Real.sin z - Real.cos z
  differentiable := Real.differentiable_sin.sub Real.differentiable_cos
  lipschitz := by
    refine ⟨2, fun x y => ?_⟩
    have hs : |Real.sin x - Real.sin y| ≤ |x - y| := by
      simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul x y
    have hc : |Real.cos x - Real.cos y| ≤ |x - y| := by
      simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul x y
    have htri : |(Real.sin x - Real.cos x) - (Real.sin y - Real.cos y)| ≤
        |Real.sin x - Real.sin y| + |Real.cos x - Real.cos y| := by
      have heq : (Real.sin x - Real.cos x) - (Real.sin y - Real.cos y) =
          (Real.sin x - Real.sin y) - (Real.cos x - Real.cos y) := by ring
      rw [heq]
      exact abs_sub _ _
    linarith

theorem staircaseAct_hasDerivAt (z : ℝ) :
    HasDerivAt staircaseAct.σ (Real.cos z + Real.sin z) z := by
  have h : HasDerivAt (fun t => Real.sin t - Real.cos t) (Real.cos z - -Real.sin z) z :=
    HasDerivAt.fun_sub (Real.hasDerivAt_sin z) (Real.hasDerivAt_cos z)
  exact h.congr_deriv (by ring)

theorem deriv_staircaseAct (z : ℝ) :
    deriv staircaseAct.σ z = Real.cos z + Real.sin z :=
  (staircaseAct_hasDerivAt z).deriv

/-- Weight vector supported on `P ⊆ Fin d` with uniform magnitude `π / 2`. -/
def supportWeights (P : Finset (Fin d)) : Fin d → ℝ :=
  fun j => if j ∈ P then Real.pi / 2 else 0

theorem dot_supportWeights_embedBool (P : Finset (Fin d)) (x : Fin d → ZMod 2) :
    ∑ j : Fin d, supportWeights P j * embedBool x j =
      (Real.pi / 2) * ∑ j ∈ P, embedBool x j := by
  unfold supportWeights
  rw [Finset.mul_sum]
  calc
    ∑ j : Fin d, (if j ∈ P then Real.pi / 2 else 0) * embedBool x j
        = ∑ j : Fin d, if j ∈ P then (Real.pi / 2) * embedBool x j else 0 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs <;> ring
    _ = ∑ j ∈ P, (Real.pi / 2) * embedBool x j := by
            rw [Finset.sum_ite_mem, Finset.univ_inter]

theorem cos_add_pi_div_two_mul_bitToSign (θ : ℝ) (b : ZMod 2) :
    Real.cos (θ + (Real.pi / 2) * bitToSign b) = -bitToSign b * Real.sin θ := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl
  · rw [bitToSign_zero, mul_one, Real.cos_add_pi_div_two]
    ring
  · rw [bitToSign_one, mul_neg_one, ← sub_eq_add_neg, Real.cos_sub_pi_div_two]
    ring

theorem sin_add_pi_div_two_mul_bitToSign (θ : ℝ) (b : ZMod 2) :
    Real.sin (θ + (Real.pi / 2) * bitToSign b) = bitToSign b * Real.cos θ := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl
  · rw [bitToSign_zero, mul_one, Real.sin_add_pi_div_two]
    ring
  · rw [bitToSign_one, mul_neg_one, ← sub_eq_add_neg, Real.sin_sub_pi_div_two]
    ring

/-- Simultaneous closed-form evaluation of `cos` and `sin` on `(π/2) ∑_{j ∈ P} x_j` for all
    `x ∈ {±1}^d` and every subset `P ⊆ Fin d`. -/
theorem cos_sin_supportWeights (P : Finset (Fin d)) (x : Fin d → ZMod 2) :
    (Real.cos ((Real.pi / 2) * ∑ j ∈ P, embedBool x j) =
      if Even P.card then (-1 : ℝ) ^ (P.card / 2) * walshChar P x else 0) ∧
    (Real.sin ((Real.pi / 2) * ∑ j ∈ P, embedBool x j) =
      if Odd P.card then (-1 : ℝ) ^ (P.card / 2) * walshChar P x else 0) := by
  induction P using Finset.induction_on with
  | empty =>
    simp [walshChar_empty]
  | insert a s ha ih =>
    obtain ⟨ihc, ihs⟩ := ih
    have hsum : (Real.pi / 2) * ∑ j ∈ insert a s, embedBool x j =
        (Real.pi / 2) * ∑ j ∈ s, embedBool x j + (Real.pi / 2) * bitToSign (x a) := by
      rw [Finset.sum_insert ha]
      simp only [embedBool]
      ring
    have hcard : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem ha
    have hwalsh : walshChar (insert a s) x = bitToSign (x a) * walshChar s x := by
      unfold walshChar
      rw [Finset.prod_insert ha]
      rfl
    rw [hsum, cos_add_pi_div_two_mul_bitToSign, sin_add_pi_div_two_mul_bitToSign,
      ihc, ihs, hcard, hwalsh]
    rcases Nat.even_or_odd s.card with hev | hodd
    · have hne_odd : ¬Odd s.card := Nat.not_odd_iff_even.mpr hev
      have hsucc_odd : Odd (s.card + 1) := hev.add_one
      have hsucc_ne_even : ¬Even (s.card + 1) := Nat.not_even_iff_odd.mpr hsucc_odd
      have hdiv : (s.card + 1) / 2 = s.card / 2 := by
        obtain ⟨m, hm⟩ := hev
        omega
      simp only [hev, hne_odd, hsucc_odd, hsucc_ne_even, ite_true, ite_false, hdiv]
      constructor <;> ring
    · have hne_even : ¬Even s.card := Nat.not_even_iff_odd.mpr hodd
      have hsucc_even : Even (s.card + 1) := hodd.add_one
      have hsucc_ne_odd : ¬Odd (s.card + 1) := Nat.not_odd_iff_even.mpr hsucc_even
      have hdiv : (s.card + 1) / 2 = s.card / 2 + 1 := by
        obtain ⟨m, hm⟩ := hodd
        omega
      simp only [hodd, hne_even, hsucc_even, hsucc_ne_odd, ite_true, ite_false, hdiv, pow_succ]
      constructor <;> ring

/-- Exact derivative identity: on any `{0, π/2}`-supported weight row `supportWeights P`,
    `σ'(w_P · x) = (-1)^(|P| / 2) χ_P(x)` identically for every `x ∈ {±1}^d`. -/
theorem staircaseAct_deriv_supportWeights (P : Finset (Fin d)) (x : Fin d → ZMod 2) :
    deriv staircaseAct.σ (∑ j : Fin d, supportWeights P j * embedBool x j) =
      (-1 : ℝ) ^ (P.card / 2) * walshChar P x := by
  rw [deriv_staircaseAct, dot_supportWeights_embedBool]
  obtain ⟨hc, hs⟩ := cos_sin_supportWeights P x
  rw [hc, hs]
  rcases Nat.even_or_odd P.card with hev | hodd
  · have hne : ¬Odd P.card := Nat.not_odd_iff_even.mpr hev
    simp [hev, hne]
  · have hne : ¬Even P.card := Nat.not_even_iff_odd.mpr hodd
    simp [hodd, hne]

/-- Exact activation value identity: on any `{0, π/2}`-supported weight row `supportWeights P`,
    `σ(w_P · x) = (-1)^((|P| + 1) / 2 + 1) χ_P(x)` identically for every `x ∈ {±1}^d`. -/
theorem staircaseAct_val_supportWeights (P : Finset (Fin d)) (x : Fin d → ZMod 2) :
    staircaseAct.σ (∑ j : Fin d, supportWeights P j * embedBool x j) =
      (-1 : ℝ) ^ ((P.card + 1) / 2 + 1) * walshChar P x := by
  change Real.sin _ - Real.cos _ = _
  rw [dot_supportWeights_embedBool]
  obtain ⟨hc, hs⟩ := cos_sin_supportWeights P x
  rw [hc, hs]
  rcases Nat.even_or_odd P.card with hev | hodd
  · have hne : ¬Odd P.card := Nat.not_odd_iff_even.mpr hev
    have hdiv : (P.card + 1) / 2 + 1 = P.card / 2 + 1 := by
      obtain ⟨m, hm⟩ := hev
      omega
    simp only [hev, hne, ite_true, ite_false, hdiv, pow_succ]
    ring
  · have hne : ¬Even P.card := Nat.not_even_iff_odd.mpr hodd
    have hdiv : (P.card + 1) / 2 + 1 = P.card / 2 + 2 := by
      obtain ⟨m, hm⟩ := hodd
      omega
    simp only [hodd, hne, ite_true, ite_false, hdiv, pow_succ]
    ring

/-! ### Leap-1 Staircase Parity Task (Abbe–Boix-Adserà–Misiakiewicz) -/

/-- The prefix of length `r` (first `r` coordinates `s 0, ..., s (r - 1)`) of an ordered support
    `s : Fin k ↪ Fin d`. -/
def prefixFinset {k : ℕ} (s : Fin k ↪ Fin d) (r : ℕ) : Finset (Fin d) :=
  (Finset.univ.filter fun t : Fin k => t.val < r).image s

/-- The full support set `S = {s 0, ..., s (k - 1)}` of an ordered `k`-staircase. -/
def staircaseSupport {k : ℕ} (s : Fin k ↪ Fin d) : Finset (Fin d) :=
  Finset.univ.image s

/-- The Abbe–Boix-Adserà–Misiakiewicz leap-1 staircase target of degree `k` on `{±1}^d`:
    `f_{s, α}(x) = ∑_{r : Fin k} α r * ∏_{t ≤ r} x_{s t}`. -/
def staircaseTarget {k : ℕ} (s : Fin k ↪ Fin d) (α : Fin k → ℝ) (x : Fin d → ZMod 2) : ℝ :=
  ∑ r : Fin k, α r * walshChar (prefixFinset s (r.val + 1)) x

theorem mem_prefixFinset_iff {k : ℕ} (s : Fin k ↪ Fin d) (r : ℕ) (j : Fin d) :
    j ∈ prefixFinset s r ↔ ∃ t : Fin k, t.val < r ∧ s t = j := by
  simp [prefixFinset]

theorem prefixFinset_zero {k : ℕ} (s : Fin k ↪ Fin d) :
    prefixFinset s 0 = ∅ := by
  ext j
  simp [mem_prefixFinset_iff]

theorem prefixFinset_full {k : ℕ} (s : Fin k ↪ Fin d) :
    prefixFinset s k = staircaseSupport s := by
  ext j
  simp only [mem_prefixFinset_iff, staircaseSupport, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨t, _, ht⟩ => ⟨t, ht⟩, fun ⟨t, ht⟩ => ⟨t, t.isLt, ht⟩⟩

theorem prefixFinset_succ {k : ℕ} (s : Fin k ↪ Fin d) (r : Fin k) :
    prefixFinset s (r.val + 1) = insert (s r) (prefixFinset s r.val) := by
  ext j
  simp only [mem_prefixFinset_iff, Finset.mem_insert]
  constructor
  · rintro ⟨t, ht, rfl⟩
    by_cases heq : t.val = r.val
    · left
      exact congrArg s (Fin.ext heq)
    · right
      exact ⟨t, by omega, rfl⟩
  · rintro (rfl | ⟨t, ht, rfl⟩)
    · exact ⟨r, Nat.lt_succ_self r.val, rfl⟩
    · exact ⟨t, Nat.lt_succ_of_lt ht, rfl⟩

theorem notMem_prefixFinset_self {k : ℕ} (s : Fin k ↪ Fin d) (r : Fin k) :
    s r ∉ prefixFinset s r.val := by
  rw [mem_prefixFinset_iff]
  rintro ⟨t, ht, hst⟩
  have htr : t = r := s.injective hst
  subst htr
  omega

theorem card_prefixFinset {k : ℕ} (s : Fin k ↪ Fin d) {r : ℕ} (hr : r ≤ k) :
    (prefixFinset s r).card = r := by
  induction r with
  | zero => simp [prefixFinset_zero]
  | succ r ih =>
    have hrk : r < k := Nat.lt_of_succ_le hr
    rw [prefixFinset_succ s ⟨r, hrk⟩, Finset.card_insert_of_notMem (notMem_prefixFinset_self s ⟨r, hrk⟩),
      ih (Nat.le_of_lt hrk)]

theorem card_staircaseSupport {k : ℕ} (s : Fin k ↪ Fin d) :
    (staircaseSupport s).card = k := by
  rw [← prefixFinset_full s]
  exact card_prefixFinset s le_rfl

theorem prefixFinset_injective {k : ℕ} (s : Fin k ↪ Fin d) :
    Function.Injective (fun r : Fin k => prefixFinset s (r.val + 1)) := by
  intro r₁ r₂ h
  have hc := congrArg Finset.card h
  rw [card_prefixFinset s (Nat.succ_le_of_lt r₁.isLt),
    card_prefixFinset s (Nat.succ_le_of_lt r₂.isLt)] at hc
  exact Fin.ext (Nat.succ.inj hc)

theorem staircaseTarget_junta {k : ℕ} (s : Fin k ↪ Fin d) (α : Fin k → ℝ) :
    Task.Junta (staircaseSupport s) (staircaseTarget s α) := by
  intro x x' hxx'
  unfold staircaseTarget
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1
  unfold walshChar
  refine Finset.prod_congr rfl fun j hj => ?_
  have hjS : j ∈ staircaseSupport s := by
    rw [mem_prefixFinset_iff] at hj
    obtain ⟨t, _, rfl⟩ := hj
    exact Finset.mem_image_of_mem s (Finset.mem_univ t)
  simp [embedBool, hxx' j hjS]

theorem abs_staircaseTarget_le {k : ℕ} (s : Fin k ↪ Fin d) (α : Fin k → ℝ)
    (x : Fin d → ZMod 2) :
    |staircaseTarget s α x| ≤ ∑ r : Fin k, |α r| := by
  unfold staircaseTarget
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun r _ => ?_
  rw [abs_mul, abs_walshChar, mul_one]

/-- Exact population correlation of the staircase target with the stage-`r` activation derivative
    times coordinate `j`:
    - For the next undiscovered coordinate `j = s r`, correlation is `± α r`.
    - For EVERY other undiscovered coordinate `j ∉ prefixFinset s (r.val + 1)`, correlation is
      **identically `0`**! -/
theorem staircase_stage_correlation_exact {k : ℕ} (s : Fin k ↪ Fin d) (α : Fin k → ℝ)
    (r : Fin k) (j : Fin d) (hj : j ∉ prefixFinset s r.val) :
    cubeExpect (fun x =>
      staircaseTarget s α x *
        deriv staircaseAct.σ (∑ u : Fin d, supportWeights (prefixFinset s r.val) u * embedBool x u) *
        embedBool x j) =
      if j = s r then (-1 : ℝ) ^ (r.val / 2) * α r else 0 := by
  have hcard : (prefixFinset s r.val).card = r.val := card_prefixFinset s (Nat.le_of_lt r.isLt)
  have hrew : ∀ x : Fin d → ZMod 2,
      staircaseTarget s α x *
        deriv staircaseAct.σ (∑ u : Fin d, supportWeights (prefixFinset s r.val) u * embedBool x u) *
        embedBool x j =
      ∑ m : Fin k, ((-1 : ℝ) ^ (r.val / 2) * α m) *
        (walshChar (prefixFinset s (m.val + 1)) x *
          walshChar (insert j (prefixFinset s r.val)) x) := by
    intro x
    rw [staircaseAct_deriv_supportWeights, hcard]
    unfold staircaseTarget
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hins : walshChar (insert j (prefixFinset s r.val)) x =
        embedBool x j * walshChar (prefixFinset s r.val) x := by
      unfold walshChar
      exact Finset.prod_insert hj
    rw [hins]
    ring
  simp_rw [hrew]
  rw [cubeExpect_sum]
  simp_rw [cubeExpect_mul_const, walshChar_orthonormal]
  by_cases hjs : j = s r
  · subst hjs
    rw [ite_eq_left rfl, ← prefixFinset_succ s r]
    rw [Finset.sum_eq_single r]
    · simp
    · intro m _ hm
      have hne : prefixFinset s (m.val + 1) ≠ prefixFinset s (r.val + 1) :=
        fun h => hm (prefixFinset_injective s h)
      simp [hne]
    · intro hr
      exact absurd (Finset.mem_univ r) hr
  · rw [ite_eq_right (fun h => hjs h)]
    refine Finset.sum_eq_zero fun m _ => ?_
    have hne : prefixFinset s (m.val + 1) ≠ insert j (prefixFinset s r.val) := by
      intro heq
      have hcm := congrArg Finset.card heq
      rw [card_prefixFinset s (Nat.succ_le_of_lt m.isLt), Finset.card_insert_of_notMem hj, hcard] at hcm
      have hmr : m = r := Fin.ext (Nat.succ.inj hcm)
      subst hmr
      rw [prefixFinset_succ s m] at heq
      have hmem : s m ∈ insert j (prefixFinset s m.val) := by
        rw [← heq]
        exact Finset.mem_insert_self (s m) _
      rcases Finset.mem_insert.mp hmem with hsm | hsm
      · exact hjs hsm.symm
      · exact notMem_prefixFinset_self s m hsm
    simp [hne]

/-- Exact population correlation of the staircase target with the learned `r`-th hidden neuron
    activation `σ(w_{P_{r+1}} · x)`: equals `(-1)^((r + 2) / 2 + 1) * α r`. -/
theorem staircase_readout_correlation_exact {k : ℕ} (s : Fin k ↪ Fin d) (α : Fin k → ℝ)
    (r : Fin k) :
    cubeExpect (fun x =>
      staircaseTarget s α x *
        staircaseAct.σ (∑ u : Fin d, supportWeights (prefixFinset s (r.val + 1)) u * embedBool x u)) =
      (-1 : ℝ) ^ ((r.val + 2) / 2 + 1) * α r := by
  have hcard : (prefixFinset s (r.val + 1)).card = r.val + 1 :=
    card_prefixFinset s (Nat.succ_le_of_lt r.isLt)
  have hrew : ∀ x : Fin d → ZMod 2,
      staircaseTarget s α x *
        staircaseAct.σ (∑ u : Fin d, supportWeights (prefixFinset s (r.val + 1)) u * embedBool x u) =
      ∑ m : Fin k, ((-1 : ℝ) ^ ((r.val + 2) / 2 + 1) * α m) *
        (walshChar (prefixFinset s (m.val + 1)) x *
          walshChar (prefixFinset s (r.val + 1)) x) := by
    intro x
    rw [staircaseAct_val_supportWeights, hcard]
    unfold staircaseTarget
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  simp_rw [hrew]
  rw [cubeExpect_sum]
  simp_rw [cubeExpect_mul_const, walshChar_orthonormal]
  rw [Finset.sum_eq_single r]
  · simp
  · intro m _ hm
    have hne : prefixFinset s (m.val + 1) ≠ prefixFinset s (r.val + 1) :=
      fun h => hm (prefixFinset_injective s h)
    simp [hne]
  · intro hr
    exact absurd (Finset.mem_univ r) hr

/-- For any odd `k`, the unit leap-1 staircase `α_r = 1` evaluates to an odd integer on every
    Boolean input `x ∈ {±1}^d`, hence enjoys uniform margin `|f(x)| ≥ 1` everywhere. -/
theorem odd_unit_staircase_margin_ge_one {k : ℕ} (hk : Odd k) (s : Fin k ↪ Fin d)
    (x : Fin d → ZMod 2) :
    1 ≤ |staircaseTarget s (fun _ => 1) x| := by
  have hwalsh_int : ∀ S : Finset (Fin d), ∃ z : ℤ, Odd z ∧ walshChar S x = (z : ℝ) := by
    intro S
    rw [walshChar_eq_parity_target]
    rcases zmod2_eq_zero_or_one (Assumptions.Instances.Parity.target d S x) with h0 | h1
    · rw [h0, bitToSign_zero]
      exact ⟨1, ⟨0, by omega⟩, by norm_num⟩
    · rw [h1, bitToSign_one]
      exact ⟨-1, ⟨-1, by omega⟩, by norm_num⟩
  choose z hz_odd hz_eq using fun r : Fin k => hwalsh_int (prefixFinset s (r.val + 1))
  have hsum_eq : staircaseTarget s (fun _ => 1) x = ((∑ r : Fin k, z r : ℤ) : ℝ) := by
    unfold staircaseTarget
    push_cast
    refine Finset.sum_congr rfl fun r _ => by rw [one_mul, hz_eq r]
  have hsum_odd : Odd (∑ r : Fin k, z r) := by
    have hmod : (∑ r : Fin k, z r) % 2 = (k : ℤ) % 2 := by
      rw [Finset.sum_int_mod]
      have hterm : ∀ r ∈ (Finset.univ : Finset (Fin k)), z r % 2 = 1 := fun r _ =>
        Int.odd_iff.mp (hz_odd r)
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    have hk_int : Odd (k : ℤ) := by
      obtain ⟨m, rfl⟩ := hk
      exact ⟨m, by push_cast; ring⟩
    rw [Int.odd_iff, hmod]
    exact Int.odd_iff.mp hk_int
  have hne0 : (∑ r : Fin k, z r) ≠ 0 := by
    intro h0
    have h1 := Int.odd_iff.mp hsum_odd
    rw [h0] at h1
    omega
  have habs_int : (1 : ℤ) ≤ |∑ r : Fin k, z r| := Int.one_le_abs hne0
  rw [hsum_eq, ← Int.cast_abs]
  exact_mod_cast habs_int

end HypercubeWalsh

/-! ## Section 3: Exact `HasDerivAt` Empirical Gradients, S-Blind Training & Permutation Equivariance -/

section EmpiricalGradientsAndAlgorithm

variable {d m n : ℕ}

/-- Empirical half-squared loss of `TwoLayerNet d m` on a finite Boolean dataset
    `D : Fin n → (Fin d → ZMod 2) × ℝ`. -/
def empLoss (D : Fin n → (Fin d → ZMod 2) × ℝ) (net : TwoLayerNet d m) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, FeatureStep.sampleLoss (net.forward (embedBool (D i).1)) (D i).2

/-- Replace one readout weight `W₂ 0 r` of `TwoLayerNet d m`. -/
def replaceW2 (net : TwoLayerNet d m) (r : Fin m) (t : ℝ) : TwoLayerNet d m :=
  { net with W₂ := fun a b => if a = 0 ∧ b = r then t else net.W₂ a b }

/-- Analytical first-layer partial derivative `∂ empLoss / ∂ W₁_{a, j}`. -/
def empLossGradW1 (D : Fin n → (Fin d → ZMod 2) × ℝ) (net : TwoLayerNet d m)
    (a : Fin m) (j : Fin d) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n,
    FeatureStep.outputResidual net (embedBool (D i).1) (D i).2 *
      net.W₂ 0 a * deriv net.act.σ (FeatureStep.preactivation net (embedBool (D i).1) a) *
      embedBool (D i).1 j

/-- Analytical readout partial derivative `∂ empLoss / ∂ W₂_{0, r}`. -/
def empLossGradW2 (D : Fin n → (Fin d → ZMod 2) × ℝ) (net : TwoLayerNet d m) (r : Fin m) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n,
    FeatureStep.outputResidual net (embedBool (D i).1) (D i).2 *
      net.act.σ (FeatureStep.preactivation net (embedBool (D i).1) r)

/-- Genuine calculus verification (`HasDerivAt`) of `empLossGradW1` via
    `OpenTheory.FeatureStep.loss_hasDerivAt_entry`. -/
theorem empLoss_hasDerivAt_W1 (D : Fin n → (Fin d → ZMod 2) × ℝ)
    (net : TwoLayerNet d m) (a : Fin m) (j : Fin d) :
    HasDerivAt (fun t => empLoss D (FeatureStep.replaceEntry net a j t))
      (empLossGradW1 D net a j) (net.W₁ a j) := by
  unfold empLoss empLossGradW1
  have hsum : HasDerivAt
      (fun t => ∑ i : Fin n,
        FeatureStep.sampleLoss ((FeatureStep.replaceEntry net a j t).forward (embedBool (D i).1)) (D i).2)
      (∑ i : Fin n,
        FeatureStep.outputResidual net (embedBool (D i).1) (D i).2 *
          net.W₂ 0 a * deriv net.act.σ (FeatureStep.preactivation net (embedBool (D i).1) a) *
          embedBool (D i).1 j)
      (net.W₁ a j) :=
    HasDerivAt.fun_sum fun i _ =>
      FeatureStep.loss_hasDerivAt_entry net (embedBool (D i).1) (D i).2 a j
  exact HasDerivAt.const_mul (n : ℝ)⁻¹ hsum

theorem replaceW2_self (net : TwoLayerNet d m) (r : Fin m) :
    replaceW2 net r (net.W₂ 0 r) = net := by
  cases net
  simp only [replaceW2]
  congr
  ext a b
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rfl
  · rfl

theorem forward_replaceW2 (net : TwoLayerNet d m) (r : Fin m) (t : ℝ) (x : Fin d → ℝ) :
    (replaceW2 net r t).forward x =
      net.forward x + (t - net.W₂ 0 r) * net.act.σ (FeatureStep.preactivation net x r) := by
  unfold TwoLayerNet.forward replaceW2 FeatureStep.preactivation
  dsimp only
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
  have hsum := Finset.sum_eq_single (s := Finset.univ) r
    (f := fun k => (if (0 : Fin 1) = 0 ∧ k = r then t else net.W₂ 0 k) *
        net.act.σ (∑ j : Fin d, net.W₁ k j * x j) -
      net.W₂ 0 k * net.act.σ (∑ j : Fin d, net.W₁ k j * x j))
    (fun k _ hk => by
      rw [ite_eq_right (fun h => hk h.2)]
      ring)
    (fun h => absurd (Finset.mem_univ r) h)
  rw [hsum, ite_eq_left ⟨rfl, rfl⟩]
  ring

theorem forward_hasDerivAt_W2 (net : TwoLayerNet d m) (r : Fin m) (x : Fin d → ℝ) :
    HasDerivAt (fun t => (replaceW2 net r t).forward x)
      (net.act.σ (FeatureStep.preactivation net x r)) (net.W₂ 0 r) := by
  have hfun : (fun t => (replaceW2 net r t).forward x) =
      fun t => net.forward x + (t - net.W₂ 0 r) * net.act.σ (FeatureStep.preactivation net x r) := by
    ext t
    exact forward_replaceW2 net r t x
  rw [hfun]
  have hsub : HasDerivAt (fun t => t - net.W₂ 0 r) 1 (net.W₂ 0 r) :=
    HasDerivAt.sub_const (net.W₂ 0 r) (hasDerivAt_id (net.W₂ 0 r))
  have hmul : HasDerivAt (fun t => (t - net.W₂ 0 r) * net.act.σ (FeatureStep.preactivation net x r))
      (net.act.σ (FeatureStep.preactivation net x r)) (net.W₂ 0 r) := by
    simpa using HasDerivAt.mul_const hsub (net.act.σ (FeatureStep.preactivation net x r))
  exact HasDerivAt.const_add (net.forward x) hmul

/-- Genuine calculus verification (`HasDerivAt`) of `empLossGradW2` on the readout layer. -/
theorem empLoss_hasDerivAt_W2 (D : Fin n → (Fin d → ZMod 2) × ℝ)
    (net : TwoLayerNet d m) (r : Fin m) :
    HasDerivAt (fun t => empLoss D (replaceW2 net r t))
      (empLossGradW2 D net r) (net.W₂ 0 r) := by
  unfold empLoss empLossGradW2
  have hterm : ∀ i : Fin n, HasDerivAt
      (fun t => FeatureStep.sampleLoss ((replaceW2 net r t).forward (embedBool (D i).1)) (D i).2)
      (FeatureStep.outputResidual net (embedBool (D i).1) (D i).2 *
        net.act.σ (FeatureStep.preactivation net (embedBool (D i).1) r))
      (net.W₂ 0 r) := by
    intro i
    have hf := forward_hasDerivAt_W2 net r (embedBool (D i).1)
    have hpt : (replaceW2 net r (net.W₂ 0 r)).forward (embedBool (D i).1) =
        net.forward (embedBool (D i).1) :=
      congrArg (fun M : TwoLayerNet d m => M.forward (embedBool (D i).1)) (replaceW2_self net r)
    have hs : HasDerivAt (fun z => FeatureStep.sampleLoss z (D i).2)
        (FeatureStep.outputResidual net (embedBool (D i).1) (D i).2)
        (net.forward (embedBool (D i).1)) := by
      simpa [FeatureStep.outputResidual] using
        FeatureStep.sampleLoss_hasDerivAt (D i).2 (net.forward (embedBool (D i).1))
    have hcomp := HasDerivAt.comp_of_eq (net.W₂ 0 r) hs hf hpt.symm
    simpa [Function.comp_def] using hcomp
  exact HasDerivAt.const_mul (n : ℝ)⁻¹ (HasDerivAt.fun_sum fun i _ => hterm i)

/-- Symmetrized 2-neuron probe network (width `2`, mirrored readouts `+1/2, -1/2`, zero initial
    forward output on every input, matching `FeatureLearningAdvantage`). -/
def probeNet (w : Fin d → ℝ) : TwoLayerNet d 2 where
  W₁ := fun _ j => w j
  W₂ := fun _ i => if i = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)
  act := staircaseAct

theorem probeNet_forward_zero (w : Fin d → ℝ) (x : Fin d → ℝ) :
    (probeNet w).forward x = 0 := by
  unfold TwoLayerNet.forward probeNet
  simp [Fin.sum_univ_two]

/-- Connection to `FeatureLearningAdvantage`: a single-sample feature-learning step with rate
    `featureLearningRate 2 = 2` on `probeNet (supportWeights P)` moves the probe preactivation
    by the exact width-independent shift `y * (-1)^(|P| / 2) * χ_P(x) * d`. -/
theorem probeNet_singleSample_preactivation_shift (P : Finset (Fin d)) (x : Fin d → ZMod 2) (y : ℝ) :
    FeatureStep.preactivation
        (FeatureStep.afterFirstLayerStep (probeNet (supportWeights P)) (embedBool x) y
          (FeatureStep.featureLearningRate 2))
        (embedBool x) 0 -
      FeatureStep.preactivation (probeNet (supportWeights P)) (embedBool x) 0 =
      y * ((-1 : ℝ) ^ (P.card / 2) * walshChar P x) * (d : ℝ) := by
  have h := FeatureLearningAdvantage.feature_learning_preactivation_shift_exact (hm := by norm_num)
    (net := probeNet (supportWeights P)) (x := embedBool x) (y := y)
    (α := (-1 : ℝ) ^ (P.card / 2) * walshChar P x)
    (s := fun i : Fin 2 => if i = 0 then (1 : ℝ) else -1) (i := 0)
    (hf0 := probeNet_forward_zero (supportWeights P) (embedBool x))
    (hW₂ := by simp [probeNet])
    (hσ := by
      change deriv staircaseAct.σ (∑ j : Fin d, supportWeights P j * embedBool x j) = _
      exact staircaseAct_deriv_supportWeights P x)
  simpa [inputEnergy_embedBool] using h

/-- Negative empirical gradient step in coordinate `j` using the width-independent feature-learning
    rate `FeatureStep.featureLearningRate 2 = 2`. -/
def empGradStepCoord (D : Fin n → (Fin d → ZMod 2) × ℝ) (w : Fin d → ℝ) (j : Fin d) : ℝ :=
  -FeatureStep.featureLearningRate 2 * empLossGradW1 D (probeNet w) 0 j

theorem empGradStepCoord_eq (D : Fin n → (Fin d → ZMod 2) × ℝ) (w : Fin d → ℝ) (j : Fin d) :
    empGradStepCoord D w j =
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        (D i).2 * deriv staircaseAct.σ (∑ u : Fin d, w u * embedBool (D i).1 u) *
          embedBool (D i).1 j := by
  unfold empGradStepCoord empLossGradW1 FeatureStep.outputResidual FeatureStep.preactivation
  have hlr : FeatureStep.featureLearningRate 2 = (2 : ℝ) := by
    simp [FeatureStep.featureLearningRate]
  have hW2 : (probeNet w).W₂ 0 0 = (1 / 2 : ℝ) := by simp [probeNet]
  have hW1 : ∀ u, (probeNet w).W₁ 0 u = w u := fun _ => rfl
  have hact : (probeNet w).act = staircaseAct := rfl
  rw [hlr, hW2, hact]
  simp_rw [probeNet_forward_zero, zero_sub, hW1]
  have hterm : ∀ i : Fin n,
      -(D i).2 * (1 / 2 : ℝ) * deriv staircaseAct.σ (∑ u : Fin d, w u * embedBool (D i).1 u) *
        embedBool (D i).1 j =
      (-(1 / 2 : ℝ)) *
        ((D i).2 * deriv staircaseAct.σ (∑ u : Fin d, w u * embedBool (D i).1 u) *
          embedBool (D i).1 j) := fun i => by ring
  simp_rw [hterm, ← Finset.mul_sum]
  ring

/-- Raw un-thresholded 1-step empirical GD first-layer weight vector from S-blind zero init. -/
def rawOneStepW1 (D : Fin n → (Fin d → ZMod 2) × ℝ) : Fin d → ℝ :=
  fun j => empGradStepCoord D (fun _ => 0) j

theorem rawOneStepW1_eq (D : Fin n → (Fin d → ZMod 2) × ℝ) (j : Fin d) :
    rawOneStepW1 D j = (n : ℝ)⁻¹ * ∑ i : Fin n, (D i).2 * embedBool (D i).1 j := by
  unfold rawOneStepW1
  rw [empGradStepCoord_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have h0 : (∑ u : Fin d, (0 : ℝ) * embedBool (D i).1 u) = 0 := by simp
  rw [h0, deriv_staircaseAct, Real.cos_zero, Real.sin_zero, add_zero, mul_one]

/-- One round of S-blind thresholded-normalized empirical gradient feature discovery:
    already-active coordinates stay locked at `π / 2`, while inactive coordinates whose empirical
    gradient magnitude exceeds `τ` activate to `π / 2`. -/
def discoverStep (D : Fin n → (Fin d → ZMod 2) × ℝ) (τ : ℝ) (w : Fin d → ℝ) : Fin d → ℝ :=
  fun j =>
    if w j ≠ 0 then w j
    else if τ < |empGradStepCoord D w j| then Real.pi / 2
    else 0

/-- First-layer feature vector after `r` S-blind gradient discovery rounds from zero init `0`. -/
def learnedWeightsAfter (D : Fin n → (Fin d → ZMod 2) × ℝ) (τ : ℝ) : ℕ → (Fin d → ℝ)
  | 0 => fun _ => 0
  | r + 1 => discoverStep D τ (learnedWeightsAfter D τ r)

/-- Assembled `k × d` learned first-layer weight matrix: neuron `r` holds the feature row after
    `r + 1` discovery rounds. -/
def learnedW1 (k : ℕ) (D : Fin n → (Fin d → ZMod 2) × ℝ) (τ : ℝ) : Matrix (Fin k) (Fin d) ℝ :=
  fun r j => learnedWeightsAfter D τ (r.val + 1) j

/-- Intermediate network with learned first layer `learnedW1` and zero-initialized readout `W₂ = 0`. -/
def learnedBackboneNet (k : ℕ) (D : Fin n → (Fin d → ZMod 2) × ℝ) (τ : ℝ) : TwoLayerNet d k where
  W₁ := learnedW1 k D τ
  W₂ := 0
  act := staircaseAct

theorem learnedBackboneNet_forward_zero (k : ℕ) (D : Fin n → (Fin d → ZMod 2) × ℝ) (τ : ℝ)
    (x : Fin d → ℝ) :
    (learnedBackboneNet k D τ).forward x = 0 := by
  unfold TwoLayerNet.forward learnedBackboneNet
  simp

/-- Readout weights obtained by one exact empirical `HasDerivAt` gradient descent step
    (learning rate `1`) from `W₂ = 0` on the **learned** (non-oracle) hidden features. -/
def learnedW2 (k : ℕ) (D : Fin n → (Fin d → ZMod 2) × ℝ) (τ : ℝ) : Matrix (Fin 1) (Fin k) ℝ :=
  fun _ r => 0 - 1 * empLossGradW2 D (learnedBackboneNet k D τ) r

theorem learnedW2_eq (k : ℕ) (D : Fin n → (Fin d → ZMod 2) × ℝ) (τ : ℝ) (r : Fin k) :
    learnedW2 k D τ 0 r =
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        (D i).2 *
          staircaseAct.σ (∑ u : Fin d, learnedW1 k D τ r u * embedBool (D i).1 u) := by
  unfold learnedW2 empLossGradW2 FeatureStep.outputResidual FeatureStep.preactivation
  simp only [learnedBackboneNet_forward_zero, zero_sub, one_mul, neg_mul, Finset.sum_neg_distrib,
    mul_neg, neg_neg]
  rfl

/-- End-to-end trained width-`k` 2-layer neural network (`OpenTheory.TwoLayerNet d k`), trained
    purely from `D` via `k` S-blind first-layer empirical GD steps followed by 1 empirical readout
    GD step. -/
def trainedStaircaseNet (k : ℕ) (D : Fin n → (Fin d → ZMod 2) × ℝ) (τ : ℝ) : TwoLayerNet d k where
  W₁ := learnedW1 k D τ
  W₂ := learnedW2 k D τ
  act := staircaseAct

/-! ### Formal S-Blindness Certificate (Exact Coordinate-Permutation Equivariance) -/

/-- Permute the `d` coordinates of a Boolean input by `π : Equiv.Perm (Fin d)`. -/
def permuteInput (π : Equiv.Perm (Fin d)) (x : Fin d → ZMod 2) : Fin d → ZMod 2 :=
  fun j => x (π j)

/-- Permute the `d` input coordinates of every example in a finite dataset `D`. -/
def permuteDataset (π : Equiv.Perm (Fin d)) (D : Fin n → (Fin d → ZMod 2) × ℝ) :
    Fin n → (Fin d → ZMod 2) × ℝ :=
  fun i => (permuteInput π (D i).1, (D i).2)

theorem empGradStepCoord_permute (π : Equiv.Perm (Fin d))
    (D : Fin n → (Fin d → ZMod 2) × ℝ) (w : Fin d → ℝ) (j : Fin d) :
    empGradStepCoord (permuteDataset π D) (fun u => w (π u)) j =
      empGradStepCoord D w (π j) := by
  rw [empGradStepCoord_eq, empGradStepCoord_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hdot : (∑ u : Fin d, w (π u) * embedBool (permuteInput π (D i).1) u) =
      ∑ u : Fin d, w u * embedBool (D i).1 u :=
    Equiv.sum_comp π (fun u => w u * embedBool (D i).1 u)
  simp only [permuteDataset, hdot]
  rfl

theorem learnedWeightsAfter_permute (π : Equiv.Perm (Fin d))
    (D : Fin n → (Fin d → ZMod 2) × ℝ) (τ : ℝ) (r : ℕ) :
    learnedWeightsAfter (permuteDataset π D) τ r =
      fun j => learnedWeightsAfter D τ r (π j) := by
  induction r with
  | zero =>
    funext j
    rfl
  | succ r ih =>
    funext j
    unfold learnedWeightsAfter discoverStep
    rw [ih, empGradStepCoord_permute]

/-- **Formal S-Blindness Certificate**: for EVERY coordinate permutation `π ∈ Perm (Fin d)`,
    EVERY finite dataset `D`, and EVERY Boolean input `x`, permuting input coordinates commutes
    identically with training and inference of `trainedStaircaseNet`. Hence no support `S` or
    coordinate ordering is hardcoded anywhere in the architecture, init, or optimizer. -/
theorem trainedStaircaseNet_permute_equivariant (k : ℕ) (π : Equiv.Perm (Fin d))
    (D : Fin n → (Fin d → ZMod 2) × ℝ) (τ : ℝ) (x : Fin d → ZMod 2) :
    (trainedStaircaseNet k (permuteDataset π D) τ).forward (embedBool (permuteInput π x)) =
      (trainedStaircaseNet k D τ).forward (embedBool x) := by
  unfold TwoLayerNet.forward trainedStaircaseNet
  dsimp only
  refine Finset.sum_congr rfl fun r _ => ?_
  have hW1 : ∀ u : Fin d, learnedW1 k (permuteDataset π D) τ r u = learnedW1 k D τ r (π u) := by
    intro u
    unfold learnedW1
    rw [learnedWeightsAfter_permute]
  have hdot : ∀ z : Fin d → ZMod 2,
      (∑ u : Fin d, learnedW1 k (permuteDataset π D) τ r u * embedBool (permuteInput π z) u) =
        ∑ u : Fin d, learnedW1 k D τ r u * embedBool z u := by
    intro z
    simp_rw [hW1]
    exact Equiv.sum_comp π (fun u => learnedW1 k D τ r u * embedBool z u)
  have hW2 : learnedW2 k (permuteDataset π D) τ 0 r = learnedW2 k D τ 0 r := by
    rw [learnedW2_eq, learnedW2_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [permuteDataset, hdot]
  rw [hW2, hdot]

end EmpiricalGradientsAndAlgorithm

/-! ## Section 4: Finite-Sample Uniform Hoeffding, Support Recovery & End-to-End Generalization -/

section FiniteSampleGeneralization

/-- **Two-Sided Uniform Hoeffding Concentration for Bounded Families**:
    for any probability law `D` and any finite family `models` of measurable `[-M, M]`-valued
    functions, the empirical mean on `n ≥ 1` IID draws deviates from the population mean by more
    than `t > 0` for some member with probability at most `2 |models| exp(-n t² / (2 M²))`.
    Derived directly from `StatLean.StatisticalLearning.finiteClass_measure_uniformDeviation_le`. -/
theorem uniform_hoeffding_bounded {Z H : Type*} [MeasurableSpace Z]
    (D : Measure Z) [IsProbabilityMeasure D]
    {n : ℕ} (models : Finset H) (g : H → Z → ℝ) {M t : ℝ}
    (hM : 0 < M) (hbound : ∀ h ∈ models, ∀ z, |g h z| ≤ M)
    (hmeas : ∀ h ∈ models, Measurable (g h))
    (hn : 1 ≤ n) (ht : 0 < t) :
    StatLean.StatisticalLearning.sampleLaw D n
      {s | ∃ h ∈ models, t < |(n : ℝ)⁻¹ * (∑ i : Fin n, g h (s i)) - ∫ z, g h z ∂D|} ≤
      ENNReal.ofReal (2 * (models.card : ℝ) * Real.exp (-(n : ℝ) * t ^ 2 / (2 * M ^ 2))) := by
  let loss : H → Z → ℝ := fun h z => (g h z + M) / (2 * M)
  have h2M : 0 < 2 * M := by linarith
  have hrange : ∀ h ∈ models, ∀ z, loss h z ∈ Set.Icc (0 : ℝ) 1 := by
    intro h hh z
    have hab := abs_le.mp (hbound h hh z)
    refine ⟨div_nonneg (by linarith) h2M.le, (div_le_one h2M).mpr (by linarith)⟩
  have hmeas_loss : ∀ h ∈ models, Measurable (loss h) := fun h hh =>
    ((hmeas h hh).add measurable_const).div_const (2 * M)
  have hε : 0 < t / (2 * M) := div_pos ht h2M
  have hstat := StatLean.StatisticalLearning.finiteClass_measure_uniformDeviation_le
    (D := D) (ℓ := loss) models hrange hmeas_loss hn hε
  have hexp : -2 * (n : ℝ) * (t / (2 * M)) ^ 2 = -(n : ℝ) * t ^ 2 / (2 * M ^ 2) := by
    field_simp [hM.ne']
  rw [hexp] at hstat
  refine le_trans (measure_mono ?_) hstat
  intro s hs
  obtain ⟨h, hh, hdev⟩ := hs
  refine ⟨h, hh, ?_⟩
  have hint_g : Integrable (g h) D :=
    (integrable_const M).mono' (hmeas h hh).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hbound h hh z)
  have hrisk : StatLean.StatisticalLearning.risk D loss h = ((∫ z, g h z ∂D) + M) / (2 * M) := by
    unfold StatLean.StatisticalLearning.risk
    dsimp only [loss]
    rw [integral_div, integral_add hint_g (integrable_const M), integral_const, probReal_univ,
      one_smul]
  have hemp : StatLean.StatisticalLearning.empRisk loss s h =
      ((n : ℝ)⁻¹ * (∑ i : Fin n, g h (s i)) + M) / (2 * M) := by
    unfold StatLean.StatisticalLearning.empRisk
    dsimp only [loss]
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    simp_rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn0, hM.ne']
  rw [hemp, hrisk]
  have hdiff : ((n : ℝ)⁻¹ * (∑ i : Fin n, g h (s i)) + M) / (2 * M) -
      ((∫ z, g h z ∂D) + M) / (2 * M) =
      ((n : ℝ)⁻¹ * (∑ i : Fin n, g h (s i)) - ∫ z, g h z ∂D) / (2 * M) := by
    ring
  rw [hdiff, abs_div, abs_of_pos h2M]
  exact div_lt_div_of_pos_right hdev h2M

/-- Label a finite Boolean sample `samples : Fin n → (Fin d → ZMod 2)` with target `f`. -/
def labelSamples {d n : ℕ} (f : (Fin d → ZMod 2) → ℝ)
    (samples : Fin n → Fin d → ZMod 2) : Fin n → (Fin d → ZMod 2) × ℝ :=
  fun i => (samples i, f (samples i))

/-- Helper: convert an outer-measure tail bound `sampleLaw D n bad ≤ ofReal δ` on a finite discrete
    sample space into a real probability lower bound `(sampleLaw D n).real good ≥ 1 - δ`. -/
theorem prob_good_of_tail_le {d n : ℕ} {good bad : Set (Fin n → Fin d → ZMod 2)}
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hcompl : goodᶜ ⊆ bad)
    (htail : StatLean.StatisticalLearning.sampleLaw (unifCube d) n bad ≤ ENNReal.ofReal δ) :
    1 - δ ≤ (StatLean.StatisticalLearning.sampleLaw (unifCube d) n).real good := by
  have hmeas_good : MeasurableSet good := (Set.toFinite good).measurableSet
  have hbad_le : StatLean.StatisticalLearning.sampleLaw (unifCube d) n goodᶜ ≤ ENNReal.ofReal δ :=
    (measure_mono hcompl).trans htail
  have hreal_compl : (StatLean.StatisticalLearning.sampleLaw (unifCube d) n).real goodᶜ ≤ δ := by
    rw [MeasureTheory.measureReal_def]
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad_le
    simpa [ENNReal.toReal_ofReal hδ] using hto
  have hsum : (StatLean.StatisticalLearning.sampleLaw (unifCube d) n).real goodᶜ =
      1 - (StatLean.StatisticalLearning.sampleLaw (unifCube d) n).real good := by
    rw [measureReal_compl hmeas_good, probReal_univ]
  linarith

/-! ### Part 4A: Raw Un-Thresholded 1-Step Empirical GD Support Separation -/

/-- **Raw 1-Step Empirical GD Support Separation** (no thresholding, no normalization):
    For any degree-1-correlated `k`-sparse function `f` on `{±1}^d` bounded by `B` whose linear
    correlations satisfy `|E[f(x) x_j]| ≥ β_min` on `S` and `E[f(x) x_j] = 0` off `S`,
    a single raw empirical gradient step from S-blind zero init separates every relevant
    coordinate `j ∈ S` from every irrelevant coordinate `j' ∉ S` with probability
    `≥ 1 - 2 d exp(-n t² / (2 B²))`. -/
theorem raw_oneStep_gd_support_separation {d n : ℕ} (S : Finset (Fin d))
    (f : (Fin d → ZMod 2) → ℝ) {B β_min t : ℝ}
    (hB : 0 < B) (hbound : ∀ x, |f x| ≤ B)
    (hrel : ∀ j ∈ S, β_min ≤ |cubeExpect (fun x => f x * embedBool x j)|)
    (hirrel : ∀ j ∉ S, cubeExpect (fun x => f x * embedBool x j) = 0)
    (hn : 1 ≤ n) (ht : 0 < t) :
    StatLean.StatisticalLearning.sampleLaw (unifCube d) n
      {samples |
        ¬ ((∀ j ∈ S, β_min - t ≤ |rawOneStepW1 (labelSamples f samples) j|) ∧
           (∀ j ∉ S, |rawOneStepW1 (labelSamples f samples) j| ≤ t))} ≤
      ENNReal.ofReal (2 * (d : ℝ) * Real.exp (-(n : ℝ) * t ^ 2 / (2 * B ^ 2))) := by
  let g : Fin d → (Fin d → ZMod 2) → ℝ := fun j x => f x * embedBool x j
  have hgbound : ∀ j ∈ (Finset.univ : Finset (Fin d)), ∀ x, |g j x| ≤ B := by
    intro j _ x
    dsimp only [g]
    rw [abs_mul, abs_embedBool, mul_one]
    exact hbound x
  have hgmeas : ∀ j ∈ (Finset.univ : Finset (Fin d)), Measurable (g j) := fun _ _ =>
    measurable_of_countable _
  have hhoeff := uniform_hoeffding_bounded (unifCube d) (Finset.univ : Finset (Fin d)) g
    hB hgbound hgmeas hn ht
  simp only [Finset.card_univ, Fintype.card_fin] at hhoeff
  refine le_trans (measure_mono ?_) hhoeff
  intro samples hbad
  by_contra hnone
  have hgood : ∀ j : Fin d,
      |(n : ℝ)⁻¹ * (∑ i : Fin n, g j (samples i)) - ∫ x, g j x ∂(unifCube d)| ≤ t := by
    intro j
    by_contra hgt
    exact hnone ⟨j, Finset.mem_univ j, lt_of_not_ge hgt⟩
  have hok : (∀ j ∈ S, β_min - t ≤ |rawOneStepW1 (labelSamples f samples) j|) ∧
      (∀ j ∉ S, |rawOneStepW1 (labelSamples f samples) j| ≤ t) := by
    constructor
    · intro j hj
      have hjg := hgood j
      rw [integral_unifCube_eq_cubeExpect] at hjg
      have hraw : rawOneStepW1 (labelSamples f samples) j =
          (n : ℝ)⁻¹ * ∑ i : Fin n, g j (samples i) := by
        rw [rawOneStepW1_eq]
        rfl
      rw [hraw]
      have htri : |cubeExpect (g j)| - |(n : ℝ)⁻¹ * ∑ i : Fin n, g j (samples i)| ≤
          |(n : ℝ)⁻¹ * ∑ i : Fin n, g j (samples i) - cubeExpect (g j)| := by
        have h := abs_sub_abs_le_abs_sub (cubeExpect (g j)) ((n : ℝ)⁻¹ * ∑ i : Fin n, g j (samples i))
        rw [abs_sub_comm] at h
        exact h
      linarith [hrel j hj]
    · intro j hj
      have hjg := hgood j
      rw [integral_unifCube_eq_cubeExpect] at hjg
      have hraw : rawOneStepW1 (labelSamples f samples) j =
          (n : ℝ)⁻¹ * ∑ i : Fin n, g j (samples i) := by
        rw [rawOneStepW1_eq]
        rfl
      rw [hraw]
      have h0 : cubeExpect (g j) = 0 := hirrel j hj
      simpa [h0] using hjg
  exact hbad hok

/-- Concrete instantiation of raw 1-step GD support separation on linear-correlated `k`-sparse
    parity `f(x) = ∑_{j ∈ S} β_j x_j + γ χ_S(x)` (`|S| ≥ 2`): exact linear correlations equal
    `β_j` on `S` and `0` outside `S` because `χ_S` is orthogonal to every degree-1 coordinate. -/
theorem correlated_parity_linear_correlation {d : ℕ} (S : Finset (Fin d)) (hS : 2 ≤ S.card)
    (β : Fin d → ℝ) (γ : ℝ) (j : Fin d) :
    cubeExpect (fun x =>
      ((∑ u ∈ S, β u * embedBool x u) + γ * walshChar S x) * embedBool x j) =
      if j ∈ S then β j else 0 := by
  have hrew : ∀ x : Fin d → ZMod 2,
      ((∑ u ∈ S, β u * embedBool x u) + γ * walshChar S x) * embedBool x j =
      (∑ u ∈ S, β u * (walshChar {u} x * walshChar {j} x)) +
        γ * (walshChar S x * walshChar {j} x) := by
    intro x
    simp_rw [walshChar_singleton, add_mul, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun u _ => by ring
    · ring
  simp_rw [hrew]
  rw [cubeExpect_add, cubeExpect_sum, cubeExpect_mul_const, walshChar_orthonormal]
  have hneS : S ≠ {j} := by
    intro h
    have hc := congrArg Finset.card h
    simp at hc
    omega
  rw [ite_eq_right (fun h => hneS h), mul_zero, add_zero]
  simp_rw [cubeExpect_mul_const, walshChar_orthonormal]
  by_cases hj : j ∈ S
  · rw [ite_eq_left hj, Finset.sum_eq_single j]
    · simp
    · intro u _ huj
      have hne : ({u} : Finset (Fin d)) ≠ {j} := by
        intro h
        exact huj (Finset.singleton_injective h)
      simp [hne]
    · intro hnot
      exact absurd hj hnot
  · rw [ite_eq_right (fun h => hj h)]
    refine Finset.sum_eq_zero fun u hu => ?_
    have hne : ({u} : Finset (Fin d)) ≠ {j} := by
      intro h
      have huj := Finset.singleton_injective h
      subst huj
      exact hj hu
    simp [hne]

/-! ### Part 4B: End-to-End `k`-Step Leap-1 Staircase Discovery & Generalization -/

/-- Deterministic induction on the Hoeffding-good event: if all `k * d` fixed stage-gradient
    correlations are within `τ < α_min / 2` of their population values, then the S-blind algorithm
    `learnedWeightsAfter` recovers `supportWeights (prefixFinset s r)` at EVERY stage `r ≤ k`. -/
theorem deterministic_staircase_recovery {d k n : ℕ}
    (s : Fin k ↪ Fin d) (α : Fin k → ℝ)
    (samples : Fin n → Fin d → ZMod 2) {α_min τ : ℝ}
    (hα : ∀ r : Fin k, α_min ≤ |α r|)
    (hτ : 2 * τ < α_min)
    (hdev : ∀ r : Fin k, ∀ j : Fin d,
      |(n : ℝ)⁻¹ * (∑ i : Fin n,
          staircaseTarget s α (samples i) *
            deriv staircaseAct.σ
              (∑ u : Fin d, supportWeights (prefixFinset s r.val) u * embedBool (samples i) u) *
            embedBool (samples i) j) -
        cubeExpect (fun x =>
          staircaseTarget s α x *
            deriv staircaseAct.σ
              (∑ u : Fin d, supportWeights (prefixFinset s r.val) u * embedBool x u) *
            embedBool x j)| ≤ τ) :
    ∀ r : ℕ, r ≤ k →
      learnedWeightsAfter (labelSamples (staircaseTarget s α) samples) τ r =
        supportWeights (prefixFinset s r) := by
  intro r hr
  induction r with
  | zero =>
    funext j
    simp [learnedWeightsAfter, supportWeights, prefixFinset_zero]
  | succ r ih =>
    have hrk : r < k := Nat.lt_of_succ_le hr
    let rFin : Fin k := ⟨r, hrk⟩
    have hprev := ih (Nat.le_of_lt hrk)
    funext j
    change discoverStep (labelSamples (staircaseTarget s α) samples) τ
      (learnedWeightsAfter (labelSamples (staircaseTarget s α) samples) τ r) j =
      supportWeights (prefixFinset s (r + 1)) j
    rw [hprev]
    unfold discoverStep
    by_cases hmem : j ∈ prefixFinset s r
    · have hne0 : supportWeights (prefixFinset s r) j ≠ 0 := by
        simp [supportWeights, hmem, ne_of_gt Real.pi_pos]
      rw [ite_eq_left hne0]
      have hmem' : j ∈ prefixFinset s (r + 1) := by
        rw [prefixFinset_succ s rFin]
        exact Finset.mem_insert_of_mem hmem
      simp [supportWeights, hmem, hmem']
    · have heq0 : ¬(supportWeights (prefixFinset s r) j ≠ 0) := by
        simp [supportWeights, hmem]
      rw [ite_eq_right (fun h => heq0 h)]
      have hgrad_eq : empGradStepCoord (labelSamples (staircaseTarget s α) samples)
          (supportWeights (prefixFinset s r)) j =
          (n : ℝ)⁻¹ * ∑ i : Fin n,
            staircaseTarget s α (samples i) *
              deriv staircaseAct.σ
                (∑ u : Fin d, supportWeights (prefixFinset s r) u * embedBool (samples i) u) *
              embedBool (samples i) j := by
        rw [empGradStepCoord_eq]
        rfl
      have hpop := staircase_stage_correlation_exact s α rFin j hmem
      have hdj := hdev rFin j
      rw [hgrad_eq]
      by_cases hjs : j = s rFin
      · rw [ite_eq_left hjs] at hpop
        have habspop : |cubeExpect (fun x =>
            staircaseTarget s α x *
              deriv staircaseAct.σ
                (∑ u : Fin d, supportWeights (prefixFinset s r) u * embedBool x u) *
              embedBool x j)| = |α rFin| := by
          rw [hpop, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        have htri : |cubeExpect (fun x =>
            staircaseTarget s α x *
              deriv staircaseAct.σ
                (∑ u : Fin d, supportWeights (prefixFinset s r) u * embedBool x u) *
              embedBool x j)| -
            |(n : ℝ)⁻¹ * ∑ i : Fin n,
              staircaseTarget s α (samples i) *
                deriv staircaseAct.σ
                  (∑ u : Fin d, supportWeights (prefixFinset s r) u * embedBool (samples i) u) *
                embedBool (samples i) j| ≤ τ := by
          have h := abs_sub_abs_le_abs_sub
            (cubeExpect (fun x =>
              staircaseTarget s α x *
                deriv staircaseAct.σ
                  (∑ u : Fin d, supportWeights (prefixFinset s r) u * embedBool x u) *
                embedBool x j))
            ((n : ℝ)⁻¹ * ∑ i : Fin n,
              staircaseTarget s α (samples i) *
                deriv staircaseAct.σ
                  (∑ u : Fin d, supportWeights (prefixFinset s r) u * embedBool (samples i) u) *
                embedBool (samples i) j)
          rw [abs_sub_comm] at h
          exact h.trans hdj
        have hgt : τ < |(n : ℝ)⁻¹ * ∑ i : Fin n,
            staircaseTarget s α (samples i) *
              deriv staircaseAct.σ
                (∑ u : Fin d, supportWeights (prefixFinset s r) u * embedBool (samples i) u) *
              embedBool (samples i) j| := by
          linarith [hα rFin, habspop]
        rw [ite_eq_left hgt]
        have hmem' : j ∈ prefixFinset s (r + 1) := by
          rw [prefixFinset_succ s rFin, hjs]
          exact Finset.mem_insert_self _ _
        simp [supportWeights, hmem']
      · rw [ite_eq_right (fun h => hjs h)] at hpop
        have hle : |(n : ℝ)⁻¹ * ∑ i : Fin n,
            staircaseTarget s α (samples i) *
              deriv staircaseAct.σ
                (∑ u : Fin d, supportWeights (prefixFinset s r) u * embedBool (samples i) u) *
              embedBool (samples i) j| ≤ τ := by
          simpa [hpop] using hdj
        rw [ite_eq_right (fun h => not_lt_of_ge hle h)]
        have hnotmem' : j ∉ prefixFinset s (r + 1) := by
          rw [prefixFinset_succ s rFin, Finset.mem_insert, not_or]
          exact ⟨hjs, hmem⟩
        simp [supportWeights, hnotmem']

/-- Exact pointwise residual expansion of `trainedStaircaseNet` once the learned first-layer rows
    equal `supportWeights (prefixFinset s (r + 1))`. -/
theorem trainedStaircaseNet_diff_eq {d k n : ℕ}
    (s : Fin k ↪ Fin d) (α : Fin k → ℝ)
    (D : Fin n → (Fin d → ZMod 2) × ℝ) (τ : ℝ)
    (hW1 : ∀ r : Fin k, learnedW1 k D τ r = supportWeights (prefixFinset s (r.val + 1)))
    (x : Fin d → ZMod 2) :
    (trainedStaircaseNet k D τ).forward (embedBool x) - staircaseTarget s α x =
      ∑ r : Fin k,
        ((-1 : ℝ) ^ ((r.val + 2) / 2 + 1) * learnedW2 k D τ 0 r - α r) *
          walshChar (prefixFinset s (r.val + 1)) x := by
  unfold TwoLayerNet.forward trainedStaircaseNet staircaseTarget
  dsimp only
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hW1 r, staircaseAct_val_supportWeights, card_prefixFinset s (Nat.succ_le_of_lt r.isLt)]
  ring

/-- Exact Parseval MSE identity for `trainedStaircaseNet` once the learned first-layer rows equal
    `supportWeights (prefixFinset s (r + 1))`. -/
theorem trainedStaircaseNet_exact_popMSE {d k n : ℕ}
    (s : Fin k ↪ Fin d) (α : Fin k → ℝ)
    (D : Fin n → (Fin d → ZMod 2) × ℝ) (τ : ℝ)
    (hW1 : ∀ r : Fin k, learnedW1 k D τ r = supportWeights (prefixFinset s (r.val + 1))) :
    popMSE (fun x => (trainedStaircaseNet k D τ).forward (embedBool x)) (staircaseTarget s α) =
      ∑ r : Fin k,
        ((-1 : ℝ) ^ ((r.val + 2) / 2 + 1) * learnedW2 k D τ 0 r - α r) ^ 2 := by
  let c : Fin k → ℝ := fun r => (-1 : ℝ) ^ ((r.val + 2) / 2 + 1) * learnedW2 k D τ 0 r - α r
  have hdiff : ∀ x : Fin d → ZMod 2,
      (trainedStaircaseNet k D τ).forward (embedBool x) - staircaseTarget s α x =
        ∑ r : Fin k, c r * walshChar (prefixFinset s (r.val + 1)) x := fun x =>
    trainedStaircaseNet_diff_eq s α D τ hW1 x
  unfold popMSE
  simp_rw [hdiff]
  have hsq : ∀ x : Fin d → ZMod 2,
      (∑ r : Fin k, c r * walshChar (prefixFinset s (r.val + 1)) x) ^ 2 =
        ∑ r : Fin k, ∑ m : Fin k,
          (c r * c m) * (walshChar (prefixFinset s (r.val + 1)) x *
            walshChar (prefixFinset s (m.val + 1)) x) := by
    intro x
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by ring
  simp_rw [hsq]
  rw [cubeExpect_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [cubeExpect_sum]
  simp_rw [cubeExpect_mul_const, walshChar_orthonormal]
  rw [Finset.sum_eq_single r]
  · simp only [ite_true, mul_one, c, sq]
  · intro m _ hm
    have hne : prefixFinset s (r.val + 1) ≠ prefixFinset s (m.val + 1) :=
      fun h => hm (prefixFinset_injective s h).symm
    simp [hne]
  · intro hr
    exact absurd (Finset.mem_univ r) hr

/-- **End-to-End S-Blind Finite-Sample Feature-Learning Tail Theorem**:
    On a single IID sample of size `n ≥ 1` from `unifCube d`, `trainedStaircaseNet` (width `k`,
    S-blind zero init, `k` empirical `HasDerivAt` gradient discovery steps + 1 empirical
    `HasDerivAt` readout step) simultaneously achieves:
    1. Exact ordered first-layer feature recovery `learnedW1 r = supportWeights (prefixFinset s (r + 1))`,
    2. Exact coordinate support recovery `j ∈ S ↔ learnedWeightsAfter k j = π / 2`,
    3. Exact population excess MSE `≤ k * η_ro²`,
    4. Uniform pointwise error `≤ k * η_ro` across ALL `2^d` Boolean inputs, and
    5. Exact recovery of pure `k`-sparse parity `χ_S` (zero error on all `2^d` inputs) at the top
       learned neuron `⟨k - 1, _⟩`,
    outside an explicit Hoeffding tail `2 k d exp(-n τ² / (2 B_f²)) + 2 k exp(-n η_ro² / (2 B_f²))`
    independent of `2^d`. -/
theorem staircase_end_to_end_feature_learning_tail {d k n : ℕ} (hk : 1 ≤ k)
    (s : Fin k ↪ Fin d) (α : Fin k → ℝ) {B_f α_min τ η_ro : ℝ}
    (hBf : 0 < B_f) (hbound : ∀ x, |staircaseTarget s α x| ≤ B_f)
    (hα : ∀ r : Fin k, α_min ≤ |α r|)
    (hn : 1 ≤ n) (hτ_pos : 0 < τ) (hτ : 2 * τ < α_min) (hη : 0 < η_ro) :
    StatLean.StatisticalLearning.sampleLaw (unifCube d) n
      {samples |
        ¬ ((∀ r : Fin k,
              learnedW1 k (labelSamples (staircaseTarget s α) samples) τ r =
                supportWeights (prefixFinset s (r.val + 1))) ∧
           (∀ j : Fin d,
              j ∈ staircaseSupport s ↔
                learnedWeightsAfter (labelSamples (staircaseTarget s α) samples) τ k j = Real.pi / 2) ∧
           (popMSE
              (fun x => (trainedStaircaseNet k (labelSamples (staircaseTarget s α) samples) τ).forward (embedBool x))
              (staircaseTarget s α) ≤ (k : ℝ) * η_ro ^ 2) ∧
           (∀ x : Fin d → ZMod 2,
              |(trainedStaircaseNet k (labelSamples (staircaseTarget s α) samples) τ).forward (embedBool x) -
                staircaseTarget s α x| ≤ (k : ℝ) * η_ro) ∧
           (∀ x : Fin d → ZMod 2,
              (-1 : ℝ) ^ ((k + 1) / 2 + 1) *
                staircaseAct.σ (FeatureStep.preactivation
                  (trainedStaircaseNet k (labelSamples (staircaseTarget s α) samples) τ)
                  (embedBool x) ⟨k - 1, by omega⟩) =
                walshChar (staircaseSupport s) x))} ≤
      ENNReal.ofReal
        (2 * ((k * d : ℕ) : ℝ) * Real.exp (-(n : ℝ) * τ ^ 2 / (2 * B_f ^ 2)) +
         2 * (k : ℝ) * Real.exp (-(n : ℝ) * η_ro ^ 2 / (2 * B_f ^ 2))) := by
  let gStage : Fin k × Fin d → (Fin d → ZMod 2) → ℝ := fun p x =>
    staircaseTarget s α x *
      deriv staircaseAct.σ (∑ u : Fin d, supportWeights (prefixFinset s p.1.val) u * embedBool x u) *
      embedBool x p.2
  let gRead : Fin k → (Fin d → ZMod 2) → ℝ := fun r x =>
    staircaseTarget s α x *
      staircaseAct.σ (∑ u : Fin d, supportWeights (prefixFinset s (r.val + 1)) u * embedBool x u)
  have hgStage_bound : ∀ p ∈ (Finset.univ : Finset (Fin k × Fin d)), ∀ x, |gStage p x| ≤ B_f := by
    intro p _ x
    dsimp only [gStage]
    rw [staircaseAct_deriv_supportWeights, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, abs_walshChar, abs_embedBool, mul_one, mul_one]
    exact hbound x
  have hgRead_bound : ∀ r ∈ (Finset.univ : Finset (Fin k)), ∀ x, |gRead r x| ≤ B_f := by
    intro r _ x
    dsimp only [gRead]
    rw [staircaseAct_val_supportWeights, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, abs_walshChar, mul_one]
    exact hbound x
  have htail1 := uniform_hoeffding_bounded (unifCube d) (Finset.univ : Finset (Fin k × Fin d))
    gStage hBf hgStage_bound (fun _ _ => measurable_of_countable _) hn hτ_pos
  have htail2 := uniform_hoeffding_bounded (unifCube d) (Finset.univ : Finset (Fin k))
    gRead hBf hgRead_bound (fun _ _ => measurable_of_countable _) hn hη
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htail1 htail2
  let E1 : Set (Fin n → Fin d → ZMod 2) :=
    {samples | ∃ p ∈ (Finset.univ : Finset (Fin k × Fin d)),
      τ < |(n : ℝ)⁻¹ * (∑ i : Fin n, gStage p (samples i)) - ∫ x, gStage p x ∂(unifCube d)|}
  let E2 : Set (Fin n → Fin d → ZMod 2) :=
    {samples | ∃ r ∈ (Finset.univ : Finset (Fin k)),
      η_ro < |(n : ℝ)⁻¹ * (∑ i : Fin n, gRead r (samples i)) - ∫ x, gRead r x ∂(unifCube d)|}
  have hsub : {samples |
        ¬ ((∀ r : Fin k,
              learnedW1 k (labelSamples (staircaseTarget s α) samples) τ r =
                supportWeights (prefixFinset s (r.val + 1))) ∧
           (∀ j : Fin d,
              j ∈ staircaseSupport s ↔
                learnedWeightsAfter (labelSamples (staircaseTarget s α) samples) τ k j = Real.pi / 2) ∧
           (popMSE
              (fun x => (trainedStaircaseNet k (labelSamples (staircaseTarget s α) samples) τ).forward (embedBool x))
              (staircaseTarget s α) ≤ (k : ℝ) * η_ro ^ 2) ∧
           (∀ x : Fin d → ZMod 2,
              |(trainedStaircaseNet k (labelSamples (staircaseTarget s α) samples) τ).forward (embedBool x) -
                staircaseTarget s α x| ≤ (k : ℝ) * η_ro) ∧
           (∀ x : Fin d → ZMod 2,
              (-1 : ℝ) ^ ((k + 1) / 2 + 1) *
                staircaseAct.σ (FeatureStep.preactivation
                  (trainedStaircaseNet k (labelSamples (staircaseTarget s α) samples) τ)
                  (embedBool x) ⟨k - 1, by omega⟩) =
                walshChar (staircaseSupport s) x))} ⊆ E1 ∪ E2 := by
    intro samples hbad
    by_contra hnot
    have hnot1 : samples ∉ E1 := fun h => hnot (Or.inl h)
    have hnot2 : samples ∉ E2 := fun h => hnot (Or.inr h)
    have hdev1 : ∀ r : Fin k, ∀ j : Fin d,
        |(n : ℝ)⁻¹ * (∑ i : Fin n, gStage (r, j) (samples i)) - cubeExpect (gStage (r, j))| ≤ τ := by
      intro r j
      rw [← integral_unifCube_eq_cubeExpect]
      by_contra hgt
      exact hnot1 ⟨(r, j), Finset.mem_univ _, lt_of_not_ge hgt⟩
    have hdev2 : ∀ r : Fin k,
        |(n : ℝ)⁻¹ * (∑ i : Fin n, gRead r (samples i)) - cubeExpect (gRead r)| ≤ η_ro := by
      intro r
      rw [← integral_unifCube_eq_cubeExpect]
      by_contra hgt
      exact hnot2 ⟨r, Finset.mem_univ _, lt_of_not_ge hgt⟩
    have hrec := deterministic_staircase_recovery s α samples hα hτ hdev1
    have hW1 : ∀ r : Fin k,
        learnedW1 k (labelSamples (staircaseTarget s α) samples) τ r =
          supportWeights (prefixFinset s (r.val + 1)) := by
      intro r
      funext j
      exact congrFun (hrec (r.val + 1) (Nat.succ_le_of_lt r.isLt)) j
    have hsupp : ∀ j : Fin d,
        j ∈ staircaseSupport s ↔
          learnedWeightsAfter (labelSamples (staircaseTarget s α) samples) τ k j = Real.pi / 2 := by
      intro j
      rw [hrec k le_rfl, prefixFinset_full s]
      unfold supportWeights
      by_cases hj : j ∈ staircaseSupport s
      · simp [hj]
      · simp [hj, ne_of_lt (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 2))]
    have hcoef : ∀ r : Fin k,
        |(-1 : ℝ) ^ ((r.val + 2) / 2 + 1) *
            learnedW2 k (labelSamples (staircaseTarget s α) samples) τ 0 r - α r| ≤ η_ro := by
      intro r
      have hr2 := hdev2 r
      have hpop_r : cubeExpect (gRead r) = (-1 : ℝ) ^ ((r.val + 2) / 2 + 1) * α r :=
        staircase_readout_correlation_exact s α r
      have hemp_r : learnedW2 k (labelSamples (staircaseTarget s α) samples) τ 0 r =
          (n : ℝ)⁻¹ * ∑ i : Fin n, gRead r (samples i) := by
        rw [learnedW2_eq]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [labelSamples, hW1 r, gRead]
      rw [hpop_r, ← hemp_r] at hr2
      have hsign_sq : ((-1 : ℝ) ^ ((r.val + 2) / 2 + 1)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      have hrewrite :
          (-1 : ℝ) ^ ((r.val + 2) / 2 + 1) *
              learnedW2 k (labelSamples (staircaseTarget s α) samples) τ 0 r - α r =
            (-1 : ℝ) ^ ((r.val + 2) / 2 + 1) *
              (learnedW2 k (labelSamples (staircaseTarget s α) samples) τ 0 r -
                (-1 : ℝ) ^ ((r.val + 2) / 2 + 1) * α r) := by
        calc
          (-1 : ℝ) ^ ((r.val + 2) / 2 + 1) *
                learnedW2 k (labelSamples (staircaseTarget s α) samples) τ 0 r - α r
              = (-1 : ℝ) ^ ((r.val + 2) / 2 + 1) *
                  learnedW2 k (labelSamples (staircaseTarget s α) samples) τ 0 r -
                  (((-1 : ℝ) ^ ((r.val + 2) / 2 + 1)) ^ 2) * α r := by rw [hsign_sq, one_mul]
          _ = (-1 : ℝ) ^ ((r.val + 2) / 2 + 1) *
                (learnedW2 k (labelSamples (staircaseTarget s α) samples) τ 0 r -
                  (-1 : ℝ) ^ ((r.val + 2) / 2 + 1) * α r) := by ring
      rw [hrewrite, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact hr2
    have hmse : popMSE
        (fun x => (trainedStaircaseNet k (labelSamples (staircaseTarget s α) samples) τ).forward (embedBool x))
        (staircaseTarget s α) ≤ (k : ℝ) * η_ro ^ 2 := by
      rw [trainedStaircaseNet_exact_popMSE s α _ τ hW1]
      calc
        ∑ r : Fin k,
            ((-1 : ℝ) ^ ((r.val + 2) / 2 + 1) *
              learnedW2 k (labelSamples (staircaseTarget s α) samples) τ 0 r - α r) ^ 2
            ≤ ∑ _r : Fin k, η_ro ^ 2 := by
              refine Finset.sum_le_sum fun r _ => ?_
              rw [← sq_abs]
              exact sq_le_sq' (by linarith [abs_nonneg ((-1 : ℝ) ^ ((r.val + 2) / 2 + 1) *
                learnedW2 k (labelSamples (staircaseTarget s α) samples) τ 0 r - α r), hcoef r])
                (hcoef r)
        _ = (k : ℝ) * η_ro ^ 2 := by simp
    have hpt : ∀ x : Fin d → ZMod 2,
        |(trainedStaircaseNet k (labelSamples (staircaseTarget s α) samples) τ).forward (embedBool x) -
          staircaseTarget s α x| ≤ (k : ℝ) * η_ro := by
      intro x
      rw [trainedStaircaseNet_diff_eq s α _ τ hW1 x]
      calc
        |∑ r : Fin k,
            ((-1 : ℝ) ^ ((r.val + 2) / 2 + 1) *
              learnedW2 k (labelSamples (staircaseTarget s α) samples) τ 0 r - α r) *
              walshChar (prefixFinset s (r.val + 1)) x|
            ≤ ∑ r : Fin k,
                |((-1 : ℝ) ^ ((r.val + 2) / 2 + 1) *
                  learnedW2 k (labelSamples (staircaseTarget s α) samples) τ 0 r - α r) *
                  walshChar (prefixFinset s (r.val + 1)) x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r : Fin k, η_ro := by
              refine Finset.sum_le_sum fun r _ => ?_
              rw [abs_mul, abs_walshChar, mul_one]
              exact hcoef r
        _ = (k : ℝ) * η_ro := by simp
    have htop : ∀ x : Fin d → ZMod 2,
        (-1 : ℝ) ^ ((k + 1) / 2 + 1) *
          staircaseAct.σ (FeatureStep.preactivation
            (trainedStaircaseNet k (labelSamples (staircaseTarget s α) samples) τ)
            (embedBool x) ⟨k - 1, by omega⟩) =
          walshChar (staircaseSupport s) x := by
      intro x
      have hk1 : k - 1 + 1 = k := by omega
      change (-1 : ℝ) ^ ((k + 1) / 2 + 1) *
          staircaseAct.σ (∑ u : Fin d,
            learnedW1 k (labelSamples (staircaseTarget s α) samples) τ ⟨k - 1, by omega⟩ u *
              embedBool x u) = _
      rw [hW1 ⟨k - 1, by omega⟩]
      dsimp only
      rw [hk1, prefixFinset_full s, staircaseAct_val_supportWeights, card_staircaseSupport s]
      have hsq1 : ((-1 : ℝ) ^ ((k + 1) / 2 + 1)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      calc
        (-1 : ℝ) ^ ((k + 1) / 2 + 1) *
            ((-1 : ℝ) ^ ((k + 1) / 2 + 1) * walshChar (staircaseSupport s) x)
            = ((-1 : ℝ) ^ ((k + 1) / 2 + 1)) ^ 2 * walshChar (staircaseSupport s) x := by ring
        _ = walshChar (staircaseSupport s) x := by rw [hsq1, one_mul]
    exact hbad ⟨hW1, hsupp, hmse, hpt, htop⟩
  have hnonneg1 : 0 ≤ 2 * ((k * d : ℕ) : ℝ) * Real.exp (-(n : ℝ) * τ ^ 2 / (2 * B_f ^ 2)) := by
    positivity
  have hnonneg2 : 0 ≤ 2 * (k : ℝ) * Real.exp (-(n : ℝ) * η_ro ^ 2 / (2 * B_f ^ 2)) := by
    positivity
  calc
    StatLean.StatisticalLearning.sampleLaw (unifCube d) n _
        ≤ StatLean.StatisticalLearning.sampleLaw (unifCube d) n (E1 ∪ E2) := measure_mono hsub
    _ ≤ StatLean.StatisticalLearning.sampleLaw (unifCube d) n E1 +
          StatLean.StatisticalLearning.sampleLaw (unifCube d) n E2 := measure_union_le E1 E2
    _ ≤ ENNReal.ofReal (2 * ((k * d : ℕ) : ℝ) * Real.exp (-(n : ℝ) * τ ^ 2 / (2 * B_f ^ 2))) +
          ENNReal.ofReal (2 * (k : ℝ) * Real.exp (-(n : ℝ) * η_ro ^ 2 / (2 * B_f ^ 2))) :=
        add_le_add htail1 htail2
    _ = ENNReal.ofReal
          (2 * ((k * d : ℕ) : ℝ) * Real.exp (-(n : ℝ) * τ ^ 2 / (2 * B_f ^ 2)) +
           2 * (k : ℝ) * Real.exp (-(n : ℝ) * η_ro ^ 2 / (2 * B_f ^ 2))) :=
        (ENNReal.ofReal_add hnonneg1 hnonneg2).symm

/-- If `|f x - g x| < γ₀ ≤ |g x|` everywhere on `{±1}^d`, then `f` and `g` have identical signs
    on all `2^d` inputs and exact `popZeroOneRisk f g = 0`. -/
theorem popZeroOneRisk_eq_zero_of_margin {d : ℕ} {f g : (Fin d → ZMod 2) → ℝ} {γ₀ : ℝ}
    (hmargin : ∀ x, γ₀ ≤ |g x|)
    (herr : ∀ x, |f x - g x| < γ₀) :
    popZeroOneRisk f g = 0 := by
  unfold popZeroOneRisk cubeExpect
  have hzero : ∀ x : Fin d → ZMod 2, (if (0 ≤ f x ↔ 0 ≤ g x) then (0 : ℝ) else 1) = 0 := by
    intro x
    have hiff : 0 ≤ f x ↔ 0 ≤ g x := by
      have hm := hmargin x
      have he := abs_lt.mp (herr x)
      rcases le_or_gt 0 (g x) with hg | hg
      · rw [abs_of_nonneg hg] at hm
        exact ⟨fun _ => hg, fun _ => by linarith⟩
      · rw [abs_of_neg hg] at hm
        exact ⟨fun hf => absurd (by linarith : f x < 0) (not_lt_of_ge hf), fun h => absurd h (not_le_of_gt hg)⟩
    rw [ite_eq_left hiff]
  simp [hzero]

/-- **End-to-End High-Probability Generalization Theorem (MSE + Exact 0-1 Zero Risk)**:
    Whenever the Hoeffding tail is bounded by `δ` and the margin condition `k * η_ro < γ₀` holds,
    with probability `≥ 1 - δ` over the IID sample `D_n ~ Unif({±1}^d)^⊗n`, `trainedStaircaseNet`
    simultaneously achieves exact support recovery, population excess MSE `≤ k * η_ro²`, and
    **exact zero 0-1 classification risk (`popZeroOneRisk = 0`)** across all `2^d` inputs. -/
theorem staircase_end_to_end_generalization_prob {d k n : ℕ} (hk : 1 ≤ k)
    (s : Fin k ↪ Fin d) (α : Fin k → ℝ) {B_f α_min τ η_ro γ₀ δ : ℝ}
    (hBf : 0 < B_f) (hbound : ∀ x, |staircaseTarget s α x| ≤ B_f)
    (hα : ∀ r : Fin k, α_min ≤ |α r|)
    (hmargin : ∀ x, γ₀ ≤ |staircaseTarget s α x|)
    (hn : 1 ≤ n) (hτ_pos : 0 < τ) (hτ : 2 * τ < α_min) (hη : 0 < η_ro)
    (hγ : (k : ℝ) * η_ro < γ₀)
    (hδ_pos : 0 ≤ δ)
    (hδ : 2 * ((k * d : ℕ) : ℝ) * Real.exp (-(n : ℝ) * τ ^ 2 / (2 * B_f ^ 2)) +
          2 * (k : ℝ) * Real.exp (-(n : ℝ) * η_ro ^ 2 / (2 * B_f ^ 2)) ≤ δ) :
    1 - δ ≤
      (StatLean.StatisticalLearning.sampleLaw (unifCube d) n).real
        {samples |
          (∀ j : Fin d,
            j ∈ staircaseSupport s ↔
              learnedWeightsAfter (labelSamples (staircaseTarget s α) samples) τ k j = Real.pi / 2) ∧
          (popMSE
            (fun x => (trainedStaircaseNet k (labelSamples (staircaseTarget s α) samples) τ).forward (embedBool x))
            (staircaseTarget s α) ≤ (k : ℝ) * η_ro ^ 2) ∧
          (popZeroOneRisk
            (fun x => (trainedStaircaseNet k (labelSamples (staircaseTarget s α) samples) τ).forward (embedBool x))
            (staircaseTarget s α) = 0)} := by
  have htail := staircase_end_to_end_feature_learning_tail hk s α hBf hbound hα hn hτ_pos hτ hη
  have htail' : StatLean.StatisticalLearning.sampleLaw (unifCube d) n _ ≤ ENNReal.ofReal δ :=
    htail.trans (ENNReal.ofReal_le_ofReal hδ)
  refine prob_good_of_tail_le hδ_pos ?_ htail'
  intro samples hnot hgood
  obtain ⟨_, hsupp, hmse, hpt, _⟩ := hgood
  have h01 : popZeroOneRisk
      (fun x => (trainedStaircaseNet k (labelSamples (staircaseTarget s α) samples) τ).forward (embedBool x))
      (staircaseTarget s α) = 0 :=
    popZeroOneRisk_eq_zero_of_margin hmargin fun x => (hpt x).trans_lt hγ
  exact hnot ⟨hsupp, hmse, h01⟩

/-- **Explicit Sample-Complexity Generalization Bound (`n = O((B_f²/α_min²) log(kd/δ) + (k B_f²/ε) log(k/δ))`)**:
    With threshold `τ = α_min / 3`, completely independent of the hypercube cardinality `2^d`,
    if `n` exceeds the stated logarithmic threshold then with probability `≥ 1 - δ` over `D_n`,
    `trainedStaircaseNet` recovers the exact support `S` and achieves population excess MSE `≤ ε`. -/
theorem staircase_sample_complexity_generalization {d k n : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d)
    (s : Fin k ↪ Fin d) (α : Fin k → ℝ) {B_f α_min ε δ : ℝ}
    (hBf : 0 < B_f) (hbound : ∀ x, |staircaseTarget s α x| ≤ B_f)
    (hα_pos : 0 < α_min) (hα : ∀ r : Fin k, α_min ≤ |α r|)
    (hε : 0 < ε) (hδ : 0 < δ) (hn : 1 ≤ n)
    (hn1 : 18 * B_f ^ 2 / α_min ^ 2 * Real.log (4 * ((k * d : ℕ) : ℝ) / δ) ≤ (n : ℝ))
    (hn2 : 2 * (k : ℝ) * B_f ^ 2 / ε * Real.log (4 * (k : ℝ) / δ) ≤ (n : ℝ)) :
    1 - δ ≤
      (StatLean.StatisticalLearning.sampleLaw (unifCube d) n).real
        {samples |
          (∀ j : Fin d,
            j ∈ staircaseSupport s ↔
              learnedWeightsAfter (labelSamples (staircaseTarget s α) samples) (α_min / 3) k j =
                Real.pi / 2) ∧
          (popMSE
            (fun x => (trainedStaircaseNet k (labelSamples (staircaseTarget s α) samples) (α_min / 3)).forward
              (embedBool x))
            (staircaseTarget s α) ≤ ε)} := by
  let τ : ℝ := α_min / 3
  let η_ro : ℝ := Real.sqrt (ε / (k : ℝ))
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hkd_pos : (0 : ℝ) < ((k * d : ℕ) : ℝ) := by
    push_cast
    exact mul_pos hk_pos hd_pos
  have hτ_pos : 0 < τ := by dsimp [τ]; linarith
  have hτ : 2 * τ < α_min := by dsimp [τ]; linarith
  have hη_pos : 0 < η_ro := Real.sqrt_pos.mpr (div_pos hε hk_pos)
  have hη_sq : η_ro ^ 2 = ε / (k : ℝ) := Real.sq_sqrt (div_pos hε hk_pos).le
  have hkη : (k : ℝ) * η_ro ^ 2 = ε := by
    rw [hη_sq]
    field_simp [hk_pos.ne']
  have hterm1 : 2 * ((k * d : ℕ) : ℝ) * Real.exp (-(n : ℝ) * τ ^ 2 / (2 * B_f ^ 2)) ≤ δ / 2 := by
    have hcoeff : 0 < 2 * ((k * d : ℕ) : ℝ) := by positivity
    have hexp_le : -(n : ℝ) * τ ^ 2 / (2 * B_f ^ 2) ≤ -Real.log (4 * ((k * d : ℕ) : ℝ) / δ) := by
      have hrate : τ ^ 2 / (2 * B_f ^ 2) = α_min ^ 2 / (18 * B_f ^ 2) := by
        dsimp [τ]
        field_simp [hBf.ne']
        ring
      have hmul := mul_le_mul_of_nonneg_left hn1 (div_nonneg (sq_nonneg α_min) (by positivity : (0 : ℝ) ≤ 18 * B_f ^ 2))
      have hsimp : α_min ^ 2 / (18 * B_f ^ 2) *
          (18 * B_f ^ 2 / α_min ^ 2 * Real.log (4 * ((k * d : ℕ) : ℝ) / δ)) =
          Real.log (4 * ((k * d : ℕ) : ℝ) / δ) := by
        field_simp [hBf.ne', hα_pos.ne']
      rw [hsimp] at hmul
      have hlhs : -(n : ℝ) * τ ^ 2 / (2 * B_f ^ 2) = -(α_min ^ 2 / (18 * B_f ^ 2) * (n : ℝ)) := by
        rw [← hrate]
        ring
      linarith
    calc
      2 * ((k * d : ℕ) : ℝ) * Real.exp (-(n : ℝ) * τ ^ 2 / (2 * B_f ^ 2))
          ≤ 2 * ((k * d : ℕ) : ℝ) * Real.exp (-Real.log (4 * ((k * d : ℕ) : ℝ) / δ)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hcoeff.le
      _ = 2 * ((k * d : ℕ) : ℝ) * (4 * ((k * d : ℕ) : ℝ) / δ)⁻¹ := by
            rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ = δ / 2 := by
            field_simp [hkd_pos.ne', hδ.ne']
            ring
  have hterm2 : 2 * (k : ℝ) * Real.exp (-(n : ℝ) * η_ro ^ 2 / (2 * B_f ^ 2)) ≤ δ / 2 := by
    have hcoeff : 0 < 2 * (k : ℝ) := by positivity
    have hexp_le : -(n : ℝ) * η_ro ^ 2 / (2 * B_f ^ 2) ≤ -Real.log (4 * (k : ℝ) / δ) := by
      have hrate : η_ro ^ 2 / (2 * B_f ^ 2) = ε / (2 * (k : ℝ) * B_f ^ 2) := by
        rw [hη_sq]
        field_simp [hk_pos.ne', hBf.ne']
      have hmul := mul_le_mul_of_nonneg_left hn2 (div_nonneg hε.le (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ) * B_f ^ 2))
      have hsimp : ε / (2 * (k : ℝ) * B_f ^ 2) *
          (2 * (k : ℝ) * B_f ^ 2 / ε * Real.log (4 * (k : ℝ) / δ)) =
          Real.log (4 * (k : ℝ) / δ) := by
        field_simp [hBf.ne', hk_pos.ne', hε.ne']
      rw [hsimp] at hmul
      have hlhs : -(n : ℝ) * η_ro ^ 2 / (2 * B_f ^ 2) = -(ε / (2 * (k : ℝ) * B_f ^ 2) * (n : ℝ)) := by
        rw [← hrate]
        ring
      linarith
    calc
      2 * (k : ℝ) * Real.exp (-(n : ℝ) * η_ro ^ 2 / (2 * B_f ^ 2))
          ≤ 2 * (k : ℝ) * Real.exp (-Real.log (4 * (k : ℝ) / δ)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hcoeff.le
      _ = 2 * (k : ℝ) * (4 * (k : ℝ) / δ)⁻¹ := by
            rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ = δ / 2 := by
            field_simp [hk_pos.ne', hδ.ne']
            ring
  have htail := staircase_end_to_end_feature_learning_tail hk s α hBf hbound hα hn hτ_pos hτ hη_pos
  have htail' : StatLean.StatisticalLearning.sampleLaw (unifCube d) n _ ≤ ENNReal.ofReal δ :=
    htail.trans (ENNReal.ofReal_le_ofReal (by linarith))
  refine prob_good_of_tail_le hδ.le ?_ htail'
  intro samples hnot hgood
  obtain ⟨_, hsupp, hmse, _, _⟩ := hgood
  rw [hkη] at hmse
  exact hnot ⟨hsupp, hmse⟩

end FiniteSampleGeneralization

/-! ## Section 5: Matching Lower Bounds (Degree-`<k` Polynomials, Additive, Fixed-Feature & CSQ) -/

section MatchingLowerBounds

variable {d : ℕ}

/-! ### Part 5A: Exact Orthogonality to Degree-`<k` Polynomials, Additive Models & Degree-`<k` Kernels -/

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

theorem bitToSign_pow_eq (b : ZMod 2) (e : ℕ) :
    bitToSign b ^ e = if Odd e then bitToSign b else 1 := by
  rcases Nat.even_or_odd e with hev | hodd
  · obtain ⟨q, rfl⟩ := hev
    have hno : ¬Odd (q + q) := Nat.not_odd_iff_even.mpr ⟨q, rfl⟩
    rw [ite_eq_right (fun h => hno h), ← two_mul, pow_mul, bitToSign_sq, one_pow]
  · obtain ⟨q, rfl⟩ := hodd
    have ho : Odd (2 * q + 1) := ⟨q, rfl⟩
    rw [ite_eq_left ho, pow_succ, pow_mul, bitToSign_sq, one_pow, one_mul]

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

/-- **Exact Walsh–Fourier Orthogonality to ALL Degree-`<k` Multivariate Polynomials**:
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

/-- **Exact Degree-`<k` Polynomial MSE Lower Bound on `k`-Sparse Parity**:
    every multivariate polynomial of total degree `< |S|` has exact population MSE
    `E[(p(x) - χ_S(x))²] = E[p(x)²] + 1 ≥ 1`. -/
theorem mvPolynomial_lt_parity_mse_lower_bound (S : Finset (Fin d)) (p : MvPolynomial (Fin d) ℝ)
    (hdeg : p.totalDegree < S.card) :
    popMSE (fun x => MvPolynomial.eval (embedBool x) p) (walshChar S) =
      cubeExpect (fun x => (MvPolynomial.eval (embedBool x) p) ^ 2) + 1 ∧
    1 ≤ popMSE (fun x => MvPolynomial.eval (embedBool x) p) (walshChar S) := by
  have hsq : ∀ x : Fin d → ZMod 2,
      (MvPolynomial.eval (embedBool x) p - walshChar S x) ^ 2 =
        (MvPolynomial.eval (embedBool x) p) ^ 2 -
          2 * (walshChar S x * MvPolynomial.eval (embedBool x) p) + 1 := by
    intro x
    have h1 := walshChar_sq S x
    nlinarith
  have heq : popMSE (fun x => MvPolynomial.eval (embedBool x) p) (walshChar S) =
      cubeExpect (fun x => (MvPolynomial.eval (embedBool x) p) ^ 2) + 1 := by
    unfold popMSE
    simp_rw [hsq]
    rw [cubeExpect_add, cubeExpect_sub, cubeExpect_mul_const, cubeExpect_const,
      walshChar_orth_mvPolynomial_lt S p hdeg]
    ring
  have hnn : 0 ≤ cubeExpect (fun x => (MvPolynomial.eval (embedBool x) p) ^ 2) :=
    cubeExpect_nonneg fun _ => sq_nonneg _
  exact ⟨heq, by linarith⟩

/-- **Degree-`<k` Kernel / RKHS Lower Bound**: any finite linear combination of kernel slices
    whose feature functions are polynomials of total degree `< |S|` suffers MSE `≥ 1` on `χ_S`. -/
theorem degree_lt_kernel_parity_mse_lower_bound {ι : Type*} (S : Finset (Fin d))
    (U : Finset ι) (c : ι → ℝ) (K : ι → MvPolynomial (Fin d) ℝ)
    (hdeg : ∀ u ∈ U, (K u).totalDegree < S.card) :
    1 ≤ popMSE (fun x => ∑ u ∈ U, c u * MvPolynomial.eval (embedBool x) (K u)) (walshChar S) := by
  rcases U.eq_empty_or_nonempty with rfl | hne
  · unfold popMSE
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

/-- **Additive / Linear Model MSE Lower Bound on `k`-Sparse Parity (`k ≥ 2`)**:
    every additive model `b + ∑ j, g j (x j)` suffers population MSE `≥ 1`. -/
theorem additive_model_parity_mse_lower_bound (S : Finset (Fin d)) (hS : 2 ≤ S.card)
    (b : ℝ) (g : Fin d → ZMod 2 → ℝ) :
    1 ≤ popMSE (fun x => b + ∑ j : Fin d, g j (x j)) (walshChar S) := by
  have hsq : ∀ x : Fin d → ZMod 2,
      ((b + ∑ j : Fin d, g j (x j)) - walshChar S x) ^ 2 =
        (b + ∑ j : Fin d, g j (x j)) ^ 2 -
          2 * ((b + ∑ j : Fin d, g j (x j)) * walshChar S x) + 1 := by
    intro x
    have h1 := walshChar_sq S x
    nlinarith
  unfold popMSE
  simp_rw [hsq]
  rw [cubeExpect_add, cubeExpect_sub, cubeExpect_mul_const, cubeExpect_const,
    additive_model_orth_walsh_ge_two S hS b g]
  have hnn : 0 ≤ cubeExpect (fun x => (b + ∑ j : Fin d, g j (x j)) ^ 2) :=
    cubeExpect_nonneg fun _ => sq_nonneg _
  linarith

/-- **Additive / Linear Model MSE Lower Bound on Leap-1 Staircase**:
    every additive model `b + ∑ j, g j (x j)` misses all degree-`≥ 2` rungs of the staircase and
    therefore suffers exact population MSE `≥ ∑_{r ≥ 1} (α r)²`. -/
theorem additive_model_staircase_mse_lower_bound {k : ℕ}
    (s : Fin k ↪ Fin d) (α : Fin k → ℝ) (b : ℝ) (g : Fin d → ZMod 2 → ℝ) :
    (∑ r : Fin k, if 1 ≤ r.val then (α r) ^ 2 else 0) ≤
      popMSE (fun x => b + ∑ j : Fin d, g j (x j)) (staircaseTarget s α) := by
  let hLow : (Fin d → ZMod 2) → ℝ := fun x =>
    (b + ∑ j : Fin d, g j (x j)) -
      ∑ r : Fin k, if r.val = 0 then α r * walshChar (prefixFinset s (r.val + 1)) x else 0
  let hHigh : (Fin d → ZMod 2) → ℝ := fun x =>
    ∑ r : Fin k, if 1 ≤ r.val then α r * walshChar (prefixFinset s (r.val + 1)) x else 0
  have hsplit : ∀ x : Fin d → ZMod 2,
      (b + ∑ j : Fin d, g j (x j)) - staircaseTarget s α x = hLow x - hHigh x := by
    intro x
    dsimp only [hLow, hHigh, staircaseTarget]
    have hsum : (∑ r : Fin k, α r * walshChar (prefixFinset s (r.val + 1)) x) =
        (∑ r : Fin k, if r.val = 0 then α r * walshChar (prefixFinset s (r.val + 1)) x else 0) +
        (∑ r : Fin k, if 1 ≤ r.val then α r * walshChar (prefixFinset s (r.val + 1)) x else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases h0 : r.val = 0
      · simp [h0]
      · have h1 : 1 ≤ r.val := by omega
        simp [h0, h1]
    linarith
  have horth : cubeExpect (fun x => hLow x * hHigh x) = 0 := by
    have hrew : ∀ x : Fin d → ZMod 2,
        hLow x * hHigh x =
          ∑ r : Fin k,
            if 1 ≤ r.val then
              α r * ((b + ∑ j : Fin d, g j (x j)) * walshChar (prefixFinset s (r.val + 1)) x) -
              ∑ m : Fin k,
                if m.val = 0 then
                  (α m * α r) * (walshChar (prefixFinset s (m.val + 1)) x *
                    walshChar (prefixFinset s (r.val + 1)) x)
                else 0
            else 0 := by
      intro x
      dsimp only [hLow, hHigh]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : 1 ≤ r.val
      · simp only [hr, ite_true, sub_mul, Finset.sum_mul]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun m _ => ?_
          by_cases hm : m.val = 0
          · simp only [hm, ite_true]; ring
          · simp [hm]
      · simp [hr]
    simp_rw [hrew]
    rw [cubeExpect_sum]
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hr : 1 ≤ r.val
    · simp only [hr, ite_true]
      rw [cubeExpect_sub, cubeExpect_mul_const, cubeExpect_sum]
      have hcard : 2 ≤ (prefixFinset s (r.val + 1)).card := by
        rw [card_prefixFinset s (Nat.succ_le_of_lt r.isLt)]
        omega
      rw [additive_model_orth_walsh_ge_two _ hcard b g, mul_zero, zero_sub]
      have h2 : (∑ m : Fin k, cubeExpect (fun x =>
          if m.val = 0 then
            (α m * α r) * (walshChar (prefixFinset s (m.val + 1)) x *
              walshChar (prefixFinset s (r.val + 1)) x)
          else 0)) = 0 := by
        refine Finset.sum_eq_zero fun m _ => ?_
        by_cases hm : m.val = 0
        · have hne : prefixFinset s (m.val + 1) ≠ prefixFinset s (r.val + 1) := by
            intro h
            have hmr := prefixFinset_injective s h
            have : m.val = r.val := congrArg Fin.val hmr
            omega
          simp only [hm, ite_true]
          rw [cubeExpect_mul_const, walshChar_orthonormal]
          have hne' : prefixFinset s (0 + 1) ≠ prefixFinset s (r.val + 1) := by
            simpa [hm] using hne
          rw [ite_eq_right (fun h => hne' h), mul_zero]
        · simp [hm, cubeExpect_const]
      rw [h2, neg_zero]
    · simp [hr, cubeExpect_const]
  have hHighSq : cubeExpect (fun x => hHigh x ^ 2) =
      ∑ r : Fin k, if 1 ≤ r.val then (α r) ^ 2 else 0 := by
    have hsq : ∀ x : Fin d → ZMod 2,
        hHigh x ^ 2 = ∑ r : Fin k, ∑ m : Fin k,
          ((if 1 ≤ r.val then α r else 0) * (if 1 ≤ m.val then α m else 0)) *
            (walshChar (prefixFinset s (r.val + 1)) x *
              walshChar (prefixFinset s (m.val + 1)) x) := by
      intro x
      have hh : hHigh x = ∑ r : Fin k, (if 1 ≤ r.val then α r else 0) *
          walshChar (prefixFinset s (r.val + 1)) x := by
        dsimp only [hHigh]
        refine Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
      rw [hh, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by ring
    simp_rw [hsq]
    rw [cubeExpect_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [cubeExpect_sum]
    simp_rw [cubeExpect_mul_const, walshChar_orthonormal]
    rw [Finset.sum_eq_single r]
    · by_cases hr : 1 ≤ r.val
      · simp [hr, sq]
      · simp [hr]
    · intro m _ hm
      have hne : prefixFinset s (r.val + 1) ≠ prefixFinset s (m.val + 1) :=
        fun h => hm (prefixFinset_injective s h).symm
      simp [hne]
    · intro hr
      exact absurd (Finset.mem_univ r) hr
  have hpyth : popMSE (fun x => b + ∑ j : Fin d, g j (x j)) (staircaseTarget s α) =
      cubeExpect (fun x => hLow x ^ 2) + cubeExpect (fun x => hHigh x ^ 2) := by
    unfold popMSE
    simp_rw [hsplit]
    have hsubsq : ∀ x, (hLow x - hHigh x) ^ 2 = hLow x ^ 2 - 2 * (hLow x * hHigh x) + hHigh x ^ 2 :=
      fun x => by ring
    simp_rw [hsubsq]
    rw [cubeExpect_add, cubeExpect_sub, cubeExpect_mul_const, horth]
    ring
  have hnn : 0 ≤ cubeExpect (fun x => hLow x ^ 2) := cubeExpect_nonneg fun _ => sq_nonneg _
  rw [hpyth, hHighSq]
  linarith

/-! ### Part 5B: Exact Fixed-Feature / Lazy-Kernel Dimension Lower Bound (`1 - M / C(d, k)`) -/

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
    ‖toL2 f - toL2 g‖ ^ 2 = popMSE f g := by
  rw [toL2_sub, norm_sq_toL2]
  rfl

/-- **Bessel's Inequality for Walsh Characters**: for any `v ∈ EuclideanSpace ℝ (Fin d → ZMod 2)`
    and any family `ℱ` of coordinate subsets, `∑_{S ∈ ℱ} ⟨v, e_S⟩² ≤ ‖v‖²`. -/
theorem bessel_walsh_subsets (v : EuclideanSpace ℝ (Fin d → ZMod 2))
    (ℱ : Finset (Finset (Fin d))) :
    ∑ S ∈ ℱ, (inner ℝ v (toL2 (walshChar S))) ^ 2 ≤ ‖v‖ ^ 2 := by
  let p : EuclideanSpace ℝ (Fin d → ZMod 2) :=
    ∑ S ∈ ℱ, inner ℝ v (toL2 (walshChar S)) • toL2 (walshChar S)
  have hvp : inner ℝ v p = ∑ S ∈ ℱ, (inner ℝ v (toL2 (walshChar S))) ^ 2 := by
    dsimp only [p]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [real_inner_smul_right, sq]
  have hpp : inner ℝ p p = ∑ S ∈ ℱ, (inner ℝ v (toL2 (walshChar S))) ^ 2 := by
    dsimp only [p]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [real_inner_smul_left, inner_sum]
    have hinner : (∑ T ∈ ℱ, inner ℝ (toL2 (walshChar S))
        (inner ℝ v (toL2 (walshChar T)) • toL2 (walshChar T))) =
        inner ℝ v (toL2 (walshChar S)) := by
      rw [Finset.sum_eq_single S]
      · rw [real_inner_smul_right, inner_toL2, walshChar_orthonormal]
        simp
      · intro T _ hTS
        rw [real_inner_smul_right, inner_toL2, walshChar_orthonormal]
        simp [Ne.symm hTS]
      · intro hnot
        exact absurd hS hnot
    rw [hinner, sq]
  have hnn : 0 ≤ ‖v - p‖ ^ 2 := sq_nonneg _
  have hexp : ‖v - p‖ ^ 2 = ‖v‖ ^ 2 - ∑ S ∈ ℱ, (inner ℝ v (toL2 (walshChar S))) ^ 2 := by
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq p, hvp, hpp]
    ring
  linarith

/-- **Subspace Projection Residual Lower Bound**: for any finite-dimensional subspace `V` of
    `L²({±1}^d)` with orthonormal basis `b`, every `y ∈ V` has distance squared to `u` at least
    `‖u‖² - ∑_r ⟨b_r, u⟩²`. -/
theorem subspace_dist_sq_lower_bound
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d → ZMod 2)))
    (b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V)
    (y : EuclideanSpace ℝ (Fin d → ZMod 2)) (hy : y ∈ V)
    (u : EuclideanSpace ℝ (Fin d → ZMod 2)) :
    ‖u‖ ^ 2 - ∑ r : Fin (Module.finrank ℝ V), (inner ℝ (b r : EuclideanSpace ℝ (Fin d → ZMod 2)) u) ^ 2 ≤
      ‖y - u‖ ^ 2 := by
  let proj : EuclideanSpace ℝ (Fin d → ZMod 2) :=
    ∑ r : Fin (Module.finrank ℝ V),
      inner ℝ (b r : EuclideanSpace ℝ (Fin d → ZMod 2)) u • (b r : EuclideanSpace ℝ (Fin d → ZMod 2))
  have hproj_mem : proj ∈ V := Submodule.sum_mem V fun r _ => Submodule.smul_mem V _ (b r).2
  have horth_basis : ∀ r : Fin (Module.finrank ℝ V),
      inner ℝ (b r : EuclideanSpace ℝ (Fin d → ZMod 2)) (u - proj) = 0 := by
    intro r
    rw [inner_sub_right]
    have hsum : inner ℝ (b r : EuclideanSpace ℝ (Fin d → ZMod 2)) proj =
        inner ℝ (b r : EuclideanSpace ℝ (Fin d → ZMod 2)) u := by
      dsimp only [proj]
      rw [inner_sum, Finset.sum_eq_single r]
      · rw [real_inner_smul_right]
        have h1 : inner ℝ (b r : EuclideanSpace ℝ (Fin d → ZMod 2)) (b r : EuclideanSpace ℝ (Fin d → ZMod 2)) = 1 := by
          rw [real_inner_self_eq_norm_sq]
          have hnorm : ‖(b r : EuclideanSpace ℝ (Fin d → ZMod 2))‖ = 1 :=
            b.orthonormal.1 r
          rw [hnorm, one_pow]
        rw [h1, mul_one]
      · intro j _ hjr
        rw [real_inner_smul_right]
        have h0 : inner ℝ (b r : EuclideanSpace ℝ (Fin d → ZMod 2)) (b j : EuclideanSpace ℝ (Fin d → ZMod 2)) = 0 := by
          simpa using b.orthonormal.2 (Ne.symm hjr)
        rw [h0, mul_zero]
      · intro hr
        exact absurd (Finset.mem_univ r) hr
    linarith
  have horth_V : ∀ z ∈ V, inner ℝ z (u - proj) = 0 := by
    intro z hz
    have hrep : (⟨z, hz⟩ : V) = ∑ r : Fin (Module.finrank ℝ V), inner ℝ (b r) (⟨z, hz⟩ : V) • b r :=
      (b.sum_repr' ⟨z, hz⟩).symm
    have hz_eq : z = ∑ r : Fin (Module.finrank ℝ V),
        inner ℝ (b r) (⟨z, hz⟩ : V) • (b r : EuclideanSpace ℝ (Fin d → ZMod 2)) := by
      have hcoe := congrArg (fun v : V => (v : EuclideanSpace ℝ (Fin d → ZMod 2))) hrep
      simpa using hcoe
    rw [hz_eq, sum_inner]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [real_inner_smul_left, horth_basis r, mul_zero]
  have hpyth : ‖y - u‖ ^ 2 = ‖y - proj‖ ^ 2 + ‖u - proj‖ ^ 2 := by
    have hsplit : y - u = (y - proj) - (u - proj) := by abel
    rw [hsplit, norm_sub_sq_real, horth_V (y - proj) (Submodule.sub_mem V hy hproj_mem)]
    ring
  have hres : ‖u - proj‖ ^ 2 =
      ‖u‖ ^ 2 - ∑ r : Fin (Module.finrank ℝ V), (inner ℝ (b r : EuclideanSpace ℝ (Fin d → ZMod 2)) u) ^ 2 := by
    have hup : inner ℝ u proj =
        ∑ r : Fin (Module.finrank ℝ V), (inner ℝ (b r : EuclideanSpace ℝ (Fin d → ZMod 2)) u) ^ 2 := by
      dsimp only [proj]
      rw [inner_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [real_inner_smul_right, real_inner_comm u (b r : EuclideanSpace ℝ (Fin d → ZMod 2)), sq]
    have hpp : ‖proj‖ ^ 2 =
        ∑ r : Fin (Module.finrank ℝ V), (inner ℝ (b r : EuclideanSpace ℝ (Fin d → ZMod 2)) u) ^ 2 := by
      have hzero := horth_V proj hproj_mem
      rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm u proj] at hzero
      linarith
    rw [norm_sub_sq_real, hup, hpp]
    ring
  linarith [sq_nonneg ‖y - proj‖]

/-- **Exact Fixed-Feature / Lazy-Kernel Average MSE Lower Bound on Pure `k`-Parity**:
    for ANY fixed S-blind `M`-dimensional feature map `Φ` and ANY (even oracle-chosen!) readout
    weights `W S : Fin M → ℝ` per `k`-subset `S`, the average population MSE over all `C(d, k)`
    subsets of size `k` is at least `1 - M / C(d, k)`. -/
theorem fixed_feature_parity_avg_mse_lower_bound {M k : ℕ} (hk : k ≤ d)
    (Φ : (Fin d → ZMod 2) → Fin M → ℝ)
    (W : Finset (Fin d) → Fin M → ℝ) :
    1 - (M : ℝ) / (d.choose k : ℝ) ≤
      (d.choose k : ℝ)⁻¹ *
        ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin d)),
          popMSE (fun x => ∑ j : Fin M, W S j * Φ x j) (walshChar S) := by
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin d → ZMod 2)) :=
    Submodule.span ℝ (Set.range fun j : Fin M => toL2 (fun x => Φ x j))
  have hfinrank : Module.finrank ℝ V ≤ M := by
    have h1 := finrank_span_le_card (R := ℝ) (s := Set.range fun j : Fin M => toL2 (fun x => Φ x j))
    rw [Set.toFinset_card] at h1
    have h2 : Fintype.card (Set.range fun j : Fin M => toL2 (fun x => Φ x j)) ≤ M := by
      have hcard := Fintype.card_range_le (fun j : Fin M => toL2 (fun x => Φ x j))
      simpa [Fintype.card_fin] using hcard
    exact h1.trans h2
  let b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V := stdOrthonormalBasis ℝ V
  let ℱ : Finset (Finset (Fin d)) := Finset.powersetCard k (Finset.univ : Finset (Fin d))
  have hcardℱ : ℱ.card = d.choose k := by
    simp [ℱ]
  have hchoose_pos : (0 : ℝ) < (d.choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos hk
  have hpt : ∀ S ∈ ℱ,
      1 - ∑ r : Fin (Module.finrank ℝ V),
          (inner ℝ (b r : EuclideanSpace ℝ (Fin d → ZMod 2)) (toL2 (walshChar S))) ^ 2 ≤
        popMSE (fun x => ∑ j : Fin M, W S j * Φ x j) (walshChar S) := by
    intro S _
    have hy : toL2 (fun x => ∑ j : Fin M, W S j * Φ x j) ∈ V := by
      have hlin : toL2 (fun x => ∑ j : Fin M, W S j * Φ x j) =
          ∑ j : Fin M, W S j • toL2 (fun x => Φ x j) := by
        rw [← toL2_sum]
        refine Finset.sum_congr rfl fun j _ => (toL2_smul (W S j) (fun x => Φ x j)).symm
      rw [hlin]
      refine Submodule.sum_mem V fun j _ => Submodule.smul_mem V _ ?_
      exact Submodule.subset_span ⟨j, rfl⟩
    have hdist := subspace_dist_sq_lower_bound V b
      (toL2 (fun x => ∑ j : Fin M, W S j * Φ x j)) hy (toL2 (walshChar S))
    have hnorm1 : ‖toL2 (walshChar S)‖ ^ 2 = 1 := by
      rw [norm_sq_toL2]
      simp_rw [walshChar_sq]
      exact cubeExpect_const 1
    rw [hnorm1, norm_sq_toL2_sub] at hdist
    exact hdist
  have hsum_le : (d.choose k : ℝ) - (M : ℝ) ≤
      ∑ S ∈ ℱ, popMSE (fun x => ∑ j : Fin M, W S j * Φ x j) (walshChar S) := by
    have h1 : ∑ S ∈ ℱ, (1 - ∑ r : Fin (Module.finrank ℝ V),
          (inner ℝ (b r : EuclideanSpace ℝ (Fin d → ZMod 2)) (toL2 (walshChar S))) ^ 2) ≤
        ∑ S ∈ ℱ, popMSE (fun x => ∑ j : Fin M, W S j * Φ x j) (walshChar S) :=
      Finset.sum_le_sum hpt
    have h2 : ∑ S ∈ ℱ, (1 - ∑ r : Fin (Module.finrank ℝ V),
          (inner ℝ (b r : EuclideanSpace ℝ (Fin d → ZMod 2)) (toL2 (walshChar S))) ^ 2) =
        (d.choose k : ℝ) -
          ∑ r : Fin (Module.finrank ℝ V), ∑ S ∈ ℱ,
            (inner ℝ (b r : EuclideanSpace ℝ (Fin d → ZMod 2)) (toL2 (walshChar S))) ^ 2 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcardℱ, Finset.sum_comm]
    have h3 : ∑ r : Fin (Module.finrank ℝ V), ∑ S ∈ ℱ,
          (inner ℝ (b r : EuclideanSpace ℝ (Fin d → ZMod 2)) (toL2 (walshChar S))) ^ 2 ≤
        (M : ℝ) := by
      calc
        ∑ r : Fin (Module.finrank ℝ V), ∑ S ∈ ℱ,
            (inner ℝ (b r : EuclideanSpace ℝ (Fin d → ZMod 2)) (toL2 (walshChar S))) ^ 2
            ≤ ∑ r : Fin (Module.finrank ℝ V), ‖(b r : EuclideanSpace ℝ (Fin d → ZMod 2))‖ ^ 2 :=
              Finset.sum_le_sum fun r _ => bessel_walsh_subsets (b r : EuclideanSpace ℝ (Fin d → ZMod 2)) ℱ
        _ = ∑ _r : Fin (Module.finrank ℝ V), (1 : ℝ) := by
              refine Finset.sum_congr rfl fun r _ => ?_
              have hunit : ‖(b r : EuclideanSpace ℝ (Fin d → ZMod 2))‖ = 1 :=
                b.orthonormal.1 r
              rw [hunit, one_pow]
        _ = (Module.finrank ℝ V : ℝ) := by simp
        _ ≤ (M : ℝ) := by exact_mod_cast hfinrank
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hchoose_pos.le)
  have hlhs : (d.choose k : ℝ)⁻¹ * ((d.choose k : ℝ) - (M : ℝ)) = 1 - (M : ℝ) / (d.choose k : ℝ) := by
    field_simp [hchoose_pos.ne']
  linarith

/-- **Worst-Case Fixed-Feature / Lazy-Kernel Lower Bound on Pure `k`-Parity**:
    for ANY fixed S-blind `M`-dimensional feature map `Φ` and ANY readout assignment `W`, there
    EXISTS a `k`-subset `S ⊆ Fin d` with population MSE `≥ 1 - M / C(d, k)`. -/
theorem fixed_feature_parity_worstCase_mse_lower_bound {M k : ℕ} (hk : k ≤ d)
    (Φ : (Fin d → ZMod 2) → Fin M → ℝ)
    (W : Finset (Fin d) → Fin M → ℝ) :
    ∃ S : Finset (Fin d), S.card = k ∧
      1 - (M : ℝ) / (d.choose k : ℝ) ≤
        popMSE (fun x => ∑ j : Fin M, W S j * Φ x j) (walshChar S) := by
  let ℱ : Finset (Finset (Fin d)) := Finset.powersetCard k (Finset.univ : Finset (Fin d))
  have havg := fixed_feature_parity_avg_mse_lower_bound hk Φ W
  have hcardℱ : ℱ.card = d.choose k := by simp [ℱ]
  have hchoose_pos : (0 : ℝ) < (d.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hneℱ : ℱ.Nonempty := Finset.card_pos.mp (by rw [hcardℱ]; exact Nat.choose_pos hk)
  by_contra hnone
  push Not at hnone
  have hlt_all : ∀ S ∈ ℱ,
      popMSE (fun x => ∑ j : Fin M, W S j * Φ x j) (walshChar S) <
        1 - (M : ℝ) / (d.choose k : ℝ) := fun S hS =>
    hnone S (Finset.mem_powersetCard.mp hS).2
  have hsum_lt :
      ∑ S ∈ ℱ, popMSE (fun x => ∑ j : Fin M, W S j * Φ x j) (walshChar S) <
        ∑ _S ∈ ℱ, (1 - (M : ℝ) / (d.choose k : ℝ)) :=
    Finset.sum_lt_sum_of_nonempty hneℱ hlt_all
  rw [Finset.sum_const, nsmul_eq_mul, hcardℱ] at hsum_lt
  have hmul := mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hchoose_pos)
  have hrhs : (d.choose k : ℝ)⁻¹ * ((d.choose k : ℝ) * (1 - (M : ℝ) / (d.choose k : ℝ))) =
      1 - (M : ℝ) / (d.choose k : ℝ) := by
    field_simp [hchoose_pos.ne']
  rw [hrhs] at hmul
  linarith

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

/-- **Worst-Case Fixed-Feature / Lazy-Kernel Lower Bound on the Leap-1 Staircase Class**:
    on the EXACT same leap-1 staircase task solved by our width-`k` feature-learning net in
    `O(k² log(kd/δ))` samples, ANY fixed S-blind `M`-dimensional feature map `Φ` (with even
    oracle readouts `W`) must suffer worst-case population MSE
    `≥ (α (k - 1))² * (1 - M / C(d, k))` over the class of unknown ordered `k`-staircases! -/
theorem fixed_feature_staircase_worstCase_mse_lower_bound {M k : ℕ}
    (hk1 : 1 ≤ k) (hkd : k ≤ d) (α : Fin k → ℝ)
    (Φ : (Fin d → ZMod 2) → Fin M → ℝ)
    (W : (Fin k ↪ Fin d) → Fin M → ℝ) :
    ∃ s : Fin k ↪ Fin d,
      (α ⟨k - 1, by omega⟩) ^ 2 * (1 - (M : ℝ) / (d.choose k : ℝ)) ≤
        popMSE (fun x => ∑ j : Fin M, W s j * Φ x j) (staircaseTarget s α) := by
  let αTop : ℝ := α ⟨k - 1, by omega⟩
  let embOfSet : ∀ S : Finset (Fin d), S.card = k → (Fin k ↪ Fin d) :=
    fun S hS => (S.orderEmbOfFin hS).toEmbedding
  by_cases hα0 : αTop = 0
  · obtain ⟨S, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin d)))
      (by simpa using hkd)
    refine ⟨embOfSet S hS.2, ?_⟩
    rw [show α ⟨k - 1, by omega⟩ = αTop from rfl, hα0, zero_pow (by norm_num), zero_mul]
    exact popMSE_nonneg _ _
  · let Ψ : (Fin d → ZMod 2) → Fin M → ℝ := fun x j => walshDegProj k (fun z => Φ z j) x
    let W_scaled : Finset (Fin d) → Fin M → ℝ := fun S j =>
      if hS : S.card = k then W (embOfSet S hS) j / αTop else 0
    obtain ⟨S, hScard, hpar⟩ := fixed_feature_parity_worstCase_mse_lower_bound hkd Ψ W_scaled
    let s : Fin k ↪ Fin d := embOfSet S hScard
    have hsupp : staircaseSupport s = S := by
      ext j
      simp only [staircaseSupport, Finset.mem_image, Finset.mem_univ, true_and, s, embOfSet]
      constructor
      · rintro ⟨t, rfl⟩
        exact Finset.orderEmbOfFin_mem S hScard t
      · intro hj
        have hrange := Finset.range_orderEmbOfFin S hScard
        have hjmem : j ∈ Set.range (S.orderEmbOfFin hScard) := by
          rw [hrange]
          exact hj
        exact hjmem
    refine ⟨s, ?_⟩
    let h : (Fin d → ZMod 2) → ℝ := fun x => ∑ j : Fin M, W s j * Φ x j
    let h_k : (Fin d → ZMod 2) → ℝ := fun x => ∑ j : Fin M, W s j * Ψ x j
    let g_low : (Fin d → ZMod 2) → ℝ := fun x =>
      ∑ r : Fin k, if r.val < k - 1 then α r * walshChar (prefixFinset s (r.val + 1)) x else 0
    have htarget : ∀ x, staircaseTarget s α x = g_low x + αTop * walshChar S x := by
      intro x
      unfold staircaseTarget
      dsimp only [g_low, αTop]
      have htop_r : prefixFinset s ((k - 1) + 1) = S := by
        rw [show k - 1 + 1 = k by omega, prefixFinset_full s, hsupp]
      have hsplit : (∑ r : Fin k, α r * walshChar (prefixFinset s (r.val + 1)) x) =
          (∑ r : Fin k, if r.val < k - 1 then α r * walshChar (prefixFinset s (r.val + 1)) x else 0) +
          (∑ r : Fin k, if r.val = k - 1 then α r * walshChar (prefixFinset s (r.val + 1)) x else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases hlt : r.val < k - 1
        · have hne : r.val ≠ k - 1 := by omega
          simp [hlt, hne]
        · have heq : r.val = k - 1 := by omega
          simp [heq]
      rw [hsplit]
      congr 1
      rw [Finset.sum_eq_single ⟨k - 1, by omega⟩]
      · simp [htop_r]
      · intro r _ hr
        have hne : r.val ≠ k - 1 := fun h => hr (Fin.ext h)
        simp [hne]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    have hhk_proj : ∀ x, h_k x = walshDegProj k h x := by
      intro x
      dsimp only [h_k, Ψ, walshDegProj, h]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T _ => ?_
      have hce : cubeExpect (fun z => (∑ j : Fin M, W s j * Φ z j) * walshChar T z) =
          ∑ j : Fin M, W s j * cubeExpect (fun z => Φ z j * walshChar T z) := by
        have h1 : ∀ z, (∑ j : Fin M, W s j * Φ z j) * walshChar T z =
            ∑ j : Fin M, W s j * (Φ z j * walshChar T z) := fun z => by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
        simp_rw [h1]
        rw [cubeExpect_sum]
        refine Finset.sum_congr rfl fun j _ => cubeExpect_mul_const _ _
      rw [hce, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    have horth : cubeExpect (fun x => ((h x - h_k x) - g_low x) * (h_k x - αTop * walshChar S x)) = 0 := by
      have h1 : cubeExpect (fun x => (h x - h_k x) * h_k x) = 0 := by
        have hmul : ∀ x, (h x - h_k x) * h_k x =
            ∑ T ∈ Finset.powersetCard k (Finset.univ : Finset (Fin d)),
              cubeExpect (fun z => h z * walshChar T z) * ((h x - walshDegProj k h x) * walshChar T x) := by
          intro x
          rw [hhk_proj x]
          conv_lhs => rhs; unfold walshDegProj
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun T _ => by ring
        simp_rw [hmul]
        rw [cubeExpect_sum]
        refine Finset.sum_eq_zero fun T hT => ?_
        rw [cubeExpect_mul_const, walshDegProj_orth_residual k h (Finset.mem_powersetCard.mp hT).2,
          mul_zero]
      have h2 : cubeExpect (fun x => (h x - h_k x) * (αTop * walshChar S x)) = 0 := by
        have hmul : ∀ x, (h x - h_k x) * (αTop * walshChar S x) =
            αTop * ((h x - walshDegProj k h x) * walshChar S x) := fun x => by
          rw [hhk_proj]; ring
        simp_rw [hmul]
        rw [cubeExpect_mul_const, walshDegProj_orth_residual k h hScard, mul_zero]
      have h3 : cubeExpect (fun x => g_low x * h_k x) = 0 := by
        simp_rw [hhk_proj]
        have hmul : ∀ x, g_low x * walshDegProj k h x =
            ∑ r : Fin k, if r.val < k - 1 then
              α r * (walshDegProj k h x * walshChar (prefixFinset s (r.val + 1)) x)
            else 0 := by
          intro x
          dsimp only [g_low]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => ?_
          split_ifs <;> ring
        simp_rw [hmul]
        rw [cubeExpect_sum]
        refine Finset.sum_eq_zero fun r _ => ?_
        by_cases hlt : r.val < k - 1
        · simp only [hlt, ite_true]
          rw [cubeExpect_mul_const, walshDegProj_orth_lower_walsh k h]
          · simp
          · rw [card_prefixFinset s (Nat.succ_le_of_lt r.isLt)]; omega
        · simp [hlt, cubeExpect_const]
      have h4 : cubeExpect (fun x => g_low x * (αTop * walshChar S x)) = 0 := by
        have hmul : ∀ x, g_low x * (αTop * walshChar S x) =
            ∑ r : Fin k, if r.val < k - 1 then
              (α r * αTop) * (walshChar (prefixFinset s (r.val + 1)) x * walshChar S x)
            else 0 := by
          intro x
          dsimp only [g_low]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => ?_
          split_ifs <;> ring
        simp_rw [hmul]
        rw [cubeExpect_sum]
        refine Finset.sum_eq_zero fun r _ => ?_
        by_cases hlt : r.val < k - 1
        · simp only [hlt, ite_true]
          rw [cubeExpect_mul_const, walshChar_orthonormal]
          have hne : prefixFinset s (r.val + 1) ≠ S := by
            intro heq
            have hc := congrArg Finset.card heq
            rw [card_prefixFinset s (Nat.succ_le_of_lt r.isLt), hScard] at hc
            omega
          simp [hne]
        · simp [hlt, cubeExpect_const]
      have hrew : ∀ x, ((h x - h_k x) - g_low x) * (h_k x - αTop * walshChar S x) =
          ((h x - h_k x) * h_k x - (h x - h_k x) * (αTop * walshChar S x)) -
          (g_low x * h_k x - g_low x * (αTop * walshChar S x)) := fun x => by ring
      simp_rw [hrew]
      rw [cubeExpect_sub, cubeExpect_sub, cubeExpect_sub, h1, h2, h3, h4]
      ring
    have hpyth : popMSE h (staircaseTarget s α) =
        cubeExpect (fun x => ((h x - h_k x) - g_low x) ^ 2) +
          popMSE h_k (fun x => αTop * walshChar S x) := by
      unfold popMSE
      have hrew : ∀ x, (h x - staircaseTarget s α x) ^ 2 =
          ((h x - h_k x) - g_low x) ^ 2 +
            2 * (((h x - h_k x) - g_low x) * (h_k x - αTop * walshChar S x)) +
            (h_k x - αTop * walshChar S x) ^ 2 := fun x => by
        rw [htarget x]; ring
      simp_rw [hrew]
      rw [cubeExpect_add, cubeExpect_add, cubeExpect_mul_const, horth]
      ring
    have hscale : popMSE h_k (fun x => αTop * walshChar S x) =
        αTop ^ 2 * popMSE (fun x => ∑ j : Fin M, W_scaled S j * Ψ x j) (walshChar S) := by
      unfold popMSE
      have hrew : ∀ x, (h_k x - αTop * walshChar S x) ^ 2 =
          αTop ^ 2 * ((∑ j : Fin M, W_scaled S j * Ψ x j) - walshChar S x) ^ 2 := by
        intro x
        have hsum : (∑ j : Fin M, W_scaled S j * Ψ x j) = h_k x / αTop := by
          dsimp only [W_scaled, h_k, s]
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ => by
            rw [dite_eq_left hScard]
            ring
        rw [hsum]
        field_simp [hα0]
      simp_rw [hrew]
      exact cubeExpect_mul_const _ _
    have hnn : 0 ≤ cubeExpect (fun x => ((h x - h_k x) - g_low x) ^ 2) :=
      cubeExpect_nonneg fun _ => sq_nonneg _
    have hlb : αTop ^ 2 * (1 - (M : ℝ) / (d.choose k : ℝ)) ≤
        popMSE h_k (fun x => αTop * walshChar S x) := by
      rw [hscale]
      exact mul_le_mul_of_nonneg_left hpar (sq_nonneg αTop)
    change αTop ^ 2 * (1 - (M : ℝ) / (d.choose k : ℝ)) ≤ popMSE h (staircaseTarget s α)
    linarith

/-! ### Part 5C: Correlational Statistical Query (CSQ) Query-Complexity Lower Bound -/

/-- **Correlational Statistical Query (CSQ) Lower Bound**:
    For any `Q` unit-variance queries `queries : Fin Q → (Fin d → ZMod 2) → ℝ` (`E[q_t²] ≤ 1`)
    and tolerance `τ > 0`, whenever `Q < τ² * C(d, k)` there EXISTS an adversarial `k`-subset
    `S ⊆ Fin d` whose correlation with EVERY query `q_t` is strictly below `τ` (so the CSQ oracle
    can legally return `0` on all `Q` queries). -/
theorem csq_query_complexity_lower_bound {Q k : ℕ}
    (queries : Fin Q → (Fin d → ZMod 2) → ℝ)
    (hunit : ∀ t : Fin Q, cubeExpect (fun x => (queries t x) ^ 2) ≤ 1)
    {τ : ℝ} (hτ : 0 < τ) (hQ : (Q : ℝ) < τ ^ 2 * (d.choose k : ℝ)) :
    ∃ S : Finset (Fin d), S.card = k ∧
      ∀ t : Fin Q, |cubeExpect (fun x => queries t x * walshChar S x)| < τ := by
  let ℱ : Finset (Finset (Fin d)) := Finset.powersetCard k (Finset.univ : Finset (Fin d))
  let hit : Fin Q → Finset (Finset (Fin d)) := fun t =>
    ℱ.filter fun S => τ ≤ |cubeExpect (fun x => queries t x * walshChar S x)|
  have hhit_card : ∀ t : Fin Q, (hit t).card * τ ^ 2 ≤ 1 := by
    intro t
    have hbes := bessel_walsh_subsets (toL2 (queries t)) (hit t)
    rw [norm_sq_toL2] at hbes
    have hlow : (hit t).card * τ ^ 2 ≤
        ∑ S ∈ hit t, (inner ℝ (toL2 (queries t)) (toL2 (walshChar S))) ^ 2 := by
      calc
        ((hit t).card : ℝ) * τ ^ 2 = ∑ _S ∈ hit t, τ ^ 2 := by simp
        _ ≤ ∑ S ∈ hit t, (inner ℝ (toL2 (queries t)) (toL2 (walshChar S))) ^ 2 := by
              refine Finset.sum_le_sum fun S hS => ?_
              rw [inner_toL2, ← sq_abs (cubeExpect fun x => queries t x * walshChar S x)]
              have hge : τ ≤ |cubeExpect (fun x => queries t x * walshChar S x)| :=
                (Finset.mem_filter.mp hS).2
              exact pow_le_pow_left₀ hτ.le hge 2
    exact hlow.trans (hbes.trans (hunit t))
  let allHits : Finset (Finset (Fin d)) := Finset.univ.biUnion hit
  have hall_le : (allHits.card : ℝ) * τ ^ 2 ≤ (Q : ℝ) := by
    have hcard_union : (allHits.card : ℝ) ≤ ∑ t : Fin Q, ((hit t).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    calc
      (allHits.card : ℝ) * τ ^ 2 ≤ (∑ t : Fin Q, ((hit t).card : ℝ)) * τ ^ 2 :=
        mul_le_mul_of_nonneg_right hcard_union (sq_nonneg τ)
      _ = ∑ t : Fin Q, ((hit t).card : ℝ) * τ ^ 2 := Finset.sum_mul _ _ _
      _ ≤ ∑ _t : Fin Q, (1 : ℝ) := Finset.sum_le_sum fun t _ => hhit_card t
      _ = (Q : ℝ) := by simp
  have hlt_real : (allHits.card : ℝ) < (ℱ.card : ℝ) := by
    have hcardℱ : (ℱ.card : ℝ) = (d.choose k : ℝ) := by simp [ℱ]
    rw [hcardℱ]
    have hτ2 : 0 < τ ^ 2 := sq_pos_of_pos hτ
    have hprod : (allHits.card : ℝ) * τ ^ 2 < (d.choose k : ℝ) * τ ^ 2 := by linarith
    exact lt_of_mul_lt_mul_right hprod hτ2.le
  have hlt_nat : allHits.card < ℱ.card := by exact_mod_cast hlt_real
  have hsub : allHits ⊆ ℱ := by
    intro S hS
    obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hS
    exact (Finset.mem_filter.mp ht).1
  have hnonempty : (ℱ \ allHits).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    omega
  obtain ⟨S, hS⟩ := hnonempty
  obtain ⟨hSℱ, hSnot⟩ := Finset.mem_sdiff.mp hS
  refine ⟨S, (Finset.mem_powersetCard.mp hSℱ).2, fun t => ?_⟩
  by_contra hge
  push Not at hge
  have hmem_hit : S ∈ hit t := Finset.mem_filter.mpr ⟨hSℱ, hge⟩
  exact hSnot (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, hmem_hit⟩)

end MatchingLowerBounds

/-! ## Section 6: Concrete Non-Vacuous Separation Witness (`d = 32, k = 3`) & Typed Open Frontier -/

section ConcreteWitnessAndOpenFrontier

/-- Elementary exponential upper bound `exp (-m * x) ≤ (1 + x)⁻¹ ^ m` via `1 + x ≤ exp x`. -/
theorem exp_neg_mul_le_inv_pow {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    Real.exp (-((m : ℝ) * x)) ≤ ((1 + x) ^ m)⁻¹ := by
  have hbase : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hpow : (1 + x) ^ m ≤ Real.exp ((m : ℝ) * x) := by
    calc
      (1 + x) ^ m ≤ (Real.exp x) ^ m := pow_le_pow_left₀ (by linarith) hbase m
      _ = Real.exp ((m : ℝ) * x) := (Real.exp_nat_mul x m).symm
  rw [Real.exp_neg]
  exact inv_anti₀ (by positivity) hpow

/-- **Concrete Non-Vacuous End-to-End Separation Witness (`d = 32, k = 3`, `|X| = 2^32`)**:
    On the `32`-dimensional Boolean hypercube (`4,294,967,296` inputs) with unknown `3`-step unit
    leap-1 staircase `f_s(x) = x_{s_0} + x_{s_0} x_{s_1} + x_{s_0} x_{s_1} x_{s_2}`:
    1. **Feature-Learning Upper Bound (width `m = 3`, `n = 6000` IID samples = `0.00014%` of `2^32`)**:
       with probability `≥ 99/100` (`δ = 1/100`), our S-blind `trainedStaircaseNet` recovers the
       exact `3`-element support `S`, achieves population MSE `≤ 1/10`, and achieves **EXACT ZERO
       0-1 classification risk (`popZeroOneRisk = 0`)** across all `2^32` inputs.
    2. **Additive / Linear Lower Bound**: EVERY additive model `b + ∑ j, g j (x j)` suffers
       population MSE `≥ 2` on the exact same staircase target.
    3. **Fixed-Feature / Lazy-Kernel Lower Bound (`M = 2480` fixed features, `826×` wider!)**:
       EVERY fixed S-blind `2480`-dimensional feature map suffers worst-case population MSE `≥ 1/2`
       on the exact same `d = 32, k = 3` staircase class.
    4. **CSQ Lower Bound**: EVERY `49` unit-variance CSQ queries at tolerance `τ = 1/10` miss at
       least one `3`-subset `S ⊆ Fin 32`. -/
theorem witness_d32_k3_feature_learning_vs_lazy_separation
    (s : Fin 3 ↪ Fin 32)
    (b : ℝ) (g : Fin 32 → ZMod 2 → ℝ)
    (Φ : (Fin 32 → ZMod 2) → Fin 2480 → ℝ)
    (W : (Fin 3 ↪ Fin 32) → Fin 2480 → ℝ)
    (queries : Fin 49 → (Fin 32 → ZMod 2) → ℝ)
    (hunit : ∀ t : Fin 49, cubeExpect (fun x => (queries t x) ^ 2) ≤ 1) :
    ((99 / 100 : ℝ) ≤
      (StatLean.StatisticalLearning.sampleLaw (unifCube 32) 6000).real
        {samples |
          (∀ j : Fin 32,
            j ∈ staircaseSupport s ↔
              learnedWeightsAfter (labelSamples (staircaseTarget s (fun _ => 1)) samples) (1 / 3) 3 j =
                Real.pi / 2) ∧
          (popMSE
            (fun x => (trainedStaircaseNet 3 (labelSamples (staircaseTarget s (fun _ => 1)) samples) (1 / 3)).forward
              (embedBool x))
            (staircaseTarget s (fun _ => 1)) ≤ (1 / 10 : ℝ)) ∧
          (popZeroOneRisk
            (fun x => (trainedStaircaseNet 3 (labelSamples (staircaseTarget s (fun _ => 1)) samples) (1 / 3)).forward
              (embedBool x))
            (staircaseTarget s (fun _ => 1)) = 0)}) ∧
    ((2 : ℝ) ≤ popMSE (fun x => b + ∑ j : Fin 32, g j (x j)) (staircaseTarget s (fun _ => 1))) ∧
    (∃ s_adv : Fin 3 ↪ Fin 32,
      (1 / 2 : ℝ) ≤
        popMSE (fun x => ∑ j : Fin 2480, W s_adv j * Φ x j)
          (staircaseTarget s_adv (fun _ => 1))) ∧
    (∃ S_csq : Finset (Fin 32), S_csq.card = 3 ∧
      ∀ t : Fin 49, |cubeExpect (fun x => queries t x * walshChar S_csq x)| < (1 / 10 : ℝ)) := by
  have hbound : ∀ x : Fin 32 → ZMod 2, |staircaseTarget s (fun _ => 1) x| ≤ 3 := by
    intro x
    calc
      |staircaseTarget s (fun _ => 1) x| ≤ ∑ _r : Fin 3, |(1 : ℝ)| := abs_staircaseTarget_le s _ x
      _ = 3 := by norm_num
  have hmargin : ∀ x : Fin 32 → ZMod 2, (1 : ℝ) ≤ |staircaseTarget s (fun _ => 1) x| :=
    fun x => odd_unit_staircase_margin_ge_one (⟨1, rfl⟩ : Odd 3) s x
  have htail_bound :
      2 * ((3 * 32 : ℕ) : ℝ) * Real.exp (-((6000 : ℕ) : ℝ) * (1 / 3 : ℝ) ^ 2 / (2 * (3 : ℝ) ^ 2)) +
      2 * ((3 : ℕ) : ℝ) * Real.exp (-((6000 : ℕ) : ℝ) * (1 / 6 : ℝ) ^ 2 / (2 * (3 : ℝ) ^ 2)) ≤
      (1 / 100 : ℝ) := by
    have hexp1 : Real.exp (-((6000 : ℕ) : ℝ) * (1 / 3 : ℝ) ^ 2 / (2 * (3 : ℝ) ^ 2)) ≤
        ((1 + (3 : ℝ)) ^ 12)⁻¹ := by
      have hle : -((6000 : ℕ) : ℝ) * (1 / 3 : ℝ) ^ 2 / (2 * (3 : ℝ) ^ 2) ≤ -(((12 : ℕ) : ℝ) * 3) := by
        norm_num
      exact (Real.exp_le_exp.mpr hle).trans (exp_neg_mul_le_inv_pow (x := 3) (by norm_num) 12)
    have hexp2 : Real.exp (-((6000 : ℕ) : ℝ) * (1 / 6 : ℝ) ^ 2 / (2 * (3 : ℝ) ^ 2)) ≤
        ((1 + (1 / 2 : ℝ)) ^ 18)⁻¹ := by
      have hle : -((6000 : ℕ) : ℝ) * (1 / 6 : ℝ) ^ 2 / (2 * (3 : ℝ) ^ 2) ≤ -(((18 : ℕ) : ℝ) * (1 / 2)) := by
        norm_num
      exact (Real.exp_le_exp.mpr hle).trans (exp_neg_mul_le_inv_pow (x := 1 / 2) (by norm_num) 18)
    have ht1 : 2 * ((3 * 32 : ℕ) : ℝ) *
        Real.exp (-((6000 : ℕ) : ℝ) * (1 / 3 : ℝ) ^ 2 / (2 * (3 : ℝ) ^ 2)) ≤ (1 / 200 : ℝ) := by
      calc
        2 * ((3 * 32 : ℕ) : ℝ) *
            Real.exp (-((6000 : ℕ) : ℝ) * (1 / 3 : ℝ) ^ 2 / (2 * (3 : ℝ) ^ 2))
            ≤ 2 * ((3 * 32 : ℕ) : ℝ) * ((1 + (3 : ℝ)) ^ 12)⁻¹ :=
              mul_le_mul_of_nonneg_left hexp1 (by positivity)
        _ ≤ (1 / 200 : ℝ) := by norm_num
    have ht2 : 2 * ((3 : ℕ) : ℝ) *
        Real.exp (-((6000 : ℕ) : ℝ) * (1 / 6 : ℝ) ^ 2 / (2 * (3 : ℝ) ^ 2)) ≤ (1 / 200 : ℝ) := by
      calc
        2 * ((3 : ℕ) : ℝ) *
            Real.exp (-((6000 : ℕ) : ℝ) * (1 / 6 : ℝ) ^ 2 / (2 * (3 : ℝ) ^ 2))
            ≤ 2 * ((3 : ℕ) : ℝ) * ((1 + (1 / 2 : ℝ)) ^ 18)⁻¹ :=
              mul_le_mul_of_nonneg_left hexp2 (by positivity)
        _ ≤ (1 / 200 : ℝ) := by norm_num
    linarith
  have hprob := staircase_end_to_end_generalization_prob (d := 32) (k := 3) (n := 6000)
    (hk := by norm_num) (s := s) (α := fun _ => 1)
    (B_f := 3) (α_min := 1) (τ := 1 / 3) (η_ro := 1 / 6) (γ₀ := 1) (δ := 1 / 100)
    (hBf := by norm_num) (hbound := hbound) (hα := fun _ => by norm_num)
    (hmargin := hmargin) (hn := by norm_num) (hτ_pos := by norm_num) (hτ := by norm_num)
    (hη := by norm_num) (hγ := by norm_num) (hδ_pos := by norm_num) (hδ := htail_bound)
  have hpart1 : (99 / 100 : ℝ) ≤
      (StatLean.StatisticalLearning.sampleLaw (unifCube 32) 6000).real
        {samples |
          (∀ j : Fin 32,
            j ∈ staircaseSupport s ↔
              learnedWeightsAfter (labelSamples (staircaseTarget s (fun _ => 1)) samples) (1 / 3) 3 j =
                Real.pi / 2) ∧
          (popMSE
            (fun x => (trainedStaircaseNet 3 (labelSamples (staircaseTarget s (fun _ => 1)) samples) (1 / 3)).forward
              (embedBool x))
            (staircaseTarget s (fun _ => 1)) ≤ (1 / 10 : ℝ)) ∧
          (popZeroOneRisk
            (fun x => (trainedStaircaseNet 3 (labelSamples (staircaseTarget s (fun _ => 1)) samples) (1 / 3)).forward
              (embedBool x))
            (staircaseTarget s (fun _ => 1)) = 0)} := by
    have hmono : (StatLean.StatisticalLearning.sampleLaw (unifCube 32) 6000).real
        {samples |
          (∀ j : Fin 32,
            j ∈ staircaseSupport s ↔
              learnedWeightsAfter (labelSamples (staircaseTarget s (fun _ => 1)) samples) (1 / 3) 3 j =
                Real.pi / 2) ∧
          (popMSE
            (fun x => (trainedStaircaseNet 3 (labelSamples (staircaseTarget s (fun _ => 1)) samples) (1 / 3)).forward
              (embedBool x))
            (staircaseTarget s (fun _ => 1)) ≤ ((3 : ℕ) : ℝ) * (1 / 6 : ℝ) ^ 2) ∧
          (popZeroOneRisk
            (fun x => (trainedStaircaseNet 3 (labelSamples (staircaseTarget s (fun _ => 1)) samples) (1 / 3)).forward
              (embedBool x))
            (staircaseTarget s (fun _ => 1)) = 0)} ≤
        (StatLean.StatisticalLearning.sampleLaw (unifCube 32) 6000).real
        {samples |
          (∀ j : Fin 32,
            j ∈ staircaseSupport s ↔
              learnedWeightsAfter (labelSamples (staircaseTarget s (fun _ => 1)) samples) (1 / 3) 3 j =
                Real.pi / 2) ∧
          (popMSE
            (fun x => (trainedStaircaseNet 3 (labelSamples (staircaseTarget s (fun _ => 1)) samples) (1 / 3)).forward
              (embedBool x))
            (staircaseTarget s (fun _ => 1)) ≤ (1 / 10 : ℝ)) ∧
          (popZeroOneRisk
            (fun x => (trainedStaircaseNet 3 (labelSamples (staircaseTarget s (fun _ => 1)) samples) (1 / 3)).forward
              (embedBool x))
            (staircaseTarget s (fun _ => 1)) = 0)} := by
      refine MeasureTheory.measureReal_mono ?_
      intro samples ⟨h1, h2, h3⟩
      exact ⟨h1, h2.trans (by norm_num), h3⟩
    have h99 : (99 / 100 : ℝ) = 1 - 1 / 100 := by norm_num
    rw [h99]
    exact hprob.trans hmono
  have hpart2 : (2 : ℝ) ≤
      popMSE (fun x => b + ∑ j : Fin 32, g j (x j)) (staircaseTarget s (fun _ => 1)) := by
    have hadd := additive_model_staircase_mse_lower_bound s (fun _ => 1) b g
    have hsum2 : (∑ r : Fin 3, if 1 ≤ r.val then ((1 : ℝ)) ^ 2 else 0) = 2 := by
      rw [Fin.sum_univ_three]
      norm_num
    linarith
  have hpart3 : ∃ s_adv : Fin 3 ↪ Fin 32,
      (1 / 2 : ℝ) ≤
        popMSE (fun x => ∑ j : Fin 2480, W s_adv j * Φ x j)
          (staircaseTarget s_adv (fun _ => 1)) := by
    obtain ⟨s_adv, hlb⟩ := fixed_feature_staircase_worstCase_mse_lower_bound
      (d := 32) (M := 2480) (k := 3) (by norm_num) (by norm_num) (fun _ => 1) Φ W
    have hval : ((1 : ℝ)) ^ 2 * (1 - (2480 : ℝ) / ((Nat.choose 32 3 : ℕ) : ℝ)) = 1 / 2 := by
      have hc : Nat.choose 32 3 = 4960 := by decide
      rw [hc]
      norm_num
    exact ⟨s_adv, by linarith⟩
  have hpart4 : ∃ S_csq : Finset (Fin 32), S_csq.card = 3 ∧
      ∀ t : Fin 49, |cubeExpect (fun x => queries t x * walshChar S_csq x)| < (1 / 10 : ℝ) := by
    have hc : Nat.choose 32 3 = 4960 := by decide
    refine csq_query_complexity_lower_bound (d := 32) (Q := 49) (k := 3)
      queries hunit (by norm_num) ?_
    rw [hc]
    norm_num
  exact ⟨hpart1, hpart2, hpart3, hpart4⟩

/-! ### Formally Typed Open Frontier Conjecture: Unrestricted Random-Init SGD on Pure `k`-Parity -/

/-- One simultaneous full-batch empirical gradient descent step on BOTH layers `(W₁, W₂)` of
    `TwoLayerNet d m` with learning rates `(η₁, η₂)` and L2 weight decay `wd`, using the exact
    `HasDerivAt` gradients `empLossGradW1` and `empLossGradW2`. -/
def jointEmpiricalGDStep {d m n : ℕ}
    (D : Fin n → (Fin d → ZMod 2) × ℝ) (η₁ η₂ wd : ℝ)
    (net : TwoLayerNet d m) : TwoLayerNet d m where
  W₁ := fun a j => (1 - η₁ * wd) * net.W₁ a j - η₁ * empLossGradW1 D net a j
  W₂ := fun c r => (1 - η₂ * wd) * net.W₂ c r - η₂ * empLossGradW2 D net r
  act := net.act

/-- `T` steps of unrestricted joint empirical gradient descent from an initial network `net₀`. -/
def jointEmpiricalGDTrajectory {d m n : ℕ}
    (D : Fin n → (Fin d → ZMod 2) × ℝ) (η₁ η₂ wd : ℝ) (T : ℕ)
    (net₀ : TwoLayerNet d m) : TwoLayerNet d m :=
  (jointEmpiricalGDStep D η₁ η₂ wd)^[T] net₀

/-- Permute the first-layer columns of `TwoLayerNet d m` by `π : Equiv.Perm (Fin d)`. -/
def permuteNetInput {d m : ℕ} (π : Equiv.Perm (Fin d)) (net : TwoLayerNet d m) :
    TwoLayerNet d m where
  W₁ := fun a j => net.W₁ a (π j)
  W₂ := net.W₂
  act := net.act

/-- **Typed Open Frontier Conjecture (Zero `sorry`)**:
    *Unrestricted Random-Init Joint GD on Pure `k`-Sparse Parity (`k ≥ 2`, leap `k`)*.
    Whereas the leap-1 staircase admits `O(k² log(kd/δ))` feature learning proved above and pure
    `k`-parity suffers the `Ω(C(d, k))` CSQ / fixed-feature lower bound, determining whether
    unrestricted joint empirical GD (`jointEmpiricalGDTrajectory` with exact `HasDerivAt` gradients)
    from a coordinate-permutation-invariant (`S`-blind) random initialization on a polynomial-width
    `TwoLayerNet d m` learns EVERY unknown pure `k`-sparse parity `χ_S` (`|S| = k ≥ 2`) in
    `O(d^{k - 1} polylog(d/δ) / ε)` samples and `poly(d^k)` steps (strictly beating the
    `Ω(d^k)` CSQ barrier via finite-batch/SGD dynamics) remains an open formal frontier. -/
def OpenFrontier_UnrestrictedRandomInitSGD_PureSparseParity : Prop :=
  ∃ (C_w C_T C_n p_w : ℕ), 0 < C_w ∧ 0 < C_T ∧ 0 < C_n ∧
    ∀ (d k : ℕ), 2 ≤ k → k ≤ d →
    ∀ (ε δ : ℝ), 0 < ε → ε < 1 / 2 → 0 < δ → δ < 1 / 2 →
    ∃ (m n T : ℕ) (η₁ η₂ wd : ℝ)
      (Ω : Type) (_ : MeasurableSpace Ω) (initLaw : Measure Ω) (_ : IsProbabilityMeasure initLaw)
      (initNet : Ω → TwoLayerNet d m),
      1 ≤ m ∧ m ≤ C_w * d ^ p_w ∧
      1 ≤ n ∧ (n : ℝ) ≤ (C_n : ℝ) * (d : ℝ) ^ (k - 1) * Real.log ((d : ℝ) / δ) / ε ∧
      1 ≤ T ∧ T ≤ C_T * d ^ k ∧
      0 < η₁ ∧ 0 < η₂ ∧ 0 ≤ wd ∧
      (∀ (π : Equiv.Perm (Fin d)) (E : Set (TwoLayerNet d m)),
        initLaw ((fun ω => permuteNetInput π (initNet ω)) ⁻¹' E) = initLaw (initNet ⁻¹' E)) ∧
      ∀ (S : Finset (Fin d)), S.card = k →
        1 - δ ≤
          ((initLaw.prod (StatLean.StatisticalLearning.sampleLaw (unifCube d) n)).real
            {p : Ω × (Fin n → Fin d → ZMod 2) |
              popMSE
                (fun x =>
                  (jointEmpiricalGDTrajectory (labelSamples (walshChar S) p.2) η₁ η₂ wd T
                    (initNet p.1)).forward (embedBool x))
                (walshChar S) ≤ ε})

end ConcreteWitnessAndOpenFrontier

end OpenTheory.Generative.SparseParityFeatureLearning
