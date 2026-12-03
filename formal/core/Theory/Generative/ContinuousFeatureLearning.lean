import Models.Basic
import Theory.Training.Parameterization.MuP
import Theory.Training.Parameterization.NTK
import Theory.Training.Dynamics.FeatureStep
import Theory.Representation.Alignment
import Theory.Representation.FeatureLearningAdvantage
import Theory.Learning.TrainedRidge
import Theory.Training.Singular.PlateauEndToEnd
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Continuous High-Dimensional Feature Learning on `ℝ^d`

Unifies OpenTheory's continuous-space deep learning core (`FeatureStep`, `FeatureLearningAdvantage`,
`MuPScaling`, `NTKScaling`, `TrainedRidge`, and `PlateauEndToEnd`) into an end-to-end theory of
**`w*`-blind single-index and low-rank feature learning on continuous `ℝ^d`** (zero `[Fintype]`
discrete-table restriction):

1. **Euclidean Alignment Geometry (`cosSim_ge_of_vecNormSq_sub_le`):**
   Exact Pythagorean projection decomposition on `Fin d → ℝ` proving that whenever an empirical
   gradient direction `v` satisfies `‖v - c₁ w*‖² ≤ (c₁² / 4) ε` (`0 < ε ≤ 1`, `‖w*‖ = 1`),
   `cosSim v w* ≥ 1 - ε` and `‖normalizeVec v - w*‖² ≤ 2 ε`.

2. **`w*`-Blind Smooth Nonlinear `TwoLayerNet`, Batch `HasDerivAt`, and μP vs. NTK Dichotomy:**
   Constructs `arctanActivation : ActivationFunction` (`σ = Real.arctan`, globally differentiable,
   1-Lipschitz, `σ 0 = 0`, `deriv σ 0 = 1`) and `w*`-blind initialization `blindZeroInitNet`
   (`W₁ = 0`, `forward = 0` everywhere). Proves genuine batch `HasDerivAt` gradients
   (`batchLoss_hasDerivAt_entry`) by composing `FeatureStep.loss_hasDerivAt_entry`, exact
   width-independent μP feature emergence at `FeatureStep.featureLearningRate m`
   (`blind_mup_batch_step_weight_exact`), exact `m`-fold ratio vs. `MuPScaling.standard`, and
   NTK lazy suppression `O(1 / √m) → 0` (`batch_ntk_preactivation_step_tendsto_zero`).

3. **Continuous Empirical-to-Population Concentration & Alignment (`mup_one_step_continuous_alignment_prob`):**
   On ANY continuous probability law `P` on `(Fin d → ℝ) × ℝ` with first Stein/Hermite correlation
   `E[y x] = c₁ w*` (`c₁ > 0`) and coordinate second-moment bound `σ_g²`, proves exact vector
   `L²` estimation error `E[‖wHat S - c₁ w*‖²] ≤ d σ_g² / n` and Markov concentration certifying
   `cosSim (learnedRow S i) w* ≥ 1 - ε` and `‖uHat - w*‖ ≤ √(2 ε)` with failure probability `≤ δ`
   at explicit sample complexity `n ≥ 4 d σ_g² / (c₁² ε δ)` (equivalently `n = O(d / ε'²)` for
   `ℓ₂` error `ε'`).

4. **End-to-End Continuous Excess Population MSE & Bridge to `TrainedRidge` and `FeatureLearningAdvantage`:**
   Proves exact population excess MSE bounds for both Lipschitz links (`≤ 2 L_φ² ε`) and nonlinear
   quadratic single-index links `c₁ ⟨w*, x⟩ + c₂ (⟨w*, x⟩² - 1)` (`≤ (4 c₁² + 16 C₄ c₂²) ε`),
   directly invokes `TrainedRidge.trained_ridge_tail` on the **2D learned feature representation**
   (dimension-2 cover `(coverAxis + 1)²` independent of `d`!), and bridges directly to
   `FeatureLearningAdvantage.ridge_mse_strict_improvement_of_kernel_growth` and
   `residual_projection_strict_decrease_of_alignment_growth`.

5. **Strict Feature-Learning vs. Fixed-Kernel / Fixed-Subspace Separation on Continuous `ℝ^d`:**
   * `linear_predictor_fails_quadratic_single_index`: EVERY affine predictor `a + ⟨v, x⟩` has
     exact MSE `a² + ‖v‖² + E[y²] ≥ E[y²]` on Hermite-2 `y = ⟨w*, x⟩² - 1` over isotropic symmetric
     continuous distributions on `ℝ^d`.
   * `fixed_rank_subspace_worst_case_lower_bound`: EVERY fixed rank-`r` orthogonal projector `P_U`
     (`r < d`) suffers average and worst-case excess risk `≥ 1 - r / d` over unit directions
     `w* ∈ S^{d-1}`, whereas rank-1 learned features achieve `O(ε)`.

6. **Direct Bridge to `PlateauEndToEnd.gd_plateau_end_to_end` & Concrete Continuous Witness (`d = 8`):**
   Verifies all spectral hypotheses of `Plateau.gd_plateau_end_to_end` for ANY rank-1 single-index
   teacher matrix `W₀ = s • (u ⊗ w*ᵀ)` (`r = 1 < min(M, N, H)`), proving GD plateau risk
   `(M + N - 1) / 2` lies strictly below Bayes RLCT `λ`, and instantiates the full continuous
   pipeline on isotropic Lebesgue measure `Unif([-√3, √3]^8)` (`d = 8, n = 3200, ε = 1/10, δ = 1/10`).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset Matrix
open scoped BigOperators RealInnerProductSpace ENNReal

namespace OpenTheory.Generative.ContinuousFeatureLearning

open OpenTheory
open OpenTheory.FeatureStep
open OpenTheory.FeatureLearningAdvantage
open OpenTheory.TrainedRidge
open OpenTheory.Plateau
open OpenTheory.HilbertSchmidt OpenTheory.RankTruncation OpenTheory.TruncationRisk OpenTheory.TruncationRank

/-! ## Section 1: Continuous Euclidean Vector Geometry & `cosSim` Alignment on `ℝ^d` -/

section VectorGeometry

/-- Standard Euclidean inner product on `Fin d → ℝ`. -/
def vecDot {d : ℕ} (u v : Fin d → ℝ) : ℝ :=
  ∑ j : Fin d, u j * v j

/-- Squared Euclidean norm on `Fin d → ℝ`. -/
def vecNormSq {d : ℕ} (u : Fin d → ℝ) : ℝ :=
  ∑ j : Fin d, u j ^ 2

/-- Euclidean norm on `Fin d → ℝ`. -/
def vecNorm {d : ℕ} (u : Fin d → ℝ) : ℝ :=
  Real.sqrt (vecNormSq u)

/-- Cosine similarity between two vectors in `ℝ^d`. -/
def cosSim {d : ℕ} (u v : Fin d → ℝ) : ℝ :=
  vecDot u v / (vecNorm u * vecNorm v)

/-- Unit-normalized vector `u / ‖u‖` in `ℝ^d`. -/
def normalizeVec {d : ℕ} (u : Fin d → ℝ) : Fin d → ℝ :=
  fun j => u j / vecNorm u

theorem vecNormSq_eq_inputEnergy {d : ℕ} (x : Fin d → ℝ) :
    vecNormSq x = FeatureStep.inputEnergy x := rfl

theorem vecNormSq_nonneg {d : ℕ} (u : Fin d → ℝ) : 0 ≤ vecNormSq u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem vecNorm_nonneg {d : ℕ} (u : Fin d → ℝ) : 0 ≤ vecNorm u :=
  Real.sqrt_nonneg _

theorem vecNorm_sq {d : ℕ} (u : Fin d → ℝ) : vecNorm u ^ 2 = vecNormSq u :=
  Real.sq_sqrt (vecNormSq_nonneg u)

theorem vecDot_comm {d : ℕ} (u v : Fin d → ℝ) : vecDot u v = vecDot v u := by
  unfold vecDot
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem vecDot_self {d : ℕ} (u : Fin d → ℝ) : vecDot u u = vecNormSq u := by
  unfold vecDot vecNormSq
  exact Finset.sum_congr rfl fun j _ => (sq (u j)).symm

theorem vecDot_smul_left {d : ℕ} (c : ℝ) (u v : Fin d → ℝ) :
    vecDot (fun j => c * u j) v = c * vecDot u v := by
  unfold vecDot
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem vecNormSq_smul {d : ℕ} (c : ℝ) (u : Fin d → ℝ) :
    vecNormSq (fun j => c * u j) = c ^ 2 * vecNormSq u := by
  unfold vecNormSq
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem vecNorm_smul_pos {d : ℕ} {c : ℝ} (hc : 0 < c) (u : Fin d → ℝ) :
    vecNorm (fun j => c * u j) = c * vecNorm u := by
  unfold vecNorm
  rw [vecNormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]

/-- Cauchy–Schwarz inequality on `Fin d → ℝ`. -/
theorem vecDot_sq_le {d : ℕ} (u v : Fin d → ℝ) :
    vecDot u v ^ 2 ≤ vecNormSq u * vecNormSq v := by
  unfold vecDot vecNormSq
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v

/-- Absolute inner-product Cauchy–Schwarz bound on `Fin d → ℝ`. -/
theorem abs_vecDot_le {d : ℕ} (u v : Fin d → ℝ) :
    |vecDot u v| ≤ vecNorm u * vecNorm v := by
  have hsq := vecDot_sq_le u v
  have hprod : vecNorm u * vecNorm v = Real.sqrt (vecNormSq u * vecNormSq v) := by
    unfold vecNorm
    exact (Real.sqrt_mul (vecNormSq_nonneg u) (vecNormSq v)).symm
  rw [hprod, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

/-- Positive scaling invariance of cosine similarity. -/
theorem cosSim_smul_left {d : ℕ} {c : ℝ} (hc : 0 < c) (u v : Fin d → ℝ) :
    cosSim (fun j => c * u j) v = cosSim u v := by
  unfold cosSim
  rw [vecDot_smul_left, vecNorm_smul_pos hc, mul_assoc,
    mul_div_mul_left _ _ (ne_of_gt hc)]

theorem cosSim_le_one {d : ℕ} (u v : Fin d → ℝ) : cosSim u v ≤ 1 := by
  unfold cosSim
  by_cases h : vecNorm u * vecNorm v = 0
  · rw [h, div_zero]; exact zero_le_one
  · have hpos : 0 < vecNorm u * vecNorm v :=
      lt_of_le_of_ne (mul_nonneg (vecNorm_nonneg u) (vecNorm_nonneg v)) (Ne.symm h)
    exact (div_le_one hpos).mpr ((le_abs_self _).trans (abs_vecDot_le u v))

theorem vecNormSq_normalizeVec {d : ℕ} {u : Fin d → ℝ} (hu : 0 < vecNorm u) :
    vecNormSq (normalizeVec u) = 1 := by
  unfold normalizeVec vecNormSq
  have hne : vecNormSq u ≠ 0 := by
    rw [← vecNorm_sq]
    exact pow_ne_zero 2 (ne_of_gt hu)
  have hsum : (∑ j : Fin d, (u j / vecNorm u) ^ 2) = vecNormSq u / vecNorm u ^ 2 := by
    unfold vecNormSq
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => div_pow (u j) (vecNorm u) 2
  rw [hsum, vecNorm_sq, div_self hne]

theorem vecNormSq_sub_unit_eq {d : ℕ} {u v : Fin d → ℝ}
    (hu : vecNormSq u = 1) (hv : vecNormSq v = 1) :
    vecNormSq (fun j => u j - v j) = 2 * (1 - vecDot u v) := by
  unfold vecNormSq vecDot at *
  have hexp : (∑ j : Fin d, (u j - v j) ^ 2) =
      (∑ j : Fin d, u j ^ 2) - 2 * (∑ j : Fin d, u j * v j) + (∑ j : Fin d, v j ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hexp, hu, hv]
  ring

/-- Exact Pythagorean projection decomposition around a unit target direction `wStar`. -/
theorem vecNormSq_sub_smul_pythagoras {d : ℕ} (v wStar : Fin d → ℝ) (c : ℝ)
    (hw : vecNormSq wStar = 1) :
    vecNormSq (fun j => v j - c * wStar j) =
      (vecNormSq v - vecDot v wStar ^ 2) + (vecDot v wStar - c) ^ 2 := by
  unfold vecNormSq vecDot at *
  have hexp : (∑ j : Fin d, (v j - c * wStar j) ^ 2) =
      (∑ j : Fin d, v j ^ 2) - 2 * c * (∑ j : Fin d, v j * wStar j) +
        c ^ 2 * (∑ j : Fin d, wStar j ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hexp, hw]
  ring

/-- **Sharp Euclidean Alignment Geometry Lemma:**
If `‖wStar‖² = 1`, `c > 0`, `0 < ε ≤ 1`, and `‖v - c wStar‖² ≤ (c² / 4) ε`, then:
1. `c / 2 ≤ ⟨v, wStar⟩` and `c / 2 ≤ ‖v‖`,
2. `1 - ε ≤ cosSim v wStar`, and
3. `‖normalizeVec v - wStar‖² ≤ 2 ε`. -/
theorem cosSim_ge_of_vecNormSq_sub_le {d : ℕ} {v wStar : Fin d → ℝ} {c ε : ℝ}
    (hw : vecNormSq wStar = 1) (hc : 0 < c) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (herr : vecNormSq (fun j => v j - c * wStar j) ≤ (c ^ 2 / 4) * ε) :
    c / 2 ≤ vecDot v wStar ∧
    c / 2 ≤ vecNorm v ∧
    1 - ε ≤ cosSim v wStar ∧
    vecNormSq (fun j => normalizeVec v j - wStar j) ≤ 2 * ε := by
  have hpyth := vecNormSq_sub_smul_pythagoras v wStar c hw
  have hperp_nn : 0 ≤ vecNormSq v - vecDot v wStar ^ 2 := by
    have hcs := vecDot_sq_le v wStar
    rw [hw, mul_one] at hcs
    linarith
  have hpar_sq : (vecDot v wStar - c) ^ 2 ≤ (c / 2) ^ 2 := by
    have h1 : (vecDot v wStar - c) ^ 2 ≤ (c ^ 2 / 4) * ε := by linarith
    have h2 : (c ^ 2 / 4) * ε ≤ c ^ 2 / 4 := by nlinarith [sq_nonneg c]
    nlinarith
  have hdot_ge : c / 2 ≤ vecDot v wStar := by
    have habs : |vecDot v wStar - c| ≤ c / 2 := by
      have hsq : |vecDot v wStar - c| ^ 2 ≤ (c / 2) ^ 2 := by rwa [sq_abs]
      nlinarith [abs_nonneg (vecDot v wStar - c)]
    linarith [(abs_le.mp habs).1]
  have hnorm_w : vecNorm wStar = 1 := by
    unfold vecNorm; rw [hw, Real.sqrt_one]
  have hnorm_v_ge : c / 2 ≤ vecNorm v := by
    have hcs := abs_vecDot_le v wStar
    rw [hnorm_w, mul_one] at hcs
    exact hdot_ge.trans ((le_abs_self _).trans hcs)
  have hnorm_v_pos : 0 < vecNorm v := by linarith
  have hnorm_v_sq_ge : (c / 2) ^ 2 ≤ vecNormSq v := by
    rw [← vecNorm_sq]
    exact pow_le_pow_left₀ (by positivity) hnorm_v_ge 2
  have hperp_le : vecNormSq v - vecDot v wStar ^ 2 ≤ (c ^ 2 / 4) * ε := by
    nlinarith [sq_nonneg (vecDot v wStar - c)]
  have hcos_eq : cosSim v wStar = vecDot v wStar / vecNorm v := by
    unfold cosSim; rw [hnorm_w, mul_one]
  have hcos_nn : 0 ≤ cosSim v wStar := by
    rw [hcos_eq]; exact div_nonneg (by linarith) hnorm_v_pos.le
  have hcos_le1 : cosSim v wStar ≤ 1 := cosSim_le_one v wStar
  have h1_sub_sq : 1 - cosSim v wStar ^ 2 ≤ ε := by
    rw [hcos_eq, div_pow, vecNorm_sq]
    have hnvsq_pos : 0 < vecNormSq v := by rw [← vecNorm_sq]; positivity
    have hident : 1 - vecDot v wStar ^ 2 / vecNormSq v =
        (vecNormSq v - vecDot v wStar ^ 2) / vecNormSq v := by
      field_simp [ne_of_gt hnvsq_pos]
    rw [hident, div_le_iff₀ hnvsq_pos]
    have hmul : (c ^ 2 / 4) * ε ≤ ε * vecNormSq v := by
      have : c ^ 2 / 4 ≤ vecNormSq v := by nlinarith
      nlinarith
    exact hperp_le.trans hmul
  have hcos_ge : 1 - ε ≤ cosSim v wStar := by
    have hfac : 1 - cosSim v wStar ^ 2 = (1 - cosSim v wStar) * (1 + cosSim v wStar) := by ring
    have h1 : 1 - cosSim v wStar ≤ 1 - cosSim v wStar ^ 2 := by
      nlinarith [hcos_nn, hcos_le1]
    linarith
  have hu_unit : vecNormSq (normalizeVec v) = 1 := vecNormSq_normalizeVec hnorm_v_pos
  have hu_dot : vecDot (normalizeVec v) wStar = cosSim v wStar := by
    rw [hcos_eq]
    unfold normalizeVec vecDot
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hdiff_sq : vecNormSq (fun j => normalizeVec v j - wStar j) ≤ 2 * ε := by
    rw [vecNormSq_sub_unit_eq hu_unit hw, hu_dot]
    linarith
  exact ⟨hdot_ge, hnorm_v_ge, hcos_ge, hdiff_sq⟩

end VectorGeometry

/-! ## Section 2: `w*`-Blind Smooth Nonlinear `TwoLayerNet`, Batch `HasDerivAt`, & μP vs. NTK Dichotomy -/

section BlindInitAndBatchDynamics

/-- Genuine smooth nonlinear globally 1-Lipschitz activation `σ(u) = Real.arctan u` (`σ 0 = 0`,
`deriv σ 0 = 1`), instantiating `OpenTheory.ActivationFunction`. -/
def arctanActivation : ActivationFunction where
  σ := Real.arctan
  differentiable := fun x => (Real.hasDerivAt_arctan x).differentiableAt
  lipschitz := by
    refine ⟨1, fun x y => ?_⟩
    have hderiv_le : ∀ z : ℝ, ‖deriv Real.arctan z‖ ≤ (1 : ℝ) := by
      intro z
      rw [(Real.hasDerivAt_arctan z).deriv, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact div_le_one_of_le₀ (by nlinarith [sq_nonneg z]) (by positivity)
    have hlip := Convex.lipschitzOnWith_of_nnnorm_deriv_le (s := Set.univ)
      (f := Real.arctan) (C := (1 : NNReal))
      (fun z _ => (Real.hasDerivAt_arctan z).differentiableAt)
      (fun z _ => by
        rw [← NNReal.coe_le_coe, coe_nnnorm]
        exact hderiv_le z)
      convex_univ
    have hdist := hlip.dist_le_mul x (Set.mem_univ x) y (Set.mem_univ y)
    simpa [Real.dist_eq] using hdist

theorem arctanActivation_zero : arctanActivation.σ 0 = 0 := Real.arctan_zero

theorem arctanActivation_deriv_zero : deriv arctanActivation.σ 0 = 1 := by
  change deriv Real.arctan 0 = 1
  rw [(Real.hasDerivAt_arctan 0).deriv]
  norm_num

theorem arctanActivation_abs_deriv_le_one (u : ℝ) : |deriv arctanActivation.σ u| ≤ 1 := by
  change |deriv Real.arctan u| ≤ 1
  rw [(Real.hasDerivAt_arctan u).deriv, abs_of_pos (by positivity)]
  exact div_le_one_of_le₀ (by nlinarith [sq_nonneg u]) (by positivity)

/-- `w*`-blind zero-first-layer initialization of `TwoLayerNet d m`: treats every input direction
in `ℝ^d` identically before seeing data (`W₁ = 0`, arbitrary readout signs/scales `w2`). -/
def blindZeroInitNet (d m : ℕ) (act : ActivationFunction) (w2 : Fin m → ℝ) : TwoLayerNet d m where
  W₁ := 0
  W₂ := fun _ i => w2 i
  act := act

theorem blindZeroInitNet_preactivation_zero {d m : ℕ} (act : ActivationFunction)
    (w2 : Fin m → ℝ) (x : Fin d → ℝ) (i : Fin m) :
    FeatureStep.preactivation (blindZeroInitNet d m act w2) x i = 0 := by
  unfold FeatureStep.preactivation blindZeroInitNet
  simp

theorem blindZeroInitNet_forward_zero {d m : ℕ} (act : ActivationFunction)
    (hact0 : act.σ 0 = 0) (w2 : Fin m → ℝ) (x : Fin d → ℝ) :
    (blindZeroInitNet d m act w2).forward x = 0 := by
  unfold TwoLayerNet.forward blindZeroInitNet
  simp [hact0]

/-- Empirical batch half-squared loss of `TwoLayerNet d m` on a continuous finite sample
`S : Fin n → (Fin d → ℝ) × ℝ`. -/
def batchLoss {d m n : ℕ} (net : TwoLayerNet d m) (S : Fin n → (Fin d → ℝ) × ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ k : Fin n, FeatureStep.sampleLoss (net.forward (S k).1) (S k).2

/-- Exact partial derivative of `batchLoss` with respect to first-layer weight `W₁ i j`. -/
def batchGradEntry {d m n : ℕ} (net : TwoLayerNet d m) (S : Fin n → (Fin d → ℝ) × ℝ)
    (i : Fin m) (j : Fin d) : ℝ :=
  (1 / (n : ℝ)) * ∑ k : Fin n,
    FeatureStep.outputResidual net (S k).1 (S k).2 * net.W₂ 0 i *
      deriv net.act.σ (FeatureStep.preactivation net (S k).1 i) * (S k).1 j

/-- **Genuine Batch Calculus Gradient (`HasDerivAt`) on Continuous `ℝ^d`:**
Directly composes `FeatureStep.loss_hasDerivAt_entry` over a finite continuous dataset `S`. -/
theorem batchLoss_hasDerivAt_entry {d m n : ℕ} (net : TwoLayerNet d m)
    (S : Fin n → (Fin d → ℝ) × ℝ) (i : Fin m) (j : Fin d) :
    HasDerivAt (fun t => batchLoss (FeatureStep.replaceEntry net i j t) S)
      (batchGradEntry net S i j) (net.W₁ i j) := by
  unfold batchLoss batchGradEntry
  have hsum : HasDerivAt
      (fun t => ∑ k : Fin n, FeatureStep.sampleLoss ((FeatureStep.replaceEntry net i j t).forward (S k).1) (S k).2)
      (∑ k : Fin n, FeatureStep.outputResidual net (S k).1 (S k).2 * net.W₂ 0 i *
        deriv net.act.σ (FeatureStep.preactivation net (S k).1 i) * (S k).1 j)
      (net.W₁ i j) :=
    HasDerivAt.fun_sum fun k _ => FeatureStep.loss_hasDerivAt_entry net (S k).1 (S k).2 i j
  exact hsum.const_mul (1 / (n : ℝ))

/-- One simultaneous batch gradient-descent step on the first layer `W₁` at learning rate `lr1`. -/
def afterBatchFirstLayerStep {d m n : ℕ} (net : TwoLayerNet d m)
    (S : Fin n → (Fin d → ℝ) × ℝ) (lr1 : ℝ) : TwoLayerNet d m :=
  { net with W₁ := fun i j => net.W₁ i j - lr1 * batchGradEntry net S i j }

/-- Empirical cross-covariance vector `(1 / n) ∑_k y_k x_k` in `ℝ^d`. -/
def empCrossCov {d n : ℕ} (S : Fin n → (Fin d → ℝ) × ℝ) : Fin d → ℝ :=
  fun j => (1 / (n : ℝ)) * ∑ k : Fin n, (S k).2 * (S k).1 j

/-- **Exact One-Step μP Feature Emergence from `w*`-Blind Init:**
With `W₂ 0 i = s i / m` and `FeatureStep.featureLearningRate m = m`, the width factor `1 / m`
cancels identically, moving every neuron's weight row from `0` to `(α * s i) • empCrossCov S`
(completely width-independent!). -/
theorem blind_mup_batch_step_weight_exact {d m n : ℕ} (hm : 0 < m)
    (act : ActivationFunction) (hact0 : act.σ 0 = 0) {α : ℝ} (hα : deriv act.σ 0 = α)
    (s : Fin m → ℝ) (S : Fin n → (Fin d → ℝ) × ℝ) (i : Fin m) (j : Fin d) :
    (afterBatchFirstLayerStep (blindZeroInitNet d m act (fun a => s a / (m : ℝ))) S
        (FeatureStep.featureLearningRate m)).W₁ i j =
      α * s i * empCrossCov S j := by
  have hm0 : (m : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hm)
  unfold afterBatchFirstLayerStep batchGradEntry FeatureStep.outputResidual
    FeatureStep.featureLearningRate empCrossCov
  dsimp only
  have hW1 : (blindZeroInitNet d m act (fun a => s a / (m : ℝ))).W₁ i j = 0 := rfl
  have hW2 : (blindZeroInitNet d m act (fun a => s a / (m : ℝ))).W₂ 0 i = s i / (m : ℝ) := rfl
  have hact_eq : (blindZeroInitNet d m act (fun a => s a / (m : ℝ))).act = act := rfl
  rw [hW1, hW2, hact_eq]
  have hterm : ∀ k : Fin n,
      ((blindZeroInitNet d m act (fun a => s a / (m : ℝ))).forward (S k).1 - (S k).2) *
        (s i / (m : ℝ)) *
        deriv act.σ (FeatureStep.preactivation (blindZeroInitNet d m act (fun a => s a / (m : ℝ))) (S k).1 i) *
        (S k).1 j =
      -(α * (s i / (m : ℝ))) * ((S k).2 * (S k).1 j) := by
    intro k
    rw [blindZeroInitNet_forward_zero act hact0, blindZeroInitNet_preactivation_zero, hα]
    ring
  have hsum_eq :
      (∑ k : Fin n,
        ((blindZeroInitNet d m act (fun a => s a / (m : ℝ))).forward (S k).1 - (S k).2) *
          (s i / (m : ℝ)) *
          deriv act.σ (FeatureStep.preactivation (blindZeroInitNet d m act (fun a => s a / (m : ℝ))) (S k).1 i) *
          (S k).1 j) =
      -(α * (s i / (m : ℝ))) * ∑ k : Fin n, (S k).2 * (S k).1 j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => hterm k
  rw [hsum_eq]
  field_simp [hm0]
  ring

/-- **Width-Independent Preactivation Shift vs. `MuPScaling.standard` (`1 / m` Suppression):**
After one batch μP feature-learning step from `w*`-blind init, the preactivation on ANY test
vector `x ∈ ℝ^d` equals `α * s i * ⟨empCrossCov S, x⟩`, which is `m` times larger than the
preactivation shift under `(MuPScaling.standard hd hm).lr_W1 = 1`. -/
theorem blind_mup_batch_preactivation_vs_standard {d m n : ℕ} (hd : 0 < (d : ℝ)) (hm : 0 < m)
    (act : ActivationFunction) (hact0 : act.σ 0 = 0) {α : ℝ} (hα : deriv act.σ 0 = α)
    (s : Fin m → ℝ) (S : Fin n → (Fin d → ℝ) × ℝ) (x : Fin d → ℝ) (i : Fin m) :
    FeatureStep.preactivation
        (afterBatchFirstLayerStep (blindZeroInitNet d m act (fun a => s a / (m : ℝ))) S
          (FeatureStep.featureLearningRate m)) x i =
      α * s i * vecDot (empCrossCov S) x ∧
    FeatureStep.preactivation
        (afterBatchFirstLayerStep (blindZeroInitNet d m act (fun a => s a / (m : ℝ))) S
          (MuPScaling.standard hd (Nat.cast_pos.mpr hm)).lr_W1) x i =
      (α * s i * vecDot (empCrossCov S) x) / (m : ℝ) := by
  have hm0 : (m : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hm)
  constructor
  · unfold FeatureStep.preactivation vecDot
    have hrow : ∀ j : Fin d,
        (afterBatchFirstLayerStep (blindZeroInitNet d m act (fun a => s a / (m : ℝ))) S
          (FeatureStep.featureLearningRate m)).W₁ i j * x j =
        (α * s i) * (empCrossCov S j * x j) := by
      intro j
      rw [blind_mup_batch_step_weight_exact hm act hact0 hα s S i j]
      ring
    simp_rw [hrow, ← Finset.mul_sum]
  · unfold FeatureStep.preactivation afterBatchFirstLayerStep batchGradEntry
      FeatureStep.outputResidual vecDot empCrossCov
    dsimp only
    have hlr : (MuPScaling.standard hd (Nat.cast_pos.mpr hm)).lr_W1 = 1 := rfl
    rw [hlr]
    have hrow : ∀ j : Fin d,
        ((blindZeroInitNet d m act (fun a => s a / (m : ℝ))).W₁ i j -
          1 * ((1 / (n : ℝ)) * ∑ k : Fin n,
            ((blindZeroInitNet d m act (fun a => s a / (m : ℝ))).forward (S k).1 - (S k).2) *
              (blindZeroInitNet d m act (fun a => s a / (m : ℝ))).W₂ 0 i *
              deriv act.σ (∑ b : Fin d,
                (blindZeroInitNet d m act (fun a => s a / (m : ℝ))).W₁ i b * (S k).1 b) * (S k).1 j)) * x j =
        (α * s i / (m : ℝ)) * (((1 / (n : ℝ)) * ∑ k : Fin n, (S k).2 * (S k).1 j) * x j) := by
      intro j
      have hsum_eq :
          (∑ k : Fin n,
            ((blindZeroInitNet d m act (fun a => s a / (m : ℝ))).forward (S k).1 - (S k).2) *
              (blindZeroInitNet d m act (fun a => s a / (m : ℝ))).W₂ 0 i *
              deriv act.σ (∑ b : Fin d,
                (blindZeroInitNet d m act (fun a => s a / (m : ℝ))).W₁ i b * (S k).1 b) * (S k).1 j) =
          -(α * (s i / (m : ℝ))) * ∑ k : Fin n, (S k).2 * (S k).1 j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hpre0 : (∑ b : Fin d,
            (blindZeroInitNet d m act (fun a => s a / (m : ℝ))).W₁ i b * (S k).1 b) = 0 :=
          blindZeroInitNet_preactivation_zero act _ (S k).1 i
        have hW2 : (blindZeroInitNet d m act (fun a => s a / (m : ℝ))).W₂ 0 i = s i / (m : ℝ) := rfl
        rw [blindZeroInitNet_forward_zero act hact0, hW2, hpre0, hα]
        ring
      have hW1 : (blindZeroInitNet d m act (fun a => s a / (m : ℝ))).W₁ i j = 0 := rfl
      rw [hW1, hsum_eq]
      ring
    calc
      ∑ j : Fin d,
          ((blindZeroInitNet d m act (fun a => s a / (m : ℝ))).W₁ i j -
            1 * ((1 / (n : ℝ)) * ∑ k : Fin n,
              ((blindZeroInitNet d m act (fun a => s a / (m : ℝ))).forward (S k).1 - (S k).2) *
                (blindZeroInitNet d m act (fun a => s a / (m : ℝ))).W₂ 0 i *
                deriv act.σ (∑ b : Fin d,
                  (blindZeroInitNet d m act (fun a => s a / (m : ℝ))).W₁ i b * (S k).1 b) * (S k).1 j)) * x j
          = ∑ j : Fin d, (α * s i / (m : ℝ)) * (((1 / (n : ℝ)) * ∑ k : Fin n, (S k).2 * (S k).1 j) * x j) :=
            Finset.sum_congr rfl fun j _ => hrow j
      _ = (α * s i / (m : ℝ)) * ∑ j : Fin d, ((1 / (n : ℝ)) * ∑ k : Fin n, (S k).2 * (S k).1 j) * x j :=
            (Finset.mul_sum _ _ _).symm
      _ = α * s i * (∑ j : Fin d, (1 / (n : ℝ)) * (∑ k : Fin n, (S k).2 * (S k).1 j) * x j) / (m : ℝ) := by
            ring

/-- **Batch NTK Lazy Preactivation Suppression (`O(1 / √m)`):**
Under `NTKScaling.standard` (`lr_W1 = 1`, `|W₂ 0 i| ≤ 1 / √m`), one batch gradient step on ANY
continuous sample `S` moves the hidden preactivation on test point `x` by at most `C / √m`,
generalizing `FeatureStep.ntk_preactivation_step_le` to batch updates on `ℝ^d`. -/
theorem batch_ntk_preactivation_step_le {d m n : ℕ} (hd : 0 < (d : ℝ)) (hm : 0 < (m : ℝ))
    (net : TwoLayerNet d m) (S : Fin n → (Fin d → ℝ) × ℝ) (x : Fin d → ℝ) (i : Fin m)
    {L : ℝ} (hL : 0 ≤ L)
    (hW : |net.W₂ 0 i| ≤ (NTKScaling.standard hd hm).init_std_W2)
    (hσ : ∀ k : Fin n, |deriv net.act.σ (FeatureStep.preactivation net (S k).1 i)| ≤ L) :
    |FeatureStep.preactivation
          (afterBatchFirstLayerStep net S (NTKScaling.standard hd hm).lr_W1) x i -
        FeatureStep.preactivation net x i| ≤
      ((1 / (n : ℝ)) * ∑ k : Fin n,
          |FeatureStep.outputResidual net (S k).1 (S k).2| * L *
            (vecNorm (S k).1 * vecNorm x)) / Real.sqrt (m : ℝ) := by
  have hlr : (NTKScaling.standard hd hm).lr_W1 = 1 := rfl
  have hstd : (NTKScaling.standard hd hm).init_std_W2 = 1 / Real.sqrt (m : ℝ) := rfl
  rw [hlr]
  rw [hstd] at hW
  have hdiff :
      FeatureStep.preactivation (afterBatchFirstLayerStep net S 1) x i -
        FeatureStep.preactivation net x i =
      -((1 / (n : ℝ)) * ∑ k : Fin n,
        FeatureStep.outputResidual net (S k).1 (S k).2 * net.W₂ 0 i *
          deriv net.act.σ (FeatureStep.preactivation net (S k).1 i) * vecDot (S k).1 x) := by
    have hpre_sub :
        FeatureStep.preactivation (afterBatchFirstLayerStep net S 1) x i -
          FeatureStep.preactivation net x i =
        ∑ j : Fin d, -(batchGradEntry net S i j * x j) := by
      unfold FeatureStep.preactivation afterBatchFirstLayerStep
      dsimp only
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hpre_sub, Finset.sum_neg_distrib]
    congr 1
    have hterm : ∀ j : Fin d,
        batchGradEntry net S i j * x j =
          (1 / (n : ℝ)) * ∑ k : Fin n,
            (FeatureStep.outputResidual net (S k).1 (S k).2 * net.W₂ 0 i *
              deriv net.act.σ (FeatureStep.preactivation net (S k).1 i)) * ((S k).1 j * x j) := by
      intro j
      unfold batchGradEntry
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by ring
    calc
      ∑ j : Fin d, batchGradEntry net S i j * x j
          = ∑ j : Fin d, (1 / (n : ℝ)) * ∑ k : Fin n,
              (FeatureStep.outputResidual net (S k).1 (S k).2 * net.W₂ 0 i *
                deriv net.act.σ (FeatureStep.preactivation net (S k).1 i)) * ((S k).1 j * x j) :=
            Finset.sum_congr rfl fun j _ => hterm j
      _ = (1 / (n : ℝ)) * ∑ j : Fin d, ∑ k : Fin n,
              (FeatureStep.outputResidual net (S k).1 (S k).2 * net.W₂ 0 i *
                deriv net.act.σ (FeatureStep.preactivation net (S k).1 i)) * ((S k).1 j * x j) :=
            (Finset.mul_sum _ _ _).symm
      _ = (1 / (n : ℝ)) * ∑ k : Fin n, ∑ j : Fin d,
              (FeatureStep.outputResidual net (S k).1 (S k).2 * net.W₂ 0 i *
                deriv net.act.σ (FeatureStep.preactivation net (S k).1 i)) * ((S k).1 j * x j) := by
            rw [Finset.sum_comm]
      _ = (1 / (n : ℝ)) * ∑ k : Fin n,
              FeatureStep.outputResidual net (S k).1 (S k).2 * net.W₂ 0 i *
                deriv net.act.σ (FeatureStep.preactivation net (S k).1 i) * vecDot (S k).1 x := by
            congr 1
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← Finset.mul_sum]
            rfl
  rw [hdiff, abs_neg, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))]
  have hsum_le :
      |∑ k : Fin n, FeatureStep.outputResidual net (S k).1 (S k).2 * net.W₂ 0 i *
          deriv net.act.σ (FeatureStep.preactivation net (S k).1 i) * vecDot (S k).1 x| ≤
        (∑ k : Fin n, |FeatureStep.outputResidual net (S k).1 (S k).2| * L *
          (vecNorm (S k).1 * vecNorm x)) * (1 / Real.sqrt (m : ℝ)) := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul, abs_mul, abs_mul]
    have hpair : |net.W₂ 0 i| * |deriv net.act.σ (FeatureStep.preactivation net (S k).1 i)| ≤
        (1 / Real.sqrt (m : ℝ)) * L :=
      mul_le_mul hW (hσ k) (abs_nonneg _) (by positivity)
    have hdot : |vecDot (S k).1 x| ≤ vecNorm (S k).1 * vecNorm x := abs_vecDot_le (S k).1 x
    have h1 : |FeatureStep.outputResidual net (S k).1 (S k).2| * |net.W₂ 0 i| *
        |deriv net.act.σ (FeatureStep.preactivation net (S k).1 i)| ≤
        |FeatureStep.outputResidual net (S k).1 (S k).2| * ((1 / Real.sqrt (m : ℝ)) * L) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hpair (abs_nonneg _)
    calc
      |FeatureStep.outputResidual net (S k).1 (S k).2| * |net.W₂ 0 i| *
          |deriv net.act.σ (FeatureStep.preactivation net (S k).1 i)| * |vecDot (S k).1 x|
          ≤ (|FeatureStep.outputResidual net (S k).1 (S k).2| * ((1 / Real.sqrt (m : ℝ)) * L)) *
              (vecNorm (S k).1 * vecNorm x) :=
            mul_le_mul h1 hdot (abs_nonneg _) (by positivity)
      _ = |FeatureStep.outputResidual net (S k).1 (S k).2| * L *
            (vecNorm (S k).1 * vecNorm x) * (1 / Real.sqrt (m : ℝ)) := by ring
  calc
    (1 / (n : ℝ)) *
        |∑ k : Fin n, FeatureStep.outputResidual net (S k).1 (S k).2 * net.W₂ 0 i *
          deriv net.act.σ (FeatureStep.preactivation net (S k).1 i) * vecDot (S k).1 x|
        ≤ (1 / (n : ℝ)) * ((∑ k : Fin n, |FeatureStep.outputResidual net (S k).1 (S k).2| * L *
            (vecNorm (S k).1 * vecNorm x)) * (1 / Real.sqrt (m : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = ((1 / (n : ℝ)) * ∑ k : Fin n,
          |FeatureStep.outputResidual net (S k).1 (S k).2| * L *
            (vecNorm (S k).1 * vecNorm x)) / Real.sqrt (m : ℝ) := by ring

/-- **Asymptotic NTK Lazy Freeze as Width `m → ∞`:**
For any fixed continuous dataset `S`, test point `x`, and uniform slope bound `L`, the NTK
preactivation displacement upper bound `C / √m` converges to `0` as width `m → ∞`. -/
theorem batch_ntk_preactivation_bound_tendsto_zero (C : ℝ) :
    Tendsto (fun m : ℕ => C / Real.sqrt (m : ℝ)) atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun m : ℕ => Real.sqrt (m : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := C)).mul (tendsto_inv_atTop_zero.comp hsqrt)

end BlindInitAndBatchDynamics

/-! ## Section 3: High-Dimensional Continuous Empirical-to-Population Concentration & Alignment -/

section ContinuousConcentration

private lemma integral_eval_pi {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (P : Measure Z) [IsProbabilityMeasure P] (k : Fin n)
    {f : Z → ℝ} (hf : Integrable f P) :
    ∫ S : Fin n → Z, f (S k) ∂(Measure.pi fun _ : Fin n => P) = ∫ z, f z ∂P := by
  have hmp : MeasurePreserving (fun S : Fin n → Z => S k) (Measure.pi fun _ : Fin n => P) P :=
    measurePreserving_eval (fun _ : Fin n => P) k
  have h1 := integral_map hmp.measurable.aemeasurable
    (by rw [hmp.map_eq]; exact hf.aestronglyMeasurable)
  rw [hmp.map_eq] at h1
  exact h1.symm

/-- Coordinate independence lemma on `Measure.pi (fun _ : Fin n => P)` for ANY measurable space `Z`:
if `f : Z → ℝ` has zero mean (`∫ z, f z ∂P = 0`) and `k ≠ l : Fin n`, then
`∫ S, f (S k) * f (S l) ∂(sampleLaw P n) = 0`. -/
theorem iid_cross_term_integral_zero {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (P : Measure Z) [IsProbabilityMeasure P]
    {f : Z → ℝ} (hf_mean : ∫ z, f z ∂P = 0)
    {k l : Fin n} (hkl : k ≠ l) :
    ∫ S, f (S k) * f (S l) ∂(StatLean.StatisticalLearning.sampleLaw P n) = 0 := by
  cases n with
  | zero => exact Fin.elim0 k
  | succ m =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Z) k
    have hmp : MeasurePreserving e
        (StatLean.StatisticalLearning.sampleLaw P (m + 1))
        (P.prod (Measure.pi fun _ : Fin m => P)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => P) k
    have hmp_symm : MeasurePreserving e.symm
        (P.prod (Measure.pi fun _ : Fin m => P))
        (StatLean.StatisticalLearning.sampleLaw P (m + 1)) := hmp.symm e
    obtain ⟨l', hl'⟩ := Fin.exists_succAbove_eq hkl.symm
    have hcomp := hmp_symm.integral_comp' (g := fun S : Fin (m + 1) → Z => f (S k) * f (S l))
    rw [← hcomp]
    have hfun : ∀ q : Z × (Fin m → Z),
        f (e.symm q k) * f (e.symm q l) = f q.1 * f (q.2 l') := by
      intro q
      change f (Fin.insertNth (α := fun _ => Z) k q.1 q.2 k) *
        f (Fin.insertNth (α := fun _ => Z) k q.1 q.2 l) = f q.1 * f (q.2 l')
      rw [Fin.insertNth_apply_same, ← hl', Fin.insertNth_apply_succAbove]
    have hrew : (fun q : Z × (Fin m → Z) => f (e.symm q k) * f (e.symm q l)) =
        fun q => f q.1 * f (q.2 l') := funext hfun
    rw [hrew, integral_prod_mul f (fun rest : Fin m → Z => f (rest l')), hf_mean, zero_mul]

/-- Exact variance of a single coordinate average `(1 / n) ∑_k (f (S k) - μ)` on ANY continuous
probability space `(Z, P)`: `∫ S, ((1 / n) ∑_k (f (S k) - μ))² ∂P^⊗n = (1 / n) ∫ z, (f z - μ)² ∂P`. -/
theorem iid_coord_avg_mse_eq {Z : Type*} [MeasurableSpace Z] {n : ℕ} (hn : 1 ≤ n)
    (P : Measure Z) [IsProbabilityMeasure P]
    {g : Z → ℝ} (hg_int : Integrable g P) (hg2_int : Integrable (fun z => g z ^ 2) P)
    (hg_mean : ∫ z, g z ∂P = 0) :
    ∫ S, ((1 / (n : ℝ)) * ∑ k : Fin n, g (S k)) ^ 2
        ∂(StatLean.StatisticalLearning.sampleLaw P n) =
      (∫ z, g z ^ 2 ∂P) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  set μ : Measure (Fin n → Z) := StatLean.StatisticalLearning.sampleLaw P n
  have hprod_int : ∀ k l : Fin n, Integrable (fun S : Fin n → Z => g (S k) * g (S l)) μ := by
    intro k l
    by_cases hkl : k = l
    · subst hkl
      have hmp : MeasurePreserving (fun S : Fin n → Z => S k) μ P :=
        measurePreserving_eval (fun _ : Fin n => P) k
      exact (hmp.integrable_comp_of_integrable hg2_int).congr
        (Filter.Eventually.of_forall fun S => by simp [sq])
    · cases n with
      | zero => exact Fin.elim0 k
      | succ m =>
        let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Z) k
        have hmp : MeasurePreserving e μ (P.prod (Measure.pi fun _ : Fin m => P)) :=
          measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => P) k
        obtain ⟨l', hl'⟩ := Fin.exists_succAbove_eq (Ne.symm hkl)
        have h1 : Integrable (fun rest : Fin m → Z => g (rest l'))
            (Measure.pi fun _ : Fin m => P) :=
          (measurePreserving_eval (fun _ : Fin m => P) l').integrable_comp_of_integrable hg_int
        have hmul : Integrable (fun q : Z × (Fin m → Z) => g q.1 * g (q.2 l'))
            (P.prod (Measure.pi fun _ : Fin m => P)) :=
          hg_int.mul_prod h1
        have hcomp := hmp.integrable_comp_of_integrable hmul
        refine hcomp.congr (Filter.Eventually.of_forall fun S => ?_)
        change g (S k) * g (S (k.succAbove l')) = g (S k) * g (S l)
        rw [hl']
  have hexp : ∀ S : Fin n → Z,
      ((1 / (n : ℝ)) * ∑ k : Fin n, g (S k)) ^ 2 =
        (1 / (n : ℝ) ^ 2) * ∑ k : Fin n, ∑ l : Fin n, g (S k) * g (S l) := by
    intro S
    rw [mul_pow, _root_.one_div_pow, sq (∑ k : Fin n, g (S k)), Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun k _ => Finset.mul_sum _ _ _
  simp_rw [hexp]
  rw [integral_const_mul,
    integral_finsetSum Finset.univ fun k _ =>
      integrable_finsetSum Finset.univ fun l _ => hprod_int k l]
  have hrow : ∀ k : Fin n,
      ∫ S, (∑ l : Fin n, g (S k) * g (S l)) ∂μ = ∫ z, g z ^ 2 ∂P := by
    intro k
    rw [integral_finsetSum Finset.univ fun l _ => hprod_int k l]
    have hsingle := Finset.sum_eq_single (s := Finset.univ) k
      (f := fun l : Fin n => ∫ S, g (S k) * g (S l) ∂μ)
      (fun l _ hlk => iid_cross_term_integral_zero P hg_mean (Ne.symm hlk))
      (fun h => absurd (Finset.mem_univ k) h)
    rw [hsingle]
    have heq : (fun S : Fin n → Z => g (S k) * g (S k)) = fun S => g (S k) ^ 2 :=
      funext fun S => (sq (g (S k))).symm
    rw [heq]
    exact integral_eval_pi P k hg2_int
  simp_rw [hrow]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn_ne]

/-- **Theorem 3A (High-Dimensional Continuous Vector `L²` Estimation Error on `ℝ^d`):**
For ANY continuous probability law `P` on `(Fin d → ℝ) × ℝ` with Stein/Hermite-1 population
correlation `∫ z, z.2 * z.1 j ∂P = c₁ * wStar j` and per-coordinate variance `≤ σ_g²`,
`∫ S, ‖empCrossCov S - c₁ wStar‖² ∂(sampleLaw P n) ≤ d * σ_g² / n`. -/
theorem empCrossCov_expected_l2_error_le {d n : ℕ} (hn : 1 ≤ n)
    (P : Measure ((Fin d → ℝ) × ℝ)) [IsProbabilityMeasure P]
    (wStar : Fin d → ℝ) {c₁ σ_g : ℝ}
    (hint : ∀ j : Fin d, Integrable (fun z : (Fin d → ℝ) × ℝ => z.2 * z.1 j) P)
    (hint2 : ∀ j : Fin d, Integrable (fun z : (Fin d → ℝ) × ℝ => (z.2 * z.1 j - c₁ * wStar j) ^ 2) P)
    (hmean : ∀ j : Fin d, ∫ z, z.2 * z.1 j ∂P = c₁ * wStar j)
    (hvar : ∀ j : Fin d, ∫ z, (z.2 * z.1 j - c₁ * wStar j) ^ 2 ∂P ≤ σ_g ^ 2) :
    ∫ S, vecNormSq (fun j => empCrossCov S j - c₁ * wStar j)
        ∂(StatLean.StatisticalLearning.sampleLaw P n) ≤
      (d : ℝ) * σ_g ^ 2 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  let g : Fin d → ((Fin d → ℝ) × ℝ) → ℝ := fun j z => z.2 * z.1 j - c₁ * wStar j
  have hg_int : ∀ j : Fin d, Integrable (g j) P := fun j =>
    (hint j).sub (integrable_const (c₁ * wStar j))
  have hg_mean : ∀ j : Fin d, ∫ z, g j z ∂P = 0 := by
    intro j
    dsimp only [g]
    rw [integral_sub (hint j) (integrable_const _), hmean j, integral_const, smul_eq_mul,
      Measure.real, measure_univ, ENNReal.toReal_one, one_mul, sub_self]
  have hcoord_eq : ∀ (S : Fin n → (Fin d → ℝ) × ℝ) (j : Fin d),
      empCrossCov S j - c₁ * wStar j = (1 / (n : ℝ)) * ∑ k : Fin n, g j (S k) := by
    intro S j
    unfold empCrossCov
    dsimp only [g]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub]
    field_simp [hn_ne]
  have hcoord_int : ∀ j : Fin d,
      Integrable (fun S : Fin n → (Fin d → ℝ) × ℝ => (empCrossCov S j - c₁ * wStar j) ^ 2)
        (StatLean.StatisticalLearning.sampleLaw P n) := by
    intro j
    simp_rw [hcoord_eq _ j]
    have hprod_int : ∀ k l : Fin n,
        Integrable (fun S : Fin n → (Fin d → ℝ) × ℝ => g j (S k) * g j (S l))
          (StatLean.StatisticalLearning.sampleLaw P n) := by
      intro k l
      by_cases hkl : k = l
      · subst hkl
        have hmp : MeasurePreserving (fun S : Fin n → (Fin d → ℝ) × ℝ => S k)
            (StatLean.StatisticalLearning.sampleLaw P n) P :=
          measurePreserving_eval (fun _ : Fin n => P) k
        exact (hmp.integrable_comp_of_integrable (hint2 j)).congr
          (Filter.Eventually.of_forall fun S => by simp [g, sq])
      · cases n with
        | zero => exact Fin.elim0 k
        | succ m =>
          let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => (Fin d → ℝ) × ℝ) k
          have hmp : MeasurePreserving e (StatLean.StatisticalLearning.sampleLaw P (m + 1))
              (P.prod (Measure.pi fun _ : Fin m => P)) :=
            measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => P) k
          obtain ⟨l', hl'⟩ := Fin.exists_succAbove_eq (Ne.symm hkl)
          have h1 : Integrable (fun rest : Fin m → (Fin d → ℝ) × ℝ => g j (rest l'))
              (Measure.pi fun _ : Fin m => P) :=
            (measurePreserving_eval (fun _ : Fin m => P) l').integrable_comp_of_integrable (hg_int j)
          have hcomp := hmp.integrable_comp_of_integrable ((hg_int j).mul_prod h1)
          refine hcomp.congr (Filter.Eventually.of_forall fun S => ?_)
          change g j (S k) * g j (S (k.succAbove l')) = g j (S k) * g j (S l)
          rw [hl']
    have hexp : ∀ S : Fin n → (Fin d → ℝ) × ℝ,
        ((1 / (n : ℝ)) * ∑ k : Fin n, g j (S k)) ^ 2 =
          (1 / (n : ℝ) ^ 2) * ∑ k : Fin n, ∑ l : Fin n, g j (S k) * g j (S l) := by
      intro S
      rw [mul_pow, _root_.one_div_pow, sq (∑ k : Fin n, g j (S k)), Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun k _ => Finset.mul_sum _ _ _
    simp_rw [hexp]
    exact (integrable_finsetSum Finset.univ fun k _ =>
      integrable_finsetSum Finset.univ fun l _ => hprod_int k l).const_mul _
  unfold vecNormSq
  rw [integral_finsetSum Finset.univ fun j _ => hcoord_int j]
  calc
    ∑ j : Fin d, ∫ S, (empCrossCov S j - c₁ * wStar j) ^ 2
        ∂(StatLean.StatisticalLearning.sampleLaw P n)
        = ∑ j : Fin d, (∫ z, g j z ^ 2 ∂P) / (n : ℝ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp_rw [hcoord_eq _ j]
          exact iid_coord_avg_mse_eq hn P (hg_int j) (hint2 j) (hg_mean j)
    _ ≤ ∑ _j : Fin d, σ_g ^ 2 / (n : ℝ) :=
          Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_right (hvar j) hn_pos.le
    _ = (d : ℝ) * σ_g ^ 2 / (n : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc]

/-- **Theorem 3B (High-Dimensional Continuous Vector Concentration Tail on `ℝ^d`):**
For any `η > 0`, `Pr_{S ~ P^⊗n}[‖empCrossCov S - c₁ wStar‖² > η²] ≤ d * σ_g² / (n * η²)`. -/
theorem empCrossCov_vector_concentration_tail {d n : ℕ} (hn : 1 ≤ n)
    (P : Measure ((Fin d → ℝ) × ℝ)) [IsProbabilityMeasure P]
    (wStar : Fin d → ℝ) {c₁ σ_g η : ℝ} (hη : 0 < η)
    (hmeas_x : ∀ j : Fin d, Measurable (fun z : (Fin d → ℝ) × ℝ => z.2 * z.1 j))
    (hint : ∀ j : Fin d, Integrable (fun z : (Fin d → ℝ) × ℝ => z.2 * z.1 j) P)
    (hint2 : ∀ j : Fin d, Integrable (fun z : (Fin d → ℝ) × ℝ => (z.2 * z.1 j - c₁ * wStar j) ^ 2) P)
    (hmean : ∀ j : Fin d, ∫ z, z.2 * z.1 j ∂P = c₁ * wStar j)
    (hvar : ∀ j : Fin d, ∫ z, (z.2 * z.1 j - c₁ * wStar j) ^ 2 ∂P ≤ σ_g ^ 2) :
    StatLean.StatisticalLearning.sampleLaw P n
        {S | η ^ 2 < vecNormSq (fun j => empCrossCov S j - c₁ * wStar j)} ≤
      ENNReal.ofReal ((d : ℝ) * σ_g ^ 2 / ((n : ℝ) * η ^ 2)) := by
  set μ : Measure (Fin n → (Fin d → ℝ) × ℝ) := StatLean.StatisticalLearning.sampleLaw P n
  let F : (Fin n → (Fin d → ℝ) × ℝ) → ℝ :=
    fun S => vecNormSq (fun j => empCrossCov S j - c₁ * wStar j)
  have hF_meas : Measurable F := by
    unfold F vecNormSq empCrossCov
    refine Finset.measurable_sum Finset.univ fun j _ => ?_
    refine ((measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ =>
      (hmeas_x j).comp (measurable_pi_apply k))).sub measurable_const).pow_const 2
  have hF_nn : ∀ S, 0 ≤ F S := fun S => vecNormSq_nonneg _
  have hF_int : Integrable F μ := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    let g : Fin d → ((Fin d → ℝ) × ℝ) → ℝ := fun j z => z.2 * z.1 j - c₁ * wStar j
    have hg_int : ∀ j : Fin d, Integrable (g j) P := fun j =>
      (hint j).sub (integrable_const (c₁ * wStar j))
    unfold F vecNormSq
    refine integrable_finsetSum Finset.univ fun j _ => ?_
    have hcoord_eq : ∀ S : Fin n → (Fin d → ℝ) × ℝ,
        (empCrossCov S j - c₁ * wStar j) ^ 2 =
          (1 / (n : ℝ) ^ 2) * ∑ k : Fin n, ∑ l : Fin n, g j (S k) * g j (S l) := by
      intro S
      have h1 : empCrossCov S j - c₁ * wStar j = (1 / (n : ℝ)) * ∑ k : Fin n, g j (S k) := by
        unfold empCrossCov; dsimp only [g]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_sub]
        field_simp [hn_ne]
      rw [h1, mul_pow, _root_.one_div_pow, sq (∑ k : Fin n, g j (S k)), Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun k _ => Finset.mul_sum _ _ _
    simp_rw [hcoord_eq]
    refine (integrable_finsetSum Finset.univ fun k _ =>
      integrable_finsetSum Finset.univ fun l _ => ?_).const_mul _
    by_cases hkl : k = l
    · subst hkl
      have hmp : MeasurePreserving (fun S : Fin n → (Fin d → ℝ) × ℝ => S k) μ P :=
        measurePreserving_eval (fun _ : Fin n => P) k
      exact (hmp.integrable_comp_of_integrable (hint2 j)).congr
        (Filter.Eventually.of_forall fun S => by simp [g, sq])
    · cases n with
      | zero => exact Fin.elim0 k
      | succ m =>
        let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => (Fin d → ℝ) × ℝ) k
        have hmp : MeasurePreserving e μ (P.prod (Measure.pi fun _ : Fin m => P)) :=
          measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => P) k
        obtain ⟨l', hl'⟩ := Fin.exists_succAbove_eq (Ne.symm hkl)
        have h1 : Integrable (fun rest : Fin m → (Fin d → ℝ) × ℝ => g j (rest l'))
            (Measure.pi fun _ : Fin m => P) :=
          (measurePreserving_eval (fun _ : Fin m => P) l').integrable_comp_of_integrable (hg_int j)
        have hcomp := hmp.integrable_comp_of_integrable ((hg_int j).mul_prod h1)
        refine hcomp.congr (Filter.Eventually.of_forall fun S => ?_)
        change g j (S k) * g j (S (k.succAbove l')) = g j (S k) * g j (S l)
        rw [hl']
  have hη2_pos : 0 < η ^ 2 := sq_pos_of_pos hη
  have hmarkov : μ {S | η ^ 2 < F S} ≤
      ENNReal.ofReal ((∫ S, F S ∂μ) / η ^ 2) := by
    calc
      μ {S | η ^ 2 < F S}
          ≤ μ {S | ENNReal.ofReal (η ^ 2) ≤ ENNReal.ofReal (F S)} :=
            measure_mono fun S hS => ENNReal.ofReal_le_ofReal (le_of_lt hS)
      _ ≤ (∫⁻ S, ENNReal.ofReal (F S) ∂μ) / ENNReal.ofReal (η ^ 2) :=
            meas_ge_le_lintegral_div (ENNReal.measurable_ofReal.comp hF_meas).aemeasurable
              (by simp [ENNReal.ofReal_eq_zero, not_le.mpr hη2_pos]) ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal ((∫ S, F S ∂μ) / η ^ 2) := by
            rw [← ofReal_integral_eq_lintegral_ofReal hF_int (Filter.Eventually.of_forall hF_nn),
              ENNReal.ofReal_div_of_pos hη2_pos]
  have hmse := empCrossCov_expected_l2_error_le hn P wStar hint hint2 hmean hvar
  refine hmarkov.trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    (∫ S, F S ∂μ) / η ^ 2
        ≤ ((d : ℝ) * σ_g ^ 2 / (n : ℝ)) / η ^ 2 := div_le_div_of_nonneg_right hmse hη2_pos.le
    _ = (d : ℝ) * σ_g ^ 2 / ((n : ℝ) * η ^ 2) := by rw [div_div]

/-- **Theorem 3C (One-Step μP Feature-Learning Alignment Theorem on Continuous `ℝ^d`):**
Starting from `w*`-blind `blindZeroInitNet d m act (fun a => s a / m)` with `act.σ 0 = 0`,
`deriv act.σ 0 = α > 0`, and neuron sign `s i > 0`, a SINGLE batch μP gradient step at
`FeatureStep.featureLearningRate m` aligns neuron `i`'s learned weight row `ŵ₁(S)` with the
unknown unit direction `wStar ∈ S^{d-1}`:
whenever `4 * d * σ_g² / (c₁² * ε * δ) ≤ n` (for `0 < ε ≤ 1, 0 < δ`), the failure event
`{S | ¬ (1 - ε ≤ cosSim ŵ₁(S) wStar ∧ ‖normalizeVec ŵ₁(S) - wStar‖² ≤ 2 ε)}` has probability
at most `δ` under `sampleLaw P n`! -/
theorem mup_one_step_continuous_alignment_prob {d m n : ℕ} (hm : 0 < m) (hn : 1 ≤ n)
    (P : Measure ((Fin d → ℝ) × ℝ)) [IsProbabilityMeasure P]
    (act : ActivationFunction) (hact0 : act.σ 0 = 0) {α : ℝ} (hα : 0 < α)
    (hderiv : deriv act.σ 0 = α)
    (s : Fin m → ℝ) (i : Fin m) (hsi : 0 < s i)
    (wStar : Fin d → ℝ) (hw : vecNormSq wStar = 1)
    {c₁ σ_g ε δ : ℝ} (hc₁ : 0 < c₁) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (hmeas_x : ∀ j : Fin d, Measurable (fun z : (Fin d → ℝ) × ℝ => z.2 * z.1 j))
    (hint : ∀ j : Fin d, Integrable (fun z : (Fin d → ℝ) × ℝ => z.2 * z.1 j) P)
    (hint2 : ∀ j : Fin d, Integrable (fun z : (Fin d → ℝ) × ℝ => (z.2 * z.1 j - c₁ * wStar j) ^ 2) P)
    (hmean : ∀ j : Fin d, ∫ z, z.2 * z.1 j ∂P = c₁ * wStar j)
    (hvar : ∀ j : Fin d, ∫ z, (z.2 * z.1 j - c₁ * wStar j) ^ 2 ∂P ≤ σ_g ^ 2)
    (hsample : 4 * (d : ℝ) * σ_g ^ 2 / (c₁ ^ 2 * ε * δ) ≤ (n : ℝ)) :
    StatLean.StatisticalLearning.sampleLaw P n
        {S | ¬ (1 - ε ≤ cosSim
            ((afterBatchFirstLayerStep (blindZeroInitNet d m act (fun a => s a / (m : ℝ))) S
              (FeatureStep.featureLearningRate m)).W₁ i) wStar ∧
          vecNormSq (fun j =>
            normalizeVec ((afterBatchFirstLayerStep (blindZeroInitNet d m act (fun a => s a / (m : ℝ))) S
              (FeatureStep.featureLearningRate m)).W₁ i) j - wStar j) ≤ 2 * ε)} ≤
      ENNReal.ofReal δ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let η : ℝ := (c₁ / 2) * Real.sqrt ε
  have hη_pos : 0 < η := mul_pos (by positivity) (Real.sqrt_pos.mpr hε0)
  have hη_sq : η ^ 2 = (c₁ ^ 2 / 4) * ε := by
    dsimp only [η]
    rw [mul_pow, div_pow, Real.sq_sqrt hε0.le]
    ring
  have hsub :
      {S : Fin n → (Fin d → ℝ) × ℝ | ¬ (1 - ε ≤ cosSim
          ((afterBatchFirstLayerStep (blindZeroInitNet d m act (fun a => s a / (m : ℝ))) S
            (FeatureStep.featureLearningRate m)).W₁ i) wStar ∧
        vecNormSq (fun j =>
          normalizeVec ((afterBatchFirstLayerStep (blindZeroInitNet d m act (fun a => s a / (m : ℝ))) S
            (FeatureStep.featureLearningRate m)).W₁ i) j - wStar j) ≤ 2 * ε)} ⊆
      {S | η ^ 2 < vecNormSq (fun j => empCrossCov S j - c₁ * wStar j)} := by
    intro S hbad
    by_contra hgood
    have hgood' : vecNormSq (fun j => empCrossCov S j - c₁ * wStar j) ≤ (c₁ ^ 2 / 4) * ε := by
      rw [← hη_sq]
      exact not_lt.mp hgood
    obtain ⟨_, _, hcos, hnorm_diff⟩ := cosSim_ge_of_vecNormSq_sub_le hw hc₁ hε0 hε1 hgood'
    have hrow_eq :
        (afterBatchFirstLayerStep (blindZeroInitNet d m act (fun a => s a / (m : ℝ))) S
          (FeatureStep.featureLearningRate m)).W₁ i =
        fun j => (α * s i) * empCrossCov S j := by
      funext j
      exact blind_mup_batch_step_weight_exact hm act hact0 hderiv s S i j
    have hαs_pos : 0 < α * s i := mul_pos hα hsi
    have hcos' : 1 - ε ≤ cosSim (fun j => (α * s i) * empCrossCov S j) wStar := by
      rw [cosSim_smul_left hαs_pos]
      exact hcos
    have hnorm_eq : normalizeVec (fun j => (α * s i) * empCrossCov S j) =
        normalizeVec (empCrossCov S) := by
      funext j
      unfold normalizeVec
      rw [vecNorm_smul_pos hαs_pos, mul_div_mul_left _ _ (ne_of_gt hαs_pos)]
    apply hbad
    rw [hrow_eq, hnorm_eq]
    exact ⟨hcos', hnorm_diff⟩
  have htail := empCrossCov_vector_concentration_tail hn P wStar hη_pos hmeas_x hint hint2 hmean hvar
  refine (measure_mono hsub).trans (htail.trans (ENNReal.ofReal_le_ofReal ?_))
  rw [hη_sq]
  have hden : 0 < c₁ ^ 2 * ε * δ := by positivity
  have hmul : 4 * (d : ℝ) * σ_g ^ 2 ≤ (n : ℝ) * (c₁ ^ 2 * ε * δ) :=
    (div_le_iff₀ hden).mp hsample
  have hden2 : 0 < (n : ℝ) * ((c₁ ^ 2 / 4) * ε) := by positivity
  rw [div_le_iff₀ hden2]
  linarith

end ContinuousConcentration

/-! ## Section 4: End-to-End Continuous Excess Population MSE, `TrainedRidge`, & `FeatureLearningAdvantage` -/

section ContinuousExcessMSEAndBridges

/-- Isotropic continuous input distribution on `ℝ^d`: `E[⟨u, x⟩ ⟨v, x⟩] = ⟨u, v⟩` for all `u, v`. -/
def IsIsotropicPop {d : ℕ} (P_X : Measure (Fin d → ℝ)) : Prop :=
  (∀ j : Fin d, Integrable (fun x : Fin d → ℝ => x j ^ 2) P_X) ∧
  (∀ u v : Fin d → ℝ, ∫ x, vecDot u x * vecDot v x ∂P_X = vecDot u v)

/-- **Theorem 4A (Lipschitz Single-Index Link Excess Population MSE from Learned Direction):**
On any isotropic continuous distribution `P_X` on `ℝ^d`, for any `L_φ`-Lipschitz single-index
link `φ : ℝ → ℝ` (`0 ≤ L_φ`) and any learned unit direction `uHat` with `cosSim uHat wStar ≥ 1 - ε`,
the 1D learned-feature predictor `x ↦ φ ⟨uHat, x⟩` has population excess MSE at most `2 * L_φ² * ε`. -/
theorem learned_direction_lipschitz_link_excess_mse {d : ℕ}
    (P_X : Measure (Fin d → ℝ)) [IsProbabilityMeasure P_X]
    (hiso : IsIsotropicPop P_X)
    {φ : ℝ → ℝ} {L_φ : ℝ} (hlip : ∀ a b : ℝ, |φ a - φ b| ≤ L_φ * |a - b|)
    {uHat wStar : Fin d → ℝ} (hu : vecNormSq uHat = 1) (hw : vecNormSq wStar = 1)
    {ε : ℝ} (halign : 1 - ε ≤ cosSim uHat wStar)
    (hint_diff : Integrable (fun x : Fin d → ℝ => (φ (vecDot uHat x) - φ (vecDot wStar x)) ^ 2) P_X)
    (hint_lin : Integrable (fun x : Fin d → ℝ => (vecDot (fun j => uHat j - wStar j) x) ^ 2) P_X) :
    ∫ x, (φ (vecDot uHat x) - φ (vecDot wStar x)) ^ 2 ∂P_X ≤ 2 * L_φ ^ 2 * ε := by
  have hpt : ∀ x : Fin d → ℝ,
      (φ (vecDot uHat x) - φ (vecDot wStar x)) ^ 2 ≤
        L_φ ^ 2 * (vecDot (fun j => uHat j - wStar j) x) ^ 2 := by
    intro x
    have hsub : vecDot uHat x - vecDot wStar x = vecDot (fun j => uHat j - wStar j) x := by
      unfold vecDot
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hl := hlip (vecDot uHat x) (vecDot wStar x)
    rw [hsub] at hl
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hl 2
    rw [sq_abs, mul_pow, sq_abs] at hsq
    exact hsq
  have hmono := integral_mono hint_diff (hint_lin.const_mul (L_φ ^ 2)) hpt
  rw [integral_const_mul] at hmono
  have hlin_eq : ∫ x, (vecDot (fun j => uHat j - wStar j) x) ^ 2 ∂P_X =
      vecNormSq (fun j => uHat j - wStar j) := by
    have hsq := hiso.2 (fun j => uHat j - wStar j) (fun j => uHat j - wStar j)
    simpa [sq, vecDot_self] using hsq
  rw [hlin_eq, vecNormSq_sub_unit_eq hu hw] at hmono
  have hcos_eq : cosSim uHat wStar = vecDot uHat wStar := by
    unfold cosSim vecNorm
    rw [hu, hw, Real.sqrt_one, mul_one, div_one]
  rw [hcos_eq] at halign
  have hle : 2 * (1 - vecDot uHat wStar) ≤ 2 * ε := by linarith
  calc
    ∫ x, (φ (vecDot uHat x) - φ (vecDot wStar x)) ^ 2 ∂P_X
        ≤ L_φ ^ 2 * (2 * (1 - vecDot uHat wStar)) := hmono
    _ ≤ L_φ ^ 2 * (2 * ε) := mul_le_mul_of_nonneg_left hle (sq_nonneg L_φ)
    _ = 2 * L_φ ^ 2 * ε := by ring

/-- **Theorem 4B (Nonlinear Quadratic + Linear Single-Index Excess MSE from Learned Direction):**
For the nonlinear target `φ_mix(t) = c₁ * t + c₂ * (t² - 1)` on an isotropic continuous input law
with 4th-moment hypercontractivity `∫ x, ⟨a, x⟩² ⟨b, x⟩² ∂P_X ≤ C₄ ‖a‖² ‖b‖²`, evaluating the
2-term quadratic readout on the learned unit direction `uHat` (`cosSim uHat wStar ≥ 1 - ε`)
achieves population excess MSE `≤ (4 c₁² + 16 C₄ c₂²) ε`. -/
theorem learned_direction_quadratic_link_excess_mse {d : ℕ}
    (P_X : Measure (Fin d → ℝ)) [IsProbabilityMeasure P_X]
    (hiso : IsIsotropicPop P_X)
    {C₄ : ℝ} (hC₄ : 0 ≤ C₄)
    (h4th : ∀ a b : Fin d → ℝ,
      ∫ x, (vecDot a x) ^ 2 * (vecDot b x) ^ 2 ∂P_X ≤ C₄ * vecNormSq a * vecNormSq b)
    (c₁ c₂ : ℝ) {uHat wStar : Fin d → ℝ} (hu : vecNormSq uHat = 1) (hw : vecNormSq wStar = 1)
    {ε : ℝ} (halign : 1 - ε ≤ cosSim uHat wStar)
    (hint_err : Integrable (fun x : Fin d → ℝ =>
      ((c₁ * vecDot uHat x + c₂ * (vecDot uHat x ^ 2 - 1)) -
        (c₁ * vecDot wStar x + c₂ * (vecDot wStar x ^ 2 - 1))) ^ 2) P_X)
    (hint_lin : Integrable (fun x : Fin d → ℝ => (vecDot (fun j => uHat j - wStar j) x) ^ 2) P_X)
    (hint_quad : Integrable (fun x : Fin d → ℝ =>
      (vecDot (fun j => uHat j - wStar j) x) ^ 2 * (vecDot (fun j => uHat j + wStar j) x) ^ 2) P_X) :
    ∫ x, ((c₁ * vecDot uHat x + c₂ * (vecDot uHat x ^ 2 - 1)) -
        (c₁ * vecDot wStar x + c₂ * (vecDot wStar x ^ 2 - 1))) ^ 2 ∂P_X ≤
      (4 * c₁ ^ 2 + 16 * C₄ * c₂ ^ 2) * ε := by
  let diff : Fin d → ℝ := fun j => uHat j - wStar j
  let sumv : Fin d → ℝ := fun j => uHat j + wStar j
  have hpt : ∀ x : Fin d → ℝ,
      ((c₁ * vecDot uHat x + c₂ * (vecDot uHat x ^ 2 - 1)) -
        (c₁ * vecDot wStar x + c₂ * (vecDot wStar x ^ 2 - 1))) ^ 2 ≤
      2 * c₁ ^ 2 * (vecDot diff x) ^ 2 +
        2 * c₂ ^ 2 * ((vecDot diff x) ^ 2 * (vecDot sumv x) ^ 2) := by
    intro x
    have hsub : vecDot uHat x - vecDot wStar x = vecDot diff x := by
      unfold vecDot diff; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hadd : vecDot uHat x + vecDot wStar x = vecDot sumv x := by
      unfold vecDot sumv; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hdecomp :
        (c₁ * vecDot uHat x + c₂ * (vecDot uHat x ^ 2 - 1)) -
          (c₁ * vecDot wStar x + c₂ * (vecDot wStar x ^ 2 - 1)) =
        c₁ * vecDot diff x + c₂ * (vecDot diff x * vecDot sumv x) := by
      rw [← hsub, ← hadd]; ring
    rw [hdecomp]
    nlinarith [sq_nonneg (c₁ * vecDot diff x - c₂ * (vecDot diff x * vecDot sumv x))]
  have hadd_int : Integrable (fun x : Fin d → ℝ =>
      2 * c₁ ^ 2 * (vecDot diff x) ^ 2 +
        2 * c₂ ^ 2 * ((vecDot diff x) ^ 2 * (vecDot sumv x) ^ 2)) P_X :=
    (hint_lin.const_mul (2 * c₁ ^ 2)).add (hint_quad.const_mul (2 * c₂ ^ 2))
  have hmono := integral_mono hint_err hadd_int hpt
  rw [integral_add (hint_lin.const_mul (2 * c₁ ^ 2)) (hint_quad.const_mul (2 * c₂ ^ 2)),
    integral_const_mul, integral_const_mul] at hmono
  have hcos_eq : cosSim uHat wStar = vecDot uHat wStar := by
    unfold cosSim vecNorm; rw [hu, hw, Real.sqrt_one, mul_one, div_one]
  rw [hcos_eq] at halign
  have hdiff_sq : vecNormSq diff ≤ 2 * ε := by
    rw [vecNormSq_sub_unit_eq hu hw]; linarith
  have hsum_sq : vecNormSq sumv ≤ 4 := by
    unfold vecNormSq sumv
    have hexp : ∑ j : Fin d, (uHat j + wStar j) ^ 2 =
        vecNormSq uHat + 2 * vecDot uHat wStar + vecNormSq wStar := by
      unfold vecNormSq vecDot
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hexp, hu, hw]
    have hcs := abs_vecDot_le uHat wStar
    unfold vecNorm at hcs
    rw [hu, hw, Real.sqrt_one, mul_one] at hcs
    linarith [(abs_le.mp hcs).2]
  have hlin_val : ∫ x, (vecDot diff x) ^ 2 ∂P_X = vecNormSq diff := by
    simpa [sq, vecDot_self] using hiso.2 diff diff
  have hquad_val : ∫ x, (vecDot diff x) ^ 2 * (vecDot sumv x) ^ 2 ∂P_X ≤ 8 * C₄ * ε := by
    calc
      ∫ x, (vecDot diff x) ^ 2 * (vecDot sumv x) ^ 2 ∂P_X
          ≤ C₄ * vecNormSq diff * vecNormSq sumv := h4th diff sumv
      _ ≤ C₄ * (2 * ε) * 4 := by
            have h1 : C₄ * vecNormSq diff ≤ C₄ * (2 * ε) :=
              mul_le_mul_of_nonneg_left hdiff_sq hC₄
            exact mul_le_mul h1 hsum_sq (vecNormSq_nonneg _)
              (mul_nonneg hC₄ (le_trans (vecNormSq_nonneg diff) hdiff_sq))
      _ = 8 * C₄ * ε := by ring
  calc
    ∫ x, ((c₁ * vecDot uHat x + c₂ * (vecDot uHat x ^ 2 - 1)) -
        (c₁ * vecDot wStar x + c₂ * (vecDot wStar x ^ 2 - 1))) ^ 2 ∂P_X
        ≤ 2 * c₁ ^ 2 * (∫ x, (vecDot diff x) ^ 2 ∂P_X) +
            2 * c₂ ^ 2 * (∫ x, (vecDot diff x) ^ 2 * (vecDot sumv x) ^ 2 ∂P_X) := hmono
    _ ≤ 2 * c₁ ^ 2 * (2 * ε) + 2 * c₂ ^ 2 * (8 * C₄ * ε) := by
          rw [hlin_val]
          exact add_le_add (mul_le_mul_of_nonneg_left hdiff_sq (by positivity))
            (mul_le_mul_of_nonneg_left hquad_val (by positivity))
    _ = (4 * c₁ ^ 2 + 16 * C₄ * c₂ ^ 2) * ε := by ring

/-- Stage-2 learned 2D feature embedding `(⟨u, x⟩, ⟨u, x⟩² - 1) ∈ Parameters 2`, mapping high-
dimensional continuous `ℝ^d` inputs into `TrainedRidge`'s 2-dimensional Euclidean feature space. -/
def learnedQuadFeatures {d : ℕ} (u : Parameters d) (x : Fin d → ℝ) : Parameters 2 :=
  WithLp.toLp 2 ![vecDot u.ofLp x, vecDot u.ofLp x ^ 2 - 1]

private abbrev parametersPiMeasSpace (k : ℕ) : MeasurableSpace (Parameters k) :=
  WithLp.measurableSpace 2 ((i : Fin k) → (fun _ => ℝ) i)

theorem measurable_learnedQuadFeatures {d : ℕ} (u : Parameters d) :
    @Measurable (Fin d → ℝ) (Parameters 2) _ (parametersPiMeasSpace 2) (learnedQuadFeatures u) := by
  have hdot : Measurable (fun x : Fin d → ℝ => vecDot u.ofLp x) := by
    unfold vecDot
    exact Finset.measurable_sum Finset.univ fun j _ => measurable_const.mul (measurable_pi_apply j)
  have hcoord : Measurable (fun x : Fin d → ℝ => ![vecDot u.ofLp x, vecDot u.ofLp x ^ 2 - 1]) := by
    refine Measurable.of_eval fun i => ?_
    fin_cases i
    · simpa using hdot
    · exact (hdot.pow_const 2).sub measurable_const
  exact measurable_iff_comap_le.mpr (by
    change MeasurableSpace.comap (fun x => WithLp.toLp 2 ![vecDot u.ofLp x, vecDot u.ofLp x ^ 2 - 1])
      (MeasurableSpace.comap WithLp.ofLp MeasurableSpace.pi) ≤ _
    rw [MeasurableSpace.comap_comp]
    exact measurable_iff_comap_le.mp hcoord)

/-- Pushforward `Population (Parameters 2 × ℝ)` induced by the learned direction `u` (using
`TrainedRidge`'s product Borel `MeasurableSpace` on `Parameters 2 × ℝ`). -/
def learnedFeaturePopulation {d : ℕ} (P : Measure ((Fin d → ℝ) × ℝ)) [IsProbabilityMeasure P]
    (u : Parameters d) :
    @Population (Parameters 2 × ℝ) (@Prod.instMeasurableSpace (Parameters 2) ℝ
      (parametersPiMeasSpace 2) Real.measurableSpace) := by
  letI : MeasurableSpace (Parameters 2) := parametersPiMeasSpace 2
  exact
    { law := P.map (fun z => (learnedQuadFeatures u z.1, z.2))
      probability :=
        (Measure.isProbabilityMeasure_map_iff
          ((measurable_learnedQuadFeatures u).comp measurable_fst |>.prodMk measurable_snd).aemeasurable).mpr
          inferInstance }

/-- **Theorem 4C (Direct Bridge to `TrainedRidge.trained_ridge_tail` on Learned 2D Features):**
Running `k` steps of zero-initialized ridge gradient descent (`TrainedRidge.iterate`) on an
independent Stage-2 sample of size `n₂` over the **learned 2D features** `learnedQuadFeatures uHat`
achieves normalized excess risk bounded by `TrainedRidge.excessBudget` with covering cardinality
`(coverAxis (2 R) (netRadius R B T ρ) 2 + 1) ^ 2` — **COMPLETELY INDEPENDENT OF AMBIENT
DIMENSION `d`**! -/
theorem two_stage_learned_feature_trained_ridge_tail {d n₂ : ℕ}
    (P : Measure ((Fin d → ℝ) × ℝ)) [IsProbabilityMeasure P]
    (uHat : Parameters d) (B T lam R ε_r ρ : ℝ) (k : ℕ)
    (hB : 0 ≤ B) (hT : 0 ≤ T) (hlam : 0 < lam) (hR : 0 ≤ R)
    (hTR : T ^ 2 ≤ lam * R ^ 2) (hn₂ : 1 ≤ n₂) (hε_r : 0 < ε_r) (hρ : 0 < ρ)
    (hsupp : @Population.law (Parameters 2 × ℝ)
        (@Prod.instMeasurableSpace (Parameters 2) ℝ (parametersPiMeasSpace 2) Real.measurableSpace)
        (learnedFeaturePopulation P uHat) (TrainedRidge.boundedSet 2 B T)ᶜ = 0) :
    @StatLean.StatisticalLearning.sampleLaw (Parameters 2 × ℝ)
        (@Prod.instMeasurableSpace (Parameters 2) ℝ (parametersPiMeasSpace 2) Real.measurableSpace)
        (@Population.law (Parameters 2 × ℝ)
          (@Prod.instMeasurableSpace (Parameters 2) ℝ (parametersPiMeasSpace 2) Real.measurableSpace)
          (learnedFeaturePopulation P uHat)) n₂
        {s | ∃ φ : Parameters 2, ‖φ‖ ≤ R ∧
          @Population.risk (Parameters 2 × ℝ)
              (@Prod.instMeasurableSpace (Parameters 2) ℝ (parametersPiMeasSpace 2) Real.measurableSpace)
              (learnedFeaturePopulation P uHat) (TrainedRidge.normalizedLoss R B T φ) +
            TrainedRidge.excessBudget B lam R ε_r ρ k (TrainedRidge.scale R B T) <
          @Population.risk (Parameters 2 × ℝ)
              (@Prod.instMeasurableSpace (Parameters 2) ℝ (parametersPiMeasSpace 2) Real.measurableSpace)
              (learnedFeaturePopulation P uHat)
              (TrainedRidge.normalizedLoss R B T (TrainedRidge.iterate B lam s k))} ≤
      ENNReal.ofReal (2 * ((BallCover.coverAxis (2 * R) (TrainedRidge.netRadius R B T ρ) 2 + 1) ^ 2) *
        Real.exp (-2 * n₂ * ε_r ^ 2)) :=
  TrainedRidge.trained_ridge_tail (d := 2) (n := n₂) (learnedFeaturePopulation P uHat)
    B T lam R ε_r ρ k hB hT hlam hR hTR hn₂ hε_r hρ hsupp

/-- **Theorem 4D (Direct Bridge to `FeatureLearningAdvantage`: Kernel Growth & Alignment Advantage):**
When feature learning grows the effective signal-aligned kernel energy from `K₀` (lazy/NTK) to
`K₁ > K₀` in the signal-dominant SNR regime and raises Frobenius subspace alignment with target
projector `P_tgt` at equal Frobenius energy, BOTH `FeatureLearningAdvantage.ridgeExpectedMSE`
and Frobenius residual projection error strictly decrease. -/
theorem continuous_feature_learning_advantage_bridge {n m : ℕ}
    {K₀ K₁ lam Δy σ : ℝ}
    (hK₀ : 0 ≤ K₀) (hK : K₀ < K₁) (hlam : 0 < lam)
    (hsnr₀ : K₀ * σ ^ 2 < lam * Δy ^ 2) (hsnr₁ : K₁ * σ ^ 2 ≤ lam * Δy ^ 2)
    (H₀ H₁ : Matrix (Fin n) (Fin m) ℝ) (P_tgt : Matrix (Fin m) (Fin m) ℝ)
    (hP : IsOrthoProjector P_tgt) (hE : frobeniusSq H₀ = frobeniusSq H₁)
    (hpos : 0 < frobeniusSq H₀) (halign : alignment H₀ P_tgt < alignment H₁ P_tgt) :
    FeatureLearningAdvantage.ridgeExpectedMSE K₁ lam Δy σ <
        FeatureLearningAdvantage.ridgeExpectedMSE K₀ lam Δy σ ∧
      frobeniusSq (H₁ - H₁ * P_tgt) < frobeniusSq (H₀ - H₀ * P_tgt) :=
  ⟨FeatureLearningAdvantage.ridge_mse_strict_improvement_of_kernel_growth hK₀ hK hlam hsnr₀ hsnr₁,
    FeatureLearningAdvantage.residual_projection_strict_decrease_of_alignment_growth
      H₀ H₁ P_tgt hP hE hpos halign⟩

end ContinuousExcessMSEAndBridges

/-! ## Section 5: Strict Feature-Learning vs. Fixed-Kernel / Fixed-Subspace Separation on `ℝ^d` -/

section SeparationLowerBounds

/-- **Theorem 5A (Exact Linear / Degree-1 Impossibility on Quadratic Hermite-2 Single-Index):**
On ANY isotropic continuous input distribution `P_X` on `ℝ^d` with zero first and third moments
(`E[x_j] = 0`, `E[x_i x_j x_k] = 0`), the quadratic single-index target `y(x) = ⟨w*, x⟩² - 1`
(with `‖w*‖ = 1`) has exact zero mean and zero linear correlation (`E[y] = 0`, `E[y x_j] = 0`),
so EVERY affine/linear predictor `a + ⟨v, x⟩` suffers population MSE
`E[(a + ⟨v, x⟩ - y)²] = a² + ‖v‖² + E[y²] ≥ E[y²]`. -/
theorem linear_predictor_fails_quadratic_single_index {d : ℕ}
    (P_X : Measure (Fin d → ℝ)) [IsProbabilityMeasure P_X]
    (hiso : IsIsotropicPop P_X)
    (hmean1 : ∀ j : Fin d, ∫ x, x j ∂P_X = 0)
    (hmean3 : ∀ i j k : Fin d, ∫ x, x i * x j * x k ∂P_X = 0)
    (hint1 : ∀ j : Fin d, Integrable (fun x : Fin d → ℝ => x j) P_X)
    (hint3 : ∀ i j k : Fin d, Integrable (fun x : Fin d → ℝ => x i * x j * x k) P_X)
    (wStar : Fin d → ℝ) (hw : vecNormSq wStar = 1)
    (hint_y2 : Integrable (fun x : Fin d → ℝ => (vecDot wStar x ^ 2 - 1) ^ 2) P_X)
    (a : ℝ) (v : Fin d → ℝ)
    (hint_lin2 : Integrable (fun x : Fin d → ℝ => (vecDot v x) ^ 2) P_X)
    (hint_v1 : Integrable (fun x : Fin d → ℝ => vecDot v x) P_X)
    (hint_y : Integrable (fun x : Fin d → ℝ => vecDot wStar x ^ 2 - 1) P_X)
    (hint_vy : Integrable (fun x : Fin d → ℝ => vecDot v x * (vecDot wStar x ^ 2 - 1)) P_X) :
    ∫ x, (a + vecDot v x - (vecDot wStar x ^ 2 - 1)) ^ 2 ∂P_X =
      a ^ 2 + vecNormSq v + ∫ x, (vecDot wStar x ^ 2 - 1) ^ 2 ∂P_X ∧
    ∫ x, (vecDot wStar x ^ 2 - 1) ^ 2 ∂P_X ≤
      ∫ x, (a + vecDot v x - (vecDot wStar x ^ 2 - 1)) ^ 2 ∂P_X := by
  have hy_mean : ∫ x, (vecDot wStar x ^ 2 - 1) ∂P_X = 0 := by
    have hsq : ∫ x, vecDot wStar x ^ 2 ∂P_X = 1 := by
      simpa [sq, vecDot_self, hw] using hiso.2 wStar wStar
    have hint_w2 : Integrable (fun x : Fin d → ℝ => vecDot wStar x ^ 2) P_X :=
      (hint_y.add (integrable_const (1 : ℝ))).congr
        (Filter.Eventually.of_forall fun x => by dsimp only [Pi.add_apply]; ring)
    rw [integral_sub hint_w2 (integrable_const (1 : ℝ)), hsq, integral_const, smul_eq_mul,
      Measure.real, measure_univ, ENNReal.toReal_one, one_mul, sub_self]
  have hv_mean : ∫ x, vecDot v x ∂P_X = 0 := by
    unfold vecDot
    rw [integral_finsetSum Finset.univ fun j _ => (hint1 j).const_mul (v j)]
    simp [integral_const_mul, hmean1]
  have hvy_mean : ∫ x, vecDot v x * (vecDot wStar x ^ 2 - 1) ∂P_X = 0 := by
    have hexp : ∀ x : Fin d → ℝ,
        vecDot v x * (vecDot wStar x ^ 2 - 1) =
          (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, (v i * wStar j * wStar k) * (x i * x j * x k)) -
            vecDot v x := by
      intro x
      unfold vecDot
      rw [mul_sub, mul_one, sq]
      congr 1
      calc
        (∑ i : Fin d, v i * x i) * ((∑ j : Fin d, wStar j * x j) * ∑ k : Fin d, wStar k * x k)
            = ∑ i : Fin d, (v i * x i) * ((∑ j : Fin d, wStar j * x j) * ∑ k : Fin d, wStar k * x k) :=
              Finset.sum_mul _ _ _
        _ = ∑ i : Fin d, ∑ j : Fin d, (v i * x i) * ((wStar j * x j) * ∑ k : Fin d, wStar k * x k) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]
        _ = ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, (v i * wStar j * wStar k) * (x i * x j * x k) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hexp]
    have htriple_int : Integrable (fun x : Fin d → ℝ =>
        ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, (v i * wStar j * wStar k) * (x i * x j * x k)) P_X :=
      integrable_finsetSum Finset.univ fun i _ =>
        integrable_finsetSum Finset.univ fun j _ =>
          integrable_finsetSum Finset.univ fun k _ => (hint3 i j k).const_mul _
    rw [integral_sub htriple_int hint_v1, hv_mean, sub_zero,
      integral_finsetSum Finset.univ fun i _ =>
        integrable_finsetSum Finset.univ fun j _ =>
          integrable_finsetSum Finset.univ fun k _ => (hint3 i j k).const_mul _]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_finsetSum Finset.univ fun j _ =>
      integrable_finsetSum Finset.univ fun k _ => (hint3 i j k).const_mul _]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [integral_finsetSum Finset.univ fun k _ => (hint3 i j k).const_mul _]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [integral_const_mul, hmean3 i j k, mul_zero]
  have hsq_exp : ∀ x : Fin d → ℝ,
      (a + vecDot v x - (vecDot wStar x ^ 2 - 1)) ^ 2 =
        a ^ 2 + (vecDot v x) ^ 2 + (vecDot wStar x ^ 2 - 1) ^ 2 +
          (2 * a) * vecDot v x - (2 * a) * (vecDot wStar x ^ 2 - 1) -
          2 * (vecDot v x * (vecDot wStar x ^ 2 - 1)) := fun x => by ring
  simp_rw [hsq_exp]
  have h1 : Integrable (fun x : Fin d → ℝ => a ^ 2 + (vecDot v x) ^ 2) P_X :=
    (integrable_const (a ^ 2)).add hint_lin2
  have h2 : Integrable (fun x : Fin d → ℝ =>
      a ^ 2 + (vecDot v x) ^ 2 + (vecDot wStar x ^ 2 - 1) ^ 2) P_X := h1.add hint_y2
  have h3 : Integrable (fun x : Fin d → ℝ =>
      a ^ 2 + (vecDot v x) ^ 2 + (vecDot wStar x ^ 2 - 1) ^ 2 + (2 * a) * vecDot v x) P_X :=
    h2.add (hint_v1.const_mul (2 * a))
  have h4 : Integrable (fun x : Fin d → ℝ =>
      a ^ 2 + (vecDot v x) ^ 2 + (vecDot wStar x ^ 2 - 1) ^ 2 + (2 * a) * vecDot v x -
        (2 * a) * (vecDot wStar x ^ 2 - 1)) P_X :=
    h3.sub (hint_y.const_mul (2 * a))
  rw [integral_sub h4 (hint_vy.const_mul 2), integral_sub h3 (hint_y.const_mul (2 * a)),
    integral_add h2 (hint_v1.const_mul (2 * a)), integral_add h1 hint_y2,
    integral_add (integrable_const (a ^ 2)) hint_lin2,
    integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul,
    integral_const_mul, integral_const_mul, integral_const_mul,
    hv_mean, hy_mean, hvy_mean]
  have hv_sq : ∫ x, (vecDot v x) ^ 2 ∂P_X = vecNormSq v := by
    simpa [sq, vecDot_self] using hiso.2 v v
  rw [hv_sq]
  have heq : a ^ 2 + vecNormSq v + (∫ x, (vecDot wStar x ^ 2 - 1) ^ 2 ∂P_X) +
      2 * a * 0 - 2 * a * 0 - 2 * 0 =
      a ^ 2 + vecNormSq v + ∫ x, (vecDot wStar x ^ 2 - 1) ^ 2 ∂P_X := by ring
  rw [heq]
  exact ⟨rfl, by linarith [sq_nonneg a, vecNormSq_nonneg v]⟩

/-- Standard `j`-th unit basis vector `e_j` in `Fin d → ℝ`. -/
def stdBasisVec {d : ℕ} (j : Fin d) : Fin d → ℝ := fun k => if k = j then 1 else 0

theorem vecNormSq_stdBasisVec {d : ℕ} (j : Fin d) : vecNormSq (stdBasisVec j) = 1 := by
  unfold vecNormSq stdBasisVec
  simp

/-- **Theorem 5B (Worst-Case & Average-Case Fixed Rank-`r` Subspace Lower Bound `≥ 1 - r / d`):**
For ANY fixed orthogonal projector `P_U : Matrix (Fin d) (Fin d) ℝ` of rank `≤ r`
(`IsOrthoProjector P_U`, `Matrix.trace P_U ≤ r`) with `0 < d`:
1. Averaged over the `d` orthogonal unit directions `{e_j}`, the residual squared projection error
   satisfies `(1 / d) ∑_j ‖(I - P_U) e_j‖² ≥ 1 - r / d`.
2. There exists a unit target direction `wStar ∈ S^{d-1}` (`vecNormSq wStar = 1`) such that on
   ANY isotropic continuous population `P_X`, EVERY predictor whose weight vector `v` lies in the
   fixed rank-`r` subspace (`P_U.mulVec v = v`) suffers excess population MSE `≥ 1 - r / d`! -/
theorem fixed_rank_subspace_worst_case_lower_bound {d r : ℕ} (hd : 0 < d)
    (P_U : Matrix (Fin d) (Fin d) ℝ) (hP : IsOrthoProjector P_U)
    (hrank : Matrix.trace P_U ≤ (r : ℝ)) :
    (1 - (r : ℝ) / (d : ℝ) ≤
      (1 / (d : ℝ)) * ∑ j : Fin d, vecNormSq (fun k => stdBasisVec j k - (P_U.mulVec (stdBasisVec j)) k)) ∧
    ∃ wStar : Fin d → ℝ, vecNormSq wStar = 1 ∧
      ∀ (P_X : Measure (Fin d → ℝ)), IsIsotropicPop P_X →
        ∀ v : Fin d → ℝ, P_U.mulVec v = v →
          1 - (r : ℝ) / (d : ℝ) ≤ ∫ x, (vecDot v x - vecDot wStar x) ^ 2 ∂P_X := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hcol_sq : ∀ j : Fin d,
      vecNormSq (fun k => P_U.mulVec (stdBasisVec j) k) = P_U j j := by
    intro j
    have hmul : ∀ k : Fin d, P_U.mulVec (stdBasisVec j) k = P_U k j := by
      intro k
      unfold Matrix.mulVec stdBasisVec
      simp [dotProduct]
    unfold vecNormSq
    simp_rw [hmul]
    have hsq : P_U * P_U = P_U := hP.1
    have hsym : P_Uᵀ = P_U := hP.2
    have hentry := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M j j) hsq
    rw [Matrix.mul_apply] at hentry
    rw [← hentry]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hjk : P_U j k = P_U k j := by
      have := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M k j) hsym
      simpa [Matrix.transpose_apply] using this
    rw [hjk, sq]
  have hres_eq : ∀ j : Fin d,
      vecNormSq (fun k => stdBasisVec j k - P_U.mulVec (stdBasisVec j) k) = 1 - P_U j j := by
    intro j
    have hmul : ∀ k : Fin d, P_U.mulVec (stdBasisVec j) k = P_U k j := by
      intro k; unfold Matrix.mulVec stdBasisVec; simp [dotProduct]
    unfold vecNormSq
    simp_rw [hmul]
    have hexp : ∑ k : Fin d, (stdBasisVec j k - P_U k j) ^ 2 =
        vecNormSq (stdBasisVec j) - 2 * P_U j j + vecNormSq (fun k => P_U.mulVec (stdBasisVec j) k) := by
      unfold vecNormSq
      simp_rw [hmul]
      have hdot : ∑ k : Fin d, stdBasisVec j k * P_U k j = P_U j j := by
        unfold stdBasisVec; simp
      rw [← hdot, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hexp, vecNormSq_stdBasisVec, hcol_sq j]
    ring
  have hsum_res : ∑ j : Fin d,
      vecNormSq (fun k => stdBasisVec j k - P_U.mulVec (stdBasisVec j) k) =
      (d : ℝ) - Matrix.trace P_U := by
    simp_rw [hres_eq]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    rfl
  have havg : 1 - (r : ℝ) / (d : ℝ) ≤
      (1 / (d : ℝ)) * ∑ j : Fin d,
        vecNormSq (fun k => stdBasisVec j k - P_U.mulVec (stdBasisVec j) k) := by
    rw [hsum_res]
    have h1 : (d : ℝ) - (r : ℝ) ≤ (d : ℝ) - Matrix.trace P_U := by linarith
    have h2 : (1 / (d : ℝ)) * ((d : ℝ) - (r : ℝ)) ≤ (1 / (d : ℝ)) * ((d : ℝ) - Matrix.trace P_U) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : (1 / (d : ℝ)) * ((d : ℝ) - (r : ℝ)) = 1 - (r : ℝ) / (d : ℝ) := by
      field_simp [ne_of_gt hd_pos]
    linarith
  have hex_j : ∃ j₀ : Fin d, P_U j₀ j₀ ≤ (r : ℝ) / (d : ℝ) := by
    by_contra hall
    push Not at hall
    have hgt : (r : ℝ) < Matrix.trace P_U := by
      have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
        ⟨⟨0, hd⟩, Finset.mem_univ _⟩
      have hsum_lt := Finset.sum_lt_sum_of_nonempty hne (fun j _ => hall j)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ (ne_of_gt hd_pos)] at hsum_lt
      exact hsum_lt
    linarith
  obtain ⟨j₀, hj₀⟩ := hex_j
  refine ⟨havg, stdBasisVec j₀, vecNormSq_stdBasisVec j₀, ?_⟩
  intro P_X hiso v hv
  have hsub_eq : ∀ x : Fin d → ℝ,
      (vecDot v x - vecDot (stdBasisVec j₀) x) ^ 2 =
        (vecDot (fun k => v k - stdBasisVec j₀ k) x) ^ 2 := by
    intro x
    congr 1
    unfold vecDot
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp_rw [hsub_eq]
  have hmse_eq : ∫ x, (vecDot (fun k => v k - stdBasisVec j₀ k) x) ^ 2 ∂P_X =
      vecNormSq (fun k => v k - stdBasisVec j₀ k) := by
    simpa [sq, vecDot_self] using hiso.2 (fun k => v k - stdBasisVec j₀ k) (fun k => v k - stdBasisVec j₀ k)
  rw [hmse_eq]
  have horth : vecDot (fun k => v k - P_U.mulVec (stdBasisVec j₀) k)
      (fun k => stdBasisVec j₀ k - P_U.mulVec (stdBasisVec j₀) k) = 0 := by
    have h1 : ∀ u : Fin d → ℝ, vecDot (P_U.mulVec u) (fun k => stdBasisVec j₀ k - P_U.mulVec (stdBasisVec j₀) k) = 0 := by
      intro u
      have hsq : P_U * P_U = P_U := hP.1
      have hsym : P_Uᵀ = P_U := hP.2
      unfold vecDot Matrix.mulVec dotProduct
      have hL : ∑ k : Fin d, (∑ l : Fin d, P_U k l * u l) *
          (stdBasisVec j₀ k - ∑ m : Fin d, P_U k m * stdBasisVec j₀ m) =
        ∑ l : Fin d, u l * (∑ k : Fin d, P_U k l * stdBasisVec j₀ k -
          ∑ k : Fin d, P_U k l * ∑ m : Fin d, P_U k m * stdBasisVec j₀ m) := by
        have hstep1 : ∀ k : Fin d,
            (∑ l : Fin d, P_U k l * u l) *
              (stdBasisVec j₀ k - ∑ m : Fin d, P_U k m * stdBasisVec j₀ m) =
            ∑ l : Fin d, (u l * (P_U k l * stdBasisVec j₀ k) -
              u l * (P_U k l * ∑ m : Fin d, P_U k m * stdBasisVec j₀ m)) := by
          intro k
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ => by ring
        simp_rw [hstep1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_sub]
      rw [hL]
      refine Finset.sum_eq_zero fun l _ => ?_
      have hterm1 : ∑ k : Fin d, P_U k l * stdBasisVec j₀ k = P_U j₀ l := by
        unfold stdBasisVec; simp
      have hterm2 : ∑ k : Fin d, P_U k l * ∑ m : Fin d, P_U k m * stdBasisVec j₀ m = P_U j₀ l := by
        have hinner : ∀ k : Fin d, ∑ m : Fin d, P_U k m * stdBasisVec j₀ m = P_U k j₀ := by
          intro k; unfold stdBasisVec; simp
        simp_rw [hinner]
        have hentry := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M j₀ l) hsq
        rw [Matrix.mul_apply] at hentry
        rw [← hentry]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hkj : P_U k j₀ = P_U j₀ k := by
          have := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M k j₀) hsym
          exact (by simpa [Matrix.transpose_apply] using this : P_U j₀ k = P_U k j₀).symm
        rw [hkj, mul_comm]
      rw [hterm1, hterm2, sub_self, mul_zero]
    have hdiff_in_range : (fun k => v k - P_U.mulVec (stdBasisVec j₀) k) =
        P_U.mulVec (v - stdBasisVec j₀) := by
      rw [Matrix.mulVec_sub, hv]
      rfl
    rw [hdiff_in_range]
    exact h1 _
  have hpyth_proj :
      vecNormSq (fun k => v k - stdBasisVec j₀ k) =
        vecNormSq (fun k => v k - P_U.mulVec (stdBasisVec j₀) k) +
          vecNormSq (fun k => stdBasisVec j₀ k - P_U.mulVec (stdBasisVec j₀) k) := by
    have hsplit : ∀ k : Fin d,
        (v k - stdBasisVec j₀ k) ^ 2 =
          (v k - P_U.mulVec (stdBasisVec j₀) k) ^ 2 -
            2 * ((v k - P_U.mulVec (stdBasisVec j₀) k) *
              (stdBasisVec j₀ k - P_U.mulVec (stdBasisVec j₀) k)) +
            (stdBasisVec j₀ k - P_U.mulVec (stdBasisVec j₀) k) ^ 2 := fun k => by ring
    calc
      vecNormSq (fun k => v k - stdBasisVec j₀ k)
          = ∑ k : Fin d, ((v k - P_U.mulVec (stdBasisVec j₀) k) ^ 2 -
              2 * ((v k - P_U.mulVec (stdBasisVec j₀) k) *
                (stdBasisVec j₀ k - P_U.mulVec (stdBasisVec j₀) k)) +
              (stdBasisVec j₀ k - P_U.mulVec (stdBasisVec j₀) k) ^ 2) :=
            Finset.sum_congr rfl fun k _ => hsplit k
      _ = vecNormSq (fun k => v k - P_U.mulVec (stdBasisVec j₀) k) -
            2 * vecDot (fun k => v k - P_U.mulVec (stdBasisVec j₀) k)
              (fun k => stdBasisVec j₀ k - P_U.mulVec (stdBasisVec j₀) k) +
            vecNormSq (fun k => stdBasisVec j₀ k - P_U.mulVec (stdBasisVec j₀) k) := by
            unfold vecNormSq vecDot
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = vecNormSq (fun k => v k - P_U.mulVec (stdBasisVec j₀) k) +
            vecNormSq (fun k => stdBasisVec j₀ k - P_U.mulVec (stdBasisVec j₀) k) := by
            rw [horth]; ring
  rw [hpyth_proj, hres_eq j₀]
  linarith [vecNormSq_nonneg (fun k => v k - P_U.mulVec (stdBasisVec j₀) k)]

end SeparationLowerBounds

/-! ## Section 6: Direct Bridge to `PlateauEndToEnd.gd_plateau_end_to_end` on Rank-1 Single-Index Teachers -/

section PlateauBridge

/-- Rank-1 continuous single-index teacher matrix `W₀ = s • (u ⊗ wStarᵀ) ∈ ℝ^{N × M}`. -/
def rankOneTeacher {M N : ℕ} (s : ℝ) (u : Fin N → ℝ) (wStar : Fin M → ℝ) :
    Matrix (Fin N) (Fin M) ℝ :=
  Matrix.of fun i j => s * u i * wStar j

/-- Left Gram operator `W₀ W₀ᵀ` of `rankOneTeacher` acts as the rank-1 projection `y ↦ s² ⟨u, y⟩ u`. -/
theorem gramL_rankOneTeacher_apply {M N : ℕ} (s : ℝ) (u : Fin N → ℝ) (wStar : Fin M → ℝ)
    (hw : vecNormSq wStar = 1) (y : EuclideanSpace ℝ (Fin N)) :
    gramL (toEuclideanLin (rankOneTeacher s u wStar)) y =
      (s ^ 2 * ⟪WithLp.toLp 2 u, y⟫) • WithLp.toLp 2 u := by
  rw [Plateau.gramL_toEuclideanLin]
  ext i
  have hmul : (rankOneTeacher s u wStar * (rankOneTeacher s u wStar)ᵀ) i =
      fun k => s ^ 2 * u i * u k := by
    funext k
    rw [Matrix.mul_apply]
    simp only [rankOneTeacher, Matrix.of_apply, Matrix.transpose_apply]
    have hre : ∀ j : Fin M, (s * u i * wStar j) * (s * u k * wStar j) =
        (s ^ 2 * u i * u k) * wStar j ^ 2 := fun j => by ring
    simp_rw [hre, ← Finset.mul_sum]
    change (s ^ 2 * u i * u k) * vecNormSq wStar = _
    rw [hw, mul_one]
  simp only [toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp]
  have hrow : ∑ j : Fin N, (rankOneTeacher s u wStar * (rankOneTeacher s u wStar)ᵀ) i j * y j =
      (s ^ 2 * ∑ j : Fin N, y j * u j) * u i := by
    have hent : ∀ j : Fin N, (rankOneTeacher s u wStar * (rankOneTeacher s u wStar)ᵀ) i j =
        s ^ 2 * u i * u j := fun j => congrFun hmul j
    simp_rw [hent]
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hrow, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct]

/-- Right Gram operator `W₀ᵀ W₀` of `rankOneTeacher` acts as `x ↦ s² ⟨wStar, x⟩ wStar`. -/
theorem gramR_rankOneTeacher_apply {M N : ℕ} (s : ℝ) (u : Fin N → ℝ) (wStar : Fin M → ℝ)
    (hu : vecNormSq u = 1) (x : EuclideanSpace ℝ (Fin M)) :
    gramR (toEuclideanLin (rankOneTeacher s u wStar)) x =
      (s ^ 2 * ⟪WithLp.toLp 2 wStar, x⟫) • WithLp.toLp 2 wStar := by
  have hR : gramR (toEuclideanLin (rankOneTeacher s u wStar)) =
      toEuclideanLin ((rankOneTeacher s u wStar)ᵀ * rankOneTeacher s u wStar) := by
    unfold gramR
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← Matrix.toLpLin_mul]
    rfl
  rw [hR]
  ext j
  have hmul : ((rankOneTeacher s u wStar)ᵀ * rankOneTeacher s u wStar) j =
      fun k => s ^ 2 * wStar j * wStar k := by
    funext k
    rw [Matrix.mul_apply]
    simp only [rankOneTeacher, Matrix.of_apply, Matrix.transpose_apply]
    have hre : ∀ i : Fin N, (s * u i * wStar j) * (s * u i * wStar k) =
        (s ^ 2 * wStar j * wStar k) * u i ^ 2 := fun i => by ring
    simp_rw [hre, ← Finset.mul_sum]
    change (s ^ 2 * wStar j * wStar k) * vecNormSq u = _
    rw [hu, mul_one]
  simp only [toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp]
  have hrow : ∑ k : Fin M, ((rankOneTeacher s u wStar)ᵀ * rankOneTeacher s u wStar) j k * x k =
      (s ^ 2 * ∑ k : Fin M, x k * wStar k) * wStar j := by
    have hent : ∀ k : Fin M, ((rankOneTeacher s u wStar)ᵀ * rankOneTeacher s u wStar) j k =
        s ^ 2 * wStar j * wStar k := fun k => congrFun hmul k
    simp_rw [hent]
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hrow, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct]

/-- Helper: every eigenvalue of a rank-1 operator `x ↦ (s² ⟨v, x⟩) • v` (`‖v‖ = 1`) is either `0`
or `s²`, and exactly one eigenvalue equals `s²`. -/
private lemma rankOne_eigenvalues_and_count {K : ℕ}
    {A : EuclideanSpace ℝ (Fin K) →ₗ[ℝ] EuclideanSpace ℝ (Fin K)}
    (hA : A.IsSymmetric) (hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin K)) = K)
    {s : ℝ} (hs : 0 < s) (v : Fin K → ℝ) (hv : vecNormSq v = 1)
    (happly : ∀ x, A x = (s ^ 2 * ⟪WithLp.toLp 2 v, x⟫) • WithLp.toLp 2 v) :
    (∀ i : Fin K, hA.eigenvalues hdim i ∉ Set.Ici (s ^ 2) → hA.eigenvalues hdim i = 0) ∧
    countIn hA hdim (Set.Ici (s ^ 2)) = 1 := by
  set u : EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 v
  have hu_norm_sq : ‖u‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]; exact hv
  have hu_inner_self : ⟪u, u⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hu_norm_sq]
  have heig_dichotomy : ∀ i : Fin K, hA.eigenvalues hdim i = 0 ∨ hA.eigenvalues hdim i = s ^ 2 := by
    intro i
    by_cases h0 : hA.eigenvalues hdim i = 0
    · exact Or.inl h0
    · right
      set e := hA.eigenvectorBasis hdim i
      have he_eq : A e = (hA.eigenvalues hdim i : ℝ) • e := by
        have h := hA.apply_eigenvectorBasis hdim i
        simp only [RCLike.ofReal_real_eq_id, id_eq] at h
        exact h
      have hinner_eq : ⟪u, A e⟫ = hA.eigenvalues hdim i * ⟪u, e⟫ := by
        rw [he_eq, real_inner_smul_right]
      have hinner_eval : ⟪u, A e⟫ = s ^ 2 * ⟪u, e⟫ := by
        rw [happly e, real_inner_smul_right, hu_inner_self, mul_one]
      have hne_inner : ⟪u, e⟫ ≠ 0 := by
        intro hzero
        have hAe0 : A e = 0 := by rw [happly e, hzero, mul_zero, zero_smul]
        rw [hAe0] at he_eq
        have he_ne0 : e ≠ 0 := by
          intro hzero_e
          have h1 := (hA.eigenvectorBasis hdim).norm_eq_one i
          rw [show (hA.eigenvectorBasis hdim) i = e from rfl, hzero_e, norm_zero] at h1
          norm_num at h1
        exact (smul_ne_zero h0 he_ne0) he_eq.symm
      exact mul_right_cancel₀ hne_inner (hinner_eq.symm.trans hinner_eval)
  have hzero_out : ∀ i : Fin K, hA.eigenvalues hdim i ∉ Set.Ici (s ^ 2) → hA.eigenvalues hdim i = 0 := by
    intro i hi
    rcases heig_dichotomy i with h0 | hs2
    · exact h0
    · exact absurd (by simp [Set.mem_Ici, hs2]) hi
  have htrace_eig : ∑ i : Fin K, hA.eigenvalues hdim i = s ^ 2 := by
    set b := hA.eigenvectorBasis hdim
    have hsum1 : ∑ i : Fin K, ⟪b i, A (b i)⟫ = ∑ i : Fin K, hA.eigenvalues hdim i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have he := hA.apply_eigenvectorBasis hdim i
      simp only [RCLike.ofReal_real_eq_id, id_eq] at he
      rw [he, real_inner_smul_right, real_inner_self_eq_norm_sq, b.norm_eq_one i, one_pow, mul_one]
    have hsum2 : ∑ i : Fin K, ⟪b i, A (b i)⟫ = s ^ 2 := by
      have hpt : ∀ i : Fin K, ⟪b i, A (b i)⟫ = s ^ 2 * ⟪u, b i⟫ ^ 2 := by
        intro i
        rw [happly (b i), real_inner_smul_right, real_inner_comm (b i) u]
        ring
      simp_rw [hpt, ← Finset.mul_sum]
      have hparseval : ∑ i : Fin K, ⟪u, b i⟫ ^ 2 = ‖u‖ ^ 2 := by
        have hp := b.sum_inner_mul_inner u u
        rw [real_inner_self_eq_norm_sq] at hp
        rw [← hp]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [real_inner_comm (b i) u, sq]
      rw [hparseval, hu_norm_sq, mul_one]
    exact hsum1.symm.trans hsum2
  have hsum_count : ∑ i : Fin K, hA.eigenvalues hdim i =
      (countIn hA hdim (Set.Ici (s ^ 2)) : ℝ) * s ^ 2 := by
    unfold countIn
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases heig_dichotomy i with h0 | hs2
    · have hnot : hA.eigenvalues hdim i ∉ Set.Ici (s ^ 2) := by
        rw [h0, Set.mem_Ici, not_le]
        exact sq_pos_of_pos hs
      rw [ite_eq_right hnot, h0]
      norm_num
    · have hmem : hA.eigenvalues hdim i ∈ Set.Ici (s ^ 2) := by
        rw [hs2, Set.mem_Ici]
      rw [ite_eq_left hmem, hs2]
      norm_num
  have hcount_real : (countIn hA hdim (Set.Ici (s ^ 2)) : ℝ) = 1 := by
    have heq : (countIn hA hdim (Set.Ici (s ^ 2)) : ℝ) * s ^ 2 = 1 * s ^ 2 := by
      rw [one_mul, ← hsum_count, htrace_eig]
    exact mul_right_cancel₀ (pow_ne_zero 2 (ne_of_gt hs)) heq
  exact ⟨hzero_out, by exact_mod_cast hcount_real⟩

/-- **Theorem 6A (Direct Bridge to `PlateauEndToEnd.gd_plateau_end_to_end` on Rank-1 Continuous Teachers):**
For ANY rank-1 single-index matrix `W₀ = rankOneTeacher s u wStar` (`s > 0`, `‖u‖ = ‖wStar‖ = 1`)
with student width `H` satisfying `1 < M`, `1 < N`, `1 < H`, `H ≤ M`, `H ≤ N`, ALL spectral
hypotheses of `Plateau.gd_plateau_end_to_end` hold, certifying:
1. Off vanishing-probability bad events, continuous GD flow reaches the exact rank-1 truncated SVD `Ŵₙ`,
2. Normalized excess risk satisfies `n · E‖Ŵₙ - W₀‖_F² → M + N - 1` (plateau dimension `(M + N - 1) / 2`),
3. Bayes RLCT satisfies `4 * (M + N - 1) + 4 ≤ RRR.rlct8 M N H 1`, i.e., `(M + N - 1) / 2 + 1/2 ≤ λ`. -/
theorem rankOne_single_index_plateau_end_to_end {M N H : ℕ}
    (hHM : H ≤ M) (hHN : H ≤ N) (hM : 1 < M) (hN : 1 < N) (hH : 1 < H)
    {s : ℝ} (hs_pos : 0 < s) (u : EuclideanSpace ℝ (Fin N)) (wStar : EuclideanSpace ℝ (Fin M))
    (hu : vecNormSq u.ofLp = 1) (hw : vecNormSq wStar.ofLp = 1) :
    (Tendsto (fun n : ℕ => ∫⁻ x, ENNReal.ofReal
        (n * HilbertSchmidt.hs (EuclideanSpace.basisFun (Fin M) ℝ)
          (trunc finrank_EN (Plateau.dataOp (rankOneTeacher s u.ofLp wStar.ofLp) n x) (s ^ 2 / 2) -
            toEuclideanLin (rankOneTeacher s u.ofLp wStar.ofLp)) ^ 2)
        ∂stdGaussian (EuclideanSpace ℝ (Fin N × Fin M)))
      atTop (𝓝 (ENNReal.ofReal ((M : ℝ) + N - 1)))) ∧
    (4 * (1 : ℤ) * ((M : ℤ) + (N : ℤ) - 1) + 4 ≤ RRR.rlct8 M N H 1) := by
  have hL := rankOne_eigenvalues_and_count
    (gramL_isSymmetric (toEuclideanLin (rankOneTeacher s u.ofLp wStar.ofLp))) finrank_EN hs_pos
    u.ofLp hu (gramL_rankOneTeacher_apply s u.ofLp wStar.ofLp hw)
  have hR := rankOne_eigenvalues_and_count
    (gramR_isSymmetric (toEuclideanLin (rankOneTeacher s u.ofLp wStar.ofLp))) finrank_EM hs_pos
    wStar.ofLp hw (gramR_rankOneTeacher_apply s u.ofLp wStar.ofLp hu)
  have hrH : countIn (gramL_isSymmetric (toEuclideanLin (rankOneTeacher s u.ofLp wStar.ofLp)))
      finrank_EN (Set.Ici (s ^ 2)) ≤ H := by
    rw [hL.2]; omega
  have hend := Plateau.gd_plateau_end_to_end hHM hHN (rankOneTeacher s u.ofLp wStar.ofLp)
    (s2 := s ^ 2) (sq_pos_of_pos hs_pos) hL.1 hR.1 hrH
  refine ⟨?_, hend.2.2 1 (by omega) (by omega) (by omega)⟩
  simpa [hL.2] using hend.2.1

end PlateauBridge

/-! ## Section 7: Concrete Non-Vacuous Continuous Witness on `ℝ^8` (`d = 8`) -/

section ConcreteContinuousWitness

/-- Continuous symmetric uniform probability measure on `[-√3, √3] ⊂ ℝ` with exact mean `0`,
exact variance `1`, exact 3rd moment `0`, and exact 4th moment `9 / 5`. -/
def symmUnitInterval : Measure ℝ :=
  ENNReal.ofReal ((2 * Real.sqrt 3)⁻¹) • volume.restrict (Set.Icc (-Real.sqrt 3) (Real.sqrt 3))

theorem isProbabilityMeasure_symmUnitInterval : IsProbabilityMeasure symmUnitInterval := by
  constructor
  unfold symmUnitInterval
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc]
  have hpos : 0 < 2 * Real.sqrt 3 := by positivity
  rw [show Real.sqrt 3 - -Real.sqrt 3 = 2 * Real.sqrt 3 by ring,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ (ne_of_gt hpos),
    ENNReal.ofReal_one]

/-- Exact polynomial moment evaluation on `symmUnitInterval`:
`∫ x, x^k ∂symmUnitInterval = ((√3)^(k+1) - (-√3)^(k+1)) / ((k+1) * 2 √3)`. -/
theorem symmUnitInterval_integral_pow (k : ℕ) :
    ∫ x : ℝ, x ^ k ∂symmUnitInterval =
      ((Real.sqrt 3) ^ (k + 1) - (-Real.sqrt 3) ^ (k + 1)) /
        (((k : ℝ) + 1) * (2 * Real.sqrt 3)) := by
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h2pos : 0 < 2 * Real.sqrt 3 := by positivity
  unfold symmUnitInterval
  rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr h2pos.le), smul_eq_mul,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -Real.sqrt 3 ≤ Real.sqrt 3),
    integral_pow]
  field_simp [ne_of_gt h2pos]

theorem symmUnitInterval_moments :
    (∫ x : ℝ, x ∂symmUnitInterval = 0) ∧
    (∫ x : ℝ, x ^ 2 ∂symmUnitInterval = 1) ∧
    (∫ x : ℝ, x ^ 3 ∂symmUnitInterval = 0) ∧
    (∫ x : ℝ, x ^ 4 ∂symmUnitInterval = 9 / 5) := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using symmUnitInterval_integral_pow 1
  · have h := symmUnitInterval_integral_pow 2
    have hpow : Real.sqrt 3 ^ 3 - (-Real.sqrt 3) ^ 3 = 6 * Real.sqrt 3 := by
      have h1 : Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
      have h2 : (-Real.sqrt 3) ^ 3 = -(Real.sqrt 3 ^ 2 * Real.sqrt 3) := by ring
      rw [h1, h2, hs3]; ring
    rw [h, hpow]
    field_simp [hs3_ne]
    norm_num
  · have h := symmUnitInterval_integral_pow 3
    have hpow : Real.sqrt 3 ^ 4 - (-Real.sqrt 3) ^ 4 = 0 := by ring
    rw [h, hpow, zero_div]
  · have h := symmUnitInterval_integral_pow 4
    have hpow : Real.sqrt 3 ^ 5 - (-Real.sqrt 3) ^ 5 = 18 * Real.sqrt 3 := by
      have h1 : Real.sqrt 3 ^ 5 = (Real.sqrt 3 ^ 2) ^ 2 * Real.sqrt 3 := by ring
      have h2 : (-Real.sqrt 3) ^ 5 = -((Real.sqrt 3 ^ 2) ^ 2 * Real.sqrt 3) := by ring
      rw [h1, h2, hs3]; ring
    rw [h, hpow]
    field_simp [hs3_ne]
    norm_num

theorem symmUnitInterval_integrable_pow (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k) symmUnitInterval := by
  unfold symmUnitInterval
  refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
  exact (continuous_pow k).continuousOn.integrableOn_Icc

/-- Continuous isotropic zero-mean product measure `Unif([-√3, √3]^d)` on `ℝ^d`. -/
def symmIsotropicCube (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi (fun _ : Fin d => symmUnitInterval)

theorem isProbabilityMeasure_symmIsotropicCube (d : ℕ) :
    IsProbabilityMeasure (symmIsotropicCube d) := by
  have : IsProbabilityMeasure symmUnitInterval := isProbabilityMeasure_symmUnitInterval
  unfold symmIsotropicCube
  infer_instance

theorem symmIsotropicCube_coord_moments {d : ℕ} (j k : Fin d) :
    (∫ x, x j ∂symmIsotropicCube d = 0) ∧
    (∫ x, x j * x k ∂symmIsotropicCube d = if j = k then 1 else 0) := by
  have : IsProbabilityMeasure symmUnitInterval := isProbabilityMeasure_symmUnitInterval
  have hm := symmUnitInterval_moments
  constructor
  · have hint1 : Integrable (fun t : ℝ => t) symmUnitInterval := by
      simpa using symmUnitInterval_integrable_pow 1
    exact (integral_eval_pi symmUnitInterval j hint1).trans hm.1
  · by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte]
      have heq : (fun x : Fin d → ℝ => x j * x j) = fun x => x j ^ 2 :=
        funext fun x => (sq (x j)).symm
      rw [heq]
      exact (integral_eval_pi symmUnitInterval j (symmUnitInterval_integrable_pow 2)).trans hm.2.1
    · simp only [hjk, ↓reduceIte]
      exact iid_cross_term_integral_zero symmUnitInterval hm.1 hjk

theorem symmIsotropicCube_isIsotropicPop (d : ℕ) : IsIsotropicPop (symmIsotropicCube d) := by
  have : IsProbabilityMeasure symmUnitInterval := isProbabilityMeasure_symmUnitInterval
  refine ⟨fun j => ?_, fun u v => ?_⟩
  · have hmp : MeasurePreserving (fun x : Fin d → ℝ => x j) (symmIsotropicCube d) symmUnitInterval :=
      measurePreserving_eval (fun _ : Fin d => symmUnitInterval) j
    exact hmp.integrable_comp_of_integrable (symmUnitInterval_integrable_pow 2)
  · have hint1_u : Integrable (fun t : ℝ => t) symmUnitInterval := by
      simpa using symmUnitInterval_integrable_pow 1
    have hprod_int : ∀ j k : Fin d,
        Integrable (fun x : Fin d → ℝ => (u j * v k) * (x j * x k)) (symmIsotropicCube d) := by
      intro j k
      refine Integrable.const_mul ?_ (u j * v k)
      by_cases hjk : j = k
      · subst hjk
        have hmp : MeasurePreserving (fun x : Fin d → ℝ => x j) (symmIsotropicCube d) symmUnitInterval :=
          measurePreserving_eval (fun _ : Fin d => symmUnitInterval) j
        exact (hmp.integrable_comp_of_integrable (symmUnitInterval_integrable_pow 2)).congr
          (Filter.Eventually.of_forall fun x => by simp [sq])
      · cases d with
        | zero => exact Fin.elim0 j
        | succ m =>
          let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j
          have hmp : MeasurePreserving e (symmIsotropicCube (m + 1))
              (symmUnitInterval.prod (Measure.pi fun _ : Fin m => symmUnitInterval)) :=
            measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => symmUnitInterval) j
          obtain ⟨k', hk'⟩ := Fin.exists_succAbove_eq (Ne.symm hjk)
          have h1 : Integrable (fun rest : Fin m → ℝ => rest k')
              (Measure.pi fun _ : Fin m => symmUnitInterval) :=
            (measurePreserving_eval (fun _ : Fin m => symmUnitInterval) k').integrable_comp_of_integrable hint1_u
          have hcomp := hmp.integrable_comp_of_integrable (hint1_u.mul_prod h1)
          refine hcomp.congr (Filter.Eventually.of_forall fun x => ?_)
          change x j * x (j.succAbove k') = x j * x k
          rw [hk']
    have hexp : ∀ x : Fin d → ℝ,
        vecDot u x * vecDot v x = ∑ j : Fin d, ∑ k : Fin d, (u j * v k) * (x j * x k) := by
      intro x
      unfold vecDot
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hexp]
    rw [integral_finsetSum Finset.univ fun j _ =>
      integrable_finsetSum Finset.univ fun k _ => hprod_int j k]
    unfold vecDot
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum Finset.univ fun k _ => hprod_int j k]
    have hterm : ∀ k : Fin d,
        ∫ x, (u j * v k) * (x j * x k) ∂symmIsotropicCube d =
          if k = j then u j * v j else 0 := by
      intro k
      rw [integral_const_mul, (symmIsotropicCube_coord_moments j k).2]
      by_cases hkj : k = j
      · subst hkj; simp
      · have hjk : j ≠ k := Ne.symm hkj
        simp [hkj, hjk]
    simp_rw [hterm]
    simp

/-- Labeled continuous single-index data law on `(Fin 8 → ℝ) × ℝ` with `x ~ Unif([-√3, √3]^8)`
and `y = ⟨e₀, x⟩ = x 0`. -/
def witnessDataLaw8 : Measure ((Fin 8 → ℝ) × ℝ) :=
  (symmIsotropicCube 8).map (fun x : Fin 8 → ℝ => (x, vecDot (stdBasisVec 0) x))

theorem isProbabilityMeasure_witnessDataLaw8 : IsProbabilityMeasure witnessDataLaw8 := by
  have : IsProbabilityMeasure (symmIsotropicCube 8) := isProbabilityMeasure_symmIsotropicCube 8
  have hmeas : Measurable (fun x : Fin 8 → ℝ => (x, vecDot (stdBasisVec 0) x)) :=
    measurable_id.prodMk (Finset.measurable_sum Finset.univ fun j _ =>
      measurable_const.mul (measurable_pi_apply j))
  exact (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance

/-- **Concrete Non-Vacuous Continuous Witness on `ℝ^8` (`d = 8, m = 16, n = 3200, ε = 1/10, δ = 1/10`):**
Simultaneously certifies on continuous `ℝ^8` (ZERO `[Fintype]`):
1. One batch μP step (`featureLearningRate 16 = 16`) from `w*`-blind zero init (`arctanActivation`)
   achieves `cosSim(ŵ₁, e₀) ≥ 9/10` and `‖normalizeVec ŵ₁ - e₀‖² ≤ 1/5` with failure prob `≤ 1/10`,
2. Any fixed rank-4 subspace (`r = 4 < 8`) has worst-case excess risk `≥ 1/2 > 1/5` on `symmIsotropicCube 8`,
3. Strict ridge MSE improvement under `FeatureLearningAdvantage.ridgeExpectedMSE` (`K₀ = 1/16 < K₁ = 1`),
4. `Plateau.gd_plateau_end_to_end` rank-1 plateau dimension `4 * (8 + 4 - 1) + 4 = 48 ≤ 80 = RRR.rlct8 8 4 4 1`! -/
theorem continuous_r8_feature_learning_witness :
    (StatLean.StatisticalLearning.sampleLaw witnessDataLaw8 3200
        {S | ¬ ((1 - (1 / 10 : ℝ)) ≤ cosSim
            ((afterBatchFirstLayerStep
              (blindZeroInitNet 8 16 arctanActivation (fun _ => (1 : ℝ) / 16)) S
              (FeatureStep.featureLearningRate 16)).W₁ 0) (stdBasisVec 0) ∧
          vecNormSq (fun j =>
            normalizeVec ((afterBatchFirstLayerStep
              (blindZeroInitNet 8 16 arctanActivation (fun _ => (1 : ℝ) / 16)) S
              (FeatureStep.featureLearningRate 16)).W₁ 0) j - stdBasisVec 0 j) ≤ 2 * (1 / 10 : ℝ))} ≤
      ENNReal.ofReal (1 / 10)) ∧
    (∀ (P_U : Matrix (Fin 8) (Fin 8) ℝ), IsOrthoProjector P_U → Matrix.trace P_U ≤ 4 →
      ∃ wStar : Fin 8 → ℝ, vecNormSq wStar = 1 ∧
        ∀ v : Fin 8 → ℝ, P_U.mulVec v = v →
          (1 / 2 : ℝ) ≤ ∫ x, (vecDot v x - vecDot wStar x) ^ 2 ∂symmIsotropicCube 8) ∧
    (FeatureLearningAdvantage.ridgeExpectedMSE 1 1 1 (1 / 2) <
      FeatureLearningAdvantage.ridgeExpectedMSE (1 / 16) 1 1 (1 / 2)) ∧
    (4 * (1 : ℤ) * ((8 : ℤ) + (4 : ℤ) - 1) + 4 ≤ RRR.rlct8 8 4 4 1) := by
  have : IsProbabilityMeasure symmUnitInterval := isProbabilityMeasure_symmUnitInterval
  have : IsProbabilityMeasure (symmIsotropicCube 8) := isProbabilityMeasure_symmIsotropicCube 8
  have : IsProbabilityMeasure witnessDataLaw8 := isProbabilityMeasure_witnessDataLaw8
  have hint1_u : Integrable (fun t : ℝ => t) symmUnitInterval := by
    simpa using symmUnitInterval_integrable_pow 1
  have hmap_meas : Measurable (fun x : Fin 8 → ℝ => (x, vecDot (stdBasisVec 0) x)) :=
    measurable_id.prodMk (Finset.measurable_sum Finset.univ fun j _ =>
      measurable_const.mul (measurable_pi_apply j))
  have hdot0 : ∀ x : Fin 8 → ℝ, vecDot (stdBasisVec 0) x = x 0 := by
    intro x; unfold vecDot stdBasisVec; simp
  have hm := symmUnitInterval_moments
  have hmeas_x : ∀ j : Fin 8, Measurable (fun z : (Fin 8 → ℝ) × ℝ => z.2 * z.1 j) := fun j =>
    measurable_snd.mul ((measurable_pi_apply j).comp measurable_fst)
  have hint_prod_j : ∀ j : Fin 8, Integrable (fun x : Fin 8 → ℝ => x 0 * x j) (symmIsotropicCube 8) := by
    intro j
    by_cases hj : j = 0
    · subst hj
      have hmp : MeasurePreserving (fun x : Fin 8 → ℝ => x 0) (symmIsotropicCube 8) symmUnitInterval :=
        measurePreserving_eval (fun _ : Fin 8 => symmUnitInterval) 0
      exact (hmp.integrable_comp_of_integrable (symmUnitInterval_integrable_pow 2)).congr
        (Filter.Eventually.of_forall fun x => by simp [sq])
    · let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 8 => ℝ) 0
      have hmp : MeasurePreserving e (symmIsotropicCube 8)
          (symmUnitInterval.prod (Measure.pi fun _ : Fin 7 => symmUnitInterval)) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin 8 => symmUnitInterval) 0
      obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hj
      have h1 : Integrable (fun rest : Fin 7 → ℝ => rest j')
          (Measure.pi fun _ : Fin 7 => symmUnitInterval) :=
        (measurePreserving_eval (fun _ : Fin 7 => symmUnitInterval) j').integrable_comp_of_integrable hint1_u
      have hcomp := hmp.integrable_comp_of_integrable (hint1_u.mul_prod h1)
      refine hcomp.congr (Filter.Eventually.of_forall fun x => ?_)
      change x 0 * x ((0 : Fin 8).succAbove j') = x 0 * x j
      rw [hj']
  have hint : ∀ j : Fin 8, Integrable (fun z : (Fin 8 → ℝ) × ℝ => z.2 * z.1 j) witnessDataLaw8 := by
    intro j
    unfold witnessDataLaw8
    rw [integrable_map_measure (hmeas_x j).aestronglyMeasurable hmap_meas.aemeasurable]
    refine (hint_prod_j j).congr (Filter.Eventually.of_forall fun x => ?_)
    simp [Function.comp_apply, hdot0]
  have hint_sq_j : ∀ j : Fin 8,
      Integrable (fun x : Fin 8 → ℝ => (x 0 * x j - stdBasisVec 0 j) ^ 2) (symmIsotropicCube 8) := by
    intro j
    by_cases hj : j = 0
    · subst hj
      have hmp : MeasurePreserving (fun x : Fin 8 → ℝ => x 0) (symmIsotropicCube 8) symmUnitInterval :=
        measurePreserving_eval (fun _ : Fin 8 => symmUnitInterval) 0
      have h1 : Integrable (fun t : ℝ => (t ^ 2 - 1) ^ 2) symmUnitInterval := by
        have hexp : (fun t : ℝ => (t ^ 2 - 1) ^ 2) = fun t => t ^ 4 - 2 * t ^ 2 + 1 := by
          funext t; ring
        rw [hexp]
        exact ((symmUnitInterval_integrable_pow 4).sub
          ((symmUnitInterval_integrable_pow 2).const_mul 2)).add (integrable_const 1)
      exact (hmp.integrable_comp_of_integrable h1).congr
        (Filter.Eventually.of_forall fun x => by simp [stdBasisVec, sq])
    · let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 8 => ℝ) 0
      have hmp : MeasurePreserving e (symmIsotropicCube 8)
          (symmUnitInterval.prod (Measure.pi fun _ : Fin 7 => symmUnitInterval)) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin 8 => symmUnitInterval) 0
      obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hj
      have h1 : Integrable (fun rest : Fin 7 → ℝ => rest j' ^ 2)
          (Measure.pi fun _ : Fin 7 => symmUnitInterval) :=
        (measurePreserving_eval (fun _ : Fin 7 => symmUnitInterval) j').integrable_comp_of_integrable
          (symmUnitInterval_integrable_pow 2)
      have hcomp := hmp.integrable_comp_of_integrable ((symmUnitInterval_integrable_pow 2).mul_prod h1)
      refine hcomp.congr (Filter.Eventually.of_forall fun x => ?_)
      change x 0 ^ 2 * x ((0 : Fin 8).succAbove j') ^ 2 = (x 0 * x j - stdBasisVec 0 j) ^ 2
      rw [hj']
      simp [stdBasisVec, hj, mul_pow]
  have hmeas_sq : ∀ j : Fin 8,
      Measurable (fun z : (Fin 8 → ℝ) × ℝ => (z.2 * z.1 j - 1 * stdBasisVec 0 j) ^ 2) := fun j =>
    ((hmeas_x j).sub measurable_const).pow_const 2
  have hint2 : ∀ j : Fin 8,
      Integrable (fun z : (Fin 8 → ℝ) × ℝ => (z.2 * z.1 j - 1 * stdBasisVec 0 j) ^ 2) witnessDataLaw8 := by
    intro j
    unfold witnessDataLaw8
    rw [integrable_map_measure (hmeas_sq j).aestronglyMeasurable hmap_meas.aemeasurable]
    refine (hint_sq_j j).congr (Filter.Eventually.of_forall fun x => ?_)
    simp [Function.comp_apply, hdot0, one_mul]
  have hmean : ∀ j : Fin 8, ∫ z, z.2 * z.1 j ∂witnessDataLaw8 = 1 * stdBasisVec 0 j := by
    intro j
    unfold witnessDataLaw8
    rw [integral_map hmap_meas.aemeasurable (hmeas_x j).aestronglyMeasurable]
    simp_rw [hdot0, one_mul]
    rw [(symmIsotropicCube_coord_moments (d := 8) 0 j).2]
    unfold stdBasisVec
    by_cases hj : j = 0
    · subst hj; simp
    · simp [hj, Ne.symm hj]
  have hvar : ∀ j : Fin 8,
      ∫ z, (z.2 * z.1 j - 1 * stdBasisVec 0 j) ^ 2 ∂witnessDataLaw8 ≤ (1 : ℝ) ^ 2 := by
    intro j
    unfold witnessDataLaw8
    rw [integral_map hmap_meas.aemeasurable (hmeas_sq j).aestronglyMeasurable]
    simp_rw [hdot0, one_mul]
    by_cases hj : j = 0
    · subst hj
      have h1_int : Integrable (fun t : ℝ => (t ^ 2 - 1) ^ 2) symmUnitInterval := by
        have hexp : (fun t : ℝ => (t ^ 2 - 1) ^ 2) = fun t => t ^ 4 - 2 * t ^ 2 + 1 := by
          funext t; ring
        rw [hexp]
        exact ((symmUnitInterval_integrable_pow 4).sub
          ((symmUnitInterval_integrable_pow 2).const_mul 2)).add (integrable_const 1)
      have heq : (fun x : Fin 8 → ℝ => (x 0 * x 0 - stdBasisVec (d := 8) 0 0) ^ 2) =
          fun x => (x 0 ^ 2 - 1) ^ 2 := by
        funext x; simp [sq, stdBasisVec]
      rw [heq]
      unfold symmIsotropicCube
      rw [integral_eval_pi symmUnitInterval (0 : Fin 8) h1_int]
      have hexp : (fun t : ℝ => (t ^ 2 - 1) ^ 2) = fun t => t ^ 4 - 2 * t ^ 2 + 1 := by
        funext t; ring
      have hsub_int : Integrable (fun t : ℝ => t ^ 4 - 2 * t ^ 2) symmUnitInterval :=
        (symmUnitInterval_integrable_pow 4).sub ((symmUnitInterval_integrable_pow 2).const_mul 2)
      rw [hexp, integral_add hsub_int (integrable_const (1 : ℝ)),
        integral_sub (symmUnitInterval_integrable_pow 4) ((symmUnitInterval_integrable_pow 2).const_mul 2),
        integral_const_mul, integral_const, smul_eq_mul, Measure.real, measure_univ,
        ENNReal.toReal_one, one_mul, hm.2.2.2, hm.2.1]
      norm_num
    · let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 8 => ℝ) 0
      have hmp : MeasurePreserving e (symmIsotropicCube 8)
          (symmUnitInterval.prod (Measure.pi fun _ : Fin 7 => symmUnitInterval)) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin 8 => symmUnitInterval) 0
      have hmp_symm := hmp.symm e
      obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hj
      have hcomp := hmp_symm.integral_comp' (g := fun x : Fin 8 → ℝ => (x 0 * x j - stdBasisVec 0 j) ^ 2)
      rw [← hcomp]
      have hfun : ∀ q : ℝ × (Fin 7 → ℝ),
          (e.symm q 0 * e.symm q j - stdBasisVec 0 j) ^ 2 = q.1 ^ 2 * (q.2 j') ^ 2 := by
        intro q
        have h0 : e.symm q 0 = q.1 := by
          simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
        have hjq : e.symm q j = q.2 j' := by
          rw [← hj']
          simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
        rw [h0, hjq]
        simp [stdBasisVec, hj, mul_pow]
      have hrew : (fun q : ℝ × (Fin 7 → ℝ) => (e.symm q 0 * e.symm q j - stdBasisVec 0 j) ^ 2) =
          fun q => q.1 ^ 2 * (q.2 j') ^ 2 := funext hfun
      rw [hrew, integral_prod_mul (fun t : ℝ => t ^ 2) (fun rest : Fin 7 → ℝ => rest j' ^ 2), hm.2.1,
        integral_eval_pi symmUnitInterval j' (symmUnitInterval_integrable_pow 2), hm.2.1]
      norm_num
  have halign := mup_one_step_continuous_alignment_prob (d := 8) (m := 16) (n := 3200)
    (by omega) (by omega) witnessDataLaw8 arctanActivation arctanActivation_zero
    (α := 1) one_pos arctanActivation_deriv_zero (fun _ => 1) 0 one_pos
    (stdBasisVec 0) (vecNormSq_stdBasisVec 0) (c₁ := 1) (σ_g := 1) (ε := 1 / 10) (δ := 1 / 10)
    one_pos (by norm_num) (by norm_num) (by norm_num) hmeas_x hint hint2 hmean hvar (by norm_num)
  refine ⟨halign, ?_, ?_, ?_⟩
  · intro P_U hP htr
    obtain ⟨_, wStar, hwStar, hlb⟩ :=
      fixed_rank_subspace_worst_case_lower_bound (d := 8) (r := 4) (by omega) P_U hP htr
    refine ⟨wStar, hwStar, fun v hv => ?_⟩
    have h := hlb (symmIsotropicCube 8) (symmIsotropicCube_isIsotropicPop 8) v hv
    linarith [show (1 : ℝ) - (4 : ℕ) / (8 : ℕ) = 1 / 2 by norm_num]
  · exact FeatureLearningAdvantage.ridge_mse_strict_improvement_of_kernel_growth
      (K₀ := 1 / 16) (K₁ := 1) (lam := 1) (Δy := 1) (σ := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact (rankOne_single_index_plateau_end_to_end (M := 8) (N := 4) (H := 4)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (s := 1) one_pos (WithLp.toLp 2 (stdBasisVec 0)) (WithLp.toLp 2 (stdBasisVec 0))
      (vecNormSq_stdBasisVec 0) (vecNormSq_stdBasisVec 0)).2

end ConcreteContinuousWitness

end OpenTheory.Generative.ContinuousFeatureLearning
