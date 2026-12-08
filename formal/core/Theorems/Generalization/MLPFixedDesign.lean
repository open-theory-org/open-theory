import Foundations.Optimization.FiniteRidge
import Theorems.Generalization.RidgeRisk
import Objects.Architecture.Components
import Objects.Architecture.EuclideanPack
import Objects.Derived
import Assumptions.World.Sampling
import Problems.Taxonomy
import Problems.Guarantees
import Problems.Dominance
import Mathlib.Analysis.Calculus.MeanValue

/-! # Multi-Observation Initial-Jacobian Ridge for Two-Layer MLPs (`Theorems/Generalization/MLPFixedDesign.lean`)

Layer 5 (`Theorems.Generalization.MLPFixedDesign`) grounds the smooth two-layer scalar MLP
initial-Jacobian ridge correspondence directly onto `Objects.Architecture.Zoo.deepMlp`,
`Assumptions.World.Sampling.IsotropicNoise`, `Theorems.Generalization.RidgeRisk`, and
`Problems.{TheoremFamily, DominatesVia}`:
* `SmoothTwoLayerMLP d m` with exact embedding `zeroBiasPack` into
  `Objects.Architecture.Zoo.deepMlp k d [m] 1` (`deepMlp_eval_eq_forward`);
* Flattened initial-Jacobian design `design net X : Parameters (m * d) →L[ℝ] Parameters n`
  matching the exact initial first-order Taylor expansion (`predict_flatten`);
* Folded `n = 1` centered ridge endpoint (`endpoint`, `ridgeWeights`,
  `endpoint_is_ridge_prediction`, formerly in `MLPEndpoint.lean`);
* Multi-observation GD convergence (`gd_to_ridge`) and expected in-sample MSE
  (`ridge_expected_mse`);
* First-class `Problems.TheoremFamily` record (`mlpFixedDesignMSEFamily`) and kernel-checked
  cross-type pullback dominance `RidgeRisk.fixedDesignMSEFamily ⪰ mlpFixedDesignMSEFamily`
  via `Problems.DominatesVia`.
-/

noncomputable section

open MeasureTheory Spec TorchLean
open OpenTheory.Objects.Architecture OpenTheory.Objects.Derived
open OpenTheory.Assumptions.World.Sampling OpenTheory.Problems
open OpenTheory.Theorems.Generalization.RidgeRisk
open scoped BigOperators RealInnerProductSpace

namespace OpenTheory.Theorems.Generalization.MLPFixedDesign

variable {d m n : ℕ}

/-! ## 1. Smooth Two-Layer Scalar MLP & Embedding into `Objects.Architecture.Zoo.deepMlp` -/

/-- Smooth biasless two-layer scalar MLP with hidden width `m` and input dimension `d`. -/
structure SmoothTwoLayerMLP (d m : ℕ) where
  W₁ : Matrix (Fin m) (Fin d) ℝ
  W₂ : Matrix (Fin 1) (Fin m) ℝ
  σ : ℝ → ℝ
  differentiable : Differentiable ℝ σ

/-- Preactivation of hidden unit `i` on input `x`. -/
def preactivation (net : SmoothTwoLayerMLP d m) (x : Fin d → ℝ) (i : Fin m) : ℝ :=
  ∑ j : Fin d, net.W₁ i j * x j

/-- Forward evaluation `x ↦ ∑ i, W₂ 0 i * σ (∑ j, W₁ i j * x j)`. -/
def SmoothTwoLayerMLP.forward (net : SmoothTwoLayerMLP d m) (x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin m, net.W₂ 0 i * net.σ (preactivation net x i)

/-- Squared Euclidean input energy `∑ j, (x j)²`. -/
def inputEnergy (x : Fin d → ℝ) : ℝ :=
  ∑ j : Fin d, (x j) ^ 2

theorem inputEnergy_nonneg (x : Fin d → ℝ) : 0 ≤ inputEnergy x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Zero-bias `TensorPack` embedding of `SmoothTwoLayerMLP d m` into the canonical architecture
grammar term `Objects.Architecture.Zoo.deepMlp k d [m] 1`. -/
def SmoothTwoLayerMLP.zeroBiasPack (net : SmoothTwoLayerMLP d m) :
    TensorPack ℝ (Zoo.deepMlpParams d [m] 1) :=
  .cons (Torch.matrix net.W₁) (.cons 0 (.cons (Torch.matrix net.W₂) (.cons 0 .nil)))

/-- Exact agreement between `Objects.Architecture.Zoo.deepMlp k d [m] 1` at `net.zeroBiasPack` and
`net.forward`, for every TorchLean activation `k` realizing `net.σ` coordinatewise. -/
theorem deepMlp_eval_eq_forward (k : Activation.Kind) (net : SmoothTwoLayerMLP d m)
    (hact : ∀ (v : Tensor ℝ [m]) (i : Fin m),
      Tensor.getScalar (k.applySpec v) i = net.σ (Tensor.getScalar v i))
    (x : Fin d → ℝ) :
    Tensor.getScalar ((Zoo.deepMlp k d [m] 1).apply net.zeroBiasPack (Torch.vector x)) 0 =
      net.forward x := by
  let l₁ : LinearSpec ℝ d m := { weights := Torch.matrix net.W₁, bias := 0 }
  let l₂ : LinearSpec ℝ m 1 := { weights := Torch.matrix net.W₂, bias := 0 }
  have h1 : ∀ i : Fin m, Tensor.getScalar (linearSpec l₁ (Torch.vector x)) i = preactivation net x i := by
    intro i
    rw [Torch.affine_coordinate]
    simp only [l₁, Torch.get2_matrix, Torch.getScalar_vector]
    have hb : Tensor.getScalar (0 : Tensor ℝ [m]) i = 0 := by
      simp [Tensor.getScalar_eq_apply]
    rw [hb, add_zero]
    rfl
  change Tensor.getScalar (linearSpec l₂ (k.applySpec (linearSpec l₁ (Torch.vector x)))) 0 =
    net.forward x
  rw [Torch.affine_coordinate]
  simp only [l₂, Torch.get2_matrix, hact, h1]
  have hb2 : Tensor.getScalar (0 : Tensor ℝ [1]) 0 = 0 := by
    simp [Tensor.getScalar_eq_apply]
  rw [hb2, add_zero]
  rfl

/-- Displaced first-layer network `W₁ ↦ W₁ + U` with frozen readout `W₂`. -/
def atDisplacement (net : SmoothTwoLayerMLP d m) (U : Matrix (Fin m) (Fin d) ℝ) :
    SmoothTwoLayerMLP d m :=
  { net with W₁ := net.W₁ + U }

/-- Hidden preactivation shift induced by first-layer displacement `U`. -/
def preShift (U : Matrix (Fin m) (Fin d) ℝ) (x : Fin d → ℝ) (i : Fin m) : ℝ :=
  ∑ j : Fin d, U i j * x j

theorem preactivation_displacement (net : SmoothTwoLayerMLP d m)
    (U : Matrix (Fin m) (Fin d) ℝ) (x : Fin d → ℝ) (i : Fin m) :
    preactivation (atDisplacement net U) x i = preactivation net x i + preShift U x i := by
  simp [preactivation, atDisplacement, preShift, add_mul, Finset.sum_add_distrib]

/-- First-order Taylor expansion of `net.forward` with respect to first-layer displacement `U`. -/
def linearizedForward (net : SmoothTwoLayerMLP d m) (U : Matrix (Fin m) (Fin d) ℝ)
    (x : Fin d → ℝ) : ℝ :=
  net.forward x + ∑ i, net.W₂ 0 i * deriv net.σ (preactivation net x i) * preShift U x i

/-- Scalar quadratic remainder inequality via the Mean Value Theorem for any differentiable
function with `M`-Lipschitz derivative. -/
theorem abs_quadratic_remainder (σ : ℝ → ℝ) (hdiff : Differentiable ℝ σ)
    {M : ℝ} (hM : 0 ≤ M) (hLip : ∀ a b, |deriv σ a - deriv σ b| ≤ M * |a - b|)
    (a b : ℝ) :
    |σ a - σ b - deriv σ b * (a - b)| ≤ M * |a - b| ^ 2 := by
  let g : ℝ → ℝ := fun u => σ u - deriv σ b * u
  have hg_diff : Differentiable ℝ g :=
    hdiff.sub ((differentiable_id).const_mul (deriv σ b))
  have hg_deriv : ∀ u, deriv g u = deriv σ u - deriv σ b := by
    intro u
    have h1 : HasDerivAt g (deriv σ u - deriv σ b * 1) u :=
      (hdiff u).hasDerivAt.sub ((hasDerivAt_id u).const_mul (deriv σ b))
    simpa [mul_one] using h1.deriv
  rcases eq_or_ne a b with rfl | hne
  · simp
  · have hmv : ∃ c ∈ Set.Ioo (min a b) (max a b),
        deriv g c = (g (max a b) - g (min a b)) / (max a b - min a b) :=
      exists_deriv_eq_slope g (min_lt_max.mpr hne)
        hg_diff.continuous.continuousOn
        (fun x _ => (hg_diff x).differentiableWithinAt)
    obtain ⟨c, hc, hslope⟩ := hmv
    have hdiff_eq : |g a - g b| = |deriv g c| * |a - b| := by
      have hpos : 0 < max a b - min a b := sub_pos.mpr (min_lt_max.mpr hne)
      have hga : |g a - g b| = |g (max a b) - g (min a b)| := by
        rcases le_total a b with hab | hba
        · rw [max_eq_right hab, min_eq_left hab, abs_sub_comm]
        · rw [max_eq_left hba, min_eq_right hba]
      have habs : |a - b| = max a b - min a b := by
        rcases le_total a b with hab | hba
        · rw [max_eq_right hab, min_eq_left hab, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
        · rw [max_eq_left hba, min_eq_right hba, abs_of_nonneg (sub_nonneg.mpr hba)]
      rw [hga, habs, hslope, abs_div, abs_of_pos hpos, div_mul_cancel₀ _ (ne_of_gt hpos)]
    have hc_dist : |c - b| ≤ |a - b| := by
      rcases le_total a b with hab | hba
      · rw [min_eq_left hab, max_eq_right hab] at hc
        rw [abs_of_neg (sub_neg.mpr hc.2), abs_of_nonpos (sub_nonpos.mpr hab)]
        linarith [hc.1]
      · rw [min_eq_right hba, max_eq_left hba] at hc
        rw [abs_of_pos (sub_pos.mpr hc.1), abs_of_nonneg (sub_nonneg.mpr hba)]
        linarith [hc.2]
    have hge : σ a - σ b - deriv σ b * (a - b) = g a - g b := by
      dsimp [g]
      ring
    rw [hge, hdiff_eq, hg_deriv c]
    calc
      |deriv σ c - deriv σ b| * |a - b|
          ≤ (M * |c - b|) * |a - b| := mul_le_mul_of_nonneg_right (hLip c b) (abs_nonneg _)
      _ ≤ (M * |a - b|) * |a - b| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_dist hM) (abs_nonneg _)
      _ = M * |a - b| ^ 2 := by ring

/-! ## 2. Flattened Initial-Jacobian Design & Multi-Observation Ridge Equivalence -/

/-- Flatten an `m × d` first-layer weight matrix into `Parameters (m * d)`. -/
def flatten (U : Matrix (Fin m) (Fin d) ℝ) : Parameters (m * d) :=
  WithLp.toLp 2 fun k => U (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

/-- Initial first-layer Jacobian feature vector at input `x`. -/
def features (net : SmoothTwoLayerMLP d m) (x : Fin d → ℝ) : Parameters (m * d) :=
  flatten fun i j => net.W₂ 0 i * deriv net.σ (preactivation net x i) * x j

/-- Multi-observation initial-Jacobian design operator `J₀ : Parameters (m * d) →L[ℝ] Parameters n`. -/
def design (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ) :
    Parameters (m * d) →L[ℝ] Parameters n :=
  Dataset.observation (fun i => (features net (X i), (0 : ℝ)))

/-- Initial output vector `F₀ = (net.forward (X r))_{r < n}`. -/
def initialOutput (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ) : Parameters n :=
  WithLp.toLp 2 fun i => net.forward (X i)

/-- Affine initial-Jacobian Taylor prediction `u ↦ F₀ + J₀ u`. -/
def predict (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ) (u : Parameters (m * d)) :
    Parameters n :=
  initialOutput net X + design net X u

/-- Exact coordinatewise correspondence between `predict net X (flatten U)` and the matrix Taylor
expansion `linearizedForward net U (X r)`. -/
theorem predict_flatten (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (U : Matrix (Fin m) (Fin d) ℝ) (r : Fin n) :
    predict net X (flatten U) r = linearizedForward net U (X r) := by
  change net.forward (X r) + ⟪features net (X r), flatten U⟫ = _
  unfold linearizedForward
  congr 1
  rw [PiLp.inner_apply]
  simp only [Real.inner_apply]
  change (∑ k : Fin (m * d),
    (net.W₂ 0 (finProdFinEquiv.symm k).1 *
      deriv net.σ (preactivation net (X r) (finProdFinEquiv.symm k).1) *
      X r (finProdFinEquiv.symm k).2) *
      U (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) = _
  rw [(finProdFinEquiv.symm : Fin (m * d) ≃ Fin m × Fin d).sum_comp
    (fun p => (net.W₂ 0 p.1 * deriv net.σ (preactivation net (X r) p.1) *
      X r p.2) * U p.1 p.2)]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  unfold preShift
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Centered initial-Jacobian ridge prediction on `n` observations. -/
def ridgePrediction (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (y : Parameters n) (lam : ℝ) (hn : 0 < n) (hlam : 0 < lam) : Parameters n :=
  predict net X (ridgeSolution (design net X) (y - initialOutput net X)
    (n : ℝ)⁻¹ lam (inv_pos.mpr (Nat.cast_pos.mpr hn)) hlam)

/-- Exact gradient-descent convergence to the centered multi-observation initial-Jacobian ridge
solution. -/
theorem gd_to_ridge (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (y : Parameters n) (lam : ℝ) (hn : 0 < n) (hlam : 0 < lam)
    (η : ℝ) (hη : 0 < η)
    (hstep : η * (Ridge.smoothness (design net X) (n : ℝ)⁻¹ lam : ℝ) ^ 2 < 2 * lam)
    (u : Parameters (m * d)) (T : ℕ) :
    ‖(Optim.GD.step η (gradient (Ridge.objective (design net X)
      (y - initialOutput net X) (n : ℝ)⁻¹ lam)))^[T] u -
      ridgeSolution (design net X) (y - initialOutput net X)
        (n : ℝ)⁻¹ lam (inv_pos.mpr (Nat.cast_pos.mpr hn)) hlam‖ ^ 2 ≤
      (Optim.GD.q η lam (Ridge.smoothness (design net X) (n : ℝ)⁻¹ lam)) ^ T *
        ‖u - ridgeSolution (design net X) (y - initialOutput net X)
          (n : ℝ)⁻¹ lam (inv_pos.mpr (Nat.cast_pos.mpr hn)) hlam‖ ^ 2 :=
  gd_approaches_ridgeSolution (design net X) (y - initialOutput net X)
    (n : ℝ)⁻¹ lam (inv_pos.mpr (Nat.cast_pos.mpr hn)) hlam η hη hstep u T

/-- Expected in-sample squared error of ridge-trained initial-Jacobian features under
`Assumptions.World.Sampling.IsotropicNoise`. -/
theorem ridge_expected_mse (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (uStar : Parameters (m * d)) (lam : ℝ) (hn : 0 < n) (hlam : 0 < lam)
    {μ : Measure (Parameters n)} {σ : ℝ} [IsProbabilityMeasure μ]
    (hnoise : IsotropicNoise μ σ) :
    (∫ z, ‖ridgePrediction net X (predict net X uStar + z) lam hn hlam -
      predict net X uStar‖ ^ 2 ∂μ) / n ≤
      (lam / 4) * ‖uStar‖ ^ 2 + σ ^ 2 * degreesOfFreedom (design net X)
        (n : ℝ)⁻¹ lam (inv_pos.mpr (Nat.cast_pos.mpr hn)) hlam / n := by
  simpa [ridgePrediction, predict, add_assoc] using
    fixed_design_mse (design net X) uStar lam hn hlam hnoise

/-! ## 3. Folded `n = 1` Centered Initial-Jacobian Ridge Endpoint (formerly `MLPEndpoint.lean`) -/

/-- Tangent parameter space `EuclideanSpace ℝ (Fin m × Fin d)` for the `n = 1` scalar ridge
endpoint. -/
abbrev TangentParameters (d m : ℕ) := EuclideanSpace ℝ (Fin m × Fin d)

/-- Scalar initial NTK value `K₀(x) = ∑ i, (W₂ 0 i)² (σ'(W₁ x)_i)² ‖x‖²` at one input `x`. -/
def scalarKernel (net : SmoothTwoLayerMLP d m) (x : Fin d → ℝ) : ℝ :=
  ∑ i, net.W₂ 0 i ^ 2 * deriv net.σ (preactivation net x i) ^ 2 * inputEnergy x

/-- Initial Jacobian vector at one input `x` in `TangentParameters d m`. -/
def scalarJacobian (net : SmoothTwoLayerMLP d m) (x : Fin d → ℝ) : TangentParameters d m :=
  WithLp.toLp 2 fun p => net.W₂ 0 p.1 * deriv net.σ (preactivation net x p.1) * x p.2

/-- Linearized one-example design functional `TangentParameters d m →L[ℝ] ℝ`. -/
def scalarDesign (net : SmoothTwoLayerMLP d m) (x : Fin d → ℝ) :
    TangentParameters d m →L[ℝ] ℝ :=
  innerSL ℝ (scalarJacobian net x)

theorem scalarJacobian_norm_sq (net : SmoothTwoLayerMLP d m) (x : Fin d → ℝ) :
    ‖scalarJacobian net x‖ ^ 2 = scalarKernel net x := by
  rw [EuclideanSpace.real_norm_sq_eq]
  change (∑ p : Fin m × Fin d,
    (net.W₂ 0 p.1 * deriv net.σ (preactivation net x p.1) * x p.2) ^ 2) = _
  rw [Fintype.sum_prod_type]
  unfold scalarKernel inputEnergy
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem scalarKernel_nonneg (net : SmoothTwoLayerMLP d m) (x : Fin d → ℝ) :
    0 ≤ scalarKernel net x := by
  rw [← scalarJacobian_norm_sq]
  positivity

/-- Closed-form `n = 1` centered initial-Jacobian ridge prediction endpoint. -/
def endpoint (net : SmoothTwoLayerMLP d m) (x : Fin d → ℝ) (y lam : ℝ) : ℝ :=
  net.forward x + (y - net.forward x) / (scalarKernel net x + lam) * scalarKernel net x

/-- Closed-form `n = 1` ridge parameter minimizer in `TangentParameters d m`. -/
def ridgeWeights (net : SmoothTwoLayerMLP d m) (x : Fin d → ℝ) (y lam : ℝ) :
    TangentParameters d m :=
  ((y - net.forward x) / (scalarKernel net x + lam)) • scalarJacobian net x

theorem scalarDesign_ridgeWeights (net : SmoothTwoLayerMLP d m) (x : Fin d → ℝ) (y lam : ℝ) :
    scalarDesign net x (ridgeWeights net x y lam) =
      (y - net.forward x) / (scalarKernel net x + lam) * scalarKernel net x := by
  simp [scalarDesign, ridgeWeights, scalarJacobian_norm_sq]

/-- `ridgeWeights` globally minimizes the centered `n = 1` ridge objective and achieves `endpoint`. -/
theorem endpoint_is_ridge_prediction (net : SmoothTwoLayerMLP d m) (x : Fin d → ℝ)
    (y lam : ℝ) (hlam : 0 < lam) :
    (∀ v, Ridge.objective (scalarDesign net x) (y - net.forward x) 1 lam
        (ridgeWeights net x y lam) ≤
      Ridge.objective (scalarDesign net x) (y - net.forward x) 1 lam v) ∧
    endpoint net x y lam = net.forward x + scalarDesign net x (ridgeWeights net x y lam) := by
  have hn : scalarKernel net x + lam ≠ 0 := ne_of_gt (by linarith [scalarKernel_nonneg net x])
  have hc : (y - net.forward x) / (scalarKernel net x + lam) * scalarKernel net x -
      (y - net.forward x) + lam * ((y - net.forward x) / (scalarKernel net x + lam)) = 0 := by
    field_simp
    ring
  have ha (r : ℝ) : (scalarDesign net x).adjoint r = r • scalarJacobian net x := by
    simp [scalarDesign, ContinuousLinearMap.adjoint_innerSL_apply]
  have hg : Ridge.grad (scalarDesign net x) (y - net.forward x) 1 lam
      (ridgeWeights net x y lam) = 0 := by
    rw [Ridge.grad, one_smul, ha, scalarDesign_ridgeWeights, ridgeWeights, smul_smul,
      ← add_smul, hc, zero_smul]
  refine ⟨Ridge.stationary_minimizes _ _ _ _ (by norm_num) hlam.le hg, ?_⟩
  rw [scalarDesign_ridgeWeights]
  rfl

/-! ## 4. First-Class `TheoremFamily` & Cross-Type Pullback Dominance (`DominatesVia`) -/

/-- Setup record for fixed-design initial-Jacobian ridge regression on a `SmoothTwoLayerMLP`. -/
structure MLPFixedDesignInstance (d m n : ℕ) where
  net : SmoothTwoLayerMLP d m
  X : Fin n → Fin d → ℝ
  uStar : Parameters (m * d)
  lam : ℝ
  μ : Measure (Parameters n)
  σ : ℝ

/-- Embedding of `MLPFixedDesignInstance d m n` into `FixedDesignRidgeInstance (m * d) n`. -/
def MLPFixedDesignInstance.toRidgeInstance (s : MLPFixedDesignInstance d m n) :
    FixedDesignRidgeInstance (m * d) n where
  A := design s.net s.X
  θStar := s.uStar
  lam := s.lam
  μ := s.μ
  σ := s.σ

/-- Admissible region for `MLPFixedDesignInstance`. -/
def mlpFixedDesignRegion (d m n : ℕ) : Set (MLPFixedDesignInstance d m n) :=
  {s | 0 < n ∧ 0 < s.lam ∧ IsProbabilityMeasure s.μ ∧ IsotropicNoise s.μ s.σ}

/-- First-class `TheoremFamily` packaging `ridge_expected_mse`. -/
def mlpFixedDesignMSEFamily (d m n : ℕ) : TheoremFamily (MLPFixedDesignInstance d m n) where
  region := mlpFixedDesignRegion d m n
  conclusion := fun s =>
    ∀ (hn : 0 < n) (hlam : 0 < s.lam),
      (∫ z, ‖ridgePrediction s.net s.X (predict s.net s.X s.uStar + z) s.lam hn hlam -
        predict s.net s.X s.uStar‖ ^ 2 ∂s.μ) / n ≤
        (s.lam / 4) * ‖s.uStar‖ ^ 2 +
          s.σ ^ 2 * degreesOfFreedom (design s.net s.X) (n : ℝ)⁻¹ s.lam
            (inv_pos.mpr (Nat.cast_pos.mpr hn)) hlam / n
  family := .generalization
  signature := {
    observable := .populationRisk
    operator := .valueBound
    quantifier := .expectation
    modality := .upper
  }
  proved := fun s hs hn hlam => by
    have : IsProbabilityMeasure s.μ := hs.2.2.1
    exact ridge_expected_mse s.net s.X s.uStar s.lam hn hlam hs.2.2.2

/-- **Kernel-checked cross-type pullback dominance**: general fixed-design ridge MSE
(`RidgeRisk.fixedDesignMSEFamily`) dominates the initial-Jacobian MLP ridge MSE
(`mlpFixedDesignMSEFamily`) via `MLPFixedDesignInstance.toRidgeInstance`. -/
theorem ridgeRisk_dominatesVia_mlpFixedDesign (d m n : ℕ) :
    DominatesVia (MLPFixedDesignInstance.toRidgeInstance (d := d) (m := m) (n := n))
      (fixedDesignMSEFamily (m * d) n).toClaimSpec
      (mlpFixedDesignMSEFamily d m n).toClaimSpec := by
  refine ⟨fun s hs => hs, fun s _ hmse hn hlam => ?_⟩
  simpa [MLPFixedDesignInstance.toRidgeInstance, ridgePrediction, predict, add_assoc] using
    hmse hn hlam

end OpenTheory.Theorems.Generalization.MLPFixedDesign
