import Foundations.LinearAlgebra.ProjectionAlignment
import Theorems.Representation.FeatureStep
import Theorems.Generalization.MLPFixedDesign
import Theorems.Generalization.MLPRisk
import Objects.Setup
import Objects.Architecture.Cut
import Objects.Architecture.Components
import Objects.Optimizer.Spec
import Assumptions.Learner.Optimizer
import Problems.Taxonomy
import Problems.Guarantees
import Problems.Dominance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Representation Learning & Feature-Learning Advantage

Layer 5 (`Theorems.Representation.FeatureLearningAdvantage`) establishes why maximal-update
feature learning (`ABCParam.mupAbsorbed`, `lr₁ = baseLr * m`) outperforms both frozen-kernel
(`ABCParam.ntk`) and uniform-LR (`ABCParam.mup`, `lr₁ = baseLr`) training dynamically,
geometrically, and statistically, grounded directly onto the Stage 2/3 spine:

1. **Dynamic Feature Alignment & `ArchCut.featureGram` Energy Growth**
   (`abc_mupAbsorbed_preactivation_shift_exact`, `abc_mupAbsorbed_vs_uniformLR_shift_ratio`,
   `abc_mupAbsorbed_preactivation_sq_strict_growth`, `preactCut_featureGram_strict_growth`,
   `scalarKernel_strict_growth_of_slope_growth`):
   grounded onto `Objects.Optimizer.ABCParam`, `Assumptions.Learner.Optimizer.HasABCParam`,
   `Objects.Architecture.ArchCut.featureGram` on `Zoo.deepMlp`, and `Objects.PairedSetup`;
2. **Strict Reduction of Regularization Bias & Expected Ridge Risk**
   (`ridgeWeights_objective_eq_minRidgeObj`, `endpoint_expected_mse_eq_ridgeExpectedMSE`,
   `mlp_kernel_growth_strict_bias_reduction`,
   `mlp_kernel_growth_strict_mse_improvement_of_weighted_snr`,
   `mlp_kernel_growth_strict_mse_improvement`,
   `endpoint_expected_mse_strict_improvement_of_weighted_snr`):
   grounded onto `Theorems.Generalization.MLPFixedDesign.{SmoothTwoLayerMLP, scalarKernel, endpoint,
   ridgeWeights}` and `Theorems.Generalization.MLPRisk.affine_noise_mse`;
3. **Frobenius Subspace Alignment Advantage**
   (`frobeniusSq_residual_eq_one_sub_alignment`,
   `residual_projection_strict_decrease_of_alignment_growth`,
   `residual_projection_gap_of_alignment_growth`):
   reusing `Foundations.LinearAlgebra.{frobeniusSq, IsOrthoProjector, alignment}`;
4. **First-Class `Problems.TheoremFamily` Exports & Kernel-Checked `Problems.Dominates`**:
   exports `ridgeWeightedSNRImprovementFamily` and `ridgeKernelGrowthImprovementFamily` with the
   kernel-checked dominance edge `ridgeWeightedSNR_dominates_kernelGrowth`
   (`weighted_snr ⪰ kernel_growth`), alongside `abcPairedFeatureShiftFamily` and
   `alignmentAdvantageFamily`.
-/

noncomputable section

open Spec TorchLean
open OpenTheory.Foundations.LinearAlgebra
open OpenTheory.Objects OpenTheory.Objects.Architecture OpenTheory.Objects.Optimizer
open OpenTheory.Assumptions.Learner.Optimizer
open OpenTheory.Problems
open OpenTheory.Theorems.Representation
open OpenTheory.Theorems.Generalization.MLPFixedDesign
open OpenTheory.Theorems.Generalization.MLPRisk
open scoped BigOperators RealInnerProductSpace

namespace OpenTheory.Theorems.Representation.FeatureLearningAdvantage

variable {d m : ℕ}

/-! ## 1. Canonical `ArchCut` & `featureGram` Bridge on `Zoo.deepMlp` -/

/-- Canonical preactivation-wire cut of `Zoo.deepMlp k d [m] 1` splitting off the first linear
layer (`Linear(d, m)`) from the activation-plus-readout suffix (`k → Linear(m, 1)`). -/
def twoLayerPreactCut (k : Activation.Kind) (d m : ℕ) :
    ArchCut (Zoo.deepMlp k d [m] 1) :=
  ArchCut.ofSeq (Arch.atom (.linear d m))
    (Arch.seq (Arch.atom (.act k [m])) (Arch.atom (.linear m 1)))

/-- Canonical hidden-activation cut of `Zoo.deepMlp k d [m] 1` splitting off the hidden encoder
`Linear(d, m) → k` from the linear readout `Linear(m, 1)`. -/
def twoLayerHiddenCut (k : Activation.Kind) (d m : ℕ) :
    ArchCut (Zoo.deepMlp k d [m] 1) where
  ps₁ := [[m, d], [m]]
  ps₂ := [[1, m], [1]]
  mid := [[m]]
  prefixArch := Arch.seq (Arch.atom (.linear d m)) (Arch.atom (.act k [m]))
  suffixArch := Arch.atom (.linear m 1)
  paramEquiv := Equiv.refl _
  sound := fun p x => by
    cases p with
    | cons w1 rest1 =>
      cases rest1 with
      | cons b1 rest2 =>
        cases rest2 with
        | cons w2 rest3 =>
          cases rest3 with
          | cons b2 rest4 =>
            cases rest4
            rfl

/-- Exact agreement between the diagonal entry of `(twoLayerPreactCut k d m).featureGram` at
`net.zeroBiasPack` and the summed squared preactivation `∑ i, preactivation net x i ^ 2`. -/
theorem twoLayerPreactCut_featureGram_diag_eq (k : Activation.Kind)
    (net : SmoothTwoLayerMLP d m) (x : Fin d → ℝ) :
    (twoLayerPreactCut k d m).featureGram net.zeroBiasPack
        (fun _ : Fin 1 => .cons (Torch.vector x) .nil) 0 0 =
      ∑ i : Fin m, Generalization.MLPFixedDesign.preactivation net x i ^ 2 := by
  have hact : ∀ i : Fin m,
      Tensor.getScalar (((twoLayerPreactCut k d m).activation net.zeroBiasPack
        (.cons (Torch.vector x) .nil)).head) i =
        Generalization.MLPFixedDesign.preactivation net x i := by
    intro i
    change Tensor.getScalar (linearSpec { weights := Torch.matrix net.W₁, bias := 0 }
      (Torch.vector x)) i = _
    rw [Torch.affine_coordinate]
    simp only [Torch.get2_matrix, Torch.getScalar_vector]
    have hb : Tensor.getScalar (0 : Tensor ℝ [m]) i = 0 := by
      simp [Tensor.getScalar_eq_apply]
    rw [hb, add_zero]
    rfl
  change ⟪(twoLayerPreactCut k d m).activation net.zeroBiasPack (.cons (Torch.vector x) .nil),
    (twoLayerPreactCut k d m).activation net.zeroBiasPack (.cons (Torch.vector x) .nil)⟫ = _
  generalize hp : (twoLayerPreactCut k d m).activation net.zeroBiasPack
    (.cons (Torch.vector x) .nil) = v at hact ⊢
  cases v with
  | cons t rest =>
    cases rest
    change ⟪(TensorPack.cons t TensorPack.nil : TensorPack ℝ [[m]]),
      TensorPack.cons t TensorPack.nil⟫ = _
    rw [Objects.Architecture.inner_cons,
      show ⟪(TensorPack.nil : TensorPack ℝ []), TensorPack.nil⟫ = 0 from by
        rw [Objects.Architecture.inner_eq_sum]; exact Finset.sum_empty,
      add_zero, TorchLean.Tensor.inner_eq_sum]
    rw [show (∑ c : TorchLean.Tensor.Internal.Coord [m], t c * t c) =
        ∑ i : Fin m, t (i, ()) * t (i, ()) from by
      refine Fintype.sum_equiv
        { toFun := fun c => c.1
          invFun := fun i => (i, ())
          left_inv := fun c => by rcases c with ⟨i, ⟨⟩⟩; rfl
          right_inv := fun _ => rfl } _ _ (fun c => by rcases c with ⟨i, ⟨⟩⟩; rfl)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hact i]
    simp [Tensor.getScalar_eq_apply, TensorPack.head, sq]

/-- Exact agreement between `(twoLayerHiddenCut k d m).featureGram` at `net.zeroBiasPack` and the
empirical hidden-feature inner product `∑ i, σ(pre_i(x_r)) * σ(pre_i(x_s))`. -/
theorem twoLayerHiddenCut_featureGram_eq (k : Activation.Kind)
    (net : SmoothTwoLayerMLP d m)
    (hact : ∀ (v : Tensor ℝ [m]) (i : Fin m),
      Tensor.getScalar (k.applySpec v) i = net.σ (Tensor.getScalar v i))
    {n : ℕ} (xs : Fin n → Fin d → ℝ) (r s : Fin n) :
    (twoLayerHiddenCut k d m).featureGram net.zeroBiasPack
        (fun j => .cons (Torch.vector (xs j)) .nil) r s =
      ∑ i : Fin m,
        net.σ (Generalization.MLPFixedDesign.preactivation net (xs r) i) *
          net.σ (Generalization.MLPFixedDesign.preactivation net (xs s) i) := by
  have hcoord : ∀ (j : Fin n) (i : Fin m),
      Tensor.getScalar (((twoLayerHiddenCut k d m).activation net.zeroBiasPack
        (.cons (Torch.vector (xs j)) .nil)).head) i =
        net.σ (Generalization.MLPFixedDesign.preactivation net (xs j) i) := by
    intro j i
    change Tensor.getScalar (k.applySpec (linearSpec { weights := Torch.matrix net.W₁, bias := 0 }
      (Torch.vector (xs j)))) i = _
    rw [hact, Torch.affine_coordinate]
    simp only [Torch.get2_matrix, Torch.getScalar_vector]
    have hb : Tensor.getScalar (0 : Tensor ℝ [m]) i = 0 := by
      simp [Tensor.getScalar_eq_apply]
    rw [hb, add_zero]
    rfl
  change ⟪(twoLayerHiddenCut k d m).activation net.zeroBiasPack (.cons (Torch.vector (xs r)) .nil),
    (twoLayerHiddenCut k d m).activation net.zeroBiasPack (.cons (Torch.vector (xs s)) .nil)⟫ = _
  generalize hpr : (twoLayerHiddenCut k d m).activation net.zeroBiasPack
    (.cons (Torch.vector (xs r)) .nil) = vr
  generalize hps : (twoLayerHiddenCut k d m).activation net.zeroBiasPack
    (.cons (Torch.vector (xs s)) .nil) = vs
  have hcr : ∀ i : Fin m, Tensor.getScalar vr.head i =
      net.σ (Generalization.MLPFixedDesign.preactivation net (xs r) i) := fun i => by rw [← hpr]; exact hcoord r i
  have hcs : ∀ i : Fin m, Tensor.getScalar vs.head i =
      net.σ (Generalization.MLPFixedDesign.preactivation net (xs s) i) := fun i => by rw [← hps]; exact hcoord s i
  cases vr with
  | cons tr restr =>
    cases restr
    cases vs with
    | cons ts rests =>
      cases rests
      change ⟪(TensorPack.cons tr TensorPack.nil : TensorPack ℝ [[m]]),
        TensorPack.cons ts TensorPack.nil⟫ = _
      rw [Objects.Architecture.inner_cons,
        show ⟪(TensorPack.nil : TensorPack ℝ []), TensorPack.nil⟫ = 0 from by
          rw [Objects.Architecture.inner_eq_sum]; exact Finset.sum_empty,
        add_zero, TorchLean.Tensor.inner_eq_sum]
      rw [show (∑ c : TorchLean.Tensor.Internal.Coord [m], tr c * ts c) =
          ∑ i : Fin m, tr (i, ()) * ts (i, ()) from by
        refine Fintype.sum_equiv
          { toFun := fun c => c.1
            invFun := fun i => (i, ())
            left_inv := fun c => by rcases c with ⟨i, ⟨⟩⟩; rfl
            right_inv := fun _ => rfl } _ _ (fun c => by rcases c with ⟨i, ⟨⟩⟩; rfl)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hcr i, ← hcs i]
      simp [Tensor.getScalar_eq_apply, TensorPack.head]

/-! ## 2. Exact `ABCParam` Feature Alignment & `ArchCut.featureGram` Growth Under One Step -/

/-- Convenience helper applying `FeatureStep.firstLayerStep` to a `SmoothTwoLayerMLP`. -/
def afterFirstLayerStep (net : SmoothTwoLayerMLP d m) (x : Fin d → ℝ) (y lr1 : ℝ) :
    SmoothTwoLayerMLP d m where
  W₁ := firstLayerStep net.W₁ (fun i => net.W₂ 0 i) net.σ x y lr1
  W₂ := net.W₂
  σ := net.σ
  differentiable := net.differentiable

/-- Exact signed preactivation displacement under `ABCParam.mupAbsorbed` (`lr1 = baseLr * m`):
when `net.forward x = 0`, `net.W₂ 0 i = s i / m`, and `deriv net.σ (pre_i) = α`, the factor
`1 / m` cancels identically, giving the width-independent shift `baseLr * y * α * s i * ‖x‖²`. -/
theorem abc_mupAbsorbed_preactivation_shift_exact (hm : 0 < m) (baseLr : ℝ)
    (net : SmoothTwoLayerMLP d m) (x : Fin d → ℝ) (y α : ℝ) (s : Fin m → ℝ) (i : Fin m)
    (hf0 : net.forward x = 0)
    (hW₂ : net.W₂ 0 i = s i / (m : ℝ))
    (hσ : deriv net.σ (Generalization.MLPFixedDesign.preactivation net x i) = α) :
    Generalization.MLPFixedDesign.preactivation
        (afterFirstLayerStep net x y (abcFirstLr (ABCParam.mupAbsorbed (twoLayerShapes d m)) baseLr)) x i -
        Generalization.MLPFixedDesign.preactivation net x i =
      baseLr * y * α * s i * Generalization.MLPFixedDesign.inputEnergy x := by
  have hm0 : (m : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hm)
  change Representation.preactivation
      (firstLayerStep net.W₁ (fun j => net.W₂ 0 j) net.σ x y
        (abcFirstLr (ABCParam.mupAbsorbed (twoLayerShapes d m)) baseLr)) x i -
      Representation.preactivation net.W₁ x i = _
  rw [Representation.preactivation_step, abcFirstLr_mupAbsorbed]
  unfold Representation.outputResidual
  have hfwd : Representation.twoLayerForward net.W₁ (fun j => net.W₂ 0 j) net.σ x = 0 := hf0
  have hσ' : deriv net.σ (Representation.preactivation net.W₁ x i) = α := hσ
  rw [hfwd, hW₂, hσ']
  change _ = baseLr * y * α * s i * Representation.inputEnergy x
  field_simp [hm0]
  ring

/-- Signed preactivation shift under `ABCParam.mupAbsorbed` when `s i ^ 2 = 1`: every neuron moves
in direction `y` by the exact width-independent amount `baseLr * y * α * ‖x‖²`. -/
theorem abc_mupAbsorbed_signed_preactivation_shift_exact (hm : 0 < m) (baseLr : ℝ)
    (net : SmoothTwoLayerMLP d m) (x : Fin d → ℝ) (y α : ℝ) (s : Fin m → ℝ) (i : Fin m)
    (hf0 : net.forward x = 0)
    (hW₂ : net.W₂ 0 i = s i / (m : ℝ))
    (hs : s i ^ 2 = 1)
    (hσ : deriv net.σ (Generalization.MLPFixedDesign.preactivation net x i) = α) :
    s i * (Generalization.MLPFixedDesign.preactivation
        (afterFirstLayerStep net x y (abcFirstLr (ABCParam.mupAbsorbed (twoLayerShapes d m)) baseLr)) x i -
        Generalization.MLPFixedDesign.preactivation net x i) =
      baseLr * y * α * Generalization.MLPFixedDesign.inputEnergy x := by
  rw [abc_mupAbsorbed_preactivation_shift_exact hm baseLr net x y α s i hf0 hW₂ hσ]
  calc
    s i * (baseLr * y * α * s i * Generalization.MLPFixedDesign.inputEnergy x)
      = baseLr * y * α * (s i ^ 2) * Generalization.MLPFixedDesign.inputEnergy x := by ring
    _ = baseLr * y * α * Generalization.MLPFixedDesign.inputEnergy x := by rw [hs]; ring

/-- Under uniform-LR scaling (`ABCParam.mup`, `lr₁ = baseLr`), the exact same setup suppresses
the preactivation shift by `1 / m`. -/
theorem abc_uniformLR_preactivation_shift_suppressed (baseLr : ℝ)
    (net : SmoothTwoLayerMLP d m) (x : Fin d → ℝ) (y α : ℝ) (s : Fin m → ℝ) (i : Fin m)
    (hf0 : net.forward x = 0)
    (hW₂ : net.W₂ 0 i = s i / (m : ℝ))
    (hσ : deriv net.σ (Generalization.MLPFixedDesign.preactivation net x i) = α) :
    Generalization.MLPFixedDesign.preactivation
        (afterFirstLayerStep net x y (abcFirstLr (ABCParam.mup (twoLayerShapes d m)) baseLr)) x i -
        Generalization.MLPFixedDesign.preactivation net x i =
      (baseLr * y * α * s i * Generalization.MLPFixedDesign.inputEnergy x) / (m : ℝ) := by
  change Representation.preactivation
      (firstLayerStep net.W₁ (fun j => net.W₂ 0 j) net.σ x y
        (abcFirstLr (ABCParam.mup (twoLayerShapes d m)) baseLr)) x i -
      Representation.preactivation net.W₁ x i = _
  rw [Representation.preactivation_step, abcFirstLr_mup]
  unfold Representation.outputResidual
  have hfwd : Representation.twoLayerForward net.W₁ (fun j => net.W₂ 0 j) net.σ x = 0 := hf0
  have hσ' : deriv net.σ (Representation.preactivation net.W₁ x i) = α := hσ
  rw [hfwd, hW₂, hσ']
  change _ = (baseLr * y * α * s i * Representation.inputEnergy x) / (m : ℝ)
  ring

/-- **Width-factor separation (`ABCParam.mupAbsorbed` vs. uniform-LR `ABCParam.mup`)**:
one `ABCParam.mupAbsorbed` step produces exactly `m` times the preactivation shift of uniform-LR
`ABCParam.mup` (and agrees with `HasABCParam` effective learning rates on constant schedules). -/
theorem abc_mupAbsorbed_vs_uniformLR_shift_ratio (hm : 0 < m) (baseLr : ℝ)
    (net : SmoothTwoLayerMLP d m) (x : Fin d → ℝ) (y α : ℝ) (s : Fin m → ℝ) (i : Fin m)
    (hf0 : net.forward x = 0)
    (hW₂ : net.W₂ 0 i = s i / (m : ℝ))
    (hσ : deriv net.σ (Generalization.MLPFixedDesign.preactivation net x i) = α) :
    Generalization.MLPFixedDesign.preactivation
        (afterFirstLayerStep net x y (abcFirstLr (ABCParam.mupAbsorbed (twoLayerShapes d m)) baseLr)) x i -
        Generalization.MLPFixedDesign.preactivation net x i =
      (m : ℝ) * (Generalization.MLPFixedDesign.preactivation
        (afterFirstLayerStep net x y (abcFirstLr (ABCParam.mup (twoLayerShapes d m)) baseLr)) x i -
        Generalization.MLPFixedDesign.preactivation net x i) := by
  have hm0 : (m : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hm)
  rw [abc_mupAbsorbed_preactivation_shift_exact hm baseLr net x y α s i hf0 hW₂ hσ,
    abc_uniformLR_preactivation_shift_suppressed baseLr net x y α s i hf0 hW₂ hσ]
  exact (mul_div_cancel₀ _ hm0).symm

/-- Strict growth of a neuron's squared preactivation after one `ABCParam.mupAbsorbed` step. -/
theorem abc_mupAbsorbed_preactivation_sq_strict_growth (hm : 0 < m) {baseLr : ℝ} (hbase : 0 < baseLr)
    (net : SmoothTwoLayerMLP d m) (x : Fin d → ℝ) (y α : ℝ) (s : Fin m → ℝ) (i : Fin m)
    (hf0 : net.forward x = 0)
    (hW₂ : net.W₂ 0 i = s i / (m : ℝ))
    (hs : s i ^ 2 = 1)
    (hσ : deriv net.σ (Generalization.MLPFixedDesign.preactivation net x i) = α)
    (hy : y ≠ 0) (hα : 0 < α) (hx : 0 < Generalization.MLPFixedDesign.inputEnergy x)
    (halign : 0 ≤ y * s i * Generalization.MLPFixedDesign.preactivation net x i) :
    Generalization.MLPFixedDesign.preactivation net x i ^ 2 + (baseLr * y * α * Generalization.MLPFixedDesign.inputEnergy x) ^ 2 ≤
      Generalization.MLPFixedDesign.preactivation
        (afterFirstLayerStep net x y (abcFirstLr (ABCParam.mupAbsorbed (twoLayerShapes d m)) baseLr)) x i ^ 2 ∧
    Generalization.MLPFixedDesign.preactivation net x i ^ 2 <
      Generalization.MLPFixedDesign.preactivation
        (afterFirstLayerStep net x y (abcFirstLr (ABCParam.mupAbsorbed (twoLayerShapes d m)) baseLr)) x i ^ 2 := by
  have hshift := abc_mupAbsorbed_preactivation_shift_exact hm baseLr net x y α s i hf0 hW₂ hσ
  have hnew : Generalization.MLPFixedDesign.preactivation
      (afterFirstLayerStep net x y (abcFirstLr (ABCParam.mupAbsorbed (twoLayerShapes d m)) baseLr)) x i =
      Generalization.MLPFixedDesign.preactivation net x i +
        baseLr * y * α * s i * Generalization.MLPFixedDesign.inputEnergy x := by linarith
  have hsq : Generalization.MLPFixedDesign.preactivation
      (afterFirstLayerStep net x y (abcFirstLr (ABCParam.mupAbsorbed (twoLayerShapes d m)) baseLr)) x i ^ 2 =
      Generalization.MLPFixedDesign.preactivation net x i ^ 2 +
        2 * (baseLr * α * Generalization.MLPFixedDesign.inputEnergy x) *
          (y * s i * Generalization.MLPFixedDesign.preactivation net x i) +
        (s i ^ 2) * (baseLr * y * α * Generalization.MLPFixedDesign.inputEnergy x) ^ 2 := by
    rw [hnew]; ring
  rw [hs, one_mul] at hsq
  have hcross : 0 ≤ 2 * (baseLr * α * Generalization.MLPFixedDesign.inputEnergy x) *
      (y * s i * Generalization.MLPFixedDesign.preactivation net x i) := by positivity
  have hpos_term : 0 < (baseLr * y * α * Generalization.MLPFixedDesign.inputEnergy x) ^ 2 := by
    have hne : baseLr * y * α * Generalization.MLPFixedDesign.inputEnergy x ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (ne_of_gt hbase) hy) (ne_of_gt hα)) (ne_of_gt hx)
    exact sq_pos_of_ne_zero hne
  exact ⟨by linarith, by linarith⟩

/-- **Strict Growth of `Objects.Architecture.ArchCut.featureGram` under `ABCParam.mupAbsorbed`**:
the diagonal preactivation Gram entry at `(twoLayerPreactCut k d m).featureGram` strictly grows
by at least `m * (baseLr * y * α * ‖x‖²)²` after one feature-learning step! -/
theorem preactCut_featureGram_strict_growth (k : Activation.Kind) (hm : 0 < m)
    {baseLr : ℝ} (hbase : 0 < baseLr)
    (net : SmoothTwoLayerMLP d m) (x : Fin d → ℝ) (y α : ℝ) (s : Fin m → ℝ)
    (hf0 : net.forward x = 0)
    (hW₂ : ∀ i, net.W₂ 0 i = s i / (m : ℝ))
    (hs : ∀ i, s i ^ 2 = 1)
    (hσ : ∀ i, deriv net.σ (Generalization.MLPFixedDesign.preactivation net x i) = α)
    (hy : y ≠ 0) (hα : 0 < α) (hx : 0 < Generalization.MLPFixedDesign.inputEnergy x)
    (halign : ∀ i, 0 ≤ y * s i * Generalization.MLPFixedDesign.preactivation net x i) :
    (twoLayerPreactCut k d m).featureGram net.zeroBiasPack
        (fun _ : Fin 1 => .cons (Torch.vector x) .nil) 0 0 +
      (m : ℝ) * (baseLr * y * α * Generalization.MLPFixedDesign.inputEnergy x) ^ 2 ≤
      (twoLayerPreactCut k d m).featureGram
        (afterFirstLayerStep net x y
          (abcFirstLr (ABCParam.mupAbsorbed (twoLayerShapes d m)) baseLr)).zeroBiasPack
        (fun _ : Fin 1 => .cons (Torch.vector x) .nil) 0 0 ∧
    (twoLayerPreactCut k d m).featureGram net.zeroBiasPack
        (fun _ : Fin 1 => .cons (Torch.vector x) .nil) 0 0 <
      (twoLayerPreactCut k d m).featureGram
        (afterFirstLayerStep net x y
          (abcFirstLr (ABCParam.mupAbsorbed (twoLayerShapes d m)) baseLr)).zeroBiasPack
        (fun _ : Fin 1 => .cons (Torch.vector x) .nil) 0 0 := by
  rw [twoLayerPreactCut_featureGram_diag_eq, twoLayerPreactCut_featureGram_diag_eq]
  have hunit : ∀ i : Fin m,
      Generalization.MLPFixedDesign.preactivation net x i ^ 2 +
        (baseLr * y * α * Generalization.MLPFixedDesign.inputEnergy x) ^ 2 ≤
      Generalization.MLPFixedDesign.preactivation
        (afterFirstLayerStep net x y
          (abcFirstLr (ABCParam.mupAbsorbed (twoLayerShapes d m)) baseLr)) x i ^ 2 := fun i =>
    (abc_mupAbsorbed_preactivation_sq_strict_growth hm hbase net x y α s i
      hf0 (hW₂ i) (hs i) (hσ i) hy hα hx (halign i)).1
  have hsum : (∑ i : Fin m, Generalization.MLPFixedDesign.preactivation net x i ^ 2) +
      (m : ℝ) * (baseLr * y * α * Generalization.MLPFixedDesign.inputEnergy x) ^ 2 ≤
      ∑ i : Fin m, Generalization.MLPFixedDesign.preactivation
        (afterFirstLayerStep net x y
          (abcFirstLr (ABCParam.mupAbsorbed (twoLayerShapes d m)) baseLr)) x i ^ 2 := by
    have hconst : ∑ _ : Fin m, (baseLr * y * α * Generalization.MLPFixedDesign.inputEnergy x) ^ 2 =
        (m : ℝ) * (baseLr * y * α * Generalization.MLPFixedDesign.inputEnergy x) ^ 2 := by
      simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← hconst, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => hunit i
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hne : baseLr * y * α * Generalization.MLPFixedDesign.inputEnergy x ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (ne_of_gt hbase) hy) (ne_of_gt hα)) (ne_of_gt hx)
  have hpos : 0 < (m : ℝ) * (baseLr * y * α * Generalization.MLPFixedDesign.inputEnergy x) ^ 2 :=
    mul_pos hm_pos (sq_pos_of_ne_zero hne)
  exact ⟨hsum, by linarith⟩

/-- Strict increase of the Jacobian feature kernel `scalarKernel net x` after a feature-learning
step whenever post-step activation slopes dominate initial slopes and strictly increase on at
least one active neuron. -/
theorem scalarKernel_strict_growth_of_slope_growth
    (net : SmoothTwoLayerMLP d m) (x : Fin d → ℝ) (y lr1 : ℝ)
    (hx : 0 < Generalization.MLPFixedDesign.inputEnergy x)
    (hdom : ∀ i : Fin m,
      deriv net.σ (Generalization.MLPFixedDesign.preactivation net x i) ^ 2 ≤
        deriv (afterFirstLayerStep net x y lr1).σ
          (Generalization.MLPFixedDesign.preactivation (afterFirstLayerStep net x y lr1) x i) ^ 2)
    (hstrict : ∃ i₀ : Fin m, net.W₂ 0 i₀ ≠ 0 ∧
      deriv net.σ (Generalization.MLPFixedDesign.preactivation net x i₀) ^ 2 <
        deriv (afterFirstLayerStep net x y lr1).σ
          (Generalization.MLPFixedDesign.preactivation (afterFirstLayerStep net x y lr1) x i₀) ^ 2) :
    scalarKernel net x < scalarKernel (afterFirstLayerStep net x y lr1) x := by
  unfold scalarKernel afterFirstLayerStep
  dsimp only
  apply Finset.sum_lt_sum
  · intro i _
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hdom i) (sq_nonneg _)) (le_of_lt hx)
  · obtain ⟨i₀, hW₀, hlt₀⟩ := hstrict
    refine ⟨i₀, Finset.mem_univ i₀, ?_⟩
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlt₀ (sq_pos_of_ne_zero hW₀)) hx

/-! ## 3. Strict Reduction of Ridge Bias & Expected Risk via Feature-Kernel Growth -/

/-- Squared regularization bias `(lam / (K + lam))² * Δy²` of the centered 1D ridge predictor. -/
def biasSq (K lam Δy : ℝ) : ℝ :=
  (lam / (K + lam)) ^ 2 * Δy ^ 2

/-- Variance term `(K / (K + lam))² * σ²` of the centered 1D ridge predictor. -/
def varianceTerm (K lam σ : ℝ) : ℝ :=
  (K / (K + lam)) ^ 2 * σ ^ 2

/-- Total expected ridge MSE `biasSq K lam Δy + varianceTerm K lam σ`. -/
def ridgeExpectedMSE (K lam Δy σ : ℝ) : ℝ :=
  biasSq K lam Δy + varianceTerm K lam σ

/-- Minimum regularized ridge objective `(1 / 2) * (lam / (K + lam)) * Δy²`. -/
def minRidgeObj (K lam Δy : ℝ) : ℝ :=
  (1 / 2) * (lam / (K + lam)) * Δy ^ 2

/-- Connection to `MLPFixedDesign`: `ridgeWeights` attains `minRidgeObj` on `Ridge.objective`. -/
theorem ridgeWeights_objective_eq_minRidgeObj (net : SmoothTwoLayerMLP d m) (x : Fin d → ℝ)
    (y lam : ℝ) (hlam : 0 < lam) :
    Ridge.objective (scalarDesign net x) (y - net.forward x) 1 lam
        (ridgeWeights net x y lam) =
      minRidgeObj (scalarKernel net x) lam (y - net.forward x) := by
  have hK := scalarKernel_nonneg net x
  have hd : scalarKernel net x + lam ≠ 0 := ne_of_gt (by linarith)
  unfold Ridge.objective minRidgeObj
  rw [scalarDesign_ridgeWeights]
  simp only [Real.norm_eq_abs, sq_abs]
  have hnorm : ‖ridgeWeights net x y lam‖ ^ 2 =
      ((y - net.forward x) / (scalarKernel net x + lam)) ^ 2 * scalarKernel net x := by
    unfold ridgeWeights
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, scalarJacobian_norm_sq]
  rw [hnorm]
  field_simp [hd]
  ring

/-- Connection to `MLPRisk`: expected squared error of the centered ridge `endpoint` under finite
zero-mean label noise of variance `σ²` equals `ridgeExpectedMSE (scalarKernel net x)`. -/
theorem endpoint_expected_mse_eq_ridgeExpectedMSE (net : SmoothTwoLayerMLP d m) (x : Fin d → ℝ)
    (target lam : ℝ) (hlam : 0 < lam)
    {Ω : Type*} [Fintype Ω] (p z : Ω → ℝ)
    (hmass : ∑ w, p w = 1) (hmean : ∑ w, p w * z w = 0)
    (σ : ℝ) (hvar : ∑ w, p w * z w ^ 2 = σ ^ 2) :
    (∑ w, p w * (endpoint net x (target + z w) lam - target) ^ 2) =
      ridgeExpectedMSE (scalarKernel net x) lam (net.forward x - target) σ := by
  have hd : scalarKernel net x + lam ≠ 0 := ne_of_gt (by linarith [scalarKernel_nonneg net x])
  have he (w : Ω) : endpoint net x (target + z w) lam - target =
      lam / (scalarKernel net x + lam) * (net.forward x - target) +
        (scalarKernel net x / (scalarKernel net x + lam)) * z w := by
    unfold endpoint
    field_simp [hd]
    ring
  simp_rw [he]
  rw [affine_noise_mse p z hmass hmean σ hvar, mul_pow]
  rfl

/-- Strict reduction of both `minRidgeObj` and `biasSq` (with exact quantitative lower bound on
the bias reduction) when feature learning grows the MLP Jacobian kernel from `net₀` to `net₁`. -/
theorem mlp_kernel_growth_strict_bias_reduction (net₀ net₁ : SmoothTwoLayerMLP d m)
    (x : Fin d → ℝ) {ΔK lam Δy : ℝ}
    (hΔK : 0 < ΔK) (hK₁ : scalarKernel net₀ x + ΔK ≤ scalarKernel net₁ x)
    (hlam : 0 < lam) (hΔy : Δy ≠ 0) :
    minRidgeObj (scalarKernel net₁ x) lam Δy < minRidgeObj (scalarKernel net₀ x) lam Δy ∧
    biasSq (scalarKernel net₁ x) lam Δy < biasSq (scalarKernel net₀ x) lam Δy ∧
    lam ^ 2 * Δy ^ 2 * ΔK * (2 * scalarKernel net₀ x + ΔK + 2 * lam) /
        ((scalarKernel net₀ x + lam) ^ 2 * (scalarKernel net₁ x + lam) ^ 2) ≤
      biasSq (scalarKernel net₀ x) lam Δy - biasSq (scalarKernel net₁ x) lam Δy := by
  set K₀ := scalarKernel net₀ x
  set K₁ := scalarKernel net₁ x
  have hK₀ : 0 ≤ K₀ := scalarKernel_nonneg net₀ x
  have hK : K₀ < K₁ := by linarith
  have h0 : 0 < K₀ + lam := by linarith
  have h1 : 0 < K₁ + lam := by linarith
  have h0ne : K₀ + lam ≠ 0 := ne_of_gt h0
  have h1ne : K₁ + lam ≠ 0 := ne_of_gt h1
  have hmin_diff : minRidgeObj K₀ lam Δy - minRidgeObj K₁ lam Δy =
      lam * Δy ^ 2 * (K₁ - K₀) / (2 * (K₀ + lam) * (K₁ + lam)) := by
    unfold minRidgeObj; field_simp [h0ne, h1ne]; ring
  have hbias_diff : biasSq K₀ lam Δy - biasSq K₁ lam Δy =
      lam ^ 2 * Δy ^ 2 * (K₁ - K₀) * (K₁ + K₀ + 2 * lam) /
        ((K₀ + lam) ^ 2 * (K₁ + lam) ^ 2) := by
    unfold biasSq; field_simp [h0ne, h1ne]; ring
  have hΔy2 : 0 < Δy ^ 2 := sq_pos_of_ne_zero hΔy
  have hsub : 0 < K₁ - K₀ := sub_pos.mpr hK
  have hmin_pos : 0 < lam * Δy ^ 2 * (K₁ - K₀) / (2 * (K₀ + lam) * (K₁ + lam)) := by positivity
  have hsum_pos : 0 < K₁ + K₀ + 2 * lam := by linarith
  have hbias_pos : 0 < lam ^ 2 * Δy ^ 2 * (K₁ - K₀) * (K₁ + K₀ + 2 * lam) /
      ((K₀ + lam) ^ 2 * (K₁ + lam) ^ 2) := by positivity
  refine ⟨by linarith, by linarith, ?_⟩
  rw [hbias_diff]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hprod : ΔK * (2 * K₀ + ΔK + 2 * lam) ≤ (K₁ - K₀) * (K₁ + K₀ + 2 * lam) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hcoeff : 0 ≤ lam ^ 2 * Δy ^ 2 := by positivity
  calc lam ^ 2 * Δy ^ 2 * ΔK * (2 * K₀ + ΔK + 2 * lam)
      = (lam ^ 2 * Δy ^ 2) * (ΔK * (2 * K₀ + ΔK + 2 * lam)) := by ring
    _ ≤ (lam ^ 2 * Δy ^ 2) * ((K₁ - K₀) * (K₁ + K₀ + 2 * lam)) :=
        mul_le_mul_of_nonneg_left hprod hcoeff
    _ = lam ^ 2 * Δy ^ 2 * (K₁ - K₀) * (K₁ + K₀ + 2 * lam) := by ring

/-- **Sharp Weighted-SNR Statistical Feature-Learning Advantage** for two MLPs `net₀, net₁`:
whenever feature learning grows the kernel `K₀ < K₁` and the weighted SNR balance
`(K₁ * (K₀ + lam) + K₀ * (K₁ + lam)) * σ² < lam * (K₁ + K₀ + 2 * lam) * Δy²` holds,
`ridgeExpectedMSE` strictly decreases at `net₁`. -/
theorem mlp_kernel_growth_strict_mse_improvement_of_weighted_snr
    (net₀ net₁ : SmoothTwoLayerMLP d m) (x : Fin d → ℝ) {lam Δy σ : ℝ}
    (hK : scalarKernel net₀ x < scalarKernel net₁ x) (hlam : 0 < lam)
    (hbal : (scalarKernel net₁ x * (scalarKernel net₀ x + lam) +
        scalarKernel net₀ x * (scalarKernel net₁ x + lam)) * σ ^ 2 <
      lam * (scalarKernel net₁ x + scalarKernel net₀ x + 2 * lam) * Δy ^ 2) :
    ridgeExpectedMSE (scalarKernel net₁ x) lam Δy σ <
      ridgeExpectedMSE (scalarKernel net₀ x) lam Δy σ := by
  set K₀ := scalarKernel net₀ x
  set K₁ := scalarKernel net₁ x
  have hK₀ : 0 ≤ K₀ := scalarKernel_nonneg net₀ x
  have h0 : 0 < K₀ + lam := by linarith
  have h1 : 0 < K₁ + lam := by linarith
  have hdiff : ridgeExpectedMSE K₀ lam Δy σ - ridgeExpectedMSE K₁ lam Δy σ =
      lam * (K₁ - K₀) *
        ((K₁ + lam) * (lam * Δy ^ 2 - K₀ * σ ^ 2) +
          (K₀ + lam) * (lam * Δy ^ 2 - K₁ * σ ^ 2)) /
        ((K₀ + lam) ^ 2 * (K₁ + lam) ^ 2) := by
    unfold ridgeExpectedMSE biasSq varianceTerm
    field_simp [ne_of_gt h0, ne_of_gt h1]
    ring
  have hsub : 0 < K₁ - K₀ := sub_pos.mpr hK
  have hsum : 0 < (K₁ + lam) * (lam * Δy ^ 2 - K₀ * σ ^ 2) +
      (K₀ + lam) * (lam * Δy ^ 2 - K₁ * σ ^ 2) := by linarith
  have hpos : 0 < lam * (K₁ - K₀) *
      ((K₁ + lam) * (lam * Δy ^ 2 - K₀ * σ ^ 2) +
        (K₀ + lam) * (lam * Δy ^ 2 - K₁ * σ ^ 2)) /
      ((K₀ + lam) ^ 2 * (K₁ + lam) ^ 2) := by positivity
  linarith

/-- **Signal-Dominant Statistical Feature-Learning Advantage** (dominated corollary of the sharp
weighted-SNR theorem): when `K₀ * σ² < lam * Δy²` and `K₁ * σ² ≤ lam * Δy²`, `K₀ < K₁` strictly
improves `ridgeExpectedMSE`. -/
theorem mlp_kernel_growth_strict_mse_improvement
    (net₀ net₁ : SmoothTwoLayerMLP d m) (x : Fin d → ℝ) {lam Δy σ : ℝ}
    (hK : scalarKernel net₀ x < scalarKernel net₁ x) (hlam : 0 < lam)
    (hsnr₀ : scalarKernel net₀ x * σ ^ 2 < lam * Δy ^ 2)
    (hsnr₁ : scalarKernel net₁ x * σ ^ 2 ≤ lam * Δy ^ 2) :
    ridgeExpectedMSE (scalarKernel net₁ x) lam Δy σ <
      ridgeExpectedMSE (scalarKernel net₀ x) lam Δy σ := by
  have hK₀ : 0 ≤ scalarKernel net₀ x := scalarKernel_nonneg net₀ x
  have h0 : 0 < scalarKernel net₀ x + lam := by linarith
  have h1 : 0 < scalarKernel net₁ x + lam := by linarith
  have ht0 : 0 < (scalarKernel net₁ x + lam) * (lam * Δy ^ 2 - scalarKernel net₀ x * σ ^ 2) :=
    mul_pos h1 (sub_pos.mpr hsnr₀)
  have ht1 : 0 ≤ (scalarKernel net₀ x + lam) * (lam * Δy ^ 2 - scalarKernel net₁ x * σ ^ 2) :=
    mul_nonneg h0.le (sub_nonneg.mpr hsnr₁)
  exact mlp_kernel_growth_strict_mse_improvement_of_weighted_snr net₀ net₁ x hK hlam (by linarith)

/-- **End-to-End Endpoint Expected-MSE Improvement**: directly compares the finite-noise expected
squared error of `endpoint net₁` vs. `endpoint net₀` when both networks share the same initial
prediction `net₀.forward x = net₁.forward x`. -/
theorem endpoint_expected_mse_strict_improvement_of_weighted_snr
    (net₀ net₁ : SmoothTwoLayerMLP d m) (x : Fin d → ℝ) (target lam : ℝ)
    (hlam : 0 < lam) (hfwd : net₁.forward x = net₀.forward x)
    (hK : scalarKernel net₀ x < scalarKernel net₁ x)
    {Ω : Type*} [Fintype Ω] (p z : Ω → ℝ)
    (hmass : ∑ w, p w = 1) (hmean : ∑ w, p w * z w = 0)
    (σ : ℝ) (hvar : ∑ w, p w * z w ^ 2 = σ ^ 2)
    (hbal : (scalarKernel net₁ x * (scalarKernel net₀ x + lam) +
        scalarKernel net₀ x * (scalarKernel net₁ x + lam)) * σ ^ 2 <
      lam * (scalarKernel net₁ x + scalarKernel net₀ x + 2 * lam) * (net₀.forward x - target) ^ 2) :
    (∑ w, p w * (endpoint net₁ x (target + z w) lam - target) ^ 2) <
      (∑ w, p w * (endpoint net₀ x (target + z w) lam - target) ^ 2) := by
  rw [endpoint_expected_mse_eq_ridgeExpectedMSE net₁ x target lam hlam p z hmass hmean σ hvar,
    endpoint_expected_mse_eq_ridgeExpectedMSE net₀ x target lam hlam p z hmass hmean σ hvar,
    hfwd]
  exact mlp_kernel_growth_strict_mse_improvement_of_weighted_snr net₀ net₁ x hK hlam hbal

/-! ## 4. Frobenius Subspace Alignment Advantage (Reusing `Foundations.LinearAlgebra`) -/

/-- Exact decomposition of residual projection error in terms of `alignment`:
for any orthogonal projector `P`, `‖H - H P‖_F² = (1 - alignment H P) * ‖H‖_F²`. -/
theorem frobeniusSq_residual_eq_one_sub_alignment {n r : ℕ}
    (H : Matrix (Fin n) (Fin r) ℝ) (P : Matrix (Fin r) (Fin r) ℝ)
    (hP : IsOrthoProjector P) :
    frobeniusSq (H - H * P) = (1 - alignment H P) * frobeniusSq H := by
  rw [frobeniusSq_sub_mul_orthoProjector H P hP]
  unfold alignment
  split_ifs with h0
  · have hle := frobeniusSq_mul_orthoProjector_le H P hP
    have hge := frobeniusSq_nonneg (H * P)
    have hHP0 : frobeniusSq (H * P) = 0 := by linarith
    rw [h0, hHP0]
    ring
  · field_simp [h0]

/-- **Frobenius Alignment Advantage**: higher alignment at equal positive Frobenius energy strictly
reduces residual subspace projection error. -/
theorem residual_projection_strict_decrease_of_alignment_growth {n r : ℕ}
    (H₀ H₁ : Matrix (Fin n) (Fin r) ℝ) (P : Matrix (Fin r) (Fin r) ℝ)
    (hP : IsOrthoProjector P)
    (hE : frobeniusSq H₀ = frobeniusSq H₁)
    (hpos : 0 < frobeniusSq H₀)
    (halign : alignment H₀ P < alignment H₁ P) :
    frobeniusSq (H₁ - H₁ * P) < frobeniusSq (H₀ - H₀ * P) := by
  rw [frobeniusSq_residual_eq_one_sub_alignment H₁ P hP,
    frobeniusSq_residual_eq_one_sub_alignment H₀ P hP, ← hE]
  exact mul_lt_mul_of_pos_right (by linarith) hpos

/-- Exact quantitative gap in residual projection error from alignment gain. -/
theorem residual_projection_gap_of_alignment_growth {n r : ℕ}
    (H₀ H₁ : Matrix (Fin n) (Fin r) ℝ) (P : Matrix (Fin r) (Fin r) ℝ)
    (hP : IsOrthoProjector P)
    (hE : frobeniusSq H₀ = frobeniusSq H₁) :
    frobeniusSq (H₀ - H₀ * P) - frobeniusSq (H₁ - H₁ * P) =
      (alignment H₁ P - alignment H₀ P) * frobeniusSq H₀ := by
  rw [frobeniusSq_residual_eq_one_sub_alignment H₀ P hP,
    frobeniusSq_residual_eq_one_sub_alignment H₁ P hP, ← hE]
  ring

/-! ## 5. First-Class `Problems.TheoremFamily` Exports & Kernel-Checked `Problems.Dominates` -/

section TheoremFamilies

/-- Configuration bundle comparing two `SmoothTwoLayerMLP` feature kernels on `RidgeExpectedMSE`. -/
structure RidgeKernelAdvantageConfig (d m : ℕ) where
  net₀ : SmoothTwoLayerMLP d m
  net₁ : SmoothTwoLayerMLP d m
  x : Fin d → ℝ
  lam : ℝ
  Δy : ℝ
  σ : ℝ

/-- Canonical `TheoremFamily` (sharp weighted-SNR threshold): `ridgeExpectedMSE` strictly
improves whenever `K₀ < K₁` and the weighted SNR balance holds. -/
def ridgeWeightedSNRImprovementFamily (d m : ℕ) :
    TheoremFamily (RidgeKernelAdvantageConfig d m) where
  region := {c |
    scalarKernel c.net₀ c.x < scalarKernel c.net₁ c.x ∧
    0 < c.lam ∧
    (scalarKernel c.net₁ c.x * (scalarKernel c.net₀ c.x + c.lam) +
      scalarKernel c.net₀ c.x * (scalarKernel c.net₁ c.x + c.lam)) * c.σ ^ 2 <
      c.lam * (scalarKernel c.net₁ c.x + scalarKernel c.net₀ c.x + 2 * c.lam) * c.Δy ^ 2}
  conclusion := fun c =>
    ridgeExpectedMSE (scalarKernel c.net₁ c.x) c.lam c.Δy c.σ <
      ridgeExpectedMSE (scalarKernel c.net₀ c.x) c.lam c.Δy c.σ
  family := .representation
  signature := {
    observable := .populationRisk
    operator := .pairedSeparation
    quantifier := .expectation
    modality := .separation
  }
  proved := fun c hc =>
    mlp_kernel_growth_strict_mse_improvement_of_weighted_snr c.net₀ c.net₁ c.x hc.1 hc.2.1 hc.2.2

/-- Canonical `TheoremFamily` (signal-dominant regime): `ridgeExpectedMSE` strictly improves
whenever `K₀ < K₁`, `K₀ σ² < lam Δy²`, and `K₁ σ² ≤ lam Δy²`. -/
def ridgeKernelGrowthImprovementFamily (d m : ℕ) :
    TheoremFamily (RidgeKernelAdvantageConfig d m) where
  region := {c |
    scalarKernel c.net₀ c.x < scalarKernel c.net₁ c.x ∧
    0 < c.lam ∧
    scalarKernel c.net₀ c.x * c.σ ^ 2 < c.lam * c.Δy ^ 2 ∧
    scalarKernel c.net₁ c.x * c.σ ^ 2 ≤ c.lam * c.Δy ^ 2}
  conclusion := fun c =>
    ridgeExpectedMSE (scalarKernel c.net₁ c.x) c.lam c.Δy c.σ <
      ridgeExpectedMSE (scalarKernel c.net₀ c.x) c.lam c.Δy c.σ
  family := .representation
  signature := {
    observable := .populationRisk
    operator := .pairedSeparation
    quantifier := .expectation
    modality := .separation
  }
  proved := fun c hc =>
    mlp_kernel_growth_strict_mse_improvement c.net₀ c.net₁ c.x hc.1 hc.2.1 hc.2.2.1 hc.2.2.2

/-- **Kernel-checked dominance (`FeatureLearningAdvantage.weighted_snr ⪰ kernel_growth`)**:
the sharp weighted-SNR theorem family strictly subsumes the signal-dominant kernel-growth
theorem family on `RidgeKernelAdvantageConfig d m`. -/
theorem ridgeWeightedSNR_dominates_kernelGrowth (d m : ℕ) :
    Dominates
      (ridgeWeightedSNRImprovementFamily d m).toClaimSpec
      (ridgeKernelGrowthImprovementFamily d m).toClaimSpec := by
  refine ⟨?_, fun _ _ h => h⟩
  intro c hc
  rcases hc with ⟨hK, hlam, hsnr₀, hsnr₁⟩
  have hK₀ : 0 ≤ scalarKernel c.net₀ c.x := scalarKernel_nonneg c.net₀ c.x
  have h0 : 0 < scalarKernel c.net₀ c.x + c.lam := by linarith
  have h1 : 0 < scalarKernel c.net₁ c.x + c.lam := by linarith
  have ht0 : 0 < (scalarKernel c.net₁ c.x + c.lam) * (c.lam * c.Δy ^ 2 - scalarKernel c.net₀ c.x * c.σ ^ 2) :=
    mul_pos h1 (sub_pos.mpr hsnr₀)
  have ht1 : 0 ≤ (scalarKernel c.net₀ c.x + c.lam) * (c.lam * c.Δy ^ 2 - scalarKernel c.net₁ c.x * c.σ ^ 2) :=
    mul_nonneg h0.le (sub_nonneg.mpr hsnr₁)
  exact ⟨hK, hlam, by linarith⟩

/-- Configuration bundle pairing `ABCParam.mupAbsorbed` (`left`) vs. uniform-LR `ABCParam.mup`
(`right`) on the same `World` (`Objects.PairedSetup`) and `HasABCParam` optimizers. -/
structure ABCPairedFeatureConfig (d m n : ℕ) (X Y O : Type*)
    [MeasurableSpace X] [MeasurableSpace Y]
    (specL specR : OptimizerSpec)
    (hdiscL : specL.update ≠ .gradientFlow) (hdiscR : specR.update ≠ .gradientFlow)
    [MeasurableSpace (specL.StateType (twoLayerShapes d m))]
    [MeasurableSpace (specR.StateType (twoLayerShapes d m))] where
  paired : PairedSetup X Y O
    (TensorPack ℝ (twoLayerShapes d m)) (specL.StateType (twoLayerShapes d m)) ℕ (Fin n → X × Y)
    (TensorPack ℝ (twoLayerShapes d m)) (specR.StateType (twoLayerShapes d m)) ℕ (Fin n → X × Y)
  algL : DiscreteAlgorithm (Fin n → X × Y) (specL.StateType (twoLayerShapes d m))
    (TensorPack ℝ (twoLayerShapes d m))
  algR : DiscreteAlgorithm (Fin n → X × Y) (specR.StateType (twoLayerShapes d m))
    (TensorPack ℝ (twoLayerShapes d m))
  cfgL : UpdateConfig specL.update (twoLayerShapes d m)
  cfgR : UpdateConfig specR.update (twoLayerShapes d m)
  baseLr : ℝ
  net : SmoothTwoLayerMLP d m
  x : Fin d → ℝ
  y : ℝ
  α : ℝ
  s : Fin m → ℝ
  i : Fin m

/-- Canonical `TheoremFamily`: paired `ABCParam.mupAbsorbed` vs. `ABCParam.mup` (`HasABCParam`)
one-step width-factor `m` preactivation separation on `Objects.PairedSetup`. -/
def abcPairedFeatureShiftFamily (d m n : ℕ) (X Y O : Type*)
    [MeasurableSpace X] [MeasurableSpace Y]
    (specL specR : OptimizerSpec)
    (hdiscL : specL.update ≠ .gradientFlow) (hdiscR : specR.update ≠ .gradientFlow)
    [MeasurableSpace (specL.StateType (twoLayerShapes d m))]
    [MeasurableSpace (specR.StateType (twoLayerShapes d m))] :
    TheoremFamily (ABCPairedFeatureConfig d m n X Y O specL specR hdiscL hdiscR) where
  region := {c |
    0 < m ∧
    specL.schedule = .constant ∧ specR.schedule = .constant ∧
    HasABCParam (ABCParam.mupAbsorbed (twoLayerShapes d m)) c.baseLr (m : ℝ) specL hdiscL c.cfgL c.algL ∧
    HasABCParam (ABCParam.mup (twoLayerShapes d m)) c.baseLr (m : ℝ) specR hdiscR c.cfgR c.algR ∧
    c.net.forward c.x = 0 ∧
    c.net.W₂ 0 c.i = c.s c.i / (m : ℝ) ∧
    deriv c.net.σ (Generalization.MLPFixedDesign.preactivation c.net c.x c.i) = c.α}
  conclusion := fun c =>
    ∀ t : ℕ,
      Generalization.MLPFixedDesign.preactivation
          (afterFirstLayerStep c.net c.x c.y
            (PackState.get (effectiveLrPack specL c.cfgL t) ⟨0, Nat.zero_lt_succ 1⟩)) c.x c.i -
          Generalization.MLPFixedDesign.preactivation c.net c.x c.i =
        (m : ℝ) * (Generalization.MLPFixedDesign.preactivation
          (afterFirstLayerStep c.net c.x c.y
            (PackState.get (effectiveLrPack specR c.cfgR t) ⟨0, Nat.zero_lt_succ 1⟩)) c.x c.i -
          Generalization.MLPFixedDesign.preactivation c.net c.x c.i)
  family := .representation
  signature := {
    observable := .representation
    operator := .pairedSeparation
    quantifier := .deterministic
    modality := .exact
  }
  proved := by
    intro c hc t
    rcases hc with ⟨hm, hsL, hsR, hL, hR, hf0, hW₂, hσ⟩
    rw [hasABCParam_firstLayer_effectiveLr hL hsL t, hasABCParam_firstLayer_effectiveLr hR hsR t]
    exact abc_mupAbsorbed_vs_uniformLR_shift_ratio hm c.baseLr c.net c.x c.y c.α c.s c.i hf0 hW₂ hσ

/-- Configuration bundle for Frobenius subspace alignment advantage. -/
structure AlignmentAdvantageConfig (n r : ℕ) where
  H₀ : Matrix (Fin n) (Fin r) ℝ
  H₁ : Matrix (Fin n) (Fin r) ℝ
  P : Matrix (Fin r) (Fin r) ℝ

/-- Canonical `TheoremFamily`: Frobenius subspace alignment advantage. -/
def alignmentAdvantageFamily (n r : ℕ) : TheoremFamily (AlignmentAdvantageConfig n r) where
  region := {c |
    IsOrthoProjector c.P ∧
    frobeniusSq c.H₀ = frobeniusSq c.H₁ ∧
    0 < frobeniusSq c.H₀ ∧
    alignment c.H₀ c.P < alignment c.H₁ c.P}
  conclusion := fun c =>
    frobeniusSq (c.H₁ - c.H₁ * c.P) < frobeniusSq (c.H₀ - c.H₀ * c.P) ∧
    frobeniusSq (c.H₀ - c.H₀ * c.P) - frobeniusSq (c.H₁ - c.H₁ * c.P) =
      (alignment c.H₁ c.P - alignment c.H₀ c.P) * frobeniusSq c.H₀
  family := .representation
  signature := {
    observable := .representation
    operator := .pairedSeparation
    quantifier := .deterministic
    modality := .separation
  }
  proved := fun c hc =>
    ⟨residual_projection_strict_decrease_of_alignment_growth c.H₀ c.H₁ c.P hc.1 hc.2.1 hc.2.2.1 hc.2.2.2,
     residual_projection_gap_of_alignment_growth c.H₀ c.H₁ c.P hc.1 hc.2.1⟩

end TheoremFamilies

end OpenTheory.Theorems.Representation.FeatureLearningAdvantage
