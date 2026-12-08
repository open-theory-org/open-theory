import Theorems.Generalization.RidgeRisk

/-! # Kernel Form of Fixed-Design Ridge Regression (`Theorems/Generalization/KernelRidge.lean`)

Layer 5 (`Theorems.Generalization.KernelRidge`) connects primal ridge regression directly to the
canonical Layer 2 kernel operators `Objects.Derived.{empiricalKernelOp, empiricalKernelHessian,
empiricalKernelInv, empiricalKernelSmoother, ridgeDegreesOfFreedom}` (`S2-GAP-4`):
* Push-through identity `(K + λ I) A = A (c A* A + λ I)` and primal–dual equivalence
  `A (ridgeSolution A y c lam hc hlam) = empiricalKernelSmoother A c lam hc.le hlam y`;
* Hat-operator identification `hat = empiricalKernelSmoother` and trace identification
  `degreesOfFreedom = ridgeDegreesOfFreedom`;
* Feature-coordinate invariance (`prediction_eq_of_empiricalKernelOp`, grounded on pairs of designs
  sharing the same kernel Gram operator);
* Kernel-form fixed-design MSE bound (`fixed_design_kernel_mse`) + `Problems.TheoremFamily` and
  mutual dominance equivalence (`DomEquiv`) with `RidgeRisk.fixedDesignMSEFamily`.
-/

noncomputable section

open MeasureTheory OpenTheory.Ridge OpenTheory.Objects.Derived
open OpenTheory.Theorems.Generalization.RidgeRisk
open OpenTheory.Assumptions.World.Sampling OpenTheory.Problems
open scoped RealInnerProductSpace
open ContinuousLinearMap

namespace OpenTheory.Theorems.Generalization.KernelRidge

variable {d m : ℕ}

/-! ## 1. Push-Through Identity & Primal–Dual Kernel Equivalence -/

/-- Pushing the design through the two ridge operators: `(K + λ I) A = A (c A* A + λ I)`. -/
theorem empiricalKernelHessian_comp_design (A : Parameters d →L[ℝ] Parameters m) (c lam : ℝ) :
    (empiricalKernelHessian A c lam).comp A = A.comp (hessian A c lam) := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [comp_apply, empiricalKernelHessian, empiricalKernelOp, hessian, add_apply,
    smul_apply, id_apply, map_add, map_smul]

theorem design_comp_hessianInv (A : Parameters d →L[ℝ] Parameters m) (c lam : ℝ)
    (hc : 0 ≤ c) (hlam : 0 < lam) :
    A.comp (hessianInv A c lam hc hlam) = (empiricalKernelInv A c lam hc hlam).comp A := by
  apply ContinuousLinearMap.ext
  intro v
  apply (empiricalKernelHessian_bijective A c lam hc hlam).1
  rw [comp_apply, comp_apply, empiricalKernelHessian_apply_inv]
  have hpt := congr_fun
    (congrArg (fun f : Parameters d →L[ℝ] Parameters m => (f : Parameters d → Parameters m))
      (empiricalKernelHessian_comp_design A c lam))
    (hessianInv A c lam hc hlam v)
  simp only [comp_apply] at hpt
  rw [hpt, hessian_apply_hessianInv]

/-- Primal ridge predictions equal the canonical `Objects.Derived.empiricalKernelSmoother`
applied to the labels. -/
theorem prediction_eq_kernelRidge (A : Parameters d →L[ℝ] Parameters m) (y : Parameters m)
    (c lam : ℝ) (hc : 0 < c) (hlam : 0 < lam) :
    A (ridgeSolution A y c lam hc hlam) = empiricalKernelSmoother A c lam hc.le hlam y := by
  rw [ridgeSolution, empiricalKernelSmoother, ← comp_apply, design_comp_hessianInv, comp_apply,
    empiricalKernelOp]
  simp [comp_apply, smul_apply, map_smul]

/-- The ridge hat operator is definitionally identical to `Objects.Derived.empiricalKernelSmoother`. -/
theorem hat_eq_empiricalKernelSmoother (A : Parameters d →L[ℝ] Parameters m) (c lam : ℝ)
    (hc : 0 < c) (hlam : 0 < lam) :
    hat A c lam hc hlam = empiricalKernelSmoother A c lam hc.le hlam := by
  apply ContinuousLinearMap.ext
  intro ε
  simp only [hat, empiricalKernelSmoother, empiricalKernelOp, comp_apply, smul_apply, map_smul]
  rw [← comp_apply, design_comp_hessianInv, comp_apply]

/-- `RidgeRisk.degreesOfFreedom` equals `Objects.Derived.ridgeDegreesOfFreedom`. -/
theorem degreesOfFreedom_eq_ridgeDegreesOfFreedom (A : Parameters d →L[ℝ] Parameters m)
    (c lam : ℝ) (hc : 0 < c) (hlam : 0 < lam) :
    degreesOfFreedom A c lam hc hlam = ridgeDegreesOfFreedom A c lam hc hlam := by
  have hEq : hat A c lam hc hlam = empiricalKernelSmoother A c lam hc.le hlam :=
    hat_eq_empiricalKernelSmoother A c lam hc hlam
  have hEig : ∀ {T₁ T₂ : Parameters m →ₗ[ℝ] Parameters m}
      (hT : T₁ = T₂) (h1 : T₁.IsSymmetric) (h2 : T₂.IsSymmetric)
      (hn1 hn2 : Module.finrank ℝ (Parameters m) = m) (i : Fin m),
      h1.eigenvalues hn1 i = h2.eigenvalues hn2 i := by
    rintro T _ rfl _ _ _ _ _
    rfl
  unfold degreesOfFreedom ridgeDegreesOfFreedom
  refine Finset.sum_congr rfl fun i _ => ?_
  exact hEig (congrArg ContinuousLinearMap.toLinearMap hEq) _ _ _ _ i

/-! ## 2. Feature-Coordinate Invariance & Kernel Rank Identity -/

/-- Equal kernel operators produce the exact same kernel smoother regardless of feature
coordinates or ambient feature dimension (`d` vs `p`). -/
theorem empiricalKernelSmoother_eq_of_kernelOp {p : ℕ}
    (A : Parameters d →L[ℝ] Parameters m) (B : Parameters p →L[ℝ] Parameters m)
    (c lam : ℝ) (hc : 0 ≤ c) (hlam : 0 < lam)
    (hK : empiricalKernelOp A c = empiricalKernelOp B c) :
    empiricalKernelSmoother A c lam hc hlam = empiricalKernelSmoother B c lam hc hlam := by
  have hL : empiricalKernelHessian A c lam = empiricalKernelHessian B c lam := by
    simp [empiricalKernelHessian, hK]
  apply ContinuousLinearMap.ext
  intro y
  apply (empiricalKernelHessian_bijective B c lam hc hlam).1
  have hAy : empiricalKernelHessian A c lam (empiricalKernelSmoother A c lam hc hlam y) =
      empiricalKernelOp A c y := by
    simp [empiricalKernelSmoother, comp_apply, empiricalKernelHessian_apply_inv]
  have hleft : empiricalKernelHessian B c lam (empiricalKernelSmoother A c lam hc hlam y) =
      empiricalKernelOp B c y := by
    rw [← hL, hAy, hK]
  have hright : empiricalKernelHessian B c lam (empiricalKernelSmoother B c lam hc hlam y) =
      empiricalKernelOp B c y := by
    simp [empiricalKernelSmoother, comp_apply, empiricalKernelHessian_apply_inv]
  rw [hleft, hright]

/-- Two feature maps with the same kernel Gram operator produce identical ridge predictions. -/
theorem prediction_eq_of_empiricalKernelOp {p : ℕ}
    (A : Parameters d →L[ℝ] Parameters m) (B : Parameters p →L[ℝ] Parameters m)
    (y : Parameters m) (c lam : ℝ) (hc : 0 < c) (hlam : 0 < lam)
    (hK : empiricalKernelOp A c = empiricalKernelOp B c) :
    A (ridgeSolution A y c lam hc hlam) = B (ridgeSolution B y c lam hc hlam) := by
  rw [prediction_eq_kernelRidge, prediction_eq_kernelRidge,
    empiricalKernelSmoother_eq_of_kernelOp A B c lam hc.le hlam hK]

/-- The empirical kernel operator has the exact same rank as the feature map `A`, so ambient
feature dimension cancels. -/
theorem kernel_rank_eq (A : Parameters d →L[ℝ] Parameters m) (c : ℝ) (hc : c ≠ 0) :
    Module.finrank ℝ (LinearMap.range (empiricalKernelOp A c).toLinearMap) =
      Module.finrank ℝ (LinearMap.range A.toLinearMap) := by
  have hrange : LinearMap.range (empiricalKernelOp A c).toLinearMap =
      LinearMap.range A.toLinearMap := by
    simp only [empiricalKernelOp, ContinuousLinearMap.toLinearMap_smul,
      ContinuousLinearMap.toLinearMap_comp]
    rw [LinearMap.range_smul _ c hc, ← ContinuousLinearMap.adjoint_toLinearMap,
      LinearMap.range_self_comp_adjoint]
  rw [hrange]

/-! ## 3. Kernel-Form Fixed-Design MSE & Mutual Dominance Equivalence -/

/-- In-sample squared error of `Objects.Derived.empiricalKernelSmoother` with variance governed by
`Objects.Derived.ridgeDegreesOfFreedom`. -/
theorem fixed_design_kernel_mse (A : Parameters d →L[ℝ] Parameters m) (θStar : Parameters d)
    (lam : ℝ) (hm : 0 < m) (hlam : 0 < lam) {μ : Measure (Parameters m)} {σ : ℝ}
    [IsProbabilityMeasure μ] (h : IsotropicNoise μ σ) :
    (∫ z, ‖empiricalKernelSmoother A ((m : ℝ)⁻¹) lam
        (inv_pos.mpr (Nat.cast_pos.mpr hm)).le hlam (A θStar + z) - A θStar‖ ^ 2 ∂μ) / m ≤
      (lam / 4) * ‖θStar‖ ^ 2 +
        σ ^ 2 * ridgeDegreesOfFreedom A ((m : ℝ)⁻¹) lam
          (inv_pos.mpr (Nat.cast_pos.mpr hm)) hlam / m := by
  have hc : 0 < (m : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hm)
  have hpred : ∀ z, empiricalKernelSmoother A ((m : ℝ)⁻¹) lam hc.le hlam (A θStar + z) =
      A (ridgeSolution A (A θStar + z) ((m : ℝ)⁻¹) lam hc hlam) :=
    fun z => (prediction_eq_kernelRidge A (A θStar + z) ((m : ℝ)⁻¹) lam hc hlam).symm
  rw [integral_congr_ae (ae_of_all μ (fun z => by rw [hpred z])),
    ← degreesOfFreedom_eq_ridgeDegreesOfFreedom]
  exact fixed_design_mse A θStar lam hm hlam h

/-- Underlying `ClaimSpec` of `fixed_design_kernel_mse` over `FixedDesignRidgeInstance`. -/
def fixedDesignKernelMSEClaim (d m : ℕ) : ClaimSpec (FixedDesignRidgeInstance d m) where
  region := fixedDesignRidgeRegion d m
  conclusion := fun s =>
    ∀ (hm : 0 < m) (hlam : 0 < s.lam),
      (∫ z, ‖empiricalKernelSmoother s.A ((m : ℝ)⁻¹) s.lam
          (inv_pos.mpr (Nat.cast_pos.mpr hm)).le hlam (s.A s.θStar + z) - s.A s.θStar‖ ^ 2 ∂s.μ) / m ≤
        (s.lam / 4) * ‖s.θStar‖ ^ 2 +
          s.σ ^ 2 * ridgeDegreesOfFreedom s.A ((m : ℝ)⁻¹) s.lam
            (inv_pos.mpr (Nat.cast_pos.mpr hm)) hlam / m
  family := .generalization
  signature := {
    observable := .populationRisk
    operator := .valueBound
    quantifier := .expectation
    modality := .upper
  }

/-- First-class `TheoremFamily` packaging `fixed_design_kernel_mse` over
`FixedDesignRidgeInstance`. -/
def fixedDesignKernelMSEFamily (d m : ℕ) : TheoremFamily (FixedDesignRidgeInstance d m) :=
  { fixedDesignKernelMSEClaim d m with
    proved := fun s hs hm hlam => by
      have : IsProbabilityMeasure s.μ := hs.2.2.1
      exact fixed_design_kernel_mse s.A s.θStar s.lam hm hlam hs.2.2.2 }

/-- Exact equality of the primal and dual ridge MSE expressions for every `FixedDesignRidgeInstance`. -/
theorem mse_primal_eq_kernel (s : FixedDesignRidgeInstance d m) (hm : 0 < m) (hlam : 0 < s.lam) :
    (∫ z, ‖s.A (ridgeSolution s.A (s.A s.θStar + z) ((m : ℝ)⁻¹) s.lam
        (inv_pos.mpr (Nat.cast_pos.mpr hm)) hlam) - s.A s.θStar‖ ^ 2 ∂s.μ) / m =
    (∫ z, ‖empiricalKernelSmoother s.A ((m : ℝ)⁻¹) s.lam
        (inv_pos.mpr (Nat.cast_pos.mpr hm)).le hlam (s.A s.θStar + z) - s.A s.θStar‖ ^ 2 ∂s.μ) / m := by
  congr 1
  refine integral_congr_ae (ae_of_all s.μ fun z => ?_)
  dsimp only
  rw [prediction_eq_kernelRidge]

private theorem fixedDesignKernelMSEClaim_domEquiv_primal (d m : ℕ) :
    DomEquiv (fixedDesignKernelMSEClaim d m) (fixedDesignMSEFamily d m).toClaimSpec := by
  refine ⟨⟨fun _ hs => hs, fun s _ hker hm hlam => ?_⟩,
          ⟨fun _ hs => hs, fun s _ hpr hm hlam => ?_⟩⟩
  · have e1 := mse_primal_eq_kernel s hm hlam
    have e2 := degreesOfFreedom_eq_ridgeDegreesOfFreedom s.A ((m : ℝ)⁻¹) s.lam
      (inv_pos.mpr (Nat.cast_pos.mpr hm)) hlam
    have hk := hker hm hlam
    exact (le_of_eq e1).trans (hk.trans_eq (by rw [e2]))
  · have e1 := mse_primal_eq_kernel s hm hlam
    have e2 := degreesOfFreedom_eq_ridgeDegreesOfFreedom s.A ((m : ℝ)⁻¹) s.lam
      (inv_pos.mpr (Nat.cast_pos.mpr hm)) hlam
    have hp := hpr hm hlam
    exact (le_of_eq e1.symm).trans (hp.trans_eq (by rw [e2]))

/-- **Kernel-checked primal–dual dominance equivalence**: the primal ridge MSE family and the
dual kernel-smoother MSE family are mutually dominating (`DomEquiv`). -/
theorem fixedDesignKernelMSE_domEquiv_primal (d m : ℕ) :
    DomEquiv (fixedDesignKernelMSEFamily d m).toClaimSpec
      (fixedDesignMSEFamily d m).toClaimSpec :=
  fixedDesignKernelMSEClaim_domEquiv_primal d m

end OpenTheory.Theorems.Generalization.KernelRidge
