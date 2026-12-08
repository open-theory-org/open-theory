import Theorems.Optimization.LocalSharpnessDescent
import Objects.Derived
import Objects.Optimizer.Spec
import Assumptions.Learner.Optimizer
import Assumptions.Joint
import Problems.Taxonomy
import Problems.Guarantees
import Problems.Dominance

/-! # Diagonal Preconditioned Descent, Anisotropic Sharpness Speedup & SignGD (`Theorems/Optimization/PreconditionedDescent.lean`)

Layer 5 (`Theorems.Optimization.PreconditionedDescent`) grounds diagonal preconditioning,
anisotropic sharpness dominance over scalar SGD, SignGD / normalized coordinate descent, and
preconditioned Polyak–Łojasiewicz (PL) geometric convergence directly onto our Layer 2–4 spine:
* **Canonical Layer 2–3 reuse**: reuses `Objects.Optimizer.realSign`,
  `Objects.Derived.{l1GradNorm, sharpnessL1, AnisotropicSmoothAt, PreconditionedPL}`, and
  `Assumptions.Joint.{AnisotropicEmpSmooth, PreconditionedEmpPL}` (`S2-GAP-2`);
* **Setup-level empirical convergence (`empRisk_diag_precond_geometric_convergence`)**: lifts
  `Assumptions.Joint.AnisotropicEmpSmooth.diag_step_contraction` directly to multi-step geometric
  convergence on `Objects.Setup`;
* **First-class `Problems.TheoremFamily` records & kernel-checked dominance over scalar descent**:
  - `optimalDiagonalDescent_dominatesVia_adaptiveStepOptimal`:
    `optimalDiagonalDescentFamily ⪰ LocalSharpnessDescent.adaptiveStepOptimalFamily`;
  - `preconditionedPL_dominatesVia_scalarPL`:
    `preconditionedPLGeometricFamily ⪰ LocalSharpnessDescent.plTrajectoryGeometricFamily`.
-/

noncomputable section

open OpenTheory.Foundations.Optimization
open OpenTheory.Objects OpenTheory.Objects.Derived OpenTheory.Objects.Optimizer
open OpenTheory.Assumptions.Joint OpenTheory.Problems
open OpenTheory.Theorems.Optimization.LocalSharpnessDescent
open scoped BigOperators

namespace OpenTheory.Theorems.Optimization.PreconditionedDescent

variable {p : ℕ}

/-! ## 1. Coordinate-Wise Anisotropic Sharpness & Optimal Diagonal Preconditioning -/

/-- Diagonal preconditioned gradient step on `Parameters p` with coordinate-wise learning rates
`η : Fin p → ℝ` along gradient `g : Parameters p`:
`(preconditionedStep η u g) i = u i - η i * g i`. -/
def preconditionedStep (η : Fin p → ℝ) (u g : Parameters p) : Parameters p :=
  WithLp.toLp 2 (fun i => u i - η i * g i)

@[simp]
theorem preconditionedStep_apply (η : Fin p → ℝ) (u g : Parameters p) (i : Fin p) :
    preconditionedStep η u g i = u i - η i * g i :=
  rfl

/-- Constant-step `preconditionedStep` coincides identically with scalar Hilbert-space GD step. -/
theorem preconditionedStep_const (c : ℝ) (u g : Parameters p) :
    preconditionedStep (fun _ => c) u g = u - c • g := by
  ext i
  simp [preconditionedStep]

/-- Guaranteed one-step objective progress under coordinate-wise learning rates `η : Fin p → ℝ`
and coordinate-wise sharpness `S : Fin p → ℝ`. -/
def coordProgress (η S : Fin p → ℝ) (g : Parameters p) : ℝ :=
  ∑ i : Fin p, η i * (1 - η i * S i / 2) * (g i) ^ 2

/-- Optimal diagonal preconditioner `η_i = 1 / S_i` matched to each coordinate's sharpness. -/
def optimalDiagStep (S : Fin p → ℝ) : Fin p → ℝ :=
  fun i => 1 / S i

@[simp]
theorem optimalDiagStep_apply (S : Fin p → ℝ) (i : Fin p) :
    optimalDiagStep S i = 1 / S i :=
  rfl

/-- **Anisotropic Sharpness Descent Lemma**:
If `L : Parameters p → ℝ` satisfies the coordinate-wise quadratic upper bound with sharpness vector
`S : Fin p → ℝ` at `u` along `g`, then `preconditionedStep η u g` decreases `L` by at least
`coordProgress η S g`. -/
theorem anisotropic_sharpness_descent (L : Parameters p → ℝ) (u g : Parameters p)
    (η S : Fin p → ℝ)
    (hquad : L (preconditionedStep η u g) ≤
      L u - ∑ i : Fin p, η i * (g i) ^ 2 + (1 / 2) * ∑ i : Fin p, S i * (η i) ^ 2 * (g i) ^ 2) :
    L (preconditionedStep η u g) ≤ L u - coordProgress η S g := by
  have hcombine :
      ∑ i : Fin p, η i * (g i) ^ 2 =
        (1 / 2) * ∑ i : Fin p, S i * (η i) ^ 2 * (g i) ^ 2 + coordProgress η S g := by
    unfold coordProgress
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  linarith

/-- Direct bridge from `Objects.Derived.AnisotropicSmoothAt` to `anisotropic_sharpness_descent`. -/
theorem anisotropic_sharpness_descent_of_smoothAt (L : Parameters p → ℝ) (u g : Parameters p)
    (η S : Fin p → ℝ) (hsmooth : AnisotropicSmoothAt L u g S) :
    L (preconditionedStep η u g) ≤ L u - coordProgress η S g :=
  anisotropic_sharpness_descent L u g η S (hsmooth η)

/-- Under positive coordinate-wise sharpness `∀ i, 0 < S i`, `optimalDiagStep S` achieves
guaranteed progress `∑ i : Fin p, (g i)² / (2 * S i)`. -/
theorem optimal_diagonal_progress_eq (S : Fin p → ℝ) (g : Parameters p)
    (hS : ∀ i, 0 < S i) :
    coordProgress (optimalDiagStep S) S g = ∑ i : Fin p, (g i) ^ 2 / (2 * S i) := by
  unfold coordProgress optimalDiagStep
  refine Finset.sum_congr rfl fun i _ => ?_
  have hSi : S i ≠ 0 := ne_of_gt (hS i)
  field_simp [hSi]
  ring

/-- Optimal one-step diagonal preconditioned loss drop:
`L (preconditionedStep (optimalDiagStep S) u g) ≤ L u - ∑ i, (g i)² / (2 * S i)`. -/
theorem optimal_diagonal_descent_drop (L : Parameters p → ℝ) (u g : Parameters p)
    (S : Fin p → ℝ) (hS : ∀ i, 0 < S i)
    (hquad : L (preconditionedStep (optimalDiagStep S) u g) ≤
      L u - ∑ i : Fin p, optimalDiagStep S i * (g i) ^ 2 +
        (1 / 2) * ∑ i : Fin p, S i * (optimalDiagStep S i) ^ 2 * (g i) ^ 2) :
    L (preconditionedStep (optimalDiagStep S) u g) ≤
      L u - ∑ i : Fin p, (g i) ^ 2 / (2 * S i) := by
  have hdesc := anisotropic_sharpness_descent L u g (optimalDiagStep S) S hquad
  rwa [optimal_diagonal_progress_eq S g hS] at hdesc

/-- **Coordinate-Wise Completion of Squares**:
The progress suboptimality gap relative to `optimalDiagStep S` is an exact sum of squares. -/
theorem coordProgress_sub_eq_sum_sq (η S : Fin p → ℝ) (g : Parameters p)
    (hS : ∀ i, 0 < S i) :
    coordProgress (optimalDiagStep S) S g - coordProgress η S g =
      ∑ i : Fin p, (S i / 2) * (η i - 1 / S i) ^ 2 * (g i) ^ 2 := by
  unfold coordProgress optimalDiagStep
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hSi : S i ≠ 0 := ne_of_gt (hS i)
  field_simp [hSi]
  ring

/-- **Global Optimality of the Diagonal Sharpness Preconditioner**:
For any positive sharpness vector `S` and any coordinate step vector `η`, `optimalDiagStep S`
achieves at least as much guaranteed progress as `η`. -/
theorem optimal_diagonal_maximizes_progress (η S : Fin p → ℝ) (g : Parameters p)
    (hS : ∀ i, 0 < S i) :
    coordProgress η S g ≤ coordProgress (optimalDiagStep S) S g := by
  have hdiff := coordProgress_sub_eq_sum_sq η S g hS
  have hnonneg : 0 ≤ ∑ i : Fin p, (S i / 2) * (η i - 1 / S i) ^ 2 * (g i) ^ 2 := by
    refine Finset.sum_nonneg fun i _ => ?_
    have hSi : 0 < S i := hS i
    positivity
  linarith

/-! ## 2. Exact Dominance & Speedup Over Scalar SGD -/

/-- Guaranteed one-step progress of conservative scalar SGD with step size `1 / S_max`. -/
def scalarMaxProgress (S_max : ℝ) (g : Parameters p) : ℝ :=
  ∑ i : Fin p, (g i) ^ 2 / (2 * S_max)

/-- Conservative scalar SGD progress equals `‖g‖² / (2 * S_max)`. -/
theorem scalar_progress_eq (S_max : ℝ) (g : Parameters p) :
    scalarMaxProgress S_max g = ‖g‖ ^ 2 / (2 * S_max) := by
  unfold scalarMaxProgress
  rw [parameters_norm_sq, Finset.sum_div]

/-- At constant sharpness `fun _ => S_max` (`S_max ≠ 0`), `coordProgress` with scalar step
`fun _ => 1 / S_max` equals `‖g‖² / (2 * S_max)`. -/
theorem coordProgress_scalar_max_eq (S_max : ℝ) (g : Parameters p) (hS_max : S_max ≠ 0) :
    coordProgress (fun _ => 1 / S_max) (fun _ => S_max) g = ‖g‖ ^ 2 / (2 * S_max) := by
  rw [← scalar_progress_eq]
  unfold coordProgress scalarMaxProgress
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp [hS_max]
  ring

/-- **Exact Algebraic Speedup Gap Over Conservative Scalar SGD**. -/
theorem diagonal_vs_scalar_max_gap_eq (S : Fin p → ℝ) (S_max : ℝ) (g : Parameters p)
    (hS : ∀ i, 0 < S i) (hS_max : 0 < S_max) :
    coordProgress (optimalDiagStep S) S g - scalarMaxProgress S_max g =
      ∑ i : Fin p, ((S_max - S i) / (2 * S i * S_max)) * (g i) ^ 2 := by
  unfold scalarMaxProgress
  rw [optimal_diagonal_progress_eq S g hS, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hSi : S i ≠ 0 := ne_of_gt (hS i)
  have hSm : S_max ≠ 0 := ne_of_gt hS_max
  field_simp [hSi, hSm]

/-- **Dominance of Diagonal Preconditioning Over Conservative Scalar SGD**:
Whenever `0 < S i ≤ S_max` for all `i`, optimal diagonal preconditioning achieves at least as
much progress as conservative scalar SGD. -/
theorem diagonal_dominates_scalar_sgd (S : Fin p → ℝ) (S_max : ℝ) (g : Parameters p)
    (hS : ∀ i, 0 < S i) (hS_le : ∀ i, S i ≤ S_max) (hS_max : 0 < S_max) :
    scalarMaxProgress S_max g ≤ coordProgress (optimalDiagStep S) S g := by
  have hgap := diagonal_vs_scalar_max_gap_eq S S_max g hS hS_max
  have hnonneg : 0 ≤ ∑ i : Fin p, ((S_max - S i) / (2 * S i * S_max)) * (g i) ^ 2 := by
    refine Finset.sum_nonneg fun i _ => ?_
    have hSi : 0 < S i := hS i
    have hsub : 0 ≤ S_max - S i := sub_nonneg.mpr (hS_le i)
    positivity
  linarith

/-- **Strict Speedup of Diagonal Preconditioning Under Anisotropic Curvature**:
If `0 < S i ≤ S_max` for all `i` and some active coordinate `i₀` has `S i₀ < S_max` and `g i₀ ≠ 0`,
optimal diagonal preconditioning strictly beats conservative scalar SGD. -/
theorem diagonal_strictly_beats_scalar_sgd (S : Fin p → ℝ) (S_max : ℝ) (g : Parameters p)
    (hS : ∀ i, 0 < S i) (hS_le : ∀ i, S i ≤ S_max)
    (i₀ : Fin p) (hi₀_lt : S i₀ < S_max) (hgi₀ : g i₀ ≠ 0) :
    scalarMaxProgress S_max g < coordProgress (optimalDiagStep S) S g := by
  have hS_max : 0 < S_max := (hS i₀).trans hi₀_lt
  have hgap := diagonal_vs_scalar_max_gap_eq S S_max g hS hS_max
  have hterm_nonneg : ∀ i ∈ Finset.univ,
      0 ≤ ((S_max - S i) / (2 * S i * S_max)) * (g i) ^ 2 := by
    intro i _
    have hSi : 0 < S i := hS i
    have hsub : 0 ≤ S_max - S i := sub_nonneg.mpr (hS_le i)
    positivity
  have hterm_pos : 0 < ((S_max - S i₀) / (2 * S i₀ * S_max)) * (g i₀) ^ 2 := by
    have hSi₀ : 0 < S i₀ := hS i₀
    have hsub : 0 < S_max - S i₀ := sub_pos.mpr hi₀_lt
    have hg2 : 0 < (g i₀) ^ 2 := sq_pos_of_ne_zero hgi₀
    positivity
  have hsum_pos : 0 < ∑ i : Fin p, ((S_max - S i) / (2 * S i * S_max)) * (g i) ^ 2 :=
    Finset.sum_pos' hterm_nonneg ⟨i₀, Finset.mem_univ i₀, hterm_pos⟩
  linarith

/-- **Dominance Over Every Scalar Step Size**: under coordinate-wise sharpness `S`,
`optimalDiagStep S` beats any constant scalar step `fun _ => η` with exact quadratic gap. -/
theorem diagonal_dominates_any_scalar_step (η : ℝ) (S : Fin p → ℝ) (g : Parameters p)
    (hS : ∀ i, 0 < S i) :
    coordProgress (fun _ => η) S g ≤ coordProgress (optimalDiagStep S) S g ∧
      coordProgress (optimalDiagStep S) S g - coordProgress (fun _ => η) S g =
        ∑ i : Fin p, (S i / 2) * (η - 1 / S i) ^ 2 * (g i) ^ 2 :=
  ⟨optimal_diagonal_maximizes_progress (fun _ => η) S g hS,
    coordProgress_sub_eq_sum_sq (fun _ => η) S g hS⟩

/-! ## 3. SignGD / Normalized Coordinate Descent (Reusing `Objects.Optimizer.realSign` & `Objects.Derived`) -/

/-- SignGD update on `Parameters p` with scalar step size `η : ℝ` using canonical
`Objects.Optimizer.realSign`. -/
def signStep (η : ℝ) (u g : Parameters p) : Parameters p :=
  WithLp.toLp 2 (fun i => u i - η * realSign (g i))

@[simp]
theorem signStep_apply (η : ℝ) (u g : Parameters p) (i : Fin p) :
    signStep η u g i = u i - η * realSign (g i) :=
  rfl

/-- Effective coordinate-wise learning rates `η / |g i|` realizing `signStep` as
`preconditionedStep`. -/
def signStepVec (η : ℝ) (g : Parameters p) : Fin p → ℝ :=
  fun i => if g i = 0 then 0 else η / |g i|

/-- Key coordinate identity: `signStepVec η g i * g i = η * realSign (g i)` for all `i`. -/
theorem signStepVec_mul_grad (η : ℝ) (g : Parameters p) (i : Fin p) :
    signStepVec η g i * g i = η * realSign (g i) := by
  unfold signStepVec realSign
  split_ifs with hzero hpos hneg hpos2 hneg2
  · linarith
  · linarith
  · ring
  · rw [abs_of_pos hpos2]
    field_simp [hzero]
  · rw [abs_of_neg hneg2]
    field_simp [hzero]
  · exfalso
    exact hzero (by linarith)

/-- **SignGD is a Diagonal Preconditioned Step**: SignGD with step size `η` equals
`preconditionedStep (signStepVec η g) u g`. -/
theorem signStep_eq_preconditionedStep (η : ℝ) (u g : Parameters p) :
    signStep η u g = preconditionedStep (signStepVec η g) u g := by
  ext i
  simp [signStep, preconditionedStep, signStepVec_mul_grad]

/-- Linear progress of a SignGD step along `g` equals `η * Objects.Derived.l1GradNorm (g ·)`. -/
theorem signGD_progress_eq (η : ℝ) (g : Parameters p) :
    (∑ i : Fin p, η * realSign (g i) * g i) = η * l1GradNorm (fun i => g i) := by
  unfold l1GradNorm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc]
  congr 1
  unfold realSign
  split_ifs with hpos hneg
  · rw [one_mul, abs_of_pos hpos]
  · rw [neg_one_mul, abs_of_neg hneg]
  · have hx : g i = 0 := by linarith
    simp [hx]

/-- **SignGD Descent Bound** governed by `Objects.Derived.{l1GradNorm, sharpnessL1}`:
`L (signStep η u g) ≤ L u - η * l1GradNorm g + (η² / 2) * sharpnessL1 S`. -/
theorem signGD_descent (L : Parameters p → ℝ) (u g : Parameters p)
    (η : ℝ) (S : Fin p → ℝ) (hS : ∀ i, 0 ≤ S i)
    (hquad : L (signStep η u g) ≤
      L u - ∑ i : Fin p, η * realSign (g i) * g i +
        (1 / 2) * ∑ i : Fin p, S i * (η * realSign (g i)) ^ 2) :
    L (signStep η u g) ≤
      L u - η * l1GradNorm (fun i => g i) + (η ^ 2 / 2) * sharpnessL1 S := by
  rw [signGD_progress_eq] at hquad
  have hcurv :
      (1 / 2) * ∑ i : Fin p, S i * (η * realSign (g i)) ^ 2 ≤
        (η ^ 2 / 2) * sharpnessL1 S := by
    unfold sharpnessL1
    have hfactor :
        (1 / 2) * ∑ i : Fin p, S i * (η * realSign (g i)) ^ 2 =
          (η ^ 2 / 2) * ∑ i : Fin p, S i * (realSign (g i)) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hfactor]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine Finset.sum_le_sum fun i _ => ?_
    have hsq1 : (realSign (g i)) ^ 2 ≤ 1 := by
      unfold realSign; split_ifs <;> norm_num
    have h1 := mul_le_mul_of_nonneg_left hsq1 (hS i)
    linarith
  linarith

/-- SignGD descent derived directly from `Objects.Derived.AnisotropicSmoothAt` via
`signStep_eq_preconditionedStep`. -/
theorem signGD_descent_from_anisotropic (L : Parameters p → ℝ) (u g : Parameters p)
    (η : ℝ) (S : Fin p → ℝ) (hS : ∀ i, 0 ≤ S i)
    (hsmooth : AnisotropicSmoothAt L u g S) :
    L (signStep η u g) ≤
      L u - η * l1GradNorm (fun i => g i) + (η ^ 2 / 2) * sharpnessL1 S := by
  have hquad := hsmooth (signStepVec η g)
  change L (preconditionedStep (signStepVec η g) u g) ≤ _ at hquad
  rw [← signStep_eq_preconditionedStep] at hquad
  apply signGD_descent L u g η S hS
  have hlin :
      (∑ i : Fin p, signStepVec η g i * (g i) ^ 2) =
        ∑ i : Fin p, η * realSign (g i) * g i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    calc
      signStepVec η g i * (g i) ^ 2
        = (signStepVec η g i * g i) * g i := by ring
      _ = η * realSign (g i) * g i := by rw [signStepVec_mul_grad]
  have hcurv :
      (∑ i : Fin p, S i * (signStepVec η g i) ^ 2 * (g i) ^ 2) =
        ∑ i : Fin p, S i * (η * realSign (g i)) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    calc
      S i * (signStepVec η g i) ^ 2 * (g i) ^ 2
        = S i * (signStepVec η g i * g i) ^ 2 := by ring
      _ = S i * (η * realSign (g i)) ^ 2 := by rw [signStepVec_mul_grad]
  linarith

/-- Optimal SignGD learning rate `l1GradNorm g / sharpnessL1 S`. -/
def optimalSignLR (S : Fin p → ℝ) (g : Parameters p) : ℝ :=
  l1GradNorm (fun i => g i) / sharpnessL1 S

/-- **Optimal SignGD One-Step Loss Drop**: choosing `η = optimalSignLR S g` guarantees a one-step
loss reduction of at least `(l1GradNorm g)² / (2 * sharpnessL1 S)`. -/
theorem signGD_optimal_lr_drop (L : Parameters p → ℝ) (u g : Parameters p)
    (S : Fin p → ℝ) (hS : ∀ i, 0 ≤ S i) (hS_sum : 0 < sharpnessL1 S)
    (hquad : L (signStep (optimalSignLR S g) u g) ≤
      L u - ∑ i : Fin p, optimalSignLR S g * realSign (g i) * g i +
        (1 / 2) * ∑ i : Fin p, S i * (optimalSignLR S g * realSign (g i)) ^ 2) :
    L (signStep (optimalSignLR S g) u g) ≤
      L u - (l1GradNorm (fun i => g i)) ^ 2 / (2 * sharpnessL1 S) := by
  have hdesc := signGD_descent L u g (optimalSignLR S g) S hS hquad
  have hne : sharpnessL1 S ≠ 0 := ne_of_gt hS_sum
  have hid :
      L u - optimalSignLR S g * l1GradNorm (fun i => g i) +
          (optimalSignLR S g ^ 2 / 2) * sharpnessL1 S =
        L u - (l1GradNorm (fun i => g i)) ^ 2 / (2 * sharpnessL1 S) := by
    unfold optimalSignLR
    field_simp [hne]
    ring
  linarith

/-- **SignGD Strictly Beats Conservative Scalar SGD on Dense Gradients**. -/
theorem signGD_strictly_beats_scalar_sgd (S : Fin p → ℝ) (S_max : ℝ) (g : Parameters p)
    (h_dense : ‖g‖ ^ 2 / S_max < (l1GradNorm (fun i => g i)) ^ 2 / sharpnessL1 S) :
    scalarMaxProgress S_max g < (l1GradNorm (fun i => g i)) ^ 2 / (2 * sharpnessL1 S) := by
  rw [scalar_progress_eq]
  have h1 : ‖g‖ ^ 2 / (2 * S_max) = (‖g‖ ^ 2 / S_max) / 2 := by ring
  have h2 : (l1GradNorm (fun i => g i)) ^ 2 / (2 * sharpnessL1 S) =
      ((l1GradNorm (fun i => g i)) ^ 2 / sharpnessL1 S) / 2 := by ring
  linarith

/-! ## 4. Preconditioned PL Geometric Convergence & `Objects.Setup` Grounding -/

/-- **One-Step Preconditioned PL Contraction**: under positive coordinate-wise sharpness `S` and
preconditioned PL `2 * μ_P * (L u - floor) ≤ ∑ i, (g i)² / S i`, optimal diagonal preconditioning
contracts `L u - floor` by `1 - μ_P`. -/
theorem preconditioned_pl_one_step_contraction (L : Parameters p → ℝ) (u g : Parameters p)
    (S : Fin p → ℝ) (floor μ_P : ℝ)
    (hS : ∀ i, 0 < S i)
    (hquad : L (preconditionedStep (optimalDiagStep S) u g) ≤
      L u - ∑ i : Fin p, optimalDiagStep S i * (g i) ^ 2 +
        (1 / 2) * ∑ i : Fin p, S i * (optimalDiagStep S i) ^ 2 * (g i) ^ 2)
    (hPL : 2 * μ_P * (L u - floor) ≤ ∑ i : Fin p, (g i) ^ 2 / S i) :
    L (preconditionedStep (optimalDiagStep S) u g) - floor ≤ (1 - μ_P) * (L u - floor) := by
  have hdrop := optimal_diagonal_descent_drop L u g S hS hquad
  have hsum_half :
      (∑ i : Fin p, (g i) ^ 2 / (2 * S i)) =
        (1 / 2) * ∑ i : Fin p, (g i) ^ 2 / S i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  linarith

/-- **Preconditioned PL Geometric Convergence**: along any optimal diagonal preconditioned
trajectory with `μ_P ≤ 1`, `L (u T) - floor ≤ (1 - μ_P)^T * (L (u 0) - floor)`. -/
theorem preconditioned_pl_geometric_convergence (L : Parameters p → ℝ)
    (u g : ℕ → Parameters p) (S : Fin p → ℝ) (floor μ_P : ℝ)
    (hS : ∀ i, 0 < S i) (hμ_le : μ_P ≤ 1)
    (hstep : ∀ t, u (t + 1) = preconditionedStep (optimalDiagStep S) (u t) (g t))
    (hquad : ∀ t, L (preconditionedStep (optimalDiagStep S) (u t) (g t)) ≤
      L (u t) - ∑ i : Fin p, optimalDiagStep S i * (g t i) ^ 2 +
        (1 / 2) * ∑ i : Fin p, S i * (optimalDiagStep S i) ^ 2 * (g t i) ^ 2)
    (hPL : ∀ t, 2 * μ_P * (L (u t) - floor) ≤ ∑ i : Fin p, (g t i) ^ 2 / S i)
    (T : ℕ) :
    L (u T) - floor ≤ (1 - μ_P) ^ T * (L (u 0) - floor) := by
  have hrate_nonneg : 0 ≤ 1 - μ_P := sub_nonneg.mpr hμ_le
  induction T with
  | zero => simp
  | succ t ih =>
    have hone := preconditioned_pl_one_step_contraction L (u t) (g t) S floor μ_P
      hS (hquad t) (hPL t)
    rw [← hstep t] at hone
    calc
      L (u (t + 1)) - floor
        ≤ (1 - μ_P) * (L (u t) - floor) := hone
      _ ≤ (1 - μ_P) * ((1 - μ_P) ^ t * (L (u 0) - floor)) :=
        mul_le_mul_of_nonneg_left ih hrate_nonneg
      _ = (1 - μ_P) ^ (t + 1) * (L (u 0) - floor) := by
        rw [pow_succ', mul_assoc]

/-- **Canonical `Objects.Setup` Multi-Step Preconditioned PL Convergence**: lifts
`Assumptions.Joint.AnisotropicEmpSmooth` + `PreconditionedEmpPL` directly onto empirical risk
`realEmpRisk s d` along any diagonal-preconditioned trajectory with certified gradients. -/
theorem empRisk_diag_precond_geometric_convergence
    {X Y O U T D : Type*} [Zero T] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] [MeasurableSpace D] {n : ℕ}
    (s : Setup X Y O (Parameters p) U T D) (d : Fin n → X × Y)
    (S : Fin p → ℝ) (μ_P floor : ℝ) (u g : ℕ → Parameters p)
    (hS : ∀ i, 0 < S i) (hμ_le : μ_P ≤ 1)
    (hsmooth : AnisotropicEmpSmooth S s d)
    (hpl : PreconditionedEmpPL S μ_P floor s d)
    (hg : ∀ t, HasParamGrad (realEmpRisk s d) (g t) (u t))
    (hstep : ∀ t, u (t + 1) = preconditionedStep (optimalDiagStep S) (u t) (g t))
    (k : ℕ) :
    realEmpRisk s d (u k) - floor ≤ (1 - μ_P) ^ k * (realEmpRisk s d (u 0) - floor) := by
  refine preconditioned_pl_geometric_convergence (realEmpRisk s d) u g S floor μ_P
    hS hμ_le hstep (fun t => ?_) (fun t => hpl (u t) (g t) (hg t)) k
  exact hsmooth (u t) (g t) (hg t) (optimalDiagStep S)

/-! ## 5. First-Class `TheoremFamily` Records & Kernel-Checked `PreconditionedDescent ⪰ LocalSharpnessDescent` -/

/-- Setup record for one-step optimal diagonal preconditioned descent on `Parameters p`. -/
structure DiagonalDescentInstance (p : ℕ) where
  L : Parameters p → ℝ
  u : Parameters p
  g : Parameters p
  S : Fin p → ℝ

/-- Admissible region for `DiagonalDescentInstance`. -/
def diagonalDescentRegion (p : ℕ) : Set (DiagonalDescentInstance p) :=
  {s | (∀ i, 0 < s.S i) ∧
    s.L (preconditionedStep (optimalDiagStep s.S) s.u s.g) ≤
      s.L s.u - ∑ i : Fin p, optimalDiagStep s.S i * (s.g i) ^ 2 +
        (1 / 2) * ∑ i : Fin p, s.S i * (optimalDiagStep s.S i) ^ 2 * (s.g i) ^ 2}

/-- First-class `TheoremFamily` packaging `optimal_diagonal_descent_drop`. -/
def optimalDiagonalDescentFamily (p : ℕ) : TheoremFamily (DiagonalDescentInstance p) where
  region := diagonalDescentRegion p
  conclusion := fun s =>
    s.L (preconditionedStep (optimalDiagStep s.S) s.u s.g) ≤
      s.L s.u - ∑ i : Fin p, (s.g i) ^ 2 / (2 * s.S i)
  family := .optimization
  signature := {
    observable := .optimization
    operator := .valueBound
    quantifier := .deterministic
    modality := .upper
  }
  proved := fun s hs => optimal_diagonal_descent_drop s.L s.u s.g s.S hs.1 hs.2

/-- Isotropic embedding of scalar `AdaptiveStepInstance p` into `DiagonalDescentInstance p`. -/
def embedAdaptiveToDiagonal (s : AdaptiveStepInstance p) : DiagonalDescentInstance p where
  L := s.L
  u := s.u
  g := s.g
  S := fun _ => s.S_loc

/-- **Kernel-checked dominance (`PreconditionedDescent ⪰ LocalSharpnessDescent`, one-step)**:
optimal diagonal preconditioned descent (`optimalDiagonalDescentFamily`) dominates scalar
local-sharpness adaptive descent (`LocalSharpnessDescent.adaptiveStepOptimalFamily`) via
the isotropic embedding `embedAdaptiveToDiagonal`. -/
theorem optimalDiagonalDescent_dominatesVia_adaptiveStepOptimal (p : ℕ) :
    DominatesVia (embedAdaptiveToDiagonal (p := p))
      (optimalDiagonalDescentFamily p).toClaimSpec
      (adaptiveStepOptimalFamily p).toClaimSpec := by
  refine ⟨fun s hs => ?_, fun s _ hdiag => ?_⟩
  · refine ⟨fun _ => hs.1, ?_⟩
    have hstep : preconditionedStep (optimalDiagStep (fun _ : Fin p => s.S_loc)) s.u s.g =
        s.u - localAdaptiveStep s.S_loc • s.g :=
      preconditionedStep_const (1 / s.S_loc) s.u s.g
    have hlin : (∑ i : Fin p, optimalDiagStep (fun _ : Fin p => s.S_loc) i * (s.g i) ^ 2) =
        localAdaptiveStep s.S_loc * ‖s.g‖ ^ 2 := by
      simp only [optimalDiagStep, localAdaptiveStep, parameters_norm_sq, Finset.mul_sum]
    have hquad : (1 / 2) * (∑ i : Fin p, s.S_loc * (optimalDiagStep (fun _ : Fin p => s.S_loc) i) ^ 2 *
        (s.g i) ^ 2) = (s.S_loc / 2) * localAdaptiveStep s.S_loc ^ 2 * ‖s.g‖ ^ 2 := by
      rw [parameters_norm_sq, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [optimalDiagStep, localAdaptiveStep]
      ring
    dsimp only [embedAdaptiveToDiagonal]
    rw [hstep, hlin, hquad]
    exact hs.2
  · have hstep : preconditionedStep (optimalDiagStep (fun _ : Fin p => s.S_loc)) s.u s.g =
        s.u - localAdaptiveStep s.S_loc • s.g :=
      preconditionedStep_const (1 / s.S_loc) s.u s.g
    have hsum : (∑ i : Fin p, (s.g i) ^ 2 / (2 * s.S_loc)) = ‖s.g‖ ^ 2 / (2 * s.S_loc) :=
      scalar_progress_eq s.S_loc s.g
    change s.L (s.u - localAdaptiveStep s.S_loc • s.g) ≤ s.L s.u - ‖s.g‖ ^ 2 / (2 * s.S_loc)
    rw [← hstep, ← hsum]
    exact hdiag

/-- Setup record for preconditioned PL geometric convergence on `Parameters p`. -/
structure PreconditionedPLInstance (p : ℕ) where
  L : Parameters p → ℝ
  u : ℕ → Parameters p
  g : ℕ → Parameters p
  S : Fin p → ℝ
  floor : ℝ
  μ_P : ℝ
  T : ℕ

/-- Admissible region for `PreconditionedPLInstance`. -/
def preconditionedPLRegion (p : ℕ) : Set (PreconditionedPLInstance p) :=
  {s | (∀ i, 0 < s.S i) ∧ s.μ_P ≤ 1 ∧
    (∀ t, s.u (t + 1) = preconditionedStep (optimalDiagStep s.S) (s.u t) (s.g t)) ∧
    (∀ t, s.L (preconditionedStep (optimalDiagStep s.S) (s.u t) (s.g t)) ≤
      s.L (s.u t) - ∑ i : Fin p, optimalDiagStep s.S i * (s.g t i) ^ 2 +
        (1 / 2) * ∑ i : Fin p, s.S i * (optimalDiagStep s.S i) ^ 2 * (s.g t i) ^ 2) ∧
    (∀ t, 2 * s.μ_P * (s.L (s.u t) - s.floor) ≤ ∑ i : Fin p, (s.g t i) ^ 2 / s.S i)}

/-- First-class `TheoremFamily` packaging `preconditioned_pl_geometric_convergence`. -/
def preconditionedPLGeometricFamily (p : ℕ) : TheoremFamily (PreconditionedPLInstance p) where
  region := preconditionedPLRegion p
  conclusion := fun s =>
    s.L (s.u s.T) - s.floor ≤ (1 - s.μ_P) ^ s.T * (s.L (s.u 0) - s.floor)
  family := .optimization
  signature := {
    observable := .optimization
    operator := .valueBound
    quantifier := .deterministic
    modality := .upper
  }
  proved := fun s hs => by
    rcases hs with ⟨hS, hμ_le, hstep, hquad, hPL⟩
    exact preconditioned_pl_geometric_convergence s.L s.u s.g s.S s.floor s.μ_P
      hS hμ_le hstep hquad hPL s.T

/-- Isotropic embedding of scalar `PLTrajectoryInstance p` into `PreconditionedPLInstance p`
with constant sharpness `fun _ => s.S_max` and preconditioned PL constant `μ_P = s.μ / s.S_max`. -/
def embedScalarPLToPreconditioned (s : PLTrajectoryInstance p) : PreconditionedPLInstance p where
  L := s.L
  u := s.u
  g := s.g
  S := fun _ => s.S_max
  floor := s.floor
  μ_P := s.μ / s.S_max
  T := s.T

/-- **Kernel-checked dominance (`PreconditionedDescent ⪰ LocalSharpnessDescent`, trajectory PL)**:
preconditioned PL geometric convergence (`preconditionedPLGeometricFamily`) dominates scalar
PL trajectory geometric convergence (`LocalSharpnessDescent.plTrajectoryGeometricFamily`) via
`embedScalarPLToPreconditioned`. -/
theorem preconditionedPL_dominatesVia_scalarPL (p : ℕ) :
    DominatesVia (embedScalarPLToPreconditioned (p := p))
      (preconditionedPLGeometricFamily p).toClaimSpec
      (plTrajectoryGeometricFamily p).toClaimSpec := by
  refine ⟨fun s hs => ?_, fun _ _ hpl => hpl⟩
  rcases hs with ⟨hμ, hμ_le, _, hstep_eq, hquad, hPL⟩
  have hS_pos : 0 < s.S_max := hμ.trans_le hμ_le
  refine ⟨fun _ => hS_pos, (div_le_one hS_pos).mpr hμ_le, fun t => ?_, fun t => ?_, fun t => ?_⟩
  · dsimp only [embedScalarPLToPreconditioned]
    rw [hstep_eq t]
    exact (preconditionedStep_const (1 / s.S_max) (s.u t) (s.g t)).symm
  · have hstep : preconditionedStep (optimalDiagStep (fun _ : Fin p => s.S_max)) (s.u t) (s.g t) =
        s.u t - localAdaptiveStep s.S_max • s.g t :=
      preconditionedStep_const (1 / s.S_max) (s.u t) (s.g t)
    have hlin : (∑ i : Fin p, optimalDiagStep (fun _ : Fin p => s.S_max) i * (s.g t i) ^ 2) =
        localAdaptiveStep s.S_max * ‖s.g t‖ ^ 2 := by
      simp only [optimalDiagStep, localAdaptiveStep, parameters_norm_sq, Finset.mul_sum]
    have hquad_eq : (1 / 2) * (∑ i : Fin p, s.S_max *
        (optimalDiagStep (fun _ : Fin p => s.S_max) i) ^ 2 * (s.g t i) ^ 2) =
        (s.S_max / 2) * localAdaptiveStep s.S_max ^ 2 * ‖s.g t‖ ^ 2 := by
      rw [parameters_norm_sq, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [optimalDiagStep, localAdaptiveStep]
      ring
    dsimp only [embedScalarPLToPreconditioned]
    rw [hstep, hlin, hquad_eq]
    exact hquad t
  · dsimp only [embedScalarPLToPreconditioned]
    have hsum : (∑ i : Fin p, (s.g t i) ^ 2 / s.S_max) = ‖s.g t‖ ^ 2 / s.S_max := by
      rw [parameters_norm_sq, Finset.sum_div]
    rw [hsum]
    have hdiv : (2 * s.μ * (s.L (s.u t) - s.floor)) / s.S_max ≤ ‖s.g t‖ ^ 2 / s.S_max :=
      div_le_div_of_nonneg_right (hPL t) hS_pos.le
    calc 2 * (s.μ / s.S_max) * (s.L (s.u t) - s.floor)
        = (2 * s.μ * (s.L (s.u t) - s.floor)) / s.S_max := by ring
      _ ≤ ‖s.g t‖ ^ 2 / s.S_max := hdiv

/-- Setup record for SignGD optimal one-step descent on `Parameters p`. -/
structure SignGDInstance (p : ℕ) where
  L : Parameters p → ℝ
  u : Parameters p
  g : Parameters p
  S : Fin p → ℝ

/-- First-class `TheoremFamily` packaging `signGD_optimal_lr_drop`. -/
def signGDOptimalDropFamily (p : ℕ) : TheoremFamily (SignGDInstance p) where
  region := {s | (∀ i, 0 ≤ s.S i) ∧ 0 < sharpnessL1 s.S ∧
    s.L (signStep (optimalSignLR s.S s.g) s.u s.g) ≤
      s.L s.u - ∑ i : Fin p, optimalSignLR s.S s.g * realSign (s.g i) * s.g i +
        (1 / 2) * ∑ i : Fin p, s.S i * (optimalSignLR s.S s.g * realSign (s.g i)) ^ 2}
  conclusion := fun s =>
    s.L (signStep (optimalSignLR s.S s.g) s.u s.g) ≤
      s.L s.u - (l1GradNorm (fun i => s.g i)) ^ 2 / (2 * sharpnessL1 s.S)
  family := .optimization
  signature := {
    observable := .optimization
    operator := .valueBound
    quantifier := .deterministic
    modality := .upper
  }
  proved := fun s hs => signGD_optimal_lr_drop s.L s.u s.g s.S hs.1 hs.2.1 hs.2.2

end OpenTheory.Theorems.Optimization.PreconditionedDescent
