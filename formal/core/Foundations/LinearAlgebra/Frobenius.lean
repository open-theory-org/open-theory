import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Dimensional Frobenius Inner Product and Norm Geometry

Pure Layer 1 (`Foundations.LinearAlgebra`) Frobenius geometry for matrix-shaped maps `Y → J → ℝ`
and Mathlib `Matrix m n ℝ`, shared across empirical ridge GD, spectral GD, coupled matrix
factorization, and in-context linear self-attention:

* `frobInner`, `frobNormSq`: bilinear Frobenius inner product and squared Frobenius norm on
  `Y → J → ℝ` (directly applicable to `Matrix Y J ℝ`);
* Positivity, definiteness, symmetry, bilinearity, polarization/expansion (`frobNormSq_add_eq`,
  `frobNormSq_sub_eq`), Cauchy–Schwarz (`frobInner_sq_le`, `abs_frobInner_le`), triangle
  inequalities (`sqrt_frobNormSq_add_le`, `sqrt_frobNormSq_sub_le`, `sqrt_frobNormSq_triangle`,
  `frobNormSq_three_add_le`), outer-product factorization (`frobNormSq_outer`), and row-wise
  dot-product bounds (`rowDot_sq_sum_le`, `abs_rowDot_le`, `oneHot_indicator_normSq`);
* Matrix specializations: `vecDot`, `frobInner_matrix_eq_trace`, `frobNormSq_matrix_eq_trace`,
  `frobNormSq_matrix_one`, `frobNormSq_matrix_smul`, `updateEntry`, `updateEntry_self`.
-/

noncomputable section

open Finset Matrix
open scoped BigOperators Classical

namespace OpenTheory.Foundations.LinearAlgebra

section FunctionMatrixFrobenius

variable {Y J : Type*} [Fintype Y] [Fintype J]

/-- Frobenius inner product `⟪A, B⟫_F = ∑ y, ∑ j, A y j * B y j` on `Y → J → ℝ`. -/
def frobInner (A B : Y → J → ℝ) : ℝ :=
  ∑ y : Y, ∑ j : J, A y j * B y j

/-- Squared Frobenius norm `‖A‖_F² = ∑ y, ∑ j, (A y j)²` on `Y → J → ℝ`. -/
def frobNormSq (A : Y → J → ℝ) : ℝ :=
  ∑ y : Y, ∑ j : J, (A y j) ^ 2

theorem frobNormSq_nonneg (A : Y → J → ℝ) : 0 ≤ frobNormSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem frobNormSq_eq_zero_iff (A : Y → J → ℝ) : frobNormSq A = 0 ↔ A = 0 := by
  constructor
  · intro h
    funext y j
    have hy := (Finset.sum_eq_zero_iff_of_nonneg (fun y' _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp h y (Finset.mem_univ y)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ => sq_nonneg (A y j'))).mp hy
      j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hj
  · rintro rfl
    unfold frobNormSq
    simp

theorem frobNormSq_zero : frobNormSq (0 : Y → J → ℝ) = 0 :=
  (frobNormSq_eq_zero_iff (0 : Y → J → ℝ)).mpr rfl

theorem frobInner_self (A : Y → J → ℝ) : frobInner A A = frobNormSq A := by
  unfold frobInner frobNormSq
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun j _ => (sq (A y j)).symm

theorem frobNormSq_eq_frobInner (A : Y → J → ℝ) : frobNormSq A = frobInner A A :=
  (frobInner_self A).symm

theorem frobInner_comm (A B : Y → J → ℝ) : frobInner A B = frobInner B A := by
  unfold frobInner
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem frobInner_zero_left (B : Y → J → ℝ) : frobInner (0 : Y → J → ℝ) B = 0 := by
  unfold frobInner; simp

theorem frobInner_zero_right (A : Y → J → ℝ) : frobInner A (0 : Y → J → ℝ) = 0 := by
  unfold frobInner; simp

theorem frobNormSq_neg (A : Y → J → ℝ) : frobNormSq (fun y j => -A y j) = frobNormSq A := by
  unfold frobNormSq; simp

theorem frobNormSq_sub_eq (A B : Y → J → ℝ) :
    frobNormSq (fun y j => A y j - B y j) =
      frobNormSq A - 2 * frobInner A B + frobNormSq B := by
  unfold frobNormSq frobInner
  have hpt : ∀ y : Y, ∀ j : J, (A y j - B y j) ^ 2 =
      (A y j) ^ 2 - 2 * (A y j * B y j) + (B y j) ^ 2 := fun y j => by ring
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

theorem frobNormSq_add_eq (A B : Y → J → ℝ) :
    frobNormSq (fun y j => A y j + B y j) =
      frobNormSq A + 2 * frobInner A B + frobNormSq B := by
  unfold frobNormSq frobInner
  have hpt : ∀ y : Y, ∀ j : J, (A y j + B y j) ^ 2 =
      (A y j) ^ 2 + 2 * (A y j * B y j) + (B y j) ^ 2 := fun y j => by ring
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]

theorem frobNormSq_smul (c : ℝ) (A : Y → J → ℝ) :
    frobNormSq (fun y j => c * A y j) = c ^ 2 * frobNormSq A := by
  unfold frobNormSq
  simp_rw [mul_pow, ← Finset.mul_sum]

theorem frobInner_smul_left (c : ℝ) (A B : Y → J → ℝ) :
    frobInner (fun y j => c * A y j) B = c * frobInner A B := by
  unfold frobInner
  simp_rw [mul_assoc, ← Finset.mul_sum]

theorem frobInner_smul_right (c : ℝ) (A B : Y → J → ℝ) :
    frobInner A (fun y j => c * B y j) = c * frobInner A B := by
  rw [frobInner_comm, frobInner_smul_left, frobInner_comm]

theorem frobInner_add_left (A B C : Y → J → ℝ) :
    frobInner (fun y j => A y j + B y j) C = frobInner A C + frobInner B C := by
  unfold frobInner
  simp_rw [add_mul, Finset.sum_add_distrib]

theorem frobInner_add_right (A B C : Y → J → ℝ) :
    frobInner A (fun y j => B y j + C y j) = frobInner A B + frobInner A C := by
  rw [frobInner_comm, frobInner_add_left, frobInner_comm B A, frobInner_comm C A]

theorem frobInner_sub_left (A B C : Y → J → ℝ) :
    frobInner (fun y j => A y j - B y j) C = frobInner A C - frobInner B C := by
  unfold frobInner
  simp_rw [sub_mul, Finset.sum_sub_distrib]

theorem frobInner_sub_right (A B C : Y → J → ℝ) :
    frobInner A (fun y j => B y j - C y j) = frobInner A B - frobInner A C := by
  rw [frobInner_comm, frobInner_sub_left, frobInner_comm B A, frobInner_comm C A]

/-- Cauchy–Schwarz inequality for the Frobenius inner product on `Y → J → ℝ`. -/
theorem frobInner_sq_le (A B : Y → J → ℝ) :
    (frobInner A B) ^ 2 ≤ frobNormSq A * frobNormSq B := by
  unfold frobInner frobNormSq
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : Y × J => A p.1 p.2)
    (fun p : Y × J => B p.1 p.2)

theorem abs_frobInner_le (A B : Y → J → ℝ) :
    |frobInner A B| ≤ Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq B) := by
  have hsq : |frobInner A B| ^ 2 ≤ (Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq B)) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt (frobNormSq_nonneg A), Real.sq_sqrt (frobNormSq_nonneg B)]
    exact frobInner_sq_le A B
  have hrhs_nn : 0 ≤ Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq B) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith [abs_nonneg (frobInner A B)]

theorem frobInner_le_sqrt_mul_sqrt (A B : Y → J → ℝ) :
    frobInner A B ≤ Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq B) :=
  le_trans (le_abs_self _) (abs_frobInner_le A B)

/-- Triangle inequality for the Frobenius norm `√(frobNormSq ·)`. -/
theorem sqrt_frobNormSq_add_le (A B : Y → J → ℝ) :
    Real.sqrt (frobNormSq (fun y j => A y j + B y j)) ≤
      Real.sqrt (frobNormSq A) + Real.sqrt (frobNormSq B) := by
  have hnn : 0 ≤ Real.sqrt (frobNormSq A) + Real.sqrt (frobNormSq B) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [← Real.sqrt_sq hnn]
  refine Real.sqrt_le_sqrt ?_
  rw [frobNormSq_add_eq, add_sq, Real.sq_sqrt (frobNormSq_nonneg A),
    Real.sq_sqrt (frobNormSq_nonneg B)]
  have hcs := frobInner_le_sqrt_mul_sqrt A B
  linarith

theorem sqrt_frobNormSq_sub_le (A B : Y → J → ℝ) :
    Real.sqrt (frobNormSq (fun y j => A y j - B y j)) ≤
      Real.sqrt (frobNormSq A) + Real.sqrt (frobNormSq B) := by
  have hsub : (fun y j => A y j - B y j) = (fun y j => A y j + (-B y j)) := by
    funext y j; ring
  rw [hsub]
  simpa [frobNormSq_neg] using sqrt_frobNormSq_add_le A (fun y j => -B y j)

theorem sqrt_frobNormSq_triangle (A B C : Y → J → ℝ) :
    Real.sqrt (frobNormSq (fun y j => A y j - C y j)) ≤
      Real.sqrt (frobNormSq (fun y j => A y j - B y j)) +
      Real.sqrt (frobNormSq (fun y j => B y j - C y j)) := by
  have hsplit : (fun y j => A y j - C y j) =
      fun y j => (A y j - B y j) + (B y j - C y j) := by
    funext y j; ring
  rw [hsplit]
  exact sqrt_frobNormSq_add_le (fun y j => A y j - B y j) (fun y j => B y j - C y j)

/-- Exact squared Frobenius norm of an outer product `(y, j) ↦ u y * v j`. -/
theorem frobNormSq_outer (u : Y → ℝ) (v : J → ℝ) :
    frobNormSq (fun y j => u y * v j) = (∑ y : Y, (u y) ^ 2) * (∑ j : J, (v j) ^ 2) := by
  unfold frobNormSq
  simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]

/-- Three-term squared Frobenius triangle inequality:
`‖A + B + C‖_F² ≤ 3 * (‖A‖_F² + ‖B‖_F² + ‖C‖_F²)`. -/
theorem frobNormSq_three_add_le (A B C : Y → J → ℝ) :
    frobNormSq (fun y j => A y j + B y j + C y j) ≤
      3 * (frobNormSq A + frobNormSq B + frobNormSq C) := by
  unfold frobNormSq
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 : 0 ≤ (A y j - B y j) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (B y j - C y j) ^ 2 := sq_nonneg _
  have h3 : 0 ≤ (C y j - A y j) ^ 2 := sq_nonneg _
  nlinarith

/-- Row-wise Cauchy–Schwarz bound: `∑ c, (∑ j, W c j * v j)² ≤ R_sq * ‖W‖_F²` whenever
`∑ j, (v j)² ≤ R_sq`. -/
theorem rowDot_sq_sum_le (W : Y → J → ℝ) (v : J → ℝ) {R_sq : ℝ}
    (hv : ∑ j : J, (v j) ^ 2 ≤ R_sq) :
    ∑ c : Y, (∑ j : J, W c j * v j) ^ 2 ≤ R_sq * frobNormSq W := by
  unfold frobNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset J) (fun j => W c j) v
  have hnn : 0 ≤ ∑ j : J, (W c j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc (∑ j : J, W c j * v j) ^ 2
      ≤ (∑ j : J, (W c j) ^ 2) * (∑ j : J, (v j) ^ 2) := hcs
    _ ≤ (∑ j : J, (W c j) ^ 2) * R_sq := mul_le_mul_of_nonneg_left hv hnn
    _ = R_sq * ∑ j : J, (W c j) ^ 2 := mul_comm _ _

/-- Single-row dot-product bound `|∑ j, W c j * v j| ≤ √R_sq * √(‖W‖_F²)`. -/
theorem abs_rowDot_le (W : Y → J → ℝ) (v : J → ℝ) (c : Y) {R_sq : ℝ}
    (hR : 0 ≤ R_sq) (hv : ∑ j : J, (v j) ^ 2 ≤ R_sq) :
    |∑ j : J, W c j * v j| ≤ Real.sqrt R_sq * Real.sqrt (frobNormSq W) := by
  have hterm : (∑ j : J, W c j * v j) ^ 2 ≤ ∑ c' : Y, (∑ j : J, W c' j * v j) ^ 2 :=
    Finset.single_le_sum (fun c' _ => sq_nonneg (∑ j : J, W c' j * v j)) (Finset.mem_univ c)
  have hsq : |∑ j : J, W c j * v j| ^ 2 ≤ (Real.sqrt R_sq * Real.sqrt (frobNormSq W)) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt hR, Real.sq_sqrt (frobNormSq_nonneg W)]
    exact le_trans hterm (rowDot_sq_sum_le W v hv)
  have hrhs_nn : 0 ≤ Real.sqrt R_sq * Real.sqrt (frobNormSq W) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith [abs_nonneg (∑ j : J, W c j * v j)]

/-- Exact squared norm of any one-hot indicator vector over a finite set `Y`. -/
theorem oneHot_indicator_normSq {Z : Type*} [Fintype Z] [DecidableEq Z] (y : Z) :
    ∑ c : Z, (if c = y then (1 : ℝ) else 0) ^ 2 = 1 := by
  have hpt : ∀ c : Z, (if c = y then (1 : ℝ) else 0) ^ 2 = if c = y then 1 else 0 := by
    intro c; split_ifs <;> norm_num
  simp_rw [hpt]
  simp

end FunctionMatrixFrobenius

/-! ## Matrix Specializations & Coordinate Perturbations -/

section MatrixFrobenius

/-- Euclidean dot product on `Fin d → ℝ`. -/
def vecDot {d : ℕ} (u v : Fin d → ℝ) : ℝ :=
  ∑ a : Fin d, u a * v a

/-- Trace identity for the Frobenius inner product: `⟪A, B⟫_F = tr(Aᵀ B)`. -/
theorem frobInner_matrix_eq_trace {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) :
    frobInner (A : m → n → ℝ) (B : m → n → ℝ) = Matrix.trace (Aᵀ * B) := by
  unfold frobInner
  rw [Matrix.trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]

/-- Trace identity for the squared Frobenius norm: `‖M‖_F² = tr(Mᵀ M)`. -/
theorem frobNormSq_matrix_eq_trace {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) :
    frobNormSq (M : m → n → ℝ) = Matrix.trace (Mᵀ * M) := by
  unfold frobNormSq
  rw [Matrix.trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

theorem frobNormSq_matrix_smul {m n : Type*} [Fintype m] [Fintype n]
    (c : ℝ) (M : Matrix m n ℝ) :
    frobNormSq ((c • M : Matrix m n ℝ) : m → n → ℝ) = c ^ 2 * frobNormSq (M : m → n → ℝ) := by
  exact frobNormSq_smul c (M : m → n → ℝ)

theorem frobNormSq_matrix_one {m : Type*} [Fintype m] [DecidableEq m] :
    frobNormSq ((1 : Matrix m m ℝ) : m → m → ℝ) = (Fintype.card m : ℝ) := by
  unfold frobNormSq
  have hrow : ∀ a : m, ∑ b : m, ((1 : Matrix m m ℝ) a b) ^ 2 = 1 := by
    intro a
    have hpt : ∀ b : m, ((1 : Matrix m m ℝ) a b) ^ 2 = if b = a then 1 else 0 := by
      intro b
      by_cases h : b = a
      · subst h; simp
      · have h' : a ≠ b := Ne.symm h
        simp [h, h']
    simp_rw [hpt]
    simp
  simp_rw [hrow]
  simp

theorem frobNormSq_matrix_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) :
    frobNormSq (M : m → n → ℝ) = 0 ↔ M = 0 := by
  constructor
  · intro h
    ext a b
    have hfn := (frobNormSq_eq_zero_iff (M : m → n → ℝ)).mp h
    exact congrFun (congrFun hfn a) b
  · rintro rfl
    exact frobNormSq_zero

/-- Single-entry matrix perturbation replacing entry `(a₀, b₀)` of `W` with `s : ℝ`. -/
def updateEntry {m n : Type*} [DecidableEq m] [DecidableEq n]
    (W : Matrix m n ℝ) (a₀ : m) (b₀ : n) (s : ℝ) : Matrix m n ℝ :=
  Matrix.of fun a b => if a = a₀ ∧ b = b₀ then s else W a b

@[simp] theorem updateEntry_self {m n : Type*} [DecidableEq m] [DecidableEq n]
    (W : Matrix m n ℝ) (a₀ : m) (b₀ : n) :
    updateEntry W a₀ b₀ (W a₀ b₀) = W := by
  ext a b
  unfold updateEntry
  simp only [Matrix.of_apply]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩; rfl
  · rfl

end MatrixFrobenius

end OpenTheory.Foundations.LinearAlgebra
