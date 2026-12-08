import Foundations.LinearAlgebra.Frobenius
import Objects.Setup
import Objects.Derived
import Objects.Architecture.EuclideanPack
import Objects.Objective.LossAtom
import Objects.Objective.Combinators
import Objects.Optimizer.Algorithm
import Objects.Optimizer.Spec
import Assumptions.Lattice
import Assumptions.Learner.Objective
import Assumptions.Learner.Optimizer
import Assumptions.Joint
import Problems.Taxonomy
import Problems.Guarantees
import Problems.Dominance
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Probability.UniformOn

/-! # Spectral GD, Adaptive Optimizers, Empirical Ridge GD & Coupled Matrix Factorization

Layer 5 (`Theorems.Optimization.SpectralGDAndEmpiricalRidge`) grounds all six task-agnostic
finite-feature and matrix-factorization dynamics engines directly onto the Stage 2 spine
(`Foundations.LinearAlgebra.Frobenius`, `Objects.Setup`, `Objects.Derived`,
`Objects.Architecture.EuclideanPack`, `Objects.Objective.{LossAtom,Combinators}`,
`Objects.Optimizer.{Algorithm,Spec}`, `Assumptions.Learner.{Objective,Optimizer}`,
`Assumptions.Joint`, and `Problems.{Taxonomy,Guarantees,Dominance}`):

0. **Canonical `TensorPack` ↔ Matrix/Vector Euclidean Isometries:** lossless adapters connecting
   `TensorPack ℝ [[k, d]]`, `TensorPack ℝ [[d]]`, `TensorPack ℝ [[r], [r]]`, and
   `TensorPack ℝ [[d₁, r], [r, d₂]]` to `Foundations.LinearAlgebra.{frobInner, frobNormSq}` and
   `Objects.Optimizer.OptimizerSpec.{evalDiscrete, evalContinuous}`.
1. **General Spectral GD Engine:** `spectralPred`, `spectralLoss`, `spectralGrad`,
   `SpectralProjGram`, exact multi-step closed-form trajectory, convergence time, and zero
   population 0-1 classification risk (`LossAtom.argmaxZeroOne`, `ennRisk = 0`, `DetBound`),
   realized directly by `OptimizerSpec.fullBatchGD.evalDiscrete`.
2. **Momentum-SGD & Adaptive Optimizer Separation:** `spectral_momentum_multiStep_convergence`
   (realized by `UpdateAtom.momentumSgd` / `UsesMomentum`), per-coordinate spurious-mode decay vs.
   persistence separating `UpdateAtom.adamW` (`UsesWeightDecay` + `UsesAdaptivePrecond`) from
   `UpdateAtom.adam` on arbitrary `TensorPack ℝ ps` (`Problems.Separation`), and decoupled
   sign-AdamW finite-time convergence (realized by `UpdateAtom.signGD` + `.weightDecay`).
3. **Nonlinear Balanced 2-Layer Factor Dynamics:** `TwoLayerFactorState`, nonconvex
   `factorModeLoss`, exact balance preservation (`Assumptions.Learner.Optimizer.LayerBalanced`),
   small-init saddle-escape delay, and Phase-2 geometric convergence realized by
   `OptimizerSpec.fullBatchGD.evalDiscrete` on `TensorPack ℝ [[r], [r]]`.
4. **Finite-Sample Empirical Ridge GD, Uniform Replace-One Stability & Population Risk:**
   reusing `Foundations.LinearAlgebra.Frobenius`, exact quadratic Taylor identity, `LSmooth` /
   `EmpLossSmooth` & `StronglyConvex` / `EmpLossStronglyConvex` on `BatchSetup`, `TrainsTo`,
   `inSampleDenoisingMSE` bridge, `Assumptions.Joint.{ReplaceOneNeighbor, UniformReplaceOneStable}`,
   and deterministic 3-term excess-risk decomposition lifted to `ennRisk` / `ennExcessRisk`.
5. **Learning-Rate & 3-Regime Weight-Decay Phase Diagrams:** convergent / critical period-2 /
   divergent learning-rate separation and under-regularized / Goldilocks / over-regularized
   weight-decay phase diagrams realized on `OptimizerSpec`.
6. **Coupled 2-Layer Matrix Factorization Dynamics:** exact partial derivatives, continuous
   gradient-flow Noether conservation of `Assumptions.Learner.Optimizer.LayerBalanced` via
   `OptimizerSpec.evalContinuous` / `FlowAlgorithm` (`IsContinuousTime`), and discrete SVD-aligned
   coupled convergence via `OptimizerSpec.fullBatchGD.evalDiscrete`.
7. **First-Class `Problems.TheoremFamily` Exports & Kernel-Checked `Dominates` / `DominatesVia`
   Edges** across all six engines.

Zero legacy imports, zero `sorry`, strictly `{propext, Classical.choice, Quot.sound}`.
-/

noncomputable section

open Finset Matrix MeasureTheory ProbabilityTheory Spec TorchLean
open OpenTheory.Foundations.LinearAlgebra
open OpenTheory.Objects OpenTheory.Objects.Architecture OpenTheory.Objects.Objective
open OpenTheory.Objects.Optimizer OpenTheory.Objects.Derived
open OpenTheory.Assumptions.Lattice OpenTheory.Assumptions.Learner
open OpenTheory.Assumptions.Joint OpenTheory.Problems
open scoped BigOperators Classical ENNReal NNReal RealInnerProductSpace

namespace OpenTheory.Theorems.Optimization.SpectralGDAndEmpiricalRidge

/-! ## Section 0: Canonical `TensorPack` ↔ Matrix / Vector Euclidean Bridges -/

section TensorPackBridges

/-- Convert a finite real vector `Fin d → ℝ` into a rank-1 `Tensor ℝ [d]`. -/
def vecToTensor {d : ℕ} (v : Fin d → ℝ) : Tensor ℝ [d] :=
  TorchLean.Tensor.Internal.Rep.ofFn fun c => v c.1

/-- Extract the underlying `Fin d → ℝ` vector from a rank-1 `Tensor ℝ [d]`. -/
def tensorToVec {d : ℕ} (t : Tensor ℝ [d]) : Fin d → ℝ :=
  fun i => t (i, ())

/-- Convert a finite real matrix `Fin m → Fin n → ℝ` into a rank-2 `Tensor ℝ [m, n]`. -/
def matToTensor {m n : ℕ} (W : Fin m → Fin n → ℝ) : Tensor ℝ [m, n] :=
  TorchLean.Tensor.Internal.Rep.ofFn fun c => W c.1 c.2.1

/-- Extract the underlying `Fin m → Fin n → ℝ` matrix from a rank-2 `Tensor ℝ [m, n]`. -/
def tensorToMat {m n : ℕ} (t : Tensor ℝ [m, n]) : Fin m → Fin n → ℝ :=
  fun i j => t (i, (j, ()))

/-- Pack a vector `Fin d → ℝ` into a single-tensor `TensorPack ℝ [[d]]`. -/
def vecToPack {d : ℕ} (v : Fin d → ℝ) : TensorPack ℝ [[d]] :=
  TensorPack.cons (vecToTensor v) TensorPack.nil

/-- Unpack a single-tensor `TensorPack ℝ [[d]]` into `Fin d → ℝ`. -/
def packToVec {d : ℕ} (p : TensorPack ℝ [[d]]) : Fin d → ℝ :=
  match p with
  | .cons t .nil => tensorToVec t

/-- Pack a matrix `Fin m → Fin n → ℝ` into a single-tensor `TensorPack ℝ [[m, n]]`. -/
def matToPack {m n : ℕ} (W : Fin m → Fin n → ℝ) : TensorPack ℝ [[m, n]] :=
  TensorPack.cons (matToTensor W) TensorPack.nil

/-- Unpack a single-tensor `TensorPack ℝ [[m, n]]` into `Fin m → Fin n → ℝ`. -/
def packToMat {m n : ℕ} (p : TensorPack ℝ [[m, n]]) : Fin m → Fin n → ℝ :=
  match p with
  | .cons t .nil => tensorToMat t

/-- Pack a two-layer diagonal factor pair `(a, b)` into `TensorPack ℝ [[r], [r]]`. -/
def factorToPack {r : ℕ} (a b : Fin r → ℝ) : TensorPack ℝ [[r], [r]] :=
  TensorPack.cons (vecToTensor a) (TensorPack.cons (vecToTensor b) TensorPack.nil)

/-- Unpack a `TensorPack ℝ [[r], [r]]` into a two-layer diagonal factor pair `(a, b)`. -/
def packToFactor {r : ℕ} (p : TensorPack ℝ [[r], [r]]) : (Fin r → ℝ) × (Fin r → ℝ) :=
  match p with
  | .cons ta (.cons tb .nil) => (tensorToVec ta, tensorToVec tb)

/-- Pack a coupled matrix-factorization pair `(A, B)` into `TensorPack ℝ [[d₁, r], [r, d₂]]`. -/
def matPairToPack {d₁ r d₂ : ℕ} (A : Matrix (Fin d₁) (Fin r) ℝ)
    (B : Matrix (Fin r) (Fin d₂) ℝ) : TensorPack ℝ [[d₁, r], [r, d₂]] :=
  TensorPack.cons (matToTensor A) (TensorPack.cons (matToTensor B) TensorPack.nil)

/-- Unpack a `TensorPack ℝ [[d₁, r], [r, d₂]]` into a coupled matrix pair `(A, B)`. -/
def packToMatPair {d₁ r d₂ : ℕ} (p : TensorPack ℝ [[d₁, r], [r, d₂]]) :
    Matrix (Fin d₁) (Fin r) ℝ × Matrix (Fin r) (Fin d₂) ℝ :=
  match p with
  | .cons tA (.cons tB .nil) => (Matrix.of (tensorToMat tA), Matrix.of (tensorToMat tB))

@[simp] theorem tensorToVec_vecToTensor {d : ℕ} (v : Fin d → ℝ) :
    tensorToVec (vecToTensor v) = v := by
  funext i
  simp [tensorToVec, vecToTensor, TorchLean.Tensor.Internal.Rep.get_ofFn]

@[simp] theorem vecToTensor_tensorToVec {d : ℕ} (t : Tensor ℝ [d]) :
    vecToTensor (tensorToVec t) = t := by
  apply TorchLean.Tensor.Internal.Rep.ext
  intro c
  rcases c with ⟨i, ⟨⟩⟩
  simp [tensorToVec, vecToTensor, TorchLean.Tensor.Internal.Rep.get_ofFn]

@[simp] theorem getScalar_vecToTensor {d : ℕ} (v : Fin d → ℝ) (i : Fin d) :
    Tensor.getScalar (vecToTensor v) i = v i := by
  simp [TorchLean.Tensor.getScalar_eq_apply, vecToTensor, TorchLean.Tensor.Internal.Rep.get_ofFn]

@[simp] theorem tensorToMat_matToTensor {m n : ℕ} (W : Fin m → Fin n → ℝ) :
    tensorToMat (matToTensor W) = W := by
  funext i j
  simp [tensorToMat, matToTensor, TorchLean.Tensor.Internal.Rep.get_ofFn]

@[simp] theorem matToTensor_tensorToMat {m n : ℕ} (t : Tensor ℝ [m, n]) :
    matToTensor (tensorToMat t) = t := by
  apply TorchLean.Tensor.Internal.Rep.ext
  intro c
  rcases c with ⟨i, j, ⟨⟩⟩
  simp [tensorToMat, matToTensor, TorchLean.Tensor.Internal.Rep.get_ofFn]

@[simp] theorem packToVec_vecToPack {d : ℕ} (v : Fin d → ℝ) :
    packToVec (vecToPack v) = v := tensorToVec_vecToTensor v

@[simp] theorem vecToPack_packToVec {d : ℕ} (p : TensorPack ℝ [[d]]) :
    vecToPack (packToVec p) = p := by
  cases p with
  | cons t rest =>
    cases rest
    simp [vecToPack, packToVec]

@[simp] theorem packToMat_matToPack {m n : ℕ} (W : Fin m → Fin n → ℝ) :
    packToMat (matToPack W) = W := tensorToMat_matToTensor W

@[simp] theorem matToPack_packToMat {m n : ℕ} (p : TensorPack ℝ [[m, n]]) :
    matToPack (packToMat p) = p := by
  cases p with
  | cons t rest =>
    cases rest
    simp [matToPack, packToMat]

theorem packToMat_injective {m n : ℕ} :
    Function.Injective (packToMat (m := m) (n := n)) := by
  intro p q h
  rw [← matToPack_packToMat p, ← matToPack_packToMat q, h]

@[simp] theorem packToFactor_factorToPack {r : ℕ} (a b : Fin r → ℝ) :
    packToFactor (factorToPack a b) = (a, b) := by
  simp [packToFactor, factorToPack]

@[simp] theorem factorToPack_packToFactor {r : ℕ} (p : TensorPack ℝ [[r], [r]]) :
    factorToPack (packToFactor p).1 (packToFactor p).2 = p := by
  cases p with
  | cons ta rest =>
    cases rest with
    | cons tb rest' =>
      cases rest'
      simp [factorToPack, packToFactor]

@[simp] theorem packToMatPair_matPairToPack {d₁ r d₂ : ℕ}
    (A : Matrix (Fin d₁) (Fin r) ℝ) (B : Matrix (Fin r) (Fin d₂) ℝ) :
    packToMatPair (matPairToPack A B) = (A, B) := by
  apply Prod.ext <;>
    (ext i j; simp [packToMatPair, matPairToPack, tensorToMat, matToTensor,
      TorchLean.Tensor.Internal.Rep.get_ofFn])

@[simp] theorem matPairToPack_packToMatPair {d₁ r d₂ : ℕ}
    (p : TensorPack ℝ [[d₁, r], [r, d₂]]) :
    matPairToPack (packToMatPair p).1 (packToMatPair p).2 = p := by
  cases p with
  | cons tA rest =>
    cases rest with
    | cons tB rest' =>
      cases rest'
      change TensorPack.cons (matToTensor (tensorToMat tA))
        (TensorPack.cons (matToTensor (tensorToMat tB)) TensorPack.nil) = _
      rw [matToTensor_tensorToMat, matToTensor_tensorToMat]

theorem packCoordGet_eq_packToMat {m n : ℕ} (p : TensorPack ℝ [[m, n]])
    (i : Fin m) (j : Fin n) :
    packCoordGet p (.inl (i, (j, ()))) = packToMat p i j := by
  cases p with
  | cons t rest =>
    cases rest
    rfl

theorem packCoordGet_eq_packToVec {d : ℕ} (p : TensorPack ℝ [[d]]) (i : Fin d) :
    packCoordGet p (.inl (i, ())) = packToVec p i := by
  cases p with
  | cons t rest =>
    cases rest
    rfl

@[simp] theorem packCoordGet_matToPack {m n : ℕ} (W : Fin m → Fin n → ℝ)
    (i : Fin m) (j : Fin n) :
    packCoordGet (matToPack W) (.inl (i, (j, ()))) = W i j := by
  rw [packCoordGet_eq_packToMat, packToMat_matToPack]

@[simp] theorem packCoordGet_vecToPack {d : ℕ} (v : Fin d → ℝ) (i : Fin d) :
    packCoordGet (vecToPack v) (.inl (i, ())) = v i := by
  rw [packCoordGet_eq_packToVec, packToVec_vecToPack]

@[simp] theorem packCoordGet_factorToPack_fst {r : ℕ} (a b : Fin r → ℝ) (i : Fin r) :
    packCoordGet (factorToPack a b) (.inl (i, ())) = a i :=
  TorchLean.Tensor.Internal.Rep.get_ofFn (s := [r]) (fun c => a c.1) (i, ())

@[simp] theorem packCoordGet_factorToPack_snd {r : ℕ} (a b : Fin r → ℝ) (i : Fin r) :
    packCoordGet (factorToPack a b) (.inr (.inl (i, ()))) = b i :=
  TorchLean.Tensor.Internal.Rep.get_ofFn (s := [r]) (fun c => b c.1) (i, ())

@[simp] theorem packCoordGet_matPairToPack_fst {d₁ r d₂ : ℕ}
    (A : Matrix (Fin d₁) (Fin r) ℝ) (B : Matrix (Fin r) (Fin d₂) ℝ) (i : Fin d₁) (j : Fin r) :
    packCoordGet (matPairToPack A B) (.inl (i, (j, ()))) = A i j :=
  TorchLean.Tensor.Internal.Rep.get_ofFn (s := [d₁, r]) (fun c => A c.1 c.2.1) (i, (j, ()))

@[simp] theorem packCoordGet_matPairToPack_snd {d₁ r d₂ : ℕ}
    (A : Matrix (Fin d₁) (Fin r) ℝ) (B : Matrix (Fin r) (Fin d₂) ℝ) (j : Fin r) (k : Fin d₂) :
    packCoordGet (matPairToPack A B) (.inr (.inl (j, (k, ())))) = B j k :=
  TorchLean.Tensor.Internal.Rep.get_ofFn (s := [r, d₂]) (fun c => B c.1 c.2.1) (j, (k, ()))

@[simp] theorem packToMat_zero {m n : ℕ} :
    packToMat (0 : TensorPack ℝ [[m, n]]) = 0 := by
  funext i j
  rw [← packCoordGet_eq_packToMat]
  exact packCoordGet_zero (ps := [[m, n]]) (.inl (i, (j, ())))

@[simp] theorem packToMat_add {m n : ℕ} (p q : TensorPack ℝ [[m, n]]) :
    packToMat (p + q) = fun i j => packToMat p i j + packToMat q i j := by
  funext i j
  rw [← packCoordGet_eq_packToMat, ← packCoordGet_eq_packToMat, ← packCoordGet_eq_packToMat]
  exact packCoordGet_add p q (.inl (i, (j, ())))

@[simp] theorem packToMat_sub {m n : ℕ} (p q : TensorPack ℝ [[m, n]]) :
    packToMat (p - q) = fun i j => packToMat p i j - packToMat q i j := by
  funext i j
  rw [← packCoordGet_eq_packToMat, ← packCoordGet_eq_packToMat, ← packCoordGet_eq_packToMat]
  exact packCoordGet_sub p q (.inl (i, (j, ())))

@[simp] theorem packToMat_smul {m n : ℕ} (c : ℝ) (p : TensorPack ℝ [[m, n]]) :
    packToMat (c • p) = fun i j => c * packToMat p i j := by
  funext i j
  rw [← packCoordGet_eq_packToMat, ← packCoordGet_eq_packToMat]
  exact packCoordGet_smul c p (.inl (i, (j, ())))

/-- Exact inner-product isometry between `TensorPack ℝ [[m, n]]` and
`Foundations.LinearAlgebra.frobInner`. -/
theorem inner_eq_frobInner_packToMat {m n : ℕ} (p q : TensorPack ℝ [[m, n]]) :
    ⟪p, q⟫ = frobInner (packToMat p) (packToMat q) := by
  rw [inner_eq_sum]
  change (∑ c : TorchLean.Tensor.Internal.Coord [m, n] ⊕ Empty,
    packCoordGet p c * packCoordGet q c) = frobInner (packToMat p) (packToMat q)
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_empty, add_zero]
  cases p with
  | cons tp rp =>
    cases rp
    cases q with
    | cons tq rq =>
      cases rq
      unfold frobInner packToMat tensorToMat
      change (∑ c : Fin m × (Fin n × Unit), tp c * tq c) = ∑ i : Fin m, ∑ j : Fin n,
        tp (i, (j, ())) * tq (i, (j, ()))
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp

/-- Exact squared-norm isometry between `TensorPack ℝ [[m, n]]` and
`Foundations.LinearAlgebra.frobNormSq`. -/
theorem norm_sq_eq_frobNormSq_packToMat {m n : ℕ} (p : TensorPack ℝ [[m, n]]) :
    ‖p‖ ^ 2 = frobNormSq (packToMat p) := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_frobInner_packToMat, frobInner_self]

theorem inner_matToPack {m n : ℕ} (A B : Fin m → Fin n → ℝ) :
    ⟪matToPack A, matToPack B⟫ = frobInner A B := by
  rw [inner_eq_frobInner_packToMat, packToMat_matToPack, packToMat_matToPack]

theorem norm_sq_matToPack {m n : ℕ} (A : Fin m → Fin n → ℝ) :
    ‖matToPack A‖ ^ 2 = frobNormSq A := by
  rw [norm_sq_eq_frobNormSq_packToMat, packToMat_matToPack]

/-- Exact norm-squared isometry on two-layer matrix pairs `TensorPack ℝ [[d₁, r], [r, d₂]]`. -/
theorem norm_sq_matPairToPack {d₁ r d₂ : ℕ}
    (A : Matrix (Fin d₁) (Fin r) ℝ) (B : Matrix (Fin r) (Fin d₂) ℝ) :
    ‖matPairToPack A B‖ ^ 2 = frobNormSq (A : Fin d₁ → Fin r → ℝ) +
      frobNormSq (B : Fin r → Fin d₂ → ℝ) := by
  unfold matPairToPack
  rw [norm_sq_cons, norm_sq_cons, norm_sq_nil, add_zero]
  have hA : ‖matToTensor A‖ ^ 2 = frobNormSq (A : Fin d₁ → Fin r → ℝ) := by
    have h := norm_sq_matToPack (A : Fin d₁ → Fin r → ℝ)
    unfold matToPack at h
    rw [norm_sq_cons, norm_sq_nil, add_zero] at h
    exact h
  have hB : ‖matToTensor B‖ ^ 2 = frobNormSq (B : Fin r → Fin d₂ → ℝ) := by
    have h := norm_sq_matToPack (B : Fin r → Fin d₂ → ℝ)
    unfold matToPack at h
    rw [norm_sq_cons, norm_sq_nil, add_zero] at h
    exact h
  rw [hA, hB]

end TensorPackBridges

/-! ## Section 1: Exponential Decay Helpers & General Spectral GD Engine -/

/-- Exponential decay helper valid on the full closed interval `0 < r ≤ 1`:
`t ≥ log(R₀ / δ) / r` implies `(1 - r)^t * R₀ ≤ δ`. -/
theorem one_sub_pow_mul_le_of_log_le {r R₀ δ : ℝ} {t : ℕ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hR : 0 ≤ R₀) (hδ : 0 < δ)
    (ht : Real.log (R₀ / δ) / r ≤ (t : ℝ)) :
    (1 - r) ^ t * R₀ ≤ δ := by
  by_cases hR0 : R₀ = 0
  · rw [hR0, mul_zero]; exact le_of_lt hδ
  · have hRpos : 0 < R₀ := lt_of_le_of_ne hR (Ne.symm hR0)
    have h1mr_nn : 0 ≤ 1 - r := by linarith
    have h1mr_exp : 1 - r ≤ Real.exp (-r) := by
      linarith [Real.add_one_le_exp (-r)]
    have hpow : (1 - r) ^ t ≤ Real.exp (-(r * (t : ℝ))) := by
      calc (1 - r) ^ t
          ≤ (Real.exp (-r)) ^ t := pow_le_pow_left₀ h1mr_nn h1mr_exp t
        _ = Real.exp ((t : ℝ) * (-r)) := (Real.exp_nat_mul (-r) t).symm
        _ = Real.exp (-(r * (t : ℝ))) := by congr 1; ring
    have hrt : Real.log (R₀ / δ) ≤ r * (t : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left ht (le_of_lt hr0)
      rwa [mul_div_cancel₀ _ (ne_of_gt hr0)] at h1
    have hexp_le : Real.exp (-(r * (t : ℝ))) ≤ δ / R₀ := by
      calc Real.exp (-(r * (t : ℝ)))
          ≤ Real.exp (-Real.log (R₀ / δ)) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (Real.log (δ / R₀)) := by
            congr 1
            rw [Real.log_div (ne_of_gt hRpos) (ne_of_gt hδ),
              Real.log_div (ne_of_gt hδ) (ne_of_gt hRpos)]
            ring
        _ = δ / R₀ := Real.exp_log (div_pos hδ hRpos)
    calc (1 - r) ^ t * R₀
        ≤ Real.exp (-(r * (t : ℝ))) * R₀ := mul_le_mul_of_nonneg_right hpow (le_of_lt hRpos)
      _ ≤ (δ / R₀) * R₀ := mul_le_mul_of_nonneg_right hexp_le (le_of_lt hRpos)
      _ = δ := div_mul_cancel₀ δ (ne_of_gt hRpos)

/-- Open-interval exponential-rate specialization (`0 < r < 1`):
`t ≥ log(R₀ / δ) / r` implies `(1 - r)^t * R₀ ≤ δ`. -/
theorem one_sub_pow_mul_le_of_log {r R₀ δ : ℝ} {t : ℕ}
    (hr0 : 0 < r) (hr1 : r < 1) (hR : 0 ≤ R₀) (hδ : 0 < δ)
    (ht : Real.log (R₀ / δ) / r ≤ (t : ℝ)) :
    (1 - r) ^ t * R₀ ≤ δ :=
  one_sub_pow_mul_le_of_log_le hr0 (le_of_lt hr1) hR hδ ht

/-- Strict exponential-rate helper: `log(R₀ / δ) / r < t` implies `(1 - r)^t * R₀ < δ`. -/
theorem one_sub_pow_mul_lt_of_log {r R₀ δ : ℝ} {t : ℕ}
    (hr0 : 0 < r) (hr1 : r < 1) (hR : 0 ≤ R₀) (hδ : 0 < δ)
    (ht : Real.log (R₀ / δ) / r < (t : ℝ)) :
    (1 - r) ^ t * R₀ < δ := by
  by_cases hR0 : R₀ = 0
  · rw [hR0, mul_zero]; exact hδ
  · have hRpos : 0 < R₀ := lt_of_le_of_ne hR (Ne.symm hR0)
    have h1mr_nn : 0 ≤ 1 - r := by linarith
    have h1mr_exp : 1 - r ≤ Real.exp (-r) := by
      have h := Real.add_one_le_exp (-r)
      linarith
    have hpow : (1 - r) ^ t ≤ Real.exp (-(r * (t : ℝ))) := by
      calc (1 - r) ^ t
          ≤ (Real.exp (-r)) ^ t := pow_le_pow_left₀ h1mr_nn h1mr_exp t
        _ = Real.exp ((t : ℝ) * (-r)) := (Real.exp_nat_mul (-r) t).symm
        _ = Real.exp (-(r * (t : ℝ))) := by congr 1; ring
    have hrt : Real.log (R₀ / δ) < r * (t : ℝ) := by
      have h1 := mul_lt_mul_of_pos_left ht hr0
      rw [mul_div_cancel₀ _ (ne_of_gt hr0)] at h1
      exact h1
    have hexp_lt : Real.exp (-(r * (t : ℝ))) < δ / R₀ := by
      calc Real.exp (-(r * (t : ℝ)))
          < Real.exp (-Real.log (R₀ / δ)) := Real.exp_lt_exp.mpr (by linarith)
        _ = Real.exp (Real.log (δ / R₀)) := by
            congr 1
            rw [Real.log_div (ne_of_gt hRpos) (ne_of_gt hδ),
              Real.log_div (ne_of_gt hδ) (ne_of_gt hRpos)]
            ring
        _ = δ / R₀ := Real.exp_log (div_pos hδ hRpos)
    calc (1 - r) ^ t * R₀
        ≤ Real.exp (-(r * (t : ℝ))) * R₀ := mul_le_mul_of_nonneg_right hpow (le_of_lt hRpos)
      _ < (δ / R₀) * R₀ := mul_lt_mul_of_pos_right hexp_lt hRpos
      _ = δ := div_mul_cancel₀ δ (ne_of_gt hRpos)

section GeneralSpectralEngine

variable {X Y J : Type*} [Fintype X] [Fintype Y] [Fintype J]

/-- Linear readout prediction `⟨W y, Φ x⟩`. -/
def spectralPred (Φ : X → J → ℝ) (W : Y → J → ℝ) (x : X) (y : Y) : ℝ :=
  ∑ j : J, W y j * Φ x j

/-- Population `L₂`-regularized squared loss of linear readout `W` on feature map `Φ`, reusing
`Foundations.LinearAlgebra.frobNormSq`. -/
def spectralLoss (Φ : X → J → ℝ) (T : X → Y → ℝ) (wd : ℝ) (W : Y → J → ℝ) : ℝ :=
  (1 / (2 * (Fintype.card X : ℝ))) *
    (∑ x : X, ∑ y : Y, (spectralPred Φ W x y - T x y) ^ 2) +
    (wd / 2) * frobNormSq W

/-- Exact analytical gradient of `spectralLoss Φ T wd` with respect to readout matrix `W`. -/
def spectralGrad (Φ : X → J → ℝ) (T : X → Y → ℝ) (wd : ℝ) (W : Y → J → ℝ) (y : Y) (j : J) : ℝ :=
  (1 / (Fintype.card X : ℝ)) * (∑ x : X, (spectralPred Φ W x y - T x y) * Φ x j) + wd * W y j

/-- **Calculus verification of `spectralGrad`:** for every coordinate `(y₀, j₀)`, `spectralGrad` is
the genuine real derivative of `spectralLoss Φ T wd` with respect to `W y₀ j₀`. -/
theorem spectralLoss_hasDerivAt (Φ : X → J → ℝ) (T : X → Y → ℝ) (wd : ℝ) (W : Y → J → ℝ)
    (y₀ : Y) (j₀ : J) :
    HasDerivAt
      (fun t : ℝ => spectralLoss Φ T wd (fun y j => if y = y₀ ∧ j = j₀ then t else W y j))
      (spectralGrad Φ T wd W y₀ j₀)
      (W y₀ j₀) := by
  let W_of : ℝ → Y → J → ℝ := fun t y j => if y = y₀ ∧ j = j₀ then t else W y j
  have hW_eq : W_of (W y₀ j₀) = W := by
    funext y j
    by_cases h : y = y₀ ∧ j = j₀ <;> simp [W_of, h]
  have hpred_deriv : ∀ (x : X) (y : Y),
      HasDerivAt (fun t : ℝ => spectralPred Φ (W_of t) x y)
        (if y = y₀ then Φ x j₀ else 0) (W y₀ j₀) := by
    intro x y
    unfold spectralPred
    have hterm : ∀ j ∈ (Finset.univ : Finset J),
        HasDerivAt (fun t : ℝ => W_of t y j * Φ x j)
          ((if y = y₀ ∧ j = j₀ then (1 : ℝ) else 0) * Φ x j) (W y₀ j₀) := by
      intro j _
      by_cases h : y = y₀ ∧ j = j₀
      · rcases h with ⟨rfl, rfl⟩
        simp only [W_of, and_self, ↓reduceIte, one_mul]
        simpa using (hasDerivAt_id (W y j)).mul_const (Φ x j)
      · simp only [W_of, h, ↓reduceIte, zero_mul]
        exact hasDerivAt_const (W y₀ j₀) (W y j * Φ x j)
    have hsum := HasDerivAt.fun_sum hterm
    have hval : (∑ j : J, (if y = y₀ ∧ j = j₀ then (1 : ℝ) else 0) * Φ x j) =
        if y = y₀ then Φ x j₀ else 0 := by
      by_cases hy : y = y₀ <;> simp [hy]
    rwa [hval] at hsum
  have hdata_deriv :
      HasDerivAt
        (fun t : ℝ => (1 / (2 * (Fintype.card X : ℝ))) *
          ∑ x : X, ∑ y : Y, (spectralPred Φ (W_of t) x y - T x y) ^ 2)
        ((1 / (Fintype.card X : ℝ)) *
          ∑ x : X, (spectralPred Φ W x y₀ - T x y₀) * Φ x j₀)
        (W y₀ j₀) := by
    have hinner : ∀ x ∈ (Finset.univ : Finset X),
        HasDerivAt (fun t : ℝ => ∑ y : Y, (spectralPred Φ (W_of t) x y - T x y) ^ 2)
          (2 * (spectralPred Φ W x y₀ - T x y₀) * Φ x j₀) (W y₀ j₀) := by
      intro x _
      have hyterm : ∀ y ∈ (Finset.univ : Finset Y),
          HasDerivAt (fun t : ℝ => (spectralPred Φ (W_of t) x y - T x y) ^ 2)
            (2 * (spectralPred Φ W x y - T x y) * (if y = y₀ then Φ x j₀ else 0)) (W y₀ j₀) := by
        intro y _
        have hpow := ((hpred_deriv x y).sub_const (T x y)).fun_pow 2
        have hval : spectralPred Φ (W_of (W y₀ j₀)) x y = spectralPred Φ W x y := by rw [hW_eq]
        rw [hval] at hpow
        simpa [Nat.cast_ofNat, pow_one, mul_assoc] using hpow
      have hsum := HasDerivAt.fun_sum hyterm
      have hsimp : (∑ y : Y, 2 * (spectralPred Φ W x y - T x y) *
          (if y = y₀ then Φ x j₀ else 0)) =
          2 * (spectralPred Φ W x y₀ - T x y₀) * Φ x j₀ := by
        have hpt : ∀ y : Y,
            2 * (spectralPred Φ W x y - T x y) * (if y = y₀ then Φ x j₀ else 0) =
              if y = y₀ then 2 * (spectralPred Φ W x y₀ - T x y₀) * Φ x j₀ else 0 := by
          intro y
          by_cases hy : y = y₀ <;> simp [hy]
        simp_rw [hpt]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rwa [hsimp] at hsum
    have htot := (HasDerivAt.fun_sum hinner).const_mul (1 / (2 * (Fintype.card X : ℝ)))
    have hsimp : (1 / (2 * (Fintype.card X : ℝ))) *
        (∑ x : X, 2 * (spectralPred Φ W x y₀ - T x y₀) * Φ x j₀) =
        (1 / (Fintype.card X : ℝ)) * ∑ x : X, (spectralPred Φ W x y₀ - T x y₀) * Φ x j₀ := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    rwa [hsimp] at htot
  have hreg_deriv :
      HasDerivAt
        (fun t : ℝ => (wd / 2) * frobNormSq (W_of t))
        (wd * W y₀ j₀) (W y₀ j₀) := by
    unfold frobNormSq
    have hy : ∀ y ∈ (Finset.univ : Finset Y),
        HasDerivAt (fun t : ℝ => ∑ j : J, (W_of t y j) ^ 2)
          (if y = y₀ then 2 * W y₀ j₀ else 0) (W y₀ j₀) := by
      intro y _
      have hj : ∀ j ∈ (Finset.univ : Finset J),
          HasDerivAt (fun t : ℝ => (W_of t y j) ^ 2)
            (if y = y₀ ∧ j = j₀ then 2 * W y₀ j₀ else 0) (W y₀ j₀) := by
        intro j _
        by_cases h : y = y₀ ∧ j = j₀
        · rcases h with ⟨rfl, rfl⟩
          simp only [W_of, and_self, ↓reduceIte]
          simpa [Nat.cast_ofNat, pow_one] using (hasDerivAt_id (W y j)).fun_pow 2
        · simp only [W_of, h, ↓reduceIte]
          exact hasDerivAt_const (W y₀ j₀) ((W y j) ^ 2)
      have hsum := HasDerivAt.fun_sum hj
      have hsimp : (∑ j : J, if y = y₀ ∧ j = j₀ then 2 * W y₀ j₀ else 0) =
          if y = y₀ then 2 * W y₀ j₀ else 0 := by
        by_cases hy0 : y = y₀ <;> simp [hy0]
      rwa [hsimp] at hsum
    have htot := (HasDerivAt.fun_sum hy).const_mul (wd / 2)
    have hsimp : (wd / 2) * (∑ y : Y, if y = y₀ then 2 * W y₀ j₀ else 0) = wd * W y₀ j₀ := by
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    rwa [hsimp] at htot
  unfold spectralLoss spectralGrad
  exact hdata_deriv.add hreg_deriv

/-- One gradient descent step on `spectralLoss Φ T wd`. -/
def spectralGDStep (Φ : X → J → ℝ) (T : X → Y → ℝ) (η wd : ℝ) (W : Y → J → ℝ) : Y → J → ℝ :=
  fun y j => W y j - η * spectralGrad Φ T wd W y j

/-- Multi-step GD trajectory on `spectralLoss Φ T wd` from arbitrary initialization `W₀`. -/
def spectralGDTrajectory (Φ : X → J → ℝ) (T : X → Y → ℝ) (η wd : ℝ) (W₀ : Y → J → ℝ) :
    ℕ → (Y → J → ℝ)
  | 0 => W₀
  | t + 1 => spectralGDStep Φ T η wd (spectralGDTrajectory Φ T η wd W₀ t)

/-- Structural specification of an orthogonal-projection spectral feature Gram operator:
`(1 / |X|) ∑_x ⟨v, Φ x⟩ Φ x = α • P v`, where `P` is a linear symmetric idempotent projection
preserving all feature inner products `⟨P v, Φ x⟩ = ⟨v, Φ x⟩`. -/
structure SpectralProjGram (Φ : X → J → ℝ) (P : (J → ℝ) → (J → ℝ)) (α : ℝ) : Prop where
  alpha_pos : 0 < α
  proj_idem : ∀ v : J → ℝ, P (P v) = P v
  proj_linear : ∀ (a b : ℝ) (u v : J → ℝ),
    P (fun j => a * u j + b * v j) = fun j => a * P u j + b * P v j
  gram_eq : ∀ (v : J → ℝ) (j : J),
    (1 / (Fintype.card X : ℝ)) * (∑ x : X, (∑ j' : J, v j' * Φ x j') * Φ x j) = α * P v j
  pred_proj : ∀ (v : J → ℝ) (x : X),
    (∑ j : J, P v j * Φ x j) = ∑ j : J, v j * Φ x j

omit [Fintype Y] in
/-- Exact decoupled spectral gradient formula under `SpectralProjGram`:
`∇_{W y} L_wd(W) = α • P(W y) - α • W_star y + wd • W y`. -/
theorem spectralGrad_eq_proj {Φ : X → J → ℝ} {P : (J → ℝ) → (J → ℝ)} {α : ℝ}
    (hG : SpectralProjGram Φ P α)
    {T : X → Y → ℝ} {W_star : Y → J → ℝ}
    (hWstar_P : ∀ y : Y, P (W_star y) = W_star y)
    (hreal : ∀ x y, T x y = spectralPred Φ W_star x y)
    (wd : ℝ) (W : Y → J → ℝ) (y : Y) (j : J) :
    spectralGrad Φ T wd W y j = α * P (W y) j - α * W_star y j + wd * W y j := by
  unfold spectralGrad
  have hdiff : ∀ x : X, spectralPred Φ W x y - T x y =
      ∑ j' : J, (W y j' - W_star y j') * Φ x j' := by
    intro x
    rw [hreal x y]
    unfold spectralPred
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j' _ => by ring
  simp_rw [hdiff]
  have hlin : P (fun j' => W y j' - W_star y j') = fun j' => P (W y) j' - W_star y j' := by
    have h1 := hG.proj_linear 1 (-1) (W y) (W_star y)
    have harg : (fun j' => (1 : ℝ) * W y j' + (-1 : ℝ) * W_star y j') =
        fun j' => W y j' - W_star y j' := by funext j'; ring
    rw [harg, hWstar_P y] at h1
    funext j'
    have hj := congrFun h1 j'
    linarith
  rw [hG.gram_eq (fun j' => W y j' - W_star y j') j, hlin]
  ring

omit [Fintype Y] in
/-- **Exact Multi-Step Closed-Form Spectral GD Trajectory:**
under `SpectralProjGram Φ P α` and `wd ≥ 0`, let `W_wd* = (α / (α + wd)) • W*`. For EVERY step
`t : ℕ` and ARBITRARY initialization `W₀ : Y → J → ℝ`:
1. The `P`-signal projection contracts geometrically at rate `(1 - η * (α + wd))^t` to `W_wd*`.
2. The `P`-null component decays geometrically at rate `(1 - η * wd)^t` to `0`.
3. For `P`-invariant initialization, `W(t) - W_wd* = (1 - η * (α + wd))^t • (W₀ - W_wd*)`.
4. For arbitrary `W₀`, all output logits satisfy the exact one-term closed form. -/
theorem spectral_gd_exact_trajectory {Φ : X → J → ℝ} {P : (J → ℝ) → (J → ℝ)} {α : ℝ}
    (hG : SpectralProjGram Φ P α)
    {T : X → Y → ℝ} {W_star : Y → J → ℝ}
    (hWstar_P : ∀ y : Y, P (W_star y) = W_star y)
    (hreal : ∀ x y, T x y = spectralPred Φ W_star x y)
    {η wd : ℝ} (hwd : 0 ≤ wd) (W₀ : Y → J → ℝ) (t : ℕ) :
    (∀ y j, P (spectralGDTrajectory Φ T η wd W₀ t y) j - (α / (α + wd)) * W_star y j =
      (1 - η * (α + wd)) ^ t * (P (W₀ y) j - (α / (α + wd)) * W_star y j)) ∧
    (∀ y j, spectralGDTrajectory Φ T η wd W₀ t y j - P (spectralGDTrajectory Φ T η wd W₀ t y) j =
      (1 - η * wd) ^ t * (W₀ y j - P (W₀ y) j)) ∧
    ((∀ y, P (W₀ y) = W₀ y) →
      ∀ y j, spectralGDTrajectory Φ T η wd W₀ t y j - (α / (α + wd)) * W_star y j =
        (1 - η * (α + wd)) ^ t * (W₀ y j - (α / (α + wd)) * W_star y j)) ∧
    (∀ x y, spectralPred Φ (spectralGDTrajectory Φ T η wd W₀ t) x y - (α / (α + wd)) * T x y =
      (1 - η * (α + wd)) ^ t * (spectralPred Φ W₀ x y - (α / (α + wd)) * T x y)) := by
  have hαwd_pos : 0 < α + wd := by linarith [hG.alpha_pos]
  have hαwd_ne : α + wd ≠ 0 := ne_of_gt hαwd_pos
  have hstep_P : ∀ (W : Y → J → ℝ) (y : Y) (j : J),
      P (spectralGDStep Φ T η wd W y) j =
        (1 - η * (α + wd)) * P (W y) j + η * α * W_star y j := by
    intro W y j
    have hfun : spectralGDStep Φ T η wd W y =
        fun j' => (1 - η * wd) * W y j' + (-η * α) * P (W y) j' + (η * α) * W_star y j' := by
      funext j'
      unfold spectralGDStep
      rw [spectralGrad_eq_proj hG hWstar_P hreal wd W y j']
      ring
    have hP1 := hG.proj_linear 1 (η * α)
      (fun j' => (1 - η * wd) * W y j' + (-η * α) * P (W y) j') (W_star y)
    have hP2 := hG.proj_linear (1 - η * wd) (-η * α) (W y) (P (W y))
    have harg1 : (fun j' => (1 : ℝ) * ((1 - η * wd) * W y j' + (-η * α) * P (W y) j') +
        (η * α) * W_star y j') = spectralGDStep Φ T η wd W y := by
      rw [hfun]; funext j'; ring
    rw [harg1, hP2, hG.proj_idem, hWstar_P y] at hP1
    have hj := congrFun hP1 j
    linarith
  have hsig : ∀ k : ℕ, ∀ y j,
      P (spectralGDTrajectory Φ T η wd W₀ k y) j - (α / (α + wd)) * W_star y j =
        (1 - η * (α + wd)) ^ k * (P (W₀ y) j - (α / (α + wd)) * W_star y j) := by
    intro k
    induction k with
    | zero => intro y j; simp [spectralGDTrajectory]
    | succ k ih =>
      intro y j
      simp only [spectralGDTrajectory]
      rw [hstep_P, pow_succ', mul_assoc (1 - η * (α + wd)) ((1 - η * (α + wd)) ^ k), ← ih y j]
      field_simp [hαwd_ne]
      ring
  have hnull : ∀ k : ℕ, ∀ y j,
      spectralGDTrajectory Φ T η wd W₀ k y j - P (spectralGDTrajectory Φ T η wd W₀ k y) j =
        (1 - η * wd) ^ k * (W₀ y j - P (W₀ y) j) := by
    intro k
    induction k with
    | zero => intro y j; simp [spectralGDTrajectory]
    | succ k ih =>
      intro y j
      simp only [spectralGDTrajectory]
      rw [hstep_P]
      unfold spectralGDStep
      rw [spectralGrad_eq_proj hG hWstar_P hreal wd _ y j,
        pow_succ', mul_assoc (1 - η * wd) ((1 - η * wd) ^ k), ← ih y j]
      ring
  refine ⟨hsig t, hnull t, ?_, ?_⟩
  · intro halign y j
    have hnull0 : spectralGDTrajectory Φ T η wd W₀ t y j -
        P (spectralGDTrajectory Φ T η wd W₀ t y) j = 0 := by
      rw [hnull t y j, halign y, sub_self, mul_zero]
    have hW_eq : spectralGDTrajectory Φ T η wd W₀ t y j =
        P (spectralGDTrajectory Φ T η wd W₀ t y) j := sub_eq_zero.mp hnull0
    rw [hW_eq, hsig t y j, halign y]
  · intro x y
    unfold spectralPred
    rw [← hG.pred_proj (spectralGDTrajectory Φ T η wd W₀ t y) x,
      ← hG.pred_proj (W₀ y) x, hreal x y]
    unfold spectralPred
    conv_lhs => rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    conv_rhs => rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 := hsig t y j
    calc P (spectralGDTrajectory Φ T η wd W₀ t y) j * Φ x j -
            (α / (α + wd)) * (W_star y j * Φ x j)
        = (P (spectralGDTrajectory Φ T η wd W₀ t y) j - (α / (α + wd)) * W_star y j) * Φ x j := by
          ring
      _ = ((1 - η * (α + wd)) ^ t * (P (W₀ y) j - (α / (α + wd)) * W_star y j)) * Φ x j := by
          rw [h1]
      _ = (1 - η * (α + wd)) ^ t * (P (W₀ y) j * Φ x j - (α / (α + wd)) * (W_star y j * Φ x j)) := by
          ring

/-- **Exact Quadratic Excess Loss Identity** for any `P`-aligned weight matrix `W` relative to
the regularized optimum `W_wd* = (α / (α + wd)) • W*`. -/
theorem spectralLoss_excess_eq_sqDist {Φ : X → J → ℝ} {P : (J → ℝ) → (J → ℝ)} {α : ℝ}
    (hG : SpectralProjGram Φ P α)
    {T : X → Y → ℝ} {W_star : Y → J → ℝ}
    (hWstar_P : ∀ y : Y, P (W_star y) = W_star y)
    (hreal : ∀ x y, T x y = spectralPred Φ W_star x y)
    {wd : ℝ} (hwd : 0 ≤ wd) (W : Y → J → ℝ) (hW_P : ∀ y, P (W y) = W y) :
    spectralLoss Φ T wd W - spectralLoss Φ T wd (fun y j => (α / (α + wd)) * W_star y j) =
      ((α + wd) / 2) * frobNormSq (fun y j => W y j - (α / (α + wd)) * W_star y j) := by
  have hαwd_ne : α + wd ≠ 0 := ne_of_gt (by linarith [hG.alpha_pos])
  let Wopt : Y → J → ℝ := fun y j => (α / (α + wd)) * W_star y j
  let Δ : Y → J → ℝ := fun y j => W y j - Wopt y j
  have hΔ_P : ∀ y, P (Δ y) = Δ y := by
    intro y
    have h1 := hG.proj_linear 1 (-(α / (α + wd))) (W y) (W_star y)
    have harg : (fun j => (1 : ℝ) * W y j + (-(α / (α + wd))) * W_star y j) = Δ y := by
      funext j; dsimp only [Δ, Wopt]; ring
    rw [harg, hW_P y, hWstar_P y] at h1
    funext j
    have hj := congrFun h1 j
    dsimp only [Δ, Wopt]
    linarith
  have hinner : ∀ (u v : J → ℝ), P v = v →
      (1 / (Fintype.card X : ℝ)) *
        (∑ x : X, (∑ j : J, u j * Φ x j) * (∑ j' : J, v j' * Φ x j')) =
      α * ∑ j : J, P u j * v j := by
    intro u v _
    have hswap :
        (∑ x : X, (∑ j : J, u j * Φ x j) * (∑ j' : J, v j' * Φ x j')) =
        ∑ j' : J, v j' * (∑ x : X, (∑ j : J, u j * Φ x j) * Φ x j') := by
      calc (∑ x : X, (∑ j : J, u j * Φ x j) * (∑ j' : J, v j' * Φ x j'))
          = ∑ x : X, ∑ j' : J, v j' * ((∑ j : J, u j * Φ x j) * Φ x j') := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j' _ => by ring
        _ = ∑ j' : J, ∑ x : X, v j' * ((∑ j : J, u j * Φ x j) * Φ x j') := Finset.sum_comm
        _ = ∑ j' : J, v j' * (∑ x : X, (∑ j : J, u j * Φ x j) * Φ x j') :=
              Finset.sum_congr rfl fun j' _ => (Finset.mul_sum _ _ _).symm
    rw [hswap, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j' _ => ?_
    have hg := hG.gram_eq u j'
    calc (1 / (Fintype.card X : ℝ)) * (v j' * ∑ x : X, (∑ j : J, u j * Φ x j) * Φ x j')
        = v j' * ((1 / (Fintype.card X : ℝ)) * ∑ x : X, (∑ j : J, u j * Φ x j) * Φ x j') := by
          ring
      _ = v j' * (α * P u j') := by rw [hg]
      _ = α * (P u j' * v j') := by ring
  have hdata_diff :
      (1 / (2 * (Fintype.card X : ℝ))) *
        (∑ x : X, ∑ y : Y, (spectralPred Φ W x y - T x y) ^ 2) -
      (1 / (2 * (Fintype.card X : ℝ))) *
        (∑ x : X, ∑ y : Y, (spectralPred Φ Wopt x y - T x y) ^ 2) =
      (α / 2) * (∑ y : Y, ∑ j : J, (Δ y j) ^ 2) -
        (α * wd / (α + wd)) * (∑ y : Y, ∑ j : J, Δ y j * W_star y j) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hpt : ∀ x : X,
        (∑ y : Y, (spectralPred Φ W x y - T x y) ^ 2) -
        (∑ y : Y, (spectralPred Φ Wopt x y - T x y) ^ 2) =
        ∑ y : Y, ((spectralPred Φ Δ x y) ^ 2 +
          2 * (spectralPred Φ Δ x y) * (-(wd / (α + wd)) * spectralPred Φ W_star x y)) := by
      intro x
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hWsplit : spectralPred Φ W x y = spectralPred Φ Δ x y + spectralPred Φ Wopt x y := by
        unfold spectralPred
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by dsimp only [Δ]; ring
      have hWopt_res : spectralPred Φ Wopt x y - T x y =
          -(wd / (α + wd)) * spectralPred Φ W_star x y := by
        rw [hreal x y]
        unfold spectralPred
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by
          dsimp only [Wopt]
          field_simp [hαwd_ne]
          ring
      rw [hWsplit]
      have hsub : spectralPred Φ Δ x y + spectralPred Φ Wopt x y - T x y =
          spectralPred Φ Δ x y + (spectralPred Φ Wopt x y - T x y) := by ring
      rw [hsub, hWopt_res]
      ring
    simp_rw [hpt]
    rw [Finset.sum_comm]
    have hy_term : ∀ y : Y,
        (1 / (2 * (Fintype.card X : ℝ))) *
          (∑ x : X, ((spectralPred Φ Δ x y) ^ 2 +
            2 * (spectralPred Φ Δ x y) * (-(wd / (α + wd)) * spectralPred Φ W_star x y))) =
        (α / 2) * (∑ j : J, (Δ y j) ^ 2) -
          (α * wd / (α + wd)) * (∑ j : J, Δ y j * W_star y j) := by
      intro y
      rw [Finset.sum_add_distrib, mul_add]
      have h1 : (1 / (2 * (Fintype.card X : ℝ))) * (∑ x : X, (spectralPred Φ Δ x y) ^ 2) =
          (α / 2) * (∑ j : J, (Δ y j) ^ 2) := by
        have hsq : (∑ x : X, (spectralPred Φ Δ x y) ^ 2) =
            ∑ x : X, (∑ j : J, Δ y j * Φ x j) * (∑ j' : J, Δ y j' * Φ x j') := by
          refine Finset.sum_congr rfl fun x _ => by unfold spectralPred; ring
        have hi := hinner (Δ y) (Δ y) (hΔ_P y)
        rw [hΔ_P y] at hi
        calc (1 / (2 * (Fintype.card X : ℝ))) * (∑ x : X, (spectralPred Φ Δ x y) ^ 2)
            = (1 / 2 : ℝ) * ((1 / (Fintype.card X : ℝ)) *
                ∑ x : X, (∑ j : J, Δ y j * Φ x j) * (∑ j' : J, Δ y j' * Φ x j')) := by
              rw [hsq]; ring
          _ = (1 / 2 : ℝ) * (α * ∑ j : J, Δ y j * Δ y j) := by rw [hi]
          _ = (α / 2) * ∑ j : J, (Δ y j) ^ 2 := by
              have hsqj : (∑ j : J, Δ y j * Δ y j) = ∑ j : J, (Δ y j) ^ 2 :=
                Finset.sum_congr rfl fun j _ => by ring
              rw [hsqj]; ring
      have h2 : (1 / (2 * (Fintype.card X : ℝ))) *
            (∑ x : X, 2 * (spectralPred Φ Δ x y) * (-(wd / (α + wd)) * spectralPred Φ W_star x y)) =
          -(α * wd / (α + wd)) * (∑ j : J, Δ y j * W_star y j) := by
        have hfac : (∑ x : X, 2 * (spectralPred Φ Δ x y) *
              (-(wd / (α + wd)) * spectralPred Φ W_star x y)) =
            (-(2 * wd / (α + wd))) *
              ∑ x : X, (∑ j : J, Δ y j * Φ x j) * (∑ j' : J, W_star y j' * Φ x j') := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by unfold spectralPred; ring
        have hi := hinner (Δ y) (W_star y) (hWstar_P y)
        rw [hΔ_P y] at hi
        calc (1 / (2 * (Fintype.card X : ℝ))) *
              (∑ x : X, 2 * (spectralPred Φ Δ x y) * (-(wd / (α + wd)) * spectralPred Φ W_star x y))
            = (-(wd / (α + wd))) * ((1 / (Fintype.card X : ℝ)) *
                ∑ x : X, (∑ j : J, Δ y j * Φ x j) * (∑ j' : J, W_star y j' * Φ x j')) := by
              rw [hfac]; ring
          _ = (-(wd / (α + wd))) * (α * ∑ j : J, Δ y j * W_star y j) := by rw [hi]
          _ = -(α * wd / (α + wd)) * ∑ j : J, Δ y j * W_star y j := by ring
      rw [h1, h2]
      ring
    rw [Finset.mul_sum]
    simp_rw [hy_term, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hreg_diff :
      (wd / 2) * frobNormSq W - (wd / 2) * frobNormSq Wopt =
      (wd / 2) * (∑ y : Y, ∑ j : J, (Δ y j) ^ 2) +
        (α * wd / (α + wd)) * (∑ y : Y, ∑ j : J, Δ y j * W_star y j) := by
    unfold frobNormSq
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hy : ∀ y : Y,
        (∑ j : J, (W y j) ^ 2) - (∑ j : J, (Wopt y j) ^ 2) =
        (∑ j : J, (Δ y j) ^ 2) + (2 * α / (α + wd)) * (∑ j : J, Δ y j * W_star y j) := by
      intro y
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by
        dsimp only [Δ, Wopt]
        ring
    simp_rw [hy, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  unfold spectralLoss
  have hcombine :
      ((1 / (2 * (Fintype.card X : ℝ))) * ∑ x : X, ∑ y : Y, (spectralPred Φ W x y - T x y) ^ 2 +
        (wd / 2) * frobNormSq W) -
      ((1 / (2 * (Fintype.card X : ℝ))) * ∑ x : X, ∑ y : Y, (spectralPred Φ Wopt x y - T x y) ^ 2 +
        (wd / 2) * frobNormSq Wopt) =
      ((1 / (2 * (Fintype.card X : ℝ))) * ∑ x : X, ∑ y : Y, (spectralPred Φ W x y - T x y) ^ 2 -
        (1 / (2 * (Fintype.card X : ℝ))) * ∑ x : X, ∑ y : Y, (spectralPred Φ Wopt x y - T x y) ^ 2) +
      ((wd / 2) * frobNormSq W - (wd / 2) * frobNormSq Wopt) := by
    ring
  change _ = ((α + wd) / 2) * frobNormSq Δ
  unfold frobNormSq at *
  rw [hcombine, hdata_diff, hreg_diff]
  ring

/-- **Exact Spectral GD Convergence Time `T(ε, η, α, wd)`:**
whenever `0 < η * (α + wd) < 1`, `wd ≥ 0`, `W₀` is `P`-aligned, and `ε > 0`, for every
`t ≥ Real.log (D₀ / ε) / (2 * η * (α + wd))` (where `D₀ = frobNormSq (W₀ - W_wd*)`), BOTH:
1. Squared parameter distance `frobNormSq (W(t) - W_wd*) ≤ ε`, AND
2. Excess regularized loss `L_wd(W(t)) - L_wd(W_wd*) ≤ ((α + wd) / 2) * ε`. -/
theorem spectral_gd_convergence_time {Φ : X → J → ℝ} {P : (J → ℝ) → (J → ℝ)} {α : ℝ}
    (hG : SpectralProjGram Φ P α)
    {T : X → Y → ℝ} {W_star : Y → J → ℝ}
    (hWstar_P : ∀ y : Y, P (W_star y) = W_star y)
    (hreal : ∀ x y, T x y = spectralPred Φ W_star x y)
    {η wd ε : ℝ} (hwd : 0 ≤ wd) (hr0 : 0 < η * (α + wd)) (hr1 : η * (α + wd) < 1) (hε : 0 < ε)
    (W₀ : Y → J → ℝ) (hW₀_P : ∀ y, P (W₀ y) = W₀ y) (t : ℕ)
    (ht : Real.log (frobNormSq (fun y j => W₀ y j - (α / (α + wd)) * W_star y j) / ε) /
      (2 * η * (α + wd)) ≤ (t : ℝ)) :
    frobNormSq (fun y j =>
      spectralGDTrajectory Φ T η wd W₀ t y j - (α / (α + wd)) * W_star y j) ≤ ε ∧
    spectralLoss Φ T wd (spectralGDTrajectory Φ T η wd W₀ t) -
      spectralLoss Φ T wd (fun y j => (α / (α + wd)) * W_star y j) ≤
      ((α + wd) / 2) * ε := by
  have htraj := spectral_gd_exact_trajectory hG hWstar_P hreal (η := η) hwd W₀ t
  have hW_P : ∀ y, P (spectralGDTrajectory Φ T η wd W₀ t y) =
      spectralGDTrajectory Φ T η wd W₀ t y := by
    intro y
    funext j
    have hnull := htraj.2.1 y j
    rw [hW₀_P y, sub_self, mul_zero] at hnull
    exact (sub_eq_zero.mp hnull).symm
  let D₀ : ℝ := frobNormSq (fun y j => W₀ y j - (α / (α + wd)) * W_star y j)
  have hD₀_nn : 0 ≤ D₀ := frobNormSq_nonneg _
  have hdist_eq :
      frobNormSq (fun y j =>
        spectralGDTrajectory Φ T η wd W₀ t y j - (α / (α + wd)) * W_star y j) =
      (1 - η * (α + wd)) ^ (2 * t) * D₀ := by
    dsimp only [D₀]
    unfold frobNormSq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only
    rw [htraj.2.2.1 hW₀_P y j, mul_pow, ← pow_mul, mul_comm t 2]
  have hdist_le : (1 - η * (α + wd)) ^ (2 * t) * D₀ ≤ ε := by
    refine one_sub_pow_mul_le_of_log hr0 hr1 hD₀_nn hε ?_
    have h1 : Real.log (D₀ / ε) / (η * (α + wd)) =
        2 * (Real.log (D₀ / ε) / (2 * η * (α + wd))) := by
      have hne : η * (α + wd) ≠ 0 := ne_of_gt hr0
      field_simp [hne]
    rw [h1]
    push_cast
    linarith
  have hdist : frobNormSq (fun y j =>
      spectralGDTrajectory Φ T η wd W₀ t y j - (α / (α + wd)) * W_star y j) ≤ ε := by
    rw [hdist_eq]; exact hdist_le
  refine ⟨hdist, ?_⟩
  rw [spectralLoss_excess_eq_sqDist hG hWstar_P hreal hwd _ hW_P]
  have hαwd_nn : 0 ≤ (α + wd) / 2 := by linarith [hG.alpha_pos]
  exact mul_le_mul_of_nonneg_left hdist hαwd_nn

omit [Fintype Y] in
/-- **Exact Zero 0-1 Classification Error after Finite Time `T_cls`:**
for ARBITRARY initialization `W₀ : Y → J → ℝ` with uniform initial logit error bound `B₀ ≥ 0`,
under exact one-hot target `T x y = if y = target x then 1 else 0`, for every `t : ℕ` with
`Real.log (2 * B₀ * (α + wd) / α) / (η * (α + wd)) < t`, the trained readout `W(t)` achieves
exact strict margin across all inputs `x : X`. -/
theorem spectral_gd_zero_class_error_after_T [DecidableEq Y]
    {Φ : X → J → ℝ} {P : (J → ℝ) → (J → ℝ)} {α : ℝ}
    (hG : SpectralProjGram Φ P α)
    (target : X → Y) {W_star : Y → J → ℝ}
    (hWstar_P : ∀ y : Y, P (W_star y) = W_star y)
    (hreal : ∀ x y, (if y = target x then (1 : ℝ) else 0) = spectralPred Φ W_star x y)
    {η wd B₀ : ℝ} (hwd : 0 ≤ wd) (hr0 : 0 < η * (α + wd)) (hr1 : η * (α + wd) < 1)
    (hB₀ : 0 ≤ B₀) (W₀ : Y → J → ℝ)
    (hinit : ∀ x y,
      |spectralPred Φ W₀ x y - (α / (α + wd)) * (if y = target x then (1 : ℝ) else 0)| ≤ B₀)
    (t : ℕ)
    (ht : Real.log (2 * B₀ * (α + wd) / α) / (η * (α + wd)) < (t : ℝ)) :
    ∀ x : X, ∀ y : Y, y ≠ target x →
      spectralPred Φ (spectralGDTrajectory Φ (fun x y => if y = target x then 1 else 0) η wd W₀ t) x y <
      spectralPred Φ (spectralGDTrajectory Φ (fun x y => if y = target x then 1 else 0) η wd W₀ t) x
        (target x) := by
  have hα_pos : 0 < α := hG.alpha_pos
  have hαwd_pos : 0 < α + wd := by linarith
  let M : ℝ := α / (α + wd)
  have hM_pos : 0 < M := div_pos hα_pos hαwd_pos
  have hM2_pos : 0 < M / 2 := by positivity
  have h1mr_nn : 0 ≤ 1 - η * (α + wd) := by linarith
  have herr_lt : (1 - η * (α + wd)) ^ t * B₀ < M / 2 := by
    refine one_sub_pow_mul_lt_of_log hr0 hr1 hB₀ hM2_pos ?_
    have heq : B₀ / (M / 2) = 2 * B₀ * (α + wd) / α := by
      dsimp only [M]
      field_simp [ne_of_gt hα_pos, ne_of_gt hαwd_pos]
    rwa [heq]
  have htraj := (spectral_gd_exact_trajectory hG hWstar_P hreal (η := η) hwd W₀ t).2.2.2
  intro x y hy
  have htrue := htraj x (target x)
  have hwrong := htraj x y
  simp only [↓reduceIte, mul_one, hy, mul_zero, sub_zero] at htrue hwrong
  have htrue_err : |spectralPred Φ (spectralGDTrajectory Φ
      (fun x y => if y = target x then 1 else 0) η wd W₀ t) x (target x) - M| < M / 2 := by
    rw [htrue, abs_mul, abs_of_nonneg (pow_nonneg h1mr_nn t)]
    have hi := hinit x (target x)
    simp only [↓reduceIte, mul_one] at hi
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hi (pow_nonneg h1mr_nn t)) herr_lt
  have hwrong_err : |spectralPred Φ (spectralGDTrajectory Φ
      (fun x y => if y = target x then 1 else 0) η wd W₀ t) x y| < M / 2 := by
    rw [hwrong, abs_mul, abs_of_nonneg (pow_nonneg h1mr_nn t)]
    have hi := hinit x y
    simp only [hy, ↓reduceIte, mul_zero, sub_zero] at hi
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hi (pow_nonneg h1mr_nn t)) herr_lt
  have h1 := (abs_lt.mp htrue_err).1
  have h2 := (abs_lt.mp hwrong_err).2
  linarith

end GeneralSpectralEngine

/-! ## Section 2: Momentum-SGD Contraction, AdamW vs. Adam Decay & Sign-AdamW Convergence -/

section MomentumAndAdamWDynamics

/-- One Momentum-SGD step (`v' = β * v + ∇ L_wd(w)`, `w' = w - η * v'`) on `spectralLoss`. -/
def spectralMomentumStep {X Y J : Type*} [Fintype X] [Fintype Y] [Fintype J]
    (Φ : X → J → ℝ) (T : X → Y → ℝ) (η β wd : ℝ)
    (st : (Y → J → ℝ) × (Y → J → ℝ)) : (Y → J → ℝ) × (Y → J → ℝ) :=
  let v' : Y → J → ℝ := fun y j => β * st.2 y j + spectralGrad Φ T wd st.1 y j
  let w' : Y → J → ℝ := fun y j => st.1 y j - η * v' y j
  (w', v')

/-- Multi-step Momentum-SGD trajectory on `spectralLoss`. -/
def spectralMomentumTrajectory {X Y J : Type*} [Fintype X] [Fintype Y] [Fintype J]
    (Φ : X → J → ℝ) (T : X → Y → ℝ) (η β wd : ℝ)
    (W₀ V₀ : Y → J → ℝ) : ℕ → (Y → J → ℝ) × (Y → J → ℝ)
  | 0 => (W₀, V₀)
  | t + 1 => spectralMomentumStep Φ T η β wd (spectralMomentumTrajectory Φ T η β wd W₀ V₀ t)

/-- Exact eigen-decomposition geometric contraction of the 2×2 overdamped Momentum-SGD
companion system `u_{t+1} = β u_t + κ e_t`, `e_{t+1} = (1 - κ) e_t - β u_t`. -/
private theorem momentum_companion_bound {β κ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hκ0 : 0 < κ) (hκ : κ < (1 - β) ^ 2 / 4) (e u : ℕ → ℝ)
    (hrec : ∀ t, u (t + 1) = β * u t + κ * e t ∧ e (t + 1) = (1 - κ) * e t - β * u t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ, |e t| ≤ C * (1 - κ / 2) ^ t ∧ |u t| ≤ C * (1 - κ / 2) ^ t := by
  have hκ_lt1 : κ < 1 := by nlinarith
  set Δ : ℝ := (1 + β - κ) ^ 2 - 4 * β
  have hΔ_pos : 0 < Δ := by
    have h1 : Δ = (1 - β) ^ 2 - 2 * κ * (1 + β) + κ ^ 2 := by dsimp [Δ]; ring
    rw [h1]; nlinarith [sq_nonneg κ]
  have hΔ_lt : Δ < (1 - β) ^ 2 := by
    have h1 : Δ = (1 - β) ^ 2 - κ * (2 + 2 * β - κ) := by dsimp [Δ]; ring
    rw [h1]; nlinarith
  set sΔ : ℝ := Real.sqrt Δ
  have hsΔ_pos : 0 < sΔ := Real.sqrt_pos.mpr hΔ_pos
  have hsΔ_sq : sΔ ^ 2 = Δ := Real.sq_sqrt (le_of_lt hΔ_pos)
  have hsΔ_lt : sΔ < 1 - β := by
    have h1 : sΔ < Real.sqrt ((1 - β) ^ 2) := Real.sqrt_lt_sqrt (le_of_lt hΔ_pos) hΔ_lt
    rwa [Real.sqrt_sq (by linarith)] at h1
  set r₁ : ℝ := ((1 + β - κ) - sΔ) / 2
  set r₂ : ℝ := ((1 + β - κ) + sΔ) / 2
  have hdiff : r₂ - r₁ = sΔ := by dsimp [r₁, r₂]; ring
  have hr1_eq : r₁ ^ 2 - (1 + β - κ) * r₁ + β = 0 := by
    have h1 : r₁ ^ 2 - (1 + β - κ) * r₁ + β = (sΔ ^ 2 - Δ) / 4 := by dsimp [r₁, Δ]; ring
    rw [h1, hsΔ_sq, sub_self, zero_div]
  have hr2_eq : r₂ ^ 2 - (1 + β - κ) * r₂ + β = 0 := by
    have h1 : r₂ ^ 2 - (1 + β - κ) * r₂ + β = (sΔ ^ 2 - Δ) / 4 := by dsimp [r₂, Δ]; ring
    rw [h1, hsΔ_sq, sub_self, zero_div]
  have hr2_lt : r₂ < 1 - κ / 2 := by dsimp [r₂]; linarith
  have hr2_pos : 0 < r₂ := by dsimp [r₂]; linarith
  have hr1_nn : 0 ≤ r₁ := by
    have hprod : r₁ * r₂ = β := by
      have h1 : r₁ * r₂ - β = (Δ - sΔ ^ 2) / 4 := by dsimp [r₁, r₂, Δ]; ring
      rw [hsΔ_sq, sub_self, zero_div] at h1; linarith
    nlinarith
  let L : ℝ → ℕ → ℝ := fun r t => κ * e t + (r - 1 + κ) * u t
  have hL_pow : ∀ r : ℝ, r ^ 2 - (1 + β - κ) * r + β = 0 → ∀ t : ℕ, L r t = r ^ t * L r 0 := by
    intro r hr t
    induction t with
    | zero => simp [L]
    | succ k ih =>
      dsimp only [L] at ih ⊢
      rw [(hrec k).1, (hrec k).2, pow_succ', mul_assoc r (r ^ k), ← ih]
      have hpoly : κ * ((1 - κ) * e k - β * u k) + (r - 1 + κ) * (β * u k + κ * e k) -
          r * (κ * e k + (r - 1 + κ) * u k) = -(r ^ 2 - (1 + β - κ) * r + β) * u k := by ring
      rw [hr] at hpoly
      linarith
  set C1 : ℝ := (|L r₁ 0| + |L r₂ 0|) / (κ * sΔ)
  set C2 : ℝ := (|L r₁ 0| + |L r₂ 0|) / sΔ
  have hC1_nn : 0 ≤ C1 := by dsimp [C1]; positivity
  have hC2_nn : 0 ≤ C2 := by dsimp [C2]; positivity
  refine ⟨C1 + C2, by linarith, fun t => ?_⟩
  have hL1 := hL_pow r₁ hr1_eq t
  have hL2 := hL_pow r₂ hr2_eq t
  have hpow_nn : 0 ≤ (1 - κ / 2) ^ t := pow_nonneg (by linarith) t
  have hL1_bd : |L r₁ t| ≤ (1 - κ / 2) ^ t * |L r₁ 0| := by
    rw [hL1, abs_mul, abs_of_nonneg (pow_nonneg hr1_nn t)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr1_nn (by linarith) t) (abs_nonneg _)
  have hL2_bd : |L r₂ t| ≤ (1 - κ / 2) ^ t * |L r₂ 0| := by
    rw [hL2, abs_mul, abs_of_nonneg (pow_nonneg (le_of_lt hr2_pos) t)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_of_lt hr2_pos) (le_of_lt hr2_lt) t)
      (abs_nonneg _)
  have hu_eq : u t = (L r₂ t - L r₁ t) / sΔ := by
    have h1 : L r₂ t - L r₁ t = sΔ * u t := by dsimp only [L]; rw [← hdiff]; ring
    rw [h1, mul_div_cancel_left₀ _ (ne_of_gt hsΔ_pos)]
  have he_eq : e t = ((r₂ - 1 + κ) * L r₁ t - (r₁ - 1 + κ) * L r₂ t) / (κ * sΔ) := by
    have h1 : (r₂ - 1 + κ) * L r₁ t - (r₁ - 1 + κ) * L r₂ t = (κ * sΔ) * e t := by
      dsimp only [L]; rw [← hdiff]; ring
    rw [h1, mul_div_cancel_left₀ _ (ne_of_gt (mul_pos hκ0 hsΔ_pos))]
  have hc1 : |r₂ - 1 + κ| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hc2 : |r₁ - 1 + κ| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  constructor
  · rw [he_eq, abs_div, abs_of_pos (mul_pos hκ0 hsΔ_pos)]
    have hnum : |(r₂ - 1 + κ) * L r₁ t - (r₁ - 1 + κ) * L r₂ t| ≤
        (1 - κ / 2) ^ t * (|L r₁ 0| + |L r₂ 0|) := by
      calc |(r₂ - 1 + κ) * L r₁ t - (r₁ - 1 + κ) * L r₂ t|
          ≤ |r₂ - 1 + κ| * |L r₁ t| + |r₁ - 1 + κ| * |L r₂ t| := by
            rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
        _ ≤ 1 * |L r₁ t| + 1 * |L r₂ t| := by gcongr
        _ ≤ (1 - κ / 2) ^ t * |L r₁ 0| + (1 - κ / 2) ^ t * |L r₂ 0| := by linarith
        _ = (1 - κ / 2) ^ t * (|L r₁ 0| + |L r₂ 0|) := by ring
    have hdiv : |(r₂ - 1 + κ) * L r₁ t - (r₁ - 1 + κ) * L r₂ t| / (κ * sΔ) ≤
        C1 * (1 - κ / 2) ^ t := by
      calc |(r₂ - 1 + κ) * L r₁ t - (r₁ - 1 + κ) * L r₂ t| / (κ * sΔ)
          ≤ ((1 - κ / 2) ^ t * (|L r₁ 0| + |L r₂ 0|)) / (κ * sΔ) :=
            div_le_div_of_nonneg_right hnum (le_of_lt (mul_pos hκ0 hsΔ_pos))
        _ = C1 * (1 - κ / 2) ^ t := by dsimp [C1]; ring
    exact le_trans hdiv (mul_le_mul_of_nonneg_right (by linarith) hpow_nn)
  · rw [hu_eq, abs_div, abs_of_pos hsΔ_pos]
    have hnum : |L r₂ t - L r₁ t| ≤ (1 - κ / 2) ^ t * (|L r₁ 0| + |L r₂ 0|) := by
      calc |L r₂ t - L r₁ t|
          ≤ |L r₂ t| + |L r₁ t| := abs_sub _ _
        _ ≤ (1 - κ / 2) ^ t * |L r₂ 0| + (1 - κ / 2) ^ t * |L r₁ 0| := by linarith
        _ = (1 - κ / 2) ^ t * (|L r₁ 0| + |L r₂ 0|) := by ring
    have hdiv : |L r₂ t - L r₁ t| / sΔ ≤ C2 * (1 - κ / 2) ^ t := by
      calc |L r₂ t - L r₁ t| / sΔ
          ≤ ((1 - κ / 2) ^ t * (|L r₁ 0| + |L r₂ 0|)) / sΔ :=
            div_le_div_of_nonneg_right hnum (le_of_lt hsΔ_pos)
        _ = C2 * (1 - κ / 2) ^ t := by dsimp [C2]; ring
    exact le_trans hdiv (mul_le_mul_of_nonneg_right (by linarith) hpow_nn)

/-- **Momentum-SGD Exact Multi-Step Geometric Convergence (`spectral_momentum_multiStep_convergence`):**
under `SpectralProjGram Φ P α`, `0 ≤ β < 1`, `wd ≥ 0`, and overdamped step size
`0 < η * (α + wd) < (1 - β)² / 4`, starting from `P`-aligned `(W₀, V₀)`, both parameter error
`|w_t - W_wd*|` and velocity `|η v_t|` contract geometrically at rate `(1 - η * (α + wd) / 2) ^ t`. -/
theorem spectral_momentum_multiStep_convergence {X Y J : Type*} [Fintype X] [Fintype Y] [Fintype J]
    {Φ : X → J → ℝ} {P : (J → ℝ) → (J → ℝ)} {α : ℝ}
    (hG : SpectralProjGram Φ P α)
    {T : X → Y → ℝ} {W_star : Y → J → ℝ}
    (hWstar_P : ∀ y : Y, P (W_star y) = W_star y)
    (hreal : ∀ x y, T x y = spectralPred Φ W_star x y)
    {η β wd : ℝ} (hwd : 0 ≤ wd) (hη : 0 < η)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hκ : η * (α + wd) < (1 - β) ^ 2 / 4)
    (W₀ V₀ : Y → J → ℝ) (hW₀_P : ∀ y, P (W₀ y) = W₀ y) (hV₀_P : ∀ y, P (V₀ y) = V₀ y) :
    ∃ C : Y → J → ℝ, (∀ y j, 0 ≤ C y j) ∧
      ∀ (t : ℕ) (y : Y) (j : J),
        |(spectralMomentumTrajectory Φ T η β wd W₀ V₀ t).1 y j -
          (α / (α + wd)) * W_star y j| ≤
          C y j * (1 - η * (α + wd) / 2) ^ t ∧
        η * |(spectralMomentumTrajectory Φ T η β wd W₀ V₀ t).2 y j| ≤
          C y j * (1 - η * (α + wd) / 2) ^ t := by
  have hμ_pos : 0 < α + wd := by linarith [hG.alpha_pos]
  have hμ_ne : α + wd ≠ 0 := ne_of_gt hμ_pos
  have hκ0 : 0 < η * (α + wd) := mul_pos hη hμ_pos
  have halign : ∀ t : ℕ,
      (∀ y, P ((spectralMomentumTrajectory Φ T η β wd W₀ V₀ t).1 y) =
        (spectralMomentumTrajectory Φ T η β wd W₀ V₀ t).1 y) ∧
      (∀ y, P ((spectralMomentumTrajectory Φ T η β wd W₀ V₀ t).2 y) =
        (spectralMomentumTrajectory Φ T η β wd W₀ V₀ t).2 y) := by
    intro t
    induction t with
    | zero => exact ⟨hW₀_P, hV₀_P⟩
    | succ k ih =>
      have hvP : ∀ y, P ((spectralMomentumTrajectory Φ T η β wd W₀ V₀ (k + 1)).2 y) =
          (spectralMomentumTrajectory Φ T η β wd W₀ V₀ (k + 1)).2 y := by
        intro y
        have hfun : (spectralMomentumTrajectory Φ T η β wd W₀ V₀ (k + 1)).2 y =
            fun j => β * (spectralMomentumTrajectory Φ T η β wd W₀ V₀ k).2 y j +
              ((α + wd) * (spectralMomentumTrajectory Φ T η β wd W₀ V₀ k).1 y j + (-α) * W_star y j) := by
          funext j
          simp only [spectralMomentumTrajectory, spectralMomentumStep]
          rw [spectralGrad_eq_proj hG hWstar_P hreal wd _ y j, ih.1 y]
          ring
        have h1 := hG.proj_linear (α + wd) (-α)
          ((spectralMomentumTrajectory Φ T η β wd W₀ V₀ k).1 y) (W_star y)
        rw [ih.1 y, hWstar_P y] at h1
        have h2 := hG.proj_linear β 1
          ((spectralMomentumTrajectory Φ T η β wd W₀ V₀ k).2 y)
          (fun j => (α + wd) * (spectralMomentumTrajectory Φ T η β wd W₀ V₀ k).1 y j + (-α) * W_star y j)
        rw [ih.2 y, h1] at h2
        rw [hfun]
        funext j
        have hj := congrFun h2 j
        simpa using hj
      refine ⟨?_, hvP⟩
      intro y
      have hfun : (spectralMomentumTrajectory Φ T η β wd W₀ V₀ (k + 1)).1 y =
          fun j => (1 : ℝ) * (spectralMomentumTrajectory Φ T η β wd W₀ V₀ k).1 y j +
            (-η) * (spectralMomentumTrajectory Φ T η β wd W₀ V₀ (k + 1)).2 y j := by
        funext j
        simp only [spectralMomentumTrajectory, spectralMomentumStep]
        ring
      have h1 := hG.proj_linear 1 (-η)
        ((spectralMomentumTrajectory Φ T η β wd W₀ V₀ k).1 y)
        ((spectralMomentumTrajectory Φ T η β wd W₀ V₀ (k + 1)).2 y)
      rw [ih.1 y, hvP y] at h1
      rw [hfun]
      exact h1
  have hcoord : ∀ (y : Y) (j : J),
      ∃ c : ℝ, 0 ≤ c ∧ ∀ t : ℕ,
        |(spectralMomentumTrajectory Φ T η β wd W₀ V₀ t).1 y j -
          (α / (α + wd)) * W_star y j| ≤ c * (1 - η * (α + wd) / 2) ^ t ∧
        η * |(spectralMomentumTrajectory Φ T η β wd W₀ V₀ t).2 y j| ≤
          c * (1 - η * (α + wd) / 2) ^ t := by
    intro y j
    let e : ℕ → ℝ := fun t =>
      (spectralMomentumTrajectory Φ T η β wd W₀ V₀ t).1 y j - (α / (α + wd)) * W_star y j
    let u : ℕ → ℝ := fun t => η * (spectralMomentumTrajectory Φ T η β wd W₀ V₀ t).2 y j
    have hrec : ∀ t : ℕ, u (t + 1) = β * u t + (η * (α + wd)) * e t ∧
        e (t + 1) = (1 - η * (α + wd)) * e t - β * u t := by
      intro t
      have hu : u (t + 1) = β * u t + (η * (α + wd)) * e t := by
        dsimp only [u, e]
        simp only [spectralMomentumTrajectory, spectralMomentumStep]
        rw [spectralGrad_eq_proj hG hWstar_P hreal wd _ y j, (halign t).1 y]
        field_simp [hμ_ne]
        ring
      have he : e (t + 1) = (1 - η * (α + wd)) * e t - β * u t := by
        have h1 : e (t + 1) = e t - u (t + 1) := by
          dsimp only [e, u]
          simp only [spectralMomentumTrajectory, spectralMomentumStep]
          ring
        rw [h1, hu]; ring
      exact ⟨hu, he⟩
    obtain ⟨c, hc_nn, hcb⟩ := momentum_companion_bound hβ0 hβ1 hκ0 hκ e u hrec
    refine ⟨c, hc_nn, fun t => ?_⟩
    have ht := hcb t
    refine ⟨ht.1, ?_⟩
    have habs : η * |(spectralMomentumTrajectory Φ T η β wd W₀ V₀ t).2 y j| = |u t| := by
      dsimp only [u]; rw [abs_mul, abs_of_pos hη]
    rw [habs]
    exact ht.2
  choose C hC using hcoord
  exact ⟨C, fun y j => (hC y j).1, fun t y j => (hC y j).2 t⟩

/-- Scalar AdamW coordinate update with bias correction at step `t + 1`. -/
def adamWScalarUpdate (η wd β₁ β₂ ε : ℝ) (step : ℕ) (w mVal vVal g : ℝ) : ℝ × ℝ × ℝ :=
  let mNew := β₁ * mVal + (1 - β₁) * g
  let vNew := β₂ * vVal + (1 - β₂) * g ^ 2
  let mHat := mNew / (1 - β₁ ^ (step + 1))
  let vHat := vNew / (1 - β₂ ^ (step + 1))
  let wNew := (1 - η * wd) * w - η * (mHat / (Real.sqrt vHat + ε))
  (wNew, mNew, vNew)

/-- Vector AdamW / Adam optimizer state over an arbitrary coordinate index type `J`. -/
structure VecAdamState (J : Type*) where
  params : J → ℝ
  m1 : J → ℝ
  v2 : J → ℝ
  step : ℕ

/-- Coordinatewise AdamW step on `VecAdamState J` using `adamWScalarUpdate`. -/
def vecAdamWStep {J : Type*} (η wd β₁ β₂ ε : ℝ) (g : J → ℝ) (st : VecAdamState J) :
    VecAdamState J where
  params j := (adamWScalarUpdate η wd β₁ β₂ ε st.step (st.params j) (st.m1 j) (st.v2 j) (g j)).1
  m1 j := (adamWScalarUpdate η wd β₁ β₂ ε st.step (st.params j) (st.m1 j) (st.v2 j) (g j)).2.1
  v2 j := (adamWScalarUpdate η wd β₁ β₂ ε st.step (st.params j) (st.m1 j) (st.v2 j) (g j)).2.2
  step := st.step + 1

/-- Multi-step AdamW trajectory driven by gradient oracle `grad`. -/
def vecAdamWTrajectory {J : Type*} (η wd β₁ β₂ ε : ℝ) (grad : ℕ → (J → ℝ) → (J → ℝ))
    (st₀ : VecAdamState J) : ℕ → VecAdamState J
  | 0 => st₀
  | t + 1 =>
    let st := vecAdamWTrajectory η wd β₁ β₂ ε grad st₀ t
    vecAdamWStep η wd β₁ β₂ ε (grad t st.params) st

/-- Multi-step Adam (`wd = 0`) trajectory driven by gradient oracle `grad`. -/
def vecAdamTrajectory {J : Type*} (η β₁ β₂ ε : ℝ) (grad : ℕ → (J → ℝ) → (J → ℝ))
    (st₀ : VecAdamState J) : ℕ → VecAdamState J :=
  vecAdamWTrajectory η 0 β₁ β₂ ε grad st₀

/-- **AdamW Spurious-Mode Exponential Decay (`adamW_spurious_mode_decay`):**
on ANY spurious / null-space coordinate `j : J` whose gradient is `0`, starting from zero moments,
decoupled AdamW with `0 < η * wd < 1` decays `|θ_j(t)| = (1 - η * wd)^t * |θ_j(0)| → 0`
exponentially, reaching `|θ_j(t)| ≤ δ` for every `t ≥ Real.log (|θ_j(0)| / δ) / (η * wd)`. -/
theorem adamW_spurious_mode_decay {J : Type*} (η wd β₁ β₂ ε : ℝ)
    (grad : ℕ → (J → ℝ) → (J → ℝ)) (st₀ : VecAdamState J) (j : J)
    (hzero_grad : ∀ t w, grad t w j = 0)
    (hm0 : st₀.m1 j = 0) (hv0 : st₀.v2 j = 0)
    (hr0 : 0 < η * wd) (hr1 : η * wd < 1) :
    (∀ t : ℕ,
      (vecAdamWTrajectory η wd β₁ β₂ ε grad st₀ t).params j = (1 - η * wd) ^ t * st₀.params j ∧
      |(vecAdamWTrajectory η wd β₁ β₂ ε grad st₀ t).params j| =
        (1 - η * wd) ^ t * |st₀.params j|) ∧
    (∀ (δ : ℝ) (t : ℕ), 0 < δ →
      Real.log (|st₀.params j| / δ) / (η * wd) ≤ (t : ℝ) →
      |(vecAdamWTrajectory η wd β₁ β₂ ε grad st₀ t).params j| ≤ δ) := by
  have hinv : ∀ t : ℕ,
      (vecAdamWTrajectory η wd β₁ β₂ ε grad st₀ t).params j = (1 - η * wd) ^ t * st₀.params j ∧
      (vecAdamWTrajectory η wd β₁ β₂ ε grad st₀ t).m1 j = 0 ∧
      (vecAdamWTrajectory η wd β₁ β₂ ε grad st₀ t).v2 j = 0 := by
    intro t
    induction t with
    | zero => simp [vecAdamWTrajectory, hm0, hv0]
    | succ k ih =>
      rcases ih with ⟨hp, hm, hv⟩
      simp only [vecAdamWTrajectory, vecAdamWStep, adamWScalarUpdate, hzero_grad, hm, hv,
        mul_zero, add_zero, zero_div, sub_zero, hp, pow_succ']
      exact ⟨by ring, trivial, by ring⟩
  have h1mr_nn : 0 ≤ 1 - η * wd := by linarith
  have hexact : ∀ t : ℕ,
      (vecAdamWTrajectory η wd β₁ β₂ ε grad st₀ t).params j = (1 - η * wd) ^ t * st₀.params j ∧
      |(vecAdamWTrajectory η wd β₁ β₂ ε grad st₀ t).params j| =
        (1 - η * wd) ^ t * |st₀.params j| := by
    intro t
    refine ⟨(hinv t).1, ?_⟩
    rw [(hinv t).1, abs_mul, abs_of_nonneg (pow_nonneg h1mr_nn t)]
  refine ⟨hexact, ?_⟩
  intro δ t hδ ht
  rw [(hexact t).2]
  exact one_sub_pow_mul_le_of_log hr0 hr1 (abs_nonneg _) hδ ht

/-- **Adam Spurious-Mode Persistence (`adam_spurious_mode_persistence`):**
under the exact same zero-gradient spurious coordinate hypothesis, standard Adam (`wd = 0`) NEVER
decays spurious weights: `θ_j(t) = θ_j(0)` for ALL `t : ℕ`. -/
theorem adam_spurious_mode_persistence {J : Type*} (η β₁ β₂ ε : ℝ)
    (grad : ℕ → (J → ℝ) → (J → ℝ)) (st₀ : VecAdamState J) (j : J)
    (hzero_grad : ∀ t w, grad t w j = 0)
    (hm0 : st₀.m1 j = 0) (hv0 : st₀.v2 j = 0) (t : ℕ) :
    (vecAdamTrajectory η β₁ β₂ ε grad st₀ t).params j = st₀.params j := by
  have hinv : ∀ k : ℕ,
      (vecAdamWTrajectory η 0 β₁ β₂ ε grad st₀ k).params j = st₀.params j ∧
      (vecAdamWTrajectory η 0 β₁ β₂ ε grad st₀ k).m1 j = 0 ∧
      (vecAdamWTrajectory η 0 β₁ β₂ ε grad st₀ k).v2 j = 0 := by
    intro k
    induction k with
    | zero => exact ⟨rfl, hm0, hv0⟩
    | succ k ih =>
      rcases ih with ⟨hp, hm, hv⟩
      simp only [vecAdamWTrajectory, vecAdamWStep, adamWScalarUpdate, hzero_grad, hm, hv,
        mul_zero, sub_zero, one_mul, add_zero, zero_div, hp]
      exact ⟨trivial, trivial, by ring⟩
  exact (hinv t).1

/-- One decoupled sign-AdamW coordinate step using `Objects.Optimizer.realSign`:
`θ'(j) = (1 - η * wd) * θ(j) - η * realSign (θ j - w_star j)`. -/
def adamWSignStep {J : Type*} (η wd : ℝ) (w_star θ : J → ℝ) (j : J) : ℝ :=
  (1 - η * wd) * θ j - η * realSign (θ j - w_star j)

/-- Multi-step decoupled sign-AdamW trajectory. -/
def adamWSignTrajectory {J : Type*} (η wd : ℝ) (w_star θ₀ : J → ℝ) : ℕ → (J → ℝ)
  | 0 => θ₀
  | t + 1 => adamWSignStep η wd w_star (adamWSignTrajectory η wd w_star θ₀ t)

/-- **Decoupled Sign-AdamW Finite-Time Entry & Permanent Trapping (`adamW_sign_finite_time_convergence`):**
whenever `0 < η`, `0 ≤ wd`, `η * wd < 1`, `0 ≤ δ < 1`, and `wd * |w_star j| ≤ δ`, the trajectory
enters the `(1 + δ) * η`-ball around `w_star j` within `⌈|θ₀ j - w_star j| / ((1 - δ) * η)⌉₊`
steps and stays trapped inside it for ALL subsequent steps. -/
theorem adamW_sign_finite_time_convergence {J : Type*}
    {η wd δ : ℝ} (hη : 0 < η) (hwd : 0 ≤ wd) (hηwd : η * wd < 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (w_star θ₀ : J → ℝ) (j : J) (hdrift : wd * |w_star j| ≤ δ) :
    (∀ t : ℕ,
      |adamWSignTrajectory η wd w_star θ₀ t j - w_star j| ≤
        max ((1 + δ) * η) (|θ₀ j - w_star j| - (t : ℝ) * ((1 - δ) * η))) ∧
    (∀ t : ℕ, |θ₀ j - w_star j| / ((1 - δ) * η) ≤ (t : ℝ) →
      |adamWSignTrajectory η wd w_star θ₀ t j - w_star j| ≤ (1 + δ) * η) := by
  have hwdw_le : |wd * w_star j| ≤ δ := by
    rw [abs_mul, abs_of_nonneg hwd]; exact hdrift
  have hwdw_lo : -δ ≤ wd * w_star j := (abs_le.mp hwdw_le).1
  have hwdw_hi : wd * w_star j ≤ δ := (abs_le.mp hwdw_le).2
  have hηwd_nn : 0 ≤ η * wd := mul_nonneg (le_of_lt hη) hwd
  have h1m_pos : 0 < 1 - η * wd := by linarith
  have hstep_pos : ∀ x : ℝ, w_star j < x →
      -(1 + δ) * η < adamWSignStep η wd w_star (fun _ => x) j - w_star j ∧
      adamWSignStep η wd w_star (fun _ => x) j - w_star j ≤ (x - w_star j) - (1 - δ) * η := by
    intro x hx
    have he_pos : 0 < x - w_star j := by linarith
    dsimp only [adamWSignStep, realSign]
    simp only [he_pos, ↓reduceIte, mul_one]
    have he'_eq : (1 - η * wd) * x - η - w_star j =
        (1 - η * wd) * (x - w_star j) - η * (1 + wd * w_star j) := by ring
    rw [he'_eq]
    constructor
    · nlinarith [mul_pos h1m_pos he_pos]
    · have h1 : (1 - η * wd) * (x - w_star j) ≤ x - w_star j := by nlinarith
      nlinarith
  have hstep_neg : ∀ x : ℝ, x < w_star j →
      (x - w_star j) + (1 - δ) * η ≤ adamWSignStep η wd w_star (fun _ => x) j - w_star j ∧
      adamWSignStep η wd w_star (fun _ => x) j - w_star j < (1 + δ) * η := by
    intro x hx
    have he_neg : x - w_star j < 0 := by linarith
    have hnot : ¬ (0 < x - w_star j) := not_lt.mpr (le_of_lt he_neg)
    dsimp only [adamWSignStep, realSign]
    simp only [hnot, he_neg, ↓reduceIte]
    have he'_eq : (1 - η * wd) * x - η * -1 - w_star j =
        (1 - η * wd) * (x - w_star j) + η * (1 - wd * w_star j) := by ring
    rw [he'_eq]
    constructor
    · have h1 : x - w_star j ≤ (1 - η * wd) * (x - w_star j) := by nlinarith
      nlinarith
    · nlinarith [mul_neg_of_pos_of_neg h1m_pos he_neg]
  have hstep_abs : ∀ θ : J → ℝ,
      |adamWSignStep η wd w_star θ j - w_star j| ≤
        max ((1 + δ) * η) (|θ j - w_star j| - (1 - δ) * η) := by
    intro θ
    have hpt_eq : adamWSignStep η wd w_star θ j =
        adamWSignStep η wd w_star (fun _ => θ j) j := rfl
    rw [hpt_eq]
    rcases lt_trichotomy (w_star j) (θ j) with hgt | heq | hlt
    · have h := hstep_pos (θ j) hgt
      have habs : |θ j - w_star j| = θ j - w_star j := abs_of_pos (by linarith)
      rw [habs, abs_le]
      constructor
      · exact le_trans (neg_le_neg (le_max_left _ _)) (by linarith [h.1])
      · exact le_trans h.2 (le_max_right _ _)
    · dsimp only [adamWSignStep]
      rw [← heq, sub_self, realSign_zero, mul_zero, sub_zero]
      have h1 : (1 - η * wd) * w_star j - w_star j = -(η * (wd * w_star j)) := by ring
      rw [h1, abs_neg, abs_mul, abs_of_pos hη]
      exact le_trans (by nlinarith [hwdw_le]) (le_max_left _ _)
    · have h := hstep_neg (θ j) hlt
      have habs : |θ j - w_star j| = -(θ j - w_star j) := abs_of_neg (by linarith)
      rw [habs, abs_le]
      constructor
      · have hle : -max ((1 + δ) * η) (-(θ j - w_star j) - (1 - δ) * η) ≤
            (θ j - w_star j) + (1 - δ) * η := by
          have h2 := le_max_right ((1 + δ) * η) (-(θ j - w_star j) - (1 - δ) * η)
          linarith
        exact le_trans hle h.1
      · exact le_trans (le_of_lt h.2) (le_max_left _ _)
  have hinv : ∀ t : ℕ,
      |adamWSignTrajectory η wd w_star θ₀ t j - w_star j| ≤
        max ((1 + δ) * η) (|θ₀ j - w_star j| - (t : ℝ) * ((1 - δ) * η)) := by
    intro t
    induction t with
    | zero =>
      simp only [adamWSignTrajectory, Nat.cast_zero, zero_mul, sub_zero]
      exact le_max_right _ _
    | succ k ih =>
      simp only [adamWSignTrajectory]
      refine le_trans (hstep_abs _) ?_
      refine max_le (le_max_left _ _) ?_
      have h1 : |adamWSignTrajectory η wd w_star θ₀ k j - w_star j| - (1 - δ) * η ≤
          max ((1 + δ) * η) (|θ₀ j - w_star j| - (k : ℝ) * ((1 - δ) * η)) - (1 - δ) * η := by
        linarith
      refine le_trans h1 ?_
      by_cases hcmp : (1 + δ) * η ≤ |θ₀ j - w_star j| - (k : ℝ) * ((1 - δ) * η)
      · rw [max_eq_right hcmp]
        have hstep : |θ₀ j - w_star j| - (k : ℝ) * ((1 - δ) * η) - (1 - δ) * η =
            |θ₀ j - w_star j| - ((k + 1 : ℕ) : ℝ) * ((1 - δ) * η) := by push_cast; ring
        rw [hstep]
        exact le_max_right _ _
      · rw [max_eq_left (le_of_not_ge hcmp)]
        have hsub : (1 + δ) * η - (1 - δ) * η ≤ (1 + δ) * η := by nlinarith
        exact le_trans hsub (le_max_left _ _)
  refine ⟨hinv, ?_⟩
  intro t ht
  have hden_pos : 0 < (1 - δ) * η := mul_pos (by linarith) hη
  have hmul : |θ₀ j - w_star j| ≤ (t : ℝ) * ((1 - δ) * η) := by
    have h1 := mul_le_mul_of_nonneg_right ht (le_of_lt hden_pos)
    rwa [div_mul_cancel₀ _ (ne_of_gt hden_pos)] at h1
  have hle0 : |θ₀ j - w_star j| - (t : ℝ) * ((1 - δ) * η) ≤ (1 + δ) * η := by nlinarith
  exact le_trans (hinv t) (max_le (le_refl _) hle0)

end MomentumAndAdamWDynamics

/-! ## Section 3: Nonlinear Balanced 2-Layer Feature-Learning Dynamics -/

section NonlinearTwoLayerEmergence

/-- Two-layer factorized spectral amplitudes `(a, b)` across modes `j : J` (hidden scale `a j` and
readout scale `b j`), modeling genuine nonlinear feature-learning dynamics. -/
structure TwoLayerFactorState (J : Type*) where
  a : J → ℝ
  b : J → ℝ

/-- Nonconvex 2-layer factorized squared loss `(1 / 2) * ∑ j, (a j * b j - s* j)^2`. -/
def factorModeLoss {J : Type*} [Fintype J] (s_star : J → ℝ) (st : TwoLayerFactorState J) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : J, (st.a j * st.b j - s_star j) ^ 2

/-- Genuine calculus partial derivative of `factorModeLoss` with respect to first-layer weight `a j₀`. -/
theorem factorModeLoss_hasDerivAt_a {J : Type*} [Fintype J] (s_star : J → ℝ)
    (st : TwoLayerFactorState J) (j₀ : J) :
    HasDerivAt
      (fun t : ℝ => factorModeLoss s_star { st with a := fun j => if j = j₀ then t else st.a j })
      ((st.a j₀ * st.b j₀ - s_star j₀) * st.b j₀)
      (st.a j₀) := by
  unfold factorModeLoss
  have hterm : ∀ j ∈ (Finset.univ : Finset J),
      HasDerivAt
        (fun t : ℝ => ((if j = j₀ then t else st.a j) * st.b j - s_star j) ^ 2)
        (if j = j₀ then 2 * (st.a j₀ * st.b j₀ - s_star j₀) * st.b j₀ else 0)
        (st.a j₀) := by
    intro j _
    by_cases h : j = j₀
    · subst h
      simp only [↓reduceIte]
      have hlin : HasDerivAt (fun t : ℝ => t * st.b j - s_star j) (st.b j) (st.a j) := by
        simpa using ((hasDerivAt_id (st.a j)).mul_const (st.b j)).sub_const (s_star j)
      simpa [Nat.cast_ofNat, pow_one, mul_assoc] using hlin.fun_pow 2
    · simp only [h, ↓reduceIte]
      exact hasDerivAt_const (st.a j₀) ((st.a j * st.b j - s_star j) ^ 2)
  have hsum := (HasDerivAt.fun_sum hterm).const_mul (1 / 2 : ℝ)
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
  have hval : (1 / 2 : ℝ) * (2 * (st.a j₀ * st.b j₀ - s_star j₀) * st.b j₀) =
      (st.a j₀ * st.b j₀ - s_star j₀) * st.b j₀ := by ring
  rwa [hval] at hsum

/-- Genuine calculus partial derivative of `factorModeLoss` with respect to second-layer weight `b j₀`. -/
theorem factorModeLoss_hasDerivAt_b {J : Type*} [Fintype J] (s_star : J → ℝ)
    (st : TwoLayerFactorState J) (j₀ : J) :
    HasDerivAt
      (fun t : ℝ => factorModeLoss s_star { st with b := fun j => if j = j₀ then t else st.b j })
      ((st.a j₀ * st.b j₀ - s_star j₀) * st.a j₀)
      (st.b j₀) := by
  unfold factorModeLoss
  have hterm : ∀ j ∈ (Finset.univ : Finset J),
      HasDerivAt
        (fun t : ℝ => (st.a j * (if j = j₀ then t else st.b j) - s_star j) ^ 2)
        (if j = j₀ then 2 * (st.a j₀ * st.b j₀ - s_star j₀) * st.a j₀ else 0)
        (st.b j₀) := by
    intro j _
    by_cases h : j = j₀
    · subst h
      simp only [↓reduceIte]
      have hlin : HasDerivAt (fun t : ℝ => st.a j * t - s_star j) (st.a j) (st.b j) := by
        simpa using ((hasDerivAt_id (st.b j)).const_mul (st.a j)).sub_const (s_star j)
      simpa [Nat.cast_ofNat, pow_one, mul_assoc] using hlin.fun_pow 2
    · simp only [h, ↓reduceIte]
      exact hasDerivAt_const (st.b j₀) ((st.a j * st.b j - s_star j) ^ 2)
  have hsum := (HasDerivAt.fun_sum hterm).const_mul (1 / 2 : ℝ)
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
  have hval : (1 / 2 : ℝ) * (2 * (st.a j₀ * st.b j₀ - s_star j₀) * st.a j₀) =
      (st.a j₀ * st.b j₀ - s_star j₀) * st.a j₀ := by ring
  rwa [hval] at hsum

/-- One exact 2-layer gradient descent step on `factorModeLoss`:
`a' = a - η (a b - s*) b`, `b' = b - η (a b - s*) a`. -/
def twoLayerFactorGDStep {J : Type*} (η : ℝ) (s_star : J → ℝ)
    (st : TwoLayerFactorState J) : TwoLayerFactorState J where
  a j := st.a j - η * ((st.a j * st.b j - s_star j) * st.b j)
  b j := st.b j - η * ((st.a j * st.b j - s_star j) * st.a j)

/-- Multi-step 2-layer nonlinear GD trajectory from initialization `st₀`. -/
def twoLayerFactorGDTrajectory {J : Type*} (η : ℝ) (s_star : J → ℝ)
    (st₀ : TwoLayerFactorState J) : ℕ → TwoLayerFactorState J
  | 0 => st₀
  | t + 1 => twoLayerFactorGDStep η s_star (twoLayerFactorGDTrajectory η s_star st₀ t)

/-- **Exact Balance Preservation (`balanced_init_preserved`):**
symmetric initialization `a₀ j = b₀ j` is preserved identically at every step `t : ℕ`, reducing
the 2-layer dynamics to the exact cubic nonlinear saddle-escape recurrence
`a(t+1) = a(t) + η * a(t) * (s* - a(t)²)`. -/
theorem balanced_init_preserved {J : Type*} (η : ℝ) (s_star : J → ℝ)
    (st₀ : TwoLayerFactorState J) (j : J) (hbal : st₀.a j = st₀.b j) (t : ℕ) :
    (twoLayerFactorGDTrajectory η s_star st₀ t).a j =
      (twoLayerFactorGDTrajectory η s_star st₀ t).b j ∧
    (twoLayerFactorGDTrajectory η s_star st₀ (t + 1)).a j =
      (twoLayerFactorGDTrajectory η s_star st₀ t).a j +
        η * (twoLayerFactorGDTrajectory η s_star st₀ t).a j *
          (s_star j - ((twoLayerFactorGDTrajectory η s_star st₀ t).a j) ^ 2) := by
  have heq : ∀ k : ℕ, (twoLayerFactorGDTrajectory η s_star st₀ k).a j =
      (twoLayerFactorGDTrajectory η s_star st₀ k).b j := by
    intro k
    induction k with
    | zero => exact hbal
    | succ k ih =>
      simp only [twoLayerFactorGDTrajectory, twoLayerFactorGDStep, ih]
  refine ⟨heq t, ?_⟩
  simp only [twoLayerFactorGDTrajectory, twoLayerFactorGDStep, heq t]
  ring

/-- **Monotone Bounded Invariance (`balanced_twoLayer_monotone_bounded`):**
for `0 < s*`, `0 < η`, `η * s* ≤ 1 / 2`, and balanced initialization `0 < a₀ ≤ √s*`, the nonlinear
cubic trajectory stays strictly positive, monotonically nondecreasing, and bounded above by `√s*`. -/
theorem balanced_twoLayer_monotone_bounded {J : Type*} {η : ℝ} {s_star : J → ℝ}
    (st₀ : TwoLayerFactorState J) (j : J) (hbal : st₀.a j = st₀.b j)
    (hs : 0 < s_star j) (hη : 0 < η) (hηs : η * s_star j ≤ 1 / 2)
    (ha0_pos : 0 < st₀.a j) (ha0_le : st₀.a j ≤ Real.sqrt (s_star j)) :
    (∀ t : ℕ,
      0 < (twoLayerFactorGDTrajectory η s_star st₀ t).a j ∧
      (twoLayerFactorGDTrajectory η s_star st₀ t).a j ≤
        (twoLayerFactorGDTrajectory η s_star st₀ (t + 1)).a j ∧
      (twoLayerFactorGDTrajectory η s_star st₀ (t + 1)).a j ≤ Real.sqrt (s_star j)) ∧
    (∀ t₁ t₂ : ℕ, t₁ ≤ t₂ →
      (twoLayerFactorGDTrajectory η s_star st₀ t₁).a j ≤
        (twoLayerFactorGDTrajectory η s_star st₀ t₂).a j) := by
  have hsq_s : (Real.sqrt (s_star j)) ^ 2 = s_star j := Real.sq_sqrt (le_of_lt hs)
  have hstep : ∀ x : ℝ, 0 < x → x ≤ Real.sqrt (s_star j) →
      x ≤ x + η * x * (s_star j - x ^ 2) ∧ x + η * x * (s_star j - x ^ 2) ≤ Real.sqrt (s_star j) := by
    intro x hx_pos hx_le
    have hx2_le : x ^ 2 ≤ s_star j := by
      calc x ^ 2 ≤ (Real.sqrt (s_star j)) ^ 2 := by nlinarith
        _ = s_star j := hsq_s
    constructor
    · nlinarith [mul_pos hη hx_pos]
    · have hfac : s_star j - x ^ 2 = (Real.sqrt (s_star j) - x) * (Real.sqrt (s_star j) + x) := by
        nlinarith [hsq_s]
      have hbd : η * x * (Real.sqrt (s_star j) + x) ≤ 1 := by
        have h1 : x * (Real.sqrt (s_star j) + x) ≤ 2 * s_star j := by
          have hsq := hsq_s
          nlinarith [Real.sqrt_nonneg (s_star j)]
        nlinarith
      have hdiff_nn : 0 ≤ Real.sqrt (s_star j) - x := by linarith
      have hmul : η * x * (s_star j - x ^ 2) ≤ Real.sqrt (s_star j) - x := by
        calc η * x * (s_star j - x ^ 2)
            = (η * x * (Real.sqrt (s_star j) + x)) * (Real.sqrt (s_star j) - x) := by
              rw [hfac]; ring
          _ ≤ 1 * (Real.sqrt (s_star j) - x) := mul_le_mul_of_nonneg_right hbd hdiff_nn
          _ = Real.sqrt (s_star j) - x := one_mul _
      linarith
  have hbounds : ∀ t : ℕ,
      0 < (twoLayerFactorGDTrajectory η s_star st₀ t).a j ∧
      (twoLayerFactorGDTrajectory η s_star st₀ t).a j ≤ Real.sqrt (s_star j) := by
    intro t
    induction t with
    | zero => exact ⟨ha0_pos, ha0_le⟩
    | succ k ih =>
      rw [(balanced_init_preserved η s_star st₀ j hbal k).2]
      have hs' := hstep _ ih.1 ih.2
      exact ⟨lt_of_lt_of_le ih.1 hs'.1, hs'.2⟩
  have hmain : ∀ t : ℕ,
      0 < (twoLayerFactorGDTrajectory η s_star st₀ t).a j ∧
      (twoLayerFactorGDTrajectory η s_star st₀ t).a j ≤
        (twoLayerFactorGDTrajectory η s_star st₀ (t + 1)).a j ∧
      (twoLayerFactorGDTrajectory η s_star st₀ (t + 1)).a j ≤ Real.sqrt (s_star j) := by
    intro t
    have hb := hbounds t
    rw [(balanced_init_preserved η s_star st₀ j hbal t).2]
    have hs' := hstep _ hb.1 hb.2
    exact ⟨hb.1, hs'.1, hs'.2⟩
  refine ⟨hmain, ?_⟩
  intro t₁ t₂ hle
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc]
    exact le_trans ih (hmain (t₁ + k)).2.1

/-- **Two-Phase Saddle-Escape Grokking Delay & Convergence Time
(`balanced_twoLayer_escape_and_convergence_time`):**
proves all four nonlinear feature-learning phase-transition laws (small-init plateau delay lower
bound, saddle-escape upper bound `T₁`, Phase-2 geometric contraction, and total `T₁ + T₂`
convergence). -/
theorem balanced_twoLayer_escape_and_convergence_time {J : Type*} {η ε : ℝ} {s_star : J → ℝ}
    (st₀ : TwoLayerFactorState J) (j : J) (hbal : st₀.a j = st₀.b j)
    (hs : 0 < s_star j) (hη : 0 < η) (hηs : η * s_star j ≤ 1 / 2)
    (ha0_pos : 0 < st₀.a j) (ha0_small : (st₀.a j) ^ 2 < s_star j / 2) (hε : 0 < ε) :
    (∀ t : ℕ, (t : ℝ) < Real.log (Real.sqrt (s_star j / 2) / st₀.a j) / (η * s_star j) →
      ((twoLayerFactorGDTrajectory η s_star st₀ t).a j) ^ 2 < s_star j / 2) ∧
    (∀ t : ℕ,
      Nat.ceil (Real.log (Real.sqrt (s_star j / 2) / st₀.a j) /
        Real.log (1 + η * s_star j / 2)) + 1 ≤ t →
      s_star j / 2 ≤ ((twoLayerFactorGDTrajectory η s_star st₀ t).a j) ^ 2) ∧
    (∀ k : ℕ,
      0 ≤ s_star j -
          ((twoLayerFactorGDTrajectory η s_star st₀
            (Nat.ceil (Real.log (Real.sqrt (s_star j / 2) / st₀.a j) /
              Real.log (1 + η * s_star j / 2)) + 1 + k)).a j) ^ 2 ∧
      s_star j -
          ((twoLayerFactorGDTrajectory η s_star st₀
            (Nat.ceil (Real.log (Real.sqrt (s_star j / 2) / st₀.a j) /
              Real.log (1 + η * s_star j / 2)) + 1 + k)).a j) ^ 2 ≤
        (1 - η * s_star j) ^ k * (s_star j / 2)) ∧
    (∀ t : ℕ,
      Nat.ceil (Real.log (Real.sqrt (s_star j / 2) / st₀.a j) /
        Real.log (1 + η * s_star j / 2)) + 1 +
      Nat.ceil (Real.log (s_star j / (2 * ε)) / (η * s_star j)) ≤ t →
      |(twoLayerFactorGDTrajectory η s_star st₀ t).a j *
        (twoLayerFactorGDTrajectory η s_star st₀ t).b j - s_star j| ≤ ε) := by
  set T₁ : ℕ := Nat.ceil (Real.log (Real.sqrt (s_star j / 2) / st₀.a j) /
    Real.log (1 + η * s_star j / 2)) + 1
  set T₂ : ℕ := Nat.ceil (Real.log (s_star j / (2 * ε)) / (η * s_star j))
  set a : ℕ → ℝ := fun t => (twoLayerFactorGDTrajectory η s_star st₀ t).a j
  have ha0_le : st₀.a j ≤ Real.sqrt (s_star j) := by
    have h1 : (st₀.a j) ^ 2 ≤ s_star j := by linarith
    calc st₀.a j = Real.sqrt ((st₀.a j) ^ 2) := (Real.sqrt_sq (le_of_lt ha0_pos)).symm
      _ ≤ Real.sqrt (s_star j) := Real.sqrt_le_sqrt h1
  have hmb := balanced_twoLayer_monotone_bounded st₀ j hbal hs hη hηs ha0_pos ha0_le
  have hrec : ∀ t : ℕ, a (t + 1) = a t + η * a t * (s_star j - (a t) ^ 2) :=
    fun t => (balanced_init_preserved η s_star st₀ j hbal t).2
  have ha_pos : ∀ t : ℕ, 0 < a t := fun t => (hmb.1 t).1
  have ha_le_sqrt : ∀ t : ℕ, a t ≤ Real.sqrt (s_star j) := by
    intro t
    cases t with
    | zero => exact ha0_le
    | succ k => exact (hmb.1 k).2.2
  have ha_sq_le : ∀ t : ℕ, (a t) ^ 2 ≤ s_star j := by
    intro t
    calc (a t) ^ 2 ≤ (Real.sqrt (s_star j)) ^ 2 :=
          pow_le_pow_left₀ (le_of_lt (ha_pos t)) (ha_le_sqrt t) 2
      _ = s_star j := Real.sq_sqrt (le_of_lt hs)
  have hr_pos : 0 < η * s_star j := mul_pos hη hs
  have hs2_pos : 0 < s_star j / 2 := by linarith
  have hsqrt_s2_pos : 0 < Real.sqrt (s_star j / 2) := Real.sqrt_pos.mpr hs2_pos
  have hdelay : ∀ t : ℕ,
      (t : ℝ) < Real.log (Real.sqrt (s_star j / 2) / st₀.a j) / (η * s_star j) →
      (a t) ^ 2 < s_star j / 2 := by
    have hupper : ∀ t : ℕ, a t ≤ Real.exp (η * s_star j * (t : ℝ)) * st₀.a j := by
      intro t
      induction t with
      | zero => simp [a, twoLayerFactorGDTrajectory]
      | succ k ih =>
        have hstep_le : a (k + 1) ≤ (1 + η * s_star j) * a k := by
          rw [hrec k]
          nlinarith [mul_pos hη (ha_pos k), sq_nonneg (a k)]
        have hexp1 : 1 + η * s_star j ≤ Real.exp (η * s_star j) := by
          linarith [Real.add_one_le_exp (η * s_star j)]
        calc a (k + 1)
            ≤ (1 + η * s_star j) * a k := hstep_le
          _ ≤ Real.exp (η * s_star j) * (Real.exp (η * s_star j * (k : ℝ)) * st₀.a j) :=
              mul_le_mul hexp1 ih (le_of_lt (ha_pos k)) (le_of_lt (Real.exp_pos _))
          _ = Real.exp (η * s_star j * ((k + 1 : ℕ) : ℝ)) * st₀.a j := by
              rw [← mul_assoc, ← Real.exp_add]
              congr 2
              push_cast
              ring
    intro t ht
    have hrt : η * s_star j * (t : ℝ) < Real.log (Real.sqrt (s_star j / 2) / st₀.a j) := by
      have h1 := mul_lt_mul_of_pos_left ht hr_pos
      rwa [mul_div_cancel₀ _ (ne_of_gt hr_pos)] at h1
    have hexp_lt : Real.exp (η * s_star j * (t : ℝ)) < Real.sqrt (s_star j / 2) / st₀.a j := by
      calc Real.exp (η * s_star j * (t : ℝ))
          < Real.exp (Real.log (Real.sqrt (s_star j / 2) / st₀.a j)) := Real.exp_lt_exp.mpr hrt
        _ = Real.sqrt (s_star j / 2) / st₀.a j := Real.exp_log (div_pos hsqrt_s2_pos ha0_pos)
    have ha_lt : a t < Real.sqrt (s_star j / 2) := by
      calc a t ≤ Real.exp (η * s_star j * (t : ℝ)) * st₀.a j := hupper t
        _ < (Real.sqrt (s_star j / 2) / st₀.a j) * st₀.a j :=
            mul_lt_mul_of_pos_right hexp_lt ha0_pos
        _ = Real.sqrt (s_star j / 2) := div_mul_cancel₀ _ (ne_of_gt ha0_pos)
    have hsq := Real.sq_sqrt (le_of_lt hs2_pos)
    have hpos := ha_pos t
    nlinarith
  have hescape : ∀ t : ℕ, T₁ ≤ t → s_star j / 2 ≤ (a t) ^ 2 := by
    intro t ht
    by_contra hlt
    push Not at hlt
    have hbelow : ∀ k : ℕ, k ≤ t → (a k) ^ 2 < s_star j / 2 := by
      intro k hk
      have hle := hmb.2 k t hk
      have hk_pos := ha_pos k
      nlinarith
    have hgrow : ∀ k : ℕ, k ≤ t → (1 + η * s_star j / 2) ^ k * st₀.a j ≤ a k := by
      intro k
      induction k with
      | zero => intro _; simp [a, twoLayerFactorGDTrajectory]
      | succ m ih =>
        intro hm
        have hm' : m ≤ t := by omega
        have hbm : (a m) ^ 2 < s_star j / 2 := hbelow m hm'
        have hstep_ge : (1 + η * s_star j / 2) * a m ≤ a (m + 1) := by
          rw [hrec m]
          nlinarith [mul_pos hη (ha_pos m)]
        calc (1 + η * s_star j / 2) ^ (m + 1) * st₀.a j
            = (1 + η * s_star j / 2) * ((1 + η * s_star j / 2) ^ m * st₀.a j) := by
              rw [pow_succ', mul_assoc]
          _ ≤ (1 + η * s_star j / 2) * a m :=
              mul_le_mul_of_nonneg_left (ih hm') (by linarith)
          _ ≤ a (m + 1) := hstep_ge
    have hat_lt : a t < Real.sqrt (s_star j / 2) := by
      have h1 : Real.sqrt ((a t) ^ 2) < Real.sqrt (s_star j / 2) :=
        Real.sqrt_lt_sqrt (sq_nonneg _) hlt
      rwa [Real.sqrt_sq (le_of_lt (ha_pos t))] at h1
    have hpow_lt : (1 + η * s_star j / 2) ^ t < Real.sqrt (s_star j / 2) / st₀.a j := by
      have h1 : (1 + η * s_star j / 2) ^ t * st₀.a j < Real.sqrt (s_star j / 2) :=
        lt_of_le_of_lt (hgrow t (le_refl t)) hat_lt
      exact (lt_div_iff₀ ha0_pos).mpr h1
    have hbase_gt1 : 1 < 1 + η * s_star j / 2 := by linarith
    have hlog_base_pos : 0 < Real.log (1 + η * s_star j / 2) := Real.log_pos hbase_gt1
    have hlog_lt : (t : ℝ) * Real.log (1 + η * s_star j / 2) <
        Real.log (Real.sqrt (s_star j / 2) / st₀.a j) := by
      have h1 : Real.log ((1 + η * s_star j / 2) ^ t) <
          Real.log (Real.sqrt (s_star j / 2) / st₀.a j) :=
        Real.log_lt_log (pow_pos (by linarith) t) hpow_lt
      rwa [Real.log_pow] at h1
    have ht_lt : (t : ℝ) <
        Real.log (Real.sqrt (s_star j / 2) / st₀.a j) / Real.log (1 + η * s_star j / 2) :=
      (lt_div_iff₀ hlog_base_pos).mpr hlog_lt
    have hceil : Real.log (Real.sqrt (s_star j / 2) / st₀.a j) /
        Real.log (1 + η * s_star j / 2) < (T₁ : ℝ) := by
      dsimp only [T₁]
      push_cast
      linarith [Nat.le_ceil (Real.log (Real.sqrt (s_star j / 2) / st₀.a j) /
        Real.log (1 + η * s_star j / 2))]
    have ht_ge : (T₁ : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  have hphase2 : ∀ k : ℕ,
      0 ≤ s_star j - (a (T₁ + k)) ^ 2 ∧
      s_star j - (a (T₁ + k)) ^ 2 ≤ (1 - η * s_star j) ^ k * (s_star j / 2) := by
    intro k
    refine ⟨by linarith [ha_sq_le (T₁ + k)], ?_⟩
    induction k with
    | zero =>
      simp only [add_zero, pow_zero, one_mul]
      linarith [hescape T₁ (le_refl T₁)]
    | succ m ih =>
      have hge : s_star j / 2 ≤ (a (T₁ + m)) ^ 2 := hescape (T₁ + m) (by omega)
      have hgap_nn : 0 ≤ s_star j - (a (T₁ + m)) ^ 2 := by linarith [ha_sq_le (T₁ + m)]
      have hstep_sq : (a (T₁ + (m + 1))) ^ 2 ≥
          (a (T₁ + m)) ^ 2 + 2 * η * (a (T₁ + m)) ^ 2 * (s_star j - (a (T₁ + m)) ^ 2) := by
        rw [← Nat.add_assoc, hrec (T₁ + m)]
        have hsq_nn : 0 ≤ (η * a (T₁ + m) * (s_star j - (a (T₁ + m)) ^ 2)) ^ 2 := sq_nonneg _
        nlinarith
      have hrate_ge : η * s_star j * (s_star j - (a (T₁ + m)) ^ 2) ≤
          2 * η * (a (T₁ + m)) ^ 2 * (s_star j - (a (T₁ + m)) ^ 2) := by
        have h1 : η * s_star j ≤ 2 * η * (a (T₁ + m)) ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_right h1 hgap_nn
      have hcontract : s_star j - (a (T₁ + (m + 1))) ^ 2 ≤
          (1 - η * s_star j) * (s_star j - (a (T₁ + m)) ^ 2) := by
        linarith
      calc s_star j - (a (T₁ + (m + 1))) ^ 2
          ≤ (1 - η * s_star j) * (s_star j - (a (T₁ + m)) ^ 2) := hcontract
        _ ≤ (1 - η * s_star j) * ((1 - η * s_star j) ^ m * (s_star j / 2)) :=
            mul_le_mul_of_nonneg_left ih (by linarith)
        _ = (1 - η * s_star j) ^ (m + 1) * (s_star j / 2) := by rw [pow_succ', mul_assoc]
  refine ⟨hdelay, hescape, hphase2, ?_⟩
  intro t ht
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show T₁ ≤ t by omega)
  have hk_ge : T₂ ≤ k := by omega
  have hbal_t := (balanced_init_preserved η s_star st₀ j hbal (T₁ + k)).1
  change |(twoLayerFactorGDTrajectory η s_star st₀ (T₁ + k)).a j *
      (twoLayerFactorGDTrajectory η s_star st₀ (T₁ + k)).b j - s_star j| ≤ ε
  rw [← hbal_t, ← sq]
  change |(a (T₁ + k)) ^ 2 - s_star j| ≤ ε
  have hp2 := hphase2 k
  rw [abs_sub_comm, abs_of_nonneg hp2.1]
  refine le_trans hp2.2 ?_
  refine one_sub_pow_mul_le_of_log hr_pos (by linarith) (le_of_lt hs2_pos) hε ?_
  have hdiv : (s_star j / 2) / ε = s_star j / (2 * ε) := by ring
  rw [hdiv]
  have hceil : Real.log (s_star j / (2 * ε)) / (η * s_star j) ≤ (T₂ : ℝ) :=
    Nat.le_ceil _
  have hkR : (T₂ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
  linarith

end NonlinearTwoLayerEmergence

/-! ## Section 4: Finite-Sample Empirical Ridge GD, Algorithmic Stability & Population Risk -/

section FiniteSampleRidgeGD

variable {X Y J : Type*} [Fintype Y] [Fintype J]

/-- Pointwise prediction squared-norm bound via `Foundations.LinearAlgebra.rowDot_sq_sum_le`:
`∑ c, ⟨W c, Φ x⟩² ≤ R_sq * ‖W‖_F²` whenever `‖Φ x‖² ≤ R_sq`. -/
theorem spectralPred_sq_sum_le (Φ : X → J → ℝ) (W : Y → J → ℝ) (x : X) {R_sq : ℝ}
    (hΦ : ∑ j : J, (Φ x j) ^ 2 ≤ R_sq) :
    ∑ c : Y, (spectralPred Φ W x c) ^ 2 ≤ R_sq * frobNormSq W :=
  rowDot_sq_sum_le W (Φ x) hΦ

/-- Single-coordinate prediction error bound via `Foundations.LinearAlgebra.abs_rowDot_le`:
`|⟨W c, Φ x⟩| ≤ √R_sq * √(‖W‖_F²)`. -/
theorem abs_spectralPred_le (Φ : X → J → ℝ) (W : Y → J → ℝ) (x : X) (c : Y) {R_sq : ℝ}
    (hR : 0 ≤ R_sq) (hΦ : ∑ j : J, (Φ x j) ^ 2 ≤ R_sq) :
    |spectralPred Φ W x c| ≤ Real.sqrt R_sq * Real.sqrt (frobNormSq W) :=
  abs_rowDot_le W (Φ x) c hR hΦ

/-- Exact finite-sample empirical `L₂`-regularized squared loss on dataset
`S : Fin n → X × (Y → ℝ)` with feature map `Φ : X → J → ℝ` and weight decay `wd`. -/
def empRidgeLoss {n : ℕ} (Φ : X → J → ℝ) (wd : ℝ)
    (S : Fin n → X × (Y → ℝ)) (W : Y → J → ℝ) : ℝ :=
  (1 / (2 * (n : ℝ))) *
    (∑ i : Fin n, ∑ c : Y, (spectralPred Φ W (S i).1 c - (S i).2 c) ^ 2) +
  (wd / 2) * frobNormSq W

/-- Exact analytical gradient of `empRidgeLoss Φ wd S` with respect to readout `W`. -/
def empRidgeGrad {n : ℕ} (Φ : X → J → ℝ) (wd : ℝ)
    (S : Fin n → X × (Y → ℝ)) (W : Y → J → ℝ) (c : Y) (j : J) : ℝ :=
  (1 / (n : ℝ)) * (∑ i : Fin n, (spectralPred Φ W (S i).1 c - (S i).2 c) * Φ (S i).1 j) +
    wd * W c j

/-- One finite-sample empirical gradient-descent step on `empRidgeLoss Φ wd S`. -/
def empRidgeGDStep {n : ℕ} (Φ : X → J → ℝ) (η wd : ℝ)
    (S : Fin n → X × (Y → ℝ)) (W : Y → J → ℝ) : Y → J → ℝ :=
  fun c j => W c j - η * empRidgeGrad Φ wd S W c j

/-- `t`-step finite-sample empirical GD trajectory from initialization `W₀`. -/
def empRidgeGDTrajectory {n : ℕ} (Φ : X → J → ℝ) (η wd : ℝ)
    (S : Fin n → X × (Y → ℝ)) (W₀ : Y → J → ℝ) : ℕ → (Y → J → ℝ)
  | 0 => W₀
  | t + 1 => empRidgeGDStep Φ η wd S (empRidgeGDTrajectory Φ η wd S W₀ t)

/-- Unregularized population squared risk over a finite input space `X`. -/
def popSqRisk [Fintype X] (Φ : X → J → ℝ) (T : X → Y → ℝ) (W : Y → J → ℝ) : ℝ :=
  (1 / (2 * (Fintype.card X : ℝ))) * ∑ x : X, ∑ y : Y, (spectralPred Φ W x y - T x y) ^ 2

/-- **Genuine Calculus Verification of `empRidgeGrad`:** for every coordinate `(c₀, j₀)`,
`empRidgeGrad Φ wd S W c₀ j₀` is the exact real derivative of `empRidgeLoss Φ wd S` with
respect to `W c₀ j₀`. -/
theorem empRidgeLoss_hasDerivAt {n : ℕ} (Φ : X → J → ℝ) (wd : ℝ)
    (S : Fin n → X × (Y → ℝ)) (W : Y → J → ℝ) (c₀ : Y) (j₀ : J) :
    HasDerivAt
      (fun t : ℝ => empRidgeLoss Φ wd S (fun c j => if c = c₀ ∧ j = j₀ then t else W c j))
      (empRidgeGrad Φ wd S W c₀ j₀)
      (W c₀ j₀) := by
  let W_of : ℝ → Y → J → ℝ := fun t c j => if c = c₀ ∧ j = j₀ then t else W c j
  have hW_eq : W_of (W c₀ j₀) = W := by
    funext c j
    by_cases h : c = c₀ ∧ j = j₀ <;> simp [W_of, h]
  have hpred_deriv : ∀ (x : X) (c : Y),
      HasDerivAt (fun t : ℝ => spectralPred Φ (W_of t) x c)
        (if c = c₀ then Φ x j₀ else 0) (W c₀ j₀) := by
    intro x c
    unfold spectralPred
    have hterm : ∀ j ∈ (Finset.univ : Finset J),
        HasDerivAt (fun t : ℝ => W_of t c j * Φ x j)
          ((if c = c₀ ∧ j = j₀ then (1 : ℝ) else 0) * Φ x j) (W c₀ j₀) := by
      intro j _
      by_cases h : c = c₀ ∧ j = j₀
      · rcases h with ⟨rfl, rfl⟩
        simp only [W_of, and_self, ↓reduceIte, one_mul]
        simpa using (hasDerivAt_id (W c j)).mul_const (Φ x j)
      · simp only [W_of, h, ↓reduceIte, zero_mul]
        exact hasDerivAt_const (W c₀ j₀) (W c j * Φ x j)
    have hsum := HasDerivAt.fun_sum hterm
    have hval : (∑ j : J, (if c = c₀ ∧ j = j₀ then (1 : ℝ) else 0) * Φ x j) =
        if c = c₀ then Φ x j₀ else 0 := by
      by_cases hc : c = c₀ <;> simp [hc]
    rwa [hval] at hsum
  have hdata_deriv :
      HasDerivAt
        (fun t : ℝ => (1 / (2 * (n : ℝ))) *
          ∑ i : Fin n, ∑ c : Y, (spectralPred Φ (W_of t) (S i).1 c - (S i).2 c) ^ 2)
        ((1 / (n : ℝ)) *
          ∑ i : Fin n, (spectralPred Φ W (S i).1 c₀ - (S i).2 c₀) * Φ (S i).1 j₀)
        (W c₀ j₀) := by
    have hinner : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        HasDerivAt (fun t : ℝ => ∑ c : Y, (spectralPred Φ (W_of t) (S i).1 c - (S i).2 c) ^ 2)
          (2 * (spectralPred Φ W (S i).1 c₀ - (S i).2 c₀) * Φ (S i).1 j₀) (W c₀ j₀) := by
      intro i _
      have hcterm : ∀ c ∈ (Finset.univ : Finset Y),
          HasDerivAt (fun t : ℝ => (spectralPred Φ (W_of t) (S i).1 c - (S i).2 c) ^ 2)
            (2 * (spectralPred Φ W (S i).1 c - (S i).2 c) * (if c = c₀ then Φ (S i).1 j₀ else 0))
            (W c₀ j₀) := by
        intro c _
        have hpow := ((hpred_deriv (S i).1 c).sub_const ((S i).2 c)).fun_pow 2
        have hval : spectralPred Φ (W_of (W c₀ j₀)) (S i).1 c = spectralPred Φ W (S i).1 c := by
          rw [hW_eq]
        rw [hval] at hpow
        simpa [Nat.cast_ofNat, pow_one, mul_assoc] using hpow
      have hsum := HasDerivAt.fun_sum hcterm
      have hsimp : (∑ c : Y, 2 * (spectralPred Φ W (S i).1 c - (S i).2 c) *
          (if c = c₀ then Φ (S i).1 j₀ else 0)) =
          2 * (spectralPred Φ W (S i).1 c₀ - (S i).2 c₀) * Φ (S i).1 j₀ := by
        have hpt : ∀ c : Y,
            2 * (spectralPred Φ W (S i).1 c - (S i).2 c) * (if c = c₀ then Φ (S i).1 j₀ else 0) =
              if c = c₀ then 2 * (spectralPred Φ W (S i).1 c₀ - (S i).2 c₀) * Φ (S i).1 j₀
              else 0 := by
          intro c; by_cases hc : c = c₀ <;> simp [hc]
        simp_rw [hpt]
        simp
      rwa [hsimp] at hsum
    have htot := (HasDerivAt.fun_sum hinner).const_mul (1 / (2 * (n : ℝ)))
    have hsimp : (1 / (2 * (n : ℝ))) *
        (∑ i : Fin n, 2 * (spectralPred Φ W (S i).1 c₀ - (S i).2 c₀) * Φ (S i).1 j₀) =
        (1 / (n : ℝ)) * ∑ i : Fin n, (spectralPred Φ W (S i).1 c₀ - (S i).2 c₀) * Φ (S i).1 j₀ := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rwa [hsimp] at htot
  have hreg_deriv :
      HasDerivAt
        (fun t : ℝ => (wd / 2) * frobNormSq (W_of t))
        (wd * W c₀ j₀) (W c₀ j₀) := by
    unfold frobNormSq
    have hc : ∀ c ∈ (Finset.univ : Finset Y),
        HasDerivAt (fun t : ℝ => ∑ j : J, (W_of t c j) ^ 2)
          (if c = c₀ then 2 * W c₀ j₀ else 0) (W c₀ j₀) := by
      intro c _
      have hj : ∀ j ∈ (Finset.univ : Finset J),
          HasDerivAt (fun t : ℝ => (W_of t c j) ^ 2)
            (if c = c₀ ∧ j = j₀ then 2 * W c₀ j₀ else 0) (W c₀ j₀) := by
        intro j _
        by_cases h : c = c₀ ∧ j = j₀
        · rcases h with ⟨rfl, rfl⟩
          simp only [W_of, and_self, ↓reduceIte]
          simpa [Nat.cast_ofNat, pow_one] using (hasDerivAt_id (W c j)).fun_pow 2
        · simp only [W_of, h, ↓reduceIte]
          exact hasDerivAt_const (W c₀ j₀) ((W c j) ^ 2)
      have hsum := HasDerivAt.fun_sum hj
      have hsimp : (∑ j : J, if c = c₀ ∧ j = j₀ then 2 * W c₀ j₀ else 0) =
          if c = c₀ then 2 * W c₀ j₀ else 0 := by
        by_cases hc0 : c = c₀ <;> simp [hc0]
      rwa [hsimp] at hsum
    have htot := (HasDerivAt.fun_sum hc).const_mul (wd / 2)
    have hsimp : (wd / 2) * (∑ c : Y, if c = c₀ then 2 * W c₀ j₀ else 0) = wd * W c₀ j₀ := by
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    rwa [hsimp] at htot
  unfold empRidgeLoss empRidgeGrad
  exact hdata_deriv.add hreg_deriv

/-- **Exact Quadratic Taylor Identity for `empRidgeLoss`:** holds identically for every dataset `S`
and every pair of weight matrices `W, W'`. -/
theorem empRidgeLoss_exact_quadratic_identity {n : ℕ} (Φ : X → J → ℝ) (wd : ℝ)
    (S : Fin n → X × (Y → ℝ)) (W W' : Y → J → ℝ) :
    empRidgeLoss Φ wd S W' - empRidgeLoss Φ wd S W -
        frobInner (empRidgeGrad Φ wd S W) (fun c j => W' c j - W c j) =
      (1 / (2 * (n : ℝ))) *
        (∑ i : Fin n, ∑ c : Y, (spectralPred Φ (fun c' j => W' c' j - W c' j) (S i).1 c) ^ 2) +
      (wd / 2) * frobNormSq (fun c j => W' c j - W c j) := by
  let Δ : Y → J → ℝ := fun c j => W' c j - W c j
  have hpred_split : ∀ (i : Fin n) (c : Y),
      spectralPred Φ W' (S i).1 c - (S i).2 c =
        spectralPred Φ Δ (S i).1 c + (spectralPred Φ W (S i).1 c - (S i).2 c) := by
    intro i c
    unfold spectralPred
    have h1 : (∑ j : J, W' c j * Φ (S i).1 j) - (∑ j : J, W c j * Φ (S i).1 j) =
        ∑ j : J, Δ c j * Φ (S i).1 j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by dsimp only [Δ]; ring
    linarith
  have hdata_diff :
      (1 / (2 * (n : ℝ))) * (∑ i : Fin n, ∑ c : Y, (spectralPred Φ W' (S i).1 c - (S i).2 c) ^ 2) -
      (1 / (2 * (n : ℝ))) * (∑ i : Fin n, ∑ c : Y, (spectralPred Φ W (S i).1 c - (S i).2 c) ^ 2) =
      (1 / (2 * (n : ℝ))) * (∑ i : Fin n, ∑ c : Y, (spectralPred Φ Δ (S i).1 c) ^ 2) +
      (1 / (n : ℝ)) * (∑ i : Fin n, ∑ c : Y,
        (spectralPred Φ W (S i).1 c - (S i).2 c) * spectralPred Φ Δ (S i).1 c) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hpt : ∀ i : Fin n,
        (∑ c : Y, (spectralPred Φ W' (S i).1 c - (S i).2 c) ^ 2) -
        (∑ c : Y, (spectralPred Φ W (S i).1 c - (S i).2 c) ^ 2) =
        (∑ c : Y, (spectralPred Φ Δ (S i).1 c) ^ 2) +
        2 * (∑ c : Y, (spectralPred Φ W (S i).1 c - (S i).2 c) * spectralPred Φ Δ (S i).1 c) := by
      intro i
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => by rw [hpred_split i c]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hgrad_inner :
      frobInner (empRidgeGrad Φ wd S W) Δ =
      (1 / (n : ℝ)) * (∑ i : Fin n, ∑ c : Y,
        (spectralPred Φ W (S i).1 c - (S i).2 c) * spectralPred Φ Δ (S i).1 c) +
      wd * frobInner W Δ := by
    unfold frobInner empRidgeGrad
    have hsplit : ∀ c : Y, ∀ j : J,
        ((1 / (n : ℝ)) * (∑ i : Fin n, (spectralPred Φ W (S i).1 c - (S i).2 c) * Φ (S i).1 j) +
          wd * W c j) * Δ c j =
        (1 / (n : ℝ)) * (∑ i : Fin n, (spectralPred Φ W (S i).1 c - (S i).2 c) * (Δ c j * Φ (S i).1 j)) +
          wd * (W c j * Δ c j) := by
      intro c j
      rw [add_mul, mul_assoc, Finset.sum_mul]
      congr 1
      · congr 1; refine Finset.sum_congr rfl fun i _ => by ring
      · ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    congr 1
    have hc_eq : ∀ c : Y,
        (∑ j : J, ∑ i : Fin n, (spectralPred Φ W (S i).1 c - (S i).2 c) * (Δ c j * Φ (S i).1 j)) =
        ∑ i : Fin n, (spectralPred Φ W (S i).1 c - (S i).2 c) * spectralPred Φ Δ (S i).1 c := by
      intro c
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold spectralPred
      rw [Finset.mul_sum]
    simp_rw [hc_eq]
    exact Finset.sum_comm
  have hreg_diff :
      (wd / 2) * frobNormSq W' - (wd / 2) * frobNormSq W =
      (wd / 2) * frobNormSq Δ + wd * frobInner W Δ := by
    unfold frobNormSq frobInner
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hpt : ∀ c : Y,
        (∑ j : J, (W' c j) ^ 2) - (∑ j : J, (W c j) ^ 2) =
        (∑ j : J, (Δ c j) ^ 2) + 2 * (∑ j : J, W c j * Δ c j) := by
      intro c
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by dsimp only [Δ]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  unfold empRidgeLoss
  linarith

/-- **Strong Convexity, Smoothness, Strong Monotonicity & Baillon–Haddad Co-Coercivity
(`empRidgeLoss_stronglyConvex_and_smooth`):**
for every finite dataset `S` (`n ≥ 1`), `wd > 0`, and bounded features `‖Φ(x)‖² ≤ R_sq`,
`empRidgeLoss Φ wd S` is simultaneously `wd`-strongly convex, `(R_sq + wd)`-smooth,
`wd`-strongly monotone, and `(1 / (R_sq + wd))`-co-coercive. -/
theorem empRidgeLoss_stronglyConvex_and_smooth {n : ℕ} (hn : 1 ≤ n)
    (Φ : X → J → ℝ) {wd R_sq : ℝ} (hwd : 0 < wd) (hR : 0 ≤ R_sq)
    (hΦ : ∀ x : X, ∑ j : J, (Φ x j) ^ 2 ≤ R_sq)
    (S : Fin n → X × (Y → ℝ)) (W W' : Y → J → ℝ) :
    ((wd / 2) * frobNormSq (fun c j => W' c j - W c j) ≤
      empRidgeLoss Φ wd S W' - empRidgeLoss Φ wd S W -
        frobInner (empRidgeGrad Φ wd S W) (fun c j => W' c j - W c j)) ∧
    (empRidgeLoss Φ wd S W' - empRidgeLoss Φ wd S W -
        frobInner (empRidgeGrad Φ wd S W) (fun c j => W' c j - W c j) ≤
      ((R_sq + wd) / 2) * frobNormSq (fun c j => W' c j - W c j)) ∧
    (wd * frobNormSq (fun c j => W' c j - W c j) ≤
      frobInner (fun c j => empRidgeGrad Φ wd S W' c j - empRidgeGrad Φ wd S W c j)
        (fun c j => W' c j - W c j)) ∧
    ((1 / (R_sq + wd)) *
        frobNormSq (fun c j => empRidgeGrad Φ wd S W' c j - empRidgeGrad Φ wd S W c j) ≤
      frobInner (fun c j => empRidgeGrad Φ wd S W' c j - empRidgeGrad Φ wd S W c j)
        (fun c j => W' c j - W c j)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hL_pos : 0 < R_sq + wd := by linarith
  have hsc : ∀ A B : Y → J → ℝ,
      (wd / 2) * frobNormSq (fun c j => B c j - A c j) ≤
        empRidgeLoss Φ wd S B - empRidgeLoss Φ wd S A -
          frobInner (empRidgeGrad Φ wd S A) (fun c j => B c j - A c j) := by
    intro A B
    rw [empRidgeLoss_exact_quadratic_identity]
    have hdata_nn : 0 ≤ (1 / (2 * (n : ℝ))) *
        (∑ i : Fin n, ∑ c : Y, (spectralPred Φ (fun c' j => B c' j - A c' j) (S i).1 c) ^ 2) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    linarith
  have hsm : ∀ A B : Y → J → ℝ,
      empRidgeLoss Φ wd S B - empRidgeLoss Φ wd S A -
          frobInner (empRidgeGrad Φ wd S A) (fun c j => B c j - A c j) ≤
        ((R_sq + wd) / 2) * frobNormSq (fun c j => B c j - A c j) := by
    intro A B
    rw [empRidgeLoss_exact_quadratic_identity]
    have hsum_le :
        (∑ i : Fin n, ∑ c : Y, (spectralPred Φ (fun c' j => B c' j - A c' j) (S i).1 c) ^ 2) ≤
        (n : ℝ) * (R_sq * frobNormSq (fun c j => B c j - A c j)) := by
      calc (∑ i : Fin n, ∑ c : Y, (spectralPred Φ (fun c' j => B c' j - A c' j) (S i).1 c) ^ 2)
          ≤ ∑ _i : Fin n, (R_sq * frobNormSq (fun c j => B c j - A c j)) :=
            Finset.sum_le_sum fun i _ => spectralPred_sq_sum_le Φ _ (S i).1 (hΦ (S i).1)
        _ = (n : ℝ) * (R_sq * frobNormSq (fun c j => B c j - A c j)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hdata_le :
        (1 / (2 * (n : ℝ))) *
          (∑ i : Fin n, ∑ c : Y, (spectralPred Φ (fun c' j => B c' j - A c' j) (S i).1 c) ^ 2) ≤
        (R_sq / 2) * frobNormSq (fun c j => B c j - A c j) := by
      calc (1 / (2 * (n : ℝ))) * _
          ≤ (1 / (2 * (n : ℝ))) * ((n : ℝ) * (R_sq * frobNormSq (fun c j => B c j - A c j))) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = (R_sq / 2) * frobNormSq (fun c j => B c j - A c j) := by
            field_simp [hn_ne]
    linarith
  have hmono : wd * frobNormSq (fun c j => W' c j - W c j) ≤
      frobInner (fun c j => empRidgeGrad Φ wd S W' c j - empRidgeGrad Φ wd S W c j)
        (fun c j => W' c j - W c j) := by
    have h1 := hsc W W'
    have h2 := hsc W' W
    have hsym_norm : frobNormSq (fun c j => W c j - W' c j) =
        frobNormSq (fun c j => W' c j - W c j) := by
      unfold frobNormSq
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => by ring
    have hsym_in : frobInner (empRidgeGrad Φ wd S W') (fun c j => W c j - W' c j) =
        -frobInner (empRidgeGrad Φ wd S W') (fun c j => W' c j - W c j) := by
      unfold frobInner
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsym_norm, hsym_in] at h2
    rw [frobInner_sub_left]
    linarith
  have hbh : ∀ A B : Y → J → ℝ,
      (1 / (2 * (R_sq + wd))) *
        frobNormSq (fun c j => empRidgeGrad Φ wd S B c j - empRidgeGrad Φ wd S A c j) ≤
      empRidgeLoss Φ wd S B - empRidgeLoss Φ wd S A -
        frobInner (empRidgeGrad Φ wd S A) (fun c j => B c j - A c j) := by
    intro A B
    let g : Y → J → ℝ := fun c j => empRidgeGrad Φ wd S B c j - empRidgeGrad Φ wd S A c j
    let U : Y → J → ℝ := fun c j => B c j - (1 / (R_sq + wd)) * g c j
    have hlow := hsc A U
    have hup := hsm B U
    have hUB : (fun c j => U c j - B c j) = fun c j => -(1 / (R_sq + wd)) * g c j := by
      funext c j; dsimp only [U]; ring
    have hUA : (fun c j => U c j - A c j) =
        fun c j => (B c j - A c j) - (1 / (R_sq + wd)) * g c j := by
      funext c j; dsimp only [U]; ring
    have hlow_nn : 0 ≤ (wd / 2) * frobNormSq (fun c j => U c j - A c j) :=
      mul_nonneg (by linarith) (frobNormSq_nonneg _)
    have hin_UA : frobInner (empRidgeGrad Φ wd S A) (fun c j => U c j - A c j) =
        frobInner (empRidgeGrad Φ wd S A) (fun c j => B c j - A c j) -
        (1 / (R_sq + wd)) * frobInner (empRidgeGrad Φ wd S A) g := by
      rw [hUA, frobInner_sub_right, frobInner_smul_right]
    have hin_UB : frobInner (empRidgeGrad Φ wd S B) (fun c j => U c j - B c j) =
        -(1 / (R_sq + wd)) * frobInner (empRidgeGrad Φ wd S B) g := by
      rw [hUB, frobInner_smul_right]
    have hnorm_UB : frobNormSq (fun c j => U c j - B c j) =
        (1 / (R_sq + wd)) ^ 2 * frobNormSq g := by
      rw [hUB, frobNormSq_smul]; ring
    rw [hin_UA] at hlow
    rw [hin_UB, hnorm_UB] at hup
    have hg_sq : frobInner (empRidgeGrad Φ wd S B) g - frobInner (empRidgeGrad Φ wd S A) g =
        frobNormSq g := by
      rw [← frobInner_sub_left]
      exact frobInner_self g
    have hcoef : ((R_sq + wd) / 2) * ((1 / (R_sq + wd)) ^ 2 * frobNormSq g) =
        (1 / (2 * (R_sq + wd))) * frobNormSq g := by
      field_simp [ne_of_gt hL_pos]
    have hcomb : (1 / (R_sq + wd)) * frobNormSq g - (1 / (2 * (R_sq + wd))) * frobNormSq g ≤
        empRidgeLoss Φ wd S B - empRidgeLoss Φ wd S A -
          frobInner (empRidgeGrad Φ wd S A) (fun c j => B c j - A c j) := by
      have hsub_in : (1 / (R_sq + wd)) * frobInner (empRidgeGrad Φ wd S B) g -
          (1 / (R_sq + wd)) * frobInner (empRidgeGrad Φ wd S A) g =
          (1 / (R_sq + wd)) * frobNormSq g := by
        rw [← mul_sub, hg_sq]
      linarith
    have hhalf : (1 / (R_sq + wd)) * frobNormSq g - (1 / (2 * (R_sq + wd))) * frobNormSq g =
        (1 / (2 * (R_sq + wd))) * frobNormSq g := by
      field_simp [ne_of_gt hL_pos]; ring
    linarith
  have hcoco : (1 / (R_sq + wd)) *
      frobNormSq (fun c j => empRidgeGrad Φ wd S W' c j - empRidgeGrad Φ wd S W c j) ≤
      frobInner (fun c j => empRidgeGrad Φ wd S W' c j - empRidgeGrad Φ wd S W c j)
        (fun c j => W' c j - W c j) := by
    have h1 := hbh W W'
    have h2 := hbh W' W
    have hsym_g : frobNormSq (fun c j => empRidgeGrad Φ wd S W c j - empRidgeGrad Φ wd S W' c j) =
        frobNormSq (fun c j => empRidgeGrad Φ wd S W' c j - empRidgeGrad Φ wd S W c j) := by
      unfold frobNormSq
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => by ring
    have hsym_in : frobInner (empRidgeGrad Φ wd S W') (fun c j => W c j - W' c j) =
        -frobInner (empRidgeGrad Φ wd S W') (fun c j => W' c j - W c j) := by
      unfold frobInner
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsym_g, hsym_in] at h2
    rw [frobInner_sub_left]
    have hadd : (1 / (2 * (R_sq + wd))) *
          frobNormSq (fun c j => empRidgeGrad Φ wd S W' c j - empRidgeGrad Φ wd S W c j) +
        (1 / (2 * (R_sq + wd))) *
          frobNormSq (fun c j => empRidgeGrad Φ wd S W' c j - empRidgeGrad Φ wd S W c j) =
        (1 / (R_sq + wd)) *
          frobNormSq (fun c j => empRidgeGrad Φ wd S W' c j - empRidgeGrad Φ wd S W c j) := by
      rw [← add_mul]
      congr 1
      field_simp [ne_of_gt hL_pos]; ring
    linarith
  exact ⟨hsc W W', hsm W W', hmono, hcoco⟩

/-- **Existence and Uniqueness of the Empirical Ridge Minimizer (`existsUnique_empRidgeMinimizer`):**
for every finite sample `S` (`n ≥ 1`) and `wd > 0`, there exists a unique readout matrix `W_star`
with `empRidgeGrad Φ wd S W_star = 0`, and it is the unique global minimizer of `empRidgeLoss`. -/
theorem existsUnique_empRidgeMinimizer {n : ℕ} (hn : 1 ≤ n)
    (Φ : X → J → ℝ) {wd : ℝ} (hwd : 0 < wd) (S : Fin n → X × (Y → ℝ)) :
    ∃! W_star : Y → J → ℝ,
      (∀ c j, empRidgeGrad Φ wd S W_star c j = 0) ∧
      (∀ W : Y → J → ℝ, empRidgeLoss Φ wd S W_star ≤ empRidgeLoss Φ wd S W) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  let H : (Y → J → ℝ) →ₗ[ℝ] (Y → J → ℝ) :=
    { toFun := fun W c j =>
        (1 / (n : ℝ)) * (∑ i : Fin n, spectralPred Φ W (S i).1 c * Φ (S i).1 j) + wd * W c j
      map_add' := fun A B => by
        funext c j
        simp only [Pi.add_apply]
        have hpred : ∀ i : Fin n,
            spectralPred Φ (A + B) (S i).1 c =
              spectralPred Φ A (S i).1 c + spectralPred Φ B (S i).1 c := by
          intro i; unfold spectralPred
          exact Eq.trans (Finset.sum_congr rfl fun j _ => add_mul (A c j) (B c j) (Φ (S i).1 j))
            Finset.sum_add_distrib
        simp_rw [hpred, add_mul, Finset.sum_add_distrib]
        ring
      map_smul' := fun r A => by
        funext c j
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hpred : ∀ i : Fin n,
            spectralPred Φ (r • A) (S i).1 c = r * spectralPred Φ A (S i).1 c := by
          intro i; unfold spectralPred
          exact Eq.trans (Finset.sum_congr rfl fun j _ => mul_assoc r (A c j) (Φ (S i).1 j))
            (Finset.mul_sum _ _ _).symm
        simp_rw [hpred, mul_assoc, ← Finset.mul_sum]
        ring }
  have hH_inj : Function.Injective H := by
    rw [injective_iff_map_eq_zero]
    intro W hW
    have hinner0 : frobInner (H W) W = 0 := by
      unfold frobInner
      refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun j _ => ?_
      have hcj := congrFun (congrFun hW c) j
      simp [hcj]
    have hinner_eq : frobInner (H W) W =
        (1 / (n : ℝ)) * (∑ i : Fin n, ∑ c : Y, (spectralPred Φ W (S i).1 c) ^ 2) +
          wd * frobNormSq W := by
      unfold frobInner frobNormSq
      have hHW : ∀ c j, H W c j =
          (1 / (n : ℝ)) * (∑ i : Fin n, spectralPred Φ W (S i).1 c * Φ (S i).1 j) + wd * W c j :=
        fun _ _ => rfl
      simp_rw [hHW]
      have hpt : ∀ c : Y, ∀ j : J,
          ((1 / (n : ℝ)) * (∑ i : Fin n, spectralPred Φ W (S i).1 c * Φ (S i).1 j) +
            wd * W c j) * W c j =
          (1 / (n : ℝ)) * (∑ i : Fin n, spectralPred Φ W (S i).1 c * (W c j * Φ (S i).1 j)) +
            wd * (W c j) ^ 2 := by
        intro c j
        rw [add_mul, mul_assoc, Finset.sum_mul]
        congr 1
        · congr 1; refine Finset.sum_congr rfl fun i _ => by ring
        · ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      congr 1
      have hc_eq : ∀ c : Y,
          (∑ j : J, ∑ i : Fin n, spectralPred Φ W (S i).1 c * (W c j * Φ (S i).1 j)) =
          ∑ i : Fin n, (spectralPred Φ W (S i).1 c) ^ 2 := by
        intro c
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum]
        unfold spectralPred
        ring
      simp_rw [hc_eq]
      exact Finset.sum_comm
    have hdata_nn : 0 ≤ (1 / (n : ℝ)) * (∑ i : Fin n, ∑ c : Y, (spectralPred Φ W (S i).1 c) ^ 2) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hnorm0 : frobNormSq W = 0 := by nlinarith [frobNormSq_nonneg W]
    exact (frobNormSq_eq_zero_iff W).mp hnorm0
  have hH_surj : Function.Surjective H := LinearMap.injective_iff_surjective.mp hH_inj
  let rhs : Y → J → ℝ := fun c j => (1 / (n : ℝ)) * ∑ i : Fin n, (S i).2 c * Φ (S i).1 j
  obtain ⟨W_star, hW_star⟩ := hH_surj rhs
  have hgrad0 : ∀ c j, empRidgeGrad Φ wd S W_star c j = 0 := by
    intro c j
    have hcj := congrFun (congrFun hW_star c) j
    unfold empRidgeGrad
    have hsub :
        (∑ i : Fin n, (spectralPred Φ W_star (S i).1 c - (S i).2 c) * Φ (S i).1 j) =
        (∑ i : Fin n, spectralPred Φ W_star (S i).1 c * Φ (S i).1 j) -
          (∑ i : Fin n, (S i).2 c * Φ (S i).1 j) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
    rw [hsub]
    change (1 / (n : ℝ)) * (∑ i : Fin n, spectralPred Φ W_star (S i).1 c * Φ (S i).1 j) +
        wd * W_star c j = (1 / (n : ℝ)) * ∑ i : Fin n, (S i).2 c * Φ (S i).1 j at hcj
    linarith
  have hmin : ∀ W : Y → J → ℝ, empRidgeLoss Φ wd S W_star ≤ empRidgeLoss Φ wd S W := by
    intro W
    have hq := empRidgeLoss_exact_quadratic_identity Φ wd S W_star W
    have hin0 : frobInner (empRidgeGrad Φ wd S W_star) (fun c j => W c j - W_star c j) = 0 := by
      unfold frobInner
      refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun j _ => by rw [hgrad0 c j, zero_mul]
    have hdata_nn : 0 ≤ (1 / (2 * (n : ℝ))) *
        (∑ i : Fin n, ∑ c : Y, (spectralPred Φ (fun c' j => W c' j - W_star c' j) (S i).1 c) ^ 2) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hreg_nn : 0 ≤ (wd / 2) * frobNormSq (fun c j => W c j - W_star c j) :=
      mul_nonneg (by linarith) (frobNormSq_nonneg _)
    linarith
  refine ⟨W_star, ⟨hgrad0, hmin⟩, ?_⟩
  intro W' ⟨hgrad', _⟩
  have hq := empRidgeLoss_exact_quadratic_identity Φ wd S W_star W'
  have hq' := empRidgeLoss_exact_quadratic_identity Φ wd S W' W_star
  have hin1 : frobInner (empRidgeGrad Φ wd S W_star) (fun c j => W' c j - W_star c j) = 0 := by
    unfold frobInner
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun j _ => by rw [hgrad0 c j, zero_mul]
  have hin2 : frobInner (empRidgeGrad Φ wd S W') (fun c j => W_star c j - W' c j) = 0 := by
    unfold frobInner
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun j _ => by rw [hgrad' c j, zero_mul]
  have hdata_nn1 : 0 ≤ (1 / (2 * (n : ℝ))) *
      (∑ i : Fin n, ∑ c : Y, (spectralPred Φ (fun c' j => W' c' j - W_star c' j) (S i).1 c) ^ 2) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hdata_nn2 : 0 ≤ (1 / (2 * (n : ℝ))) *
      (∑ i : Fin n, ∑ c : Y, (spectralPred Φ (fun c' j => W_star c' j - W' c' j) (S i).1 c) ^ 2) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hsym : frobNormSq (fun c j => W_star c j - W' c j) =
      frobNormSq (fun c j => W' c j - W_star c j) := by
    unfold frobNormSq
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => by ring
  have hnorm0 : frobNormSq (fun c j => W' c j - W_star c j) = 0 := by
    nlinarith [frobNormSq_nonneg (fun c j => W' c j - W_star c j)]
  have hdiff0 := (frobNormSq_eq_zero_iff (fun c j => W' c j - W_star c j)).mp hnorm0
  funext c j
  have hcj := congrFun (congrFun hdiff0 c) j
  exact sub_eq_zero.mp hcj

/-- Canonical empirical ridge minimizer mapping any dataset `S` to its unique ridge solution. -/
def empRidgeMinimizer {n : ℕ} (hn : 1 ≤ n) (Φ : X → J → ℝ) {wd : ℝ} (hwd : 0 < wd)
    (S : Fin n → X × (Y → ℝ)) : Y → J → ℝ :=
  (existsUnique_empRidgeMinimizer hn Φ hwd S).choose

theorem empRidgeMinimizer_grad_zero {n : ℕ} (hn : 1 ≤ n) (Φ : X → J → ℝ) {wd : ℝ} (hwd : 0 < wd)
    (S : Fin n → X × (Y → ℝ)) (c : Y) (j : J) :
    empRidgeGrad Φ wd S (empRidgeMinimizer hn Φ hwd S) c j = 0 :=
  (existsUnique_empRidgeMinimizer hn Φ hwd S).choose_spec.1.1 c j

theorem empRidgeMinimizer_isMin {n : ℕ} (hn : 1 ≤ n) (Φ : X → J → ℝ) {wd : ℝ} (hwd : 0 < wd)
    (S : Fin n → X × (Y → ℝ)) (W : Y → J → ℝ) :
    empRidgeLoss Φ wd S (empRidgeMinimizer hn Φ hwd S) ≤ empRidgeLoss Φ wd S W :=
  (existsUnique_empRidgeMinimizer hn Φ hwd S).choose_spec.1.2 W

/-- **Exact Empirical Ridge Minimizer Norm Bound:**
if `∀ i, ‖(S i).2‖² ≤ B_y²` (`0 ≤ B_y`), then the empirical ridge minimizer `W_star` satisfies
`‖W_star‖_F² ≤ B_y² / wd` and `‖W_star‖_F ≤ B_y / √wd`. -/
theorem empRidgeMinimizer_norm_bound {n : ℕ} (hn : 1 ≤ n)
    (Φ : X → J → ℝ) {wd B_y : ℝ} (hwd : 0 < wd) (hBy : 0 ≤ B_y)
    (S : Fin n → X × (Y → ℝ)) (hS_y : ∀ i : Fin n, ∑ c : Y, ((S i).2 c) ^ 2 ≤ B_y ^ 2)
    (W_star : Y → J → ℝ) (hopt : ∀ c j, empRidgeGrad Φ wd S W_star c j = 0) :
    frobNormSq W_star ≤ B_y ^ 2 / wd ∧
    Real.sqrt (frobNormSq W_star) ≤ B_y / Real.sqrt wd := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hmin : empRidgeLoss Φ wd S W_star ≤ empRidgeLoss Φ wd S (fun _ _ => 0) := by
    have hq := empRidgeLoss_exact_quadratic_identity Φ wd S W_star (fun _ _ => 0)
    have hin0 : frobInner (empRidgeGrad Φ wd S W_star) (fun c j => (0 : ℝ) - W_star c j) = 0 := by
      unfold frobInner
      refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun j _ => by rw [hopt c j, zero_mul]
    have hdata_nn : 0 ≤ (1 / (2 * (n : ℝ))) *
        (∑ i : Fin n, ∑ c : Y, (spectralPred Φ (fun c' j => (0 : ℝ) - W_star c' j) (S i).1 c) ^ 2) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hreg_nn : 0 ≤ (wd / 2) * frobNormSq (fun c j => (0 : ℝ) - W_star c j) :=
      mul_nonneg (by linarith) (frobNormSq_nonneg _)
    linarith
  have hlow : (wd / 2) * frobNormSq W_star ≤ empRidgeLoss Φ wd S W_star := by
    unfold empRidgeLoss
    have hdata_nn : 0 ≤ (1 / (2 * (n : ℝ))) *
        (∑ i : Fin n, ∑ c : Y, (spectralPred Φ W_star (S i).1 c - (S i).2 c) ^ 2) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    linarith
  have hzero_le : empRidgeLoss Φ wd S (fun _ _ => 0) ≤ B_y ^ 2 / 2 := by
    unfold empRidgeLoss frobNormSq spectralPred
    simp only [zero_mul, Finset.sum_const_zero, zero_sub, neg_sq, mul_zero, add_zero, zero_pow two_ne_zero]
    have hsum_le : (∑ i : Fin n, ∑ c : Y, ((S i).2 c) ^ 2) ≤ (n : ℝ) * B_y ^ 2 := by
      calc (∑ i : Fin n, ∑ c : Y, ((S i).2 c) ^ 2)
          ≤ ∑ _i : Fin n, B_y ^ 2 := Finset.sum_le_sum fun i _ => hS_y i
        _ = (n : ℝ) * B_y ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc (1 / (2 * (n : ℝ))) * (∑ i : Fin n, ∑ c : Y, ((S i).2 c) ^ 2)
        ≤ (1 / (2 * (n : ℝ))) * ((n : ℝ) * B_y ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = B_y ^ 2 / 2 := by field_simp [hn_ne]
  have hsq : frobNormSq W_star ≤ B_y ^ 2 / wd := by
    rw [le_div_iff₀ hwd]
    linarith
  refine ⟨hsq, ?_⟩
  calc Real.sqrt (frobNormSq W_star)
      ≤ Real.sqrt (B_y ^ 2 / wd) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (B_y ^ 2) / Real.sqrt wd := Real.sqrt_div (sq_nonneg B_y) wd
    _ = B_y / Real.sqrt wd := by rw [Real.sqrt_sq hBy]

/-- **Exact Finite-Sample Empirical Ridge GD Convergence (`empRidge_gd_exact_finiteSample_convergence`):**
proves monotone empirical loss descent, exact `(1 - η * wd)^t` parameter contraction to `W_star`,
and exact finite-sample convergence time `T_S(ε)`. -/
theorem empRidge_gd_exact_finiteSample_convergence {n : ℕ} (hn : 1 ≤ n)
    (Φ : X → J → ℝ) {wd R_sq η : ℝ} (hwd : 0 < wd) (hR : 0 ≤ R_sq)
    (hΦ : ∀ x : X, ∑ j : J, (Φ x j) ^ 2 ≤ R_sq)
    (hη0 : 0 < η) (hη_le : η ≤ 1 / (R_sq + wd))
    (S : Fin n → X × (Y → ℝ)) (W₀ W_star : Y → J → ℝ)
    (hopt : ∀ c j, empRidgeGrad Φ wd S W_star c j = 0) :
    (∀ t : ℕ,
      empRidgeLoss Φ wd S (empRidgeGDTrajectory Φ η wd S W₀ (t + 1)) ≤
        empRidgeLoss Φ wd S (empRidgeGDTrajectory Φ η wd S W₀ t)) ∧
    (∀ t : ℕ,
      frobNormSq (fun c j => empRidgeGDTrajectory Φ η wd S W₀ t c j - W_star c j) ≤
        (1 - η * wd) ^ t * frobNormSq (fun c j => W₀ c j - W_star c j)) ∧
    (∀ (ε : ℝ) (t : ℕ), 0 < ε →
      Real.log (frobNormSq (fun c j => W₀ c j - W_star c j) / ε) / (η * wd) ≤ (t : ℝ) →
      frobNormSq (fun c j => empRidgeGDTrajectory Φ η wd S W₀ t c j - W_star c j) ≤ ε ∧
      empRidgeLoss Φ wd S (empRidgeGDTrajectory Φ η wd S W₀ t) -
        empRidgeLoss Φ wd S W_star ≤ ((R_sq + wd) / 2) * ε) := by
  have hL_pos : 0 < R_sq + wd := by linarith
  have hηL : η * (R_sq + wd) ≤ 1 := (le_div_iff₀ hL_pos).mp hη_le
  have hηwd_pos : 0 < η * wd := mul_pos hη0 hwd
  have hηwd_le1 : η * wd ≤ 1 := by nlinarith
  have h1m_nn : 0 ≤ 1 - η * wd := by linarith
  have hdesc : ∀ t : ℕ,
      empRidgeLoss Φ wd S (empRidgeGDTrajectory Φ η wd S W₀ (t + 1)) ≤
        empRidgeLoss Φ wd S (empRidgeGDTrajectory Φ η wd S W₀ t) := by
    intro t
    set W := empRidgeGDTrajectory Φ η wd S W₀ t
    set g := empRidgeGrad Φ wd S W
    have hsm := (empRidgeLoss_stronglyConvex_and_smooth hn Φ hwd hR hΦ S W
      (empRidgeGDStep Φ η wd S W)).2.1
    have hdiff : (fun c j => empRidgeGDStep Φ η wd S W c j - W c j) = fun c j => (-η) * g c j := by
      funext c j; unfold empRidgeGDStep; ring
    rw [hdiff, frobInner_smul_right, frobInner_self, frobNormSq_smul] at hsm
    have hquad_le : (-η) * frobNormSq g + ((R_sq + wd) / 2) * ((-η) ^ 2 * frobNormSq g) ≤ 0 := by
      have hfac : (-η) * frobNormSq g + ((R_sq + wd) / 2) * ((-η) ^ 2 * frobNormSq g) =
          -η * (1 - η * (R_sq + wd) / 2) * frobNormSq g := by ring
      rw [hfac]
      have h1 : 0 ≤ 1 - η * (R_sq + wd) / 2 := by linarith
      have h2 : 0 ≤ η * (1 - η * (R_sq + wd) / 2) := mul_nonneg (le_of_lt hη0) h1
      nlinarith [frobNormSq_nonneg g]
    change empRidgeLoss Φ wd S (empRidgeGDStep Φ η wd S W) ≤ empRidgeLoss Φ wd S W
    linarith
  have hstep_contract : ∀ W : Y → J → ℝ,
      frobNormSq (fun c j => empRidgeGDStep Φ η wd S W c j - W_star c j) ≤
        (1 - η * wd) * frobNormSq (fun c j => W c j - W_star c j) := by
    intro W
    set g := empRidgeGrad Φ wd S W
    have hg_eq : (fun c j => empRidgeGrad Φ wd S W c j - empRidgeGrad Φ wd S W_star c j) = g := by
      funext c j; rw [hopt c j, sub_zero]
    have hscs := empRidgeLoss_stronglyConvex_and_smooth hn Φ hwd hR hΦ S W_star W
    have hmono : wd * frobNormSq (fun c j => W c j - W_star c j) ≤
        frobInner g (fun c j => W c j - W_star c j) := by
      simpa [hg_eq] using hscs.2.2.1
    have hcoco : (1 / (R_sq + wd)) * frobNormSq g ≤
        frobInner g (fun c j => W c j - W_star c j) := by
      simpa [hg_eq] using hscs.2.2.2
    have hinner_nn : 0 ≤ frobInner g (fun c j => W c j - W_star c j) :=
      le_trans (mul_nonneg (le_of_lt hwd) (frobNormSq_nonneg _)) hmono
    have hη2g : η ^ 2 * frobNormSq g ≤ η * frobInner g (fun c j => W c j - W_star c j) := by
      have h1 : frobNormSq g ≤ (R_sq + wd) * frobInner g (fun c j => W c j - W_star c j) := by
        have hmul := mul_le_mul_of_nonneg_left hcoco (le_of_lt hL_pos)
        rwa [← mul_assoc, mul_one_div_cancel (ne_of_gt hL_pos), one_mul] at hmul
      calc η ^ 2 * frobNormSq g
          ≤ η ^ 2 * ((R_sq + wd) * frobInner g (fun c j => W c j - W_star c j)) :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg η)
        _ = η * (η * (R_sq + wd)) * frobInner g (fun c j => W c j - W_star c j) := by ring
        _ ≤ η * 1 * frobInner g (fun c j => W c j - W_star c j) := by
            have h2 : η * (η * (R_sq + wd)) ≤ η * 1 := mul_le_mul_of_nonneg_left hηL (le_of_lt hη0)
            exact mul_le_mul_of_nonneg_right h2 hinner_nn
        _ = η * frobInner g (fun c j => W c j - W_star c j) := by ring
    have hexp :
        frobNormSq (fun c j => empRidgeGDStep Φ η wd S W c j - W_star c j) =
        frobNormSq (fun c j => W c j - W_star c j) -
          2 * η * frobInner g (fun c j => W c j - W_star c j) +
          η ^ 2 * frobNormSq g := by
      have hsplit : (fun c j => empRidgeGDStep Φ η wd S W c j - W_star c j) =
          fun c j => (W c j - W_star c j) - η * g c j := by
        funext c j; unfold empRidgeGDStep; ring
      rw [hsplit, frobNormSq_sub_eq, frobInner_smul_right, frobNormSq_smul, frobInner_comm]
      ring
    rw [hexp]
    have hηmono : η * (wd * frobNormSq (fun c j => W c j - W_star c j)) ≤
        η * frobInner g (fun c j => W c j - W_star c j) :=
      mul_le_mul_of_nonneg_left hmono (le_of_lt hη0)
    linarith
  have hcontract : ∀ t : ℕ,
      frobNormSq (fun c j => empRidgeGDTrajectory Φ η wd S W₀ t c j - W_star c j) ≤
        (1 - η * wd) ^ t * frobNormSq (fun c j => W₀ c j - W_star c j) := by
    intro t
    induction t with
    | zero => simp [empRidgeGDTrajectory]
    | succ k ih =>
      simp only [empRidgeGDTrajectory]
      calc frobNormSq (fun c j =>
              empRidgeGDStep Φ η wd S (empRidgeGDTrajectory Φ η wd S W₀ k) c j - W_star c j)
          ≤ (1 - η * wd) *
              frobNormSq (fun c j => empRidgeGDTrajectory Φ η wd S W₀ k c j - W_star c j) :=
            hstep_contract _
        _ ≤ (1 - η * wd) *
              ((1 - η * wd) ^ k * frobNormSq (fun c j => W₀ c j - W_star c j)) :=
            mul_le_mul_of_nonneg_left ih h1m_nn
        _ = (1 - η * wd) ^ (k + 1) * frobNormSq (fun c j => W₀ c j - W_star c j) := by
            rw [pow_succ', mul_assoc]
  refine ⟨hdesc, hcontract, ?_⟩
  intro ε t hε ht
  have hdist : frobNormSq (fun c j => empRidgeGDTrajectory Φ η wd S W₀ t c j - W_star c j) ≤ ε :=
    le_trans (hcontract t) (one_sub_pow_mul_le_of_log_le hηwd_pos hηwd_le1 (frobNormSq_nonneg _) hε ht)
  refine ⟨hdist, ?_⟩
  have hsm := (empRidgeLoss_stronglyConvex_and_smooth hn Φ hwd hR hΦ S W_star
    (empRidgeGDTrajectory Φ η wd S W₀ t)).2.1
  have hin0 : frobInner (empRidgeGrad Φ wd S W_star)
      (fun c j => empRidgeGDTrajectory Φ η wd S W₀ t c j - W_star c j) = 0 := by
    unfold frobInner
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun j _ => by rw [hopt c j, zero_mul]
  rw [hin0, sub_zero] at hsm
  exact le_trans hsm (mul_le_mul_of_nonneg_left hdist (by linarith))

/-- **Uniform Replace-One Stability (`empRidge_uniform_replaceOne_stability`):**
for any two neighboring datasets `S, S'` differing at index `i₀`, bounds replace-one stability
for the exact minimizer `W_S*`, finite-`T` GD iterates `W_S(T)`, and pointwise predictions. -/
theorem empRidge_uniform_replaceOne_stability {n : ℕ} (hn : 1 ≤ n)
    (Φ : X → J → ℝ) {wd R_sq B_y η : ℝ} (hwd : 0 < wd) (hR : 0 ≤ R_sq) (hBy : 0 ≤ B_y)
    (hΦ : ∀ x : X, ∑ j : J, (Φ x j) ^ 2 ≤ R_sq)
    (hη0 : 0 < η) (hη_le : η ≤ 1 / (R_sq + wd))
    (S S' : Fin n → X × (Y → ℝ)) (i₀ : Fin n) (hdiff : ∀ i : Fin n, i ≠ i₀ → S i = S' i)
    (hS_y : ∀ i : Fin n, ∑ c : Y, ((S i).2 c) ^ 2 ≤ B_y ^ 2)
    (hS'_y : ∀ i : Fin n, ∑ c : Y, ((S' i).2 c) ^ 2 ≤ B_y ^ 2)
    (W_S W_S' W₀ : Y → J → ℝ)
    (hopt : ∀ c j, empRidgeGrad Φ wd S W_S c j = 0)
    (hopt' : ∀ c j, empRidgeGrad Φ wd S' W_S' c j = 0) :
    (Real.sqrt (frobNormSq (fun c j => W_S c j - W_S' c j)) ≤
      (2 * Real.sqrt R_sq * (B_y + Real.sqrt R_sq * (B_y / Real.sqrt wd))) / ((n : ℝ) * wd)) ∧
    (∀ T : ℕ,
      Real.sqrt (frobNormSq (fun c j =>
        empRidgeGDTrajectory Φ η wd S W₀ T c j - empRidgeGDTrajectory Φ η wd S' W₀ T c j)) ≤
      (2 * Real.sqrt R_sq * (B_y + Real.sqrt R_sq * (B_y / Real.sqrt wd))) / ((n : ℝ) * wd) +
        2 * Real.sqrt ((1 - η * wd) ^ T) * (Real.sqrt (frobNormSq W₀) + B_y / Real.sqrt wd)) ∧
    (∀ (T : ℕ) (x : X) (c : Y),
      |spectralPred Φ (empRidgeGDTrajectory Φ η wd S W₀ T) x c -
        spectralPred Φ (empRidgeGDTrajectory Φ η wd S' W₀ T) x c| ≤
      Real.sqrt R_sq *
        ((2 * Real.sqrt R_sq * (B_y + Real.sqrt R_sq * (B_y / Real.sqrt wd))) / ((n : ℝ) * wd) +
          2 * Real.sqrt ((1 - η * wd) ^ T) * (Real.sqrt (frobNormSq W₀) + B_y / Real.sqrt wd))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  set R : ℝ := Real.sqrt R_sq
  set M_err : ℝ := B_y + R * (B_y / Real.sqrt wd)
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hM_nn : 0 ≤ M_err := add_nonneg hBy (mul_nonneg hR_nn (div_nonneg hBy (Real.sqrt_nonneg _)))
  have hW_bd := empRidgeMinimizer_norm_bound hn Φ hwd hBy S hS_y W_S hopt
  have hW'_bd := empRidgeMinimizer_norm_bound hn Φ hwd hBy S' hS'_y W_S' hopt'
  have hres_bd : ∀ (x : X) (y : Y → ℝ), (∑ c : Y, (y c) ^ 2 ≤ B_y ^ 2) →
      Real.sqrt (∑ c : Y, (spectralPred Φ W_S' x c - y c) ^ 2) ≤ M_err := by
    intro x y hy
    have hpred_sq : ∑ c : Y, (spectralPred Φ W_S' x c) ^ 2 ≤ (R * (B_y / Real.sqrt wd)) ^ 2 := by
      calc ∑ c : Y, (spectralPred Φ W_S' x c) ^ 2
          ≤ R_sq * frobNormSq W_S' := spectralPred_sq_sum_le Φ W_S' x (hΦ x)
        _ ≤ R_sq * (B_y ^ 2 / wd) := mul_le_mul_of_nonneg_left hW'_bd.1 hR
        _ = (R * (B_y / Real.sqrt wd)) ^ 2 := by
            rw [mul_pow, div_pow, Real.sq_sqrt hR, Real.sq_sqrt (le_of_lt hwd)]
    have hpred_norm : Real.sqrt (∑ c : Y, (spectralPred Φ W_S' x c) ^ 2) ≤
        R * (B_y / Real.sqrt wd) := by
      have hrhs_nn : 0 ≤ R * (B_y / Real.sqrt wd) :=
        mul_nonneg hR_nn (div_nonneg hBy (Real.sqrt_nonneg _))
      calc Real.sqrt (∑ c : Y, (spectralPred Φ W_S' x c) ^ 2)
          ≤ Real.sqrt ((R * (B_y / Real.sqrt wd)) ^ 2) := Real.sqrt_le_sqrt hpred_sq
        _ = R * (B_y / Real.sqrt wd) := Real.sqrt_sq hrhs_nn
    have hy_norm : Real.sqrt (∑ c : Y, (y c) ^ 2) ≤ B_y := by
      calc Real.sqrt (∑ c : Y, (y c) ^ 2) ≤ Real.sqrt (B_y ^ 2) := Real.sqrt_le_sqrt hy
        _ = B_y := Real.sqrt_sq hBy
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Y)
      (fun c => spectralPred Φ W_S' x c) (fun c => y c)
    have hsum_nn1 : 0 ≤ ∑ c : Y, (spectralPred Φ W_S' x c) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsum_nn2 : 0 ≤ ∑ c : Y, (y c) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hcross : -(∑ c : Y, spectralPred Φ W_S' x c * y c) ≤
        Real.sqrt (∑ c : Y, (spectralPred Φ W_S' x c) ^ 2) * Real.sqrt (∑ c : Y, (y c) ^ 2) := by
      have hsq_in : (∑ c : Y, spectralPred Φ W_S' x c * y c) ^ 2 ≤
          (Real.sqrt (∑ c : Y, (spectralPred Φ W_S' x c) ^ 2) * Real.sqrt (∑ c : Y, (y c) ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hsum_nn1, Real.sq_sqrt hsum_nn2]
        exact hcs
      have hnn := mul_nonneg (Real.sqrt_nonneg (∑ c : Y, (spectralPred Φ W_S' x c) ^ 2))
        (Real.sqrt_nonneg (∑ c : Y, (y c) ^ 2))
      nlinarith
    have htri_sq : ∑ c : Y, (spectralPred Φ W_S' x c - y c) ^ 2 ≤
        (Real.sqrt (∑ c : Y, (spectralPred Φ W_S' x c) ^ 2) + Real.sqrt (∑ c : Y, (y c) ^ 2)) ^ 2 := by
      have hexp : (∑ c : Y, (spectralPred Φ W_S' x c - y c) ^ 2) =
          (∑ c : Y, (spectralPred Φ W_S' x c) ^ 2) -
          2 * (∑ c : Y, spectralPred Φ W_S' x c * y c) +
          (∑ c : Y, (y c) ^ 2) := by
        have hpt : ∀ c : Y, (spectralPred Φ W_S' x c - y c) ^ 2 =
            (spectralPred Φ W_S' x c) ^ 2 - 2 * (spectralPred Φ W_S' x c * y c) + (y c) ^ 2 :=
          fun _ => by ring
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hexp, add_sq, Real.sq_sqrt hsum_nn1, Real.sq_sqrt hsum_nn2]
      linarith
    have htri : Real.sqrt (∑ c : Y, (spectralPred Φ W_S' x c - y c) ^ 2) ≤
        Real.sqrt (∑ c : Y, (spectralPred Φ W_S' x c) ^ 2) + Real.sqrt (∑ c : Y, (y c) ^ 2) := by
      calc Real.sqrt (∑ c : Y, (spectralPred Φ W_S' x c - y c) ^ 2)
          ≤ Real.sqrt ((Real.sqrt (∑ c : Y, (spectralPred Φ W_S' x c) ^ 2) +
              Real.sqrt (∑ c : Y, (y c) ^ 2)) ^ 2) := Real.sqrt_le_sqrt htri_sq
        _ = Real.sqrt (∑ c : Y, (spectralPred Φ W_S' x c) ^ 2) + Real.sqrt (∑ c : Y, (y c) ^ 2) :=
            Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    dsimp only [M_err]
    linarith
  set D : Y → J → ℝ := fun c j => empRidgeGrad Φ wd S' W_S' c j - empRidgeGrad Φ wd S W_S' c j
  have hD_eq : ∀ c j, D c j =
      (1 / (n : ℝ)) *
        ((spectralPred Φ W_S' (S' i₀).1 c - (S' i₀).2 c) * Φ (S' i₀).1 j -
         (spectralPred Φ W_S' (S i₀).1 c - (S i₀).2 c) * Φ (S i₀).1 j) := by
    intro c j
    dsimp only [D]
    unfold empRidgeGrad
    have hsum_sub :
        (∑ i : Fin n, (spectralPred Φ W_S' (S' i).1 c - (S' i).2 c) * Φ (S' i).1 j) -
        (∑ i : Fin n, (spectralPred Φ W_S' (S i).1 c - (S i).2 c) * Φ (S i).1 j) =
        (spectralPred Φ W_S' (S' i₀).1 c - (S' i₀).2 c) * Φ (S' i₀).1 j -
        (spectralPred Φ W_S' (S i₀).1 c - (S i₀).2 c) * Φ (S i₀).1 j := by
      rw [← Finset.sum_sub_distrib]
      have hpt : ∀ i : Fin n,
          (spectralPred Φ W_S' (S' i).1 c - (S' i).2 c) * Φ (S' i).1 j -
            (spectralPred Φ W_S' (S i).1 c - (S i).2 c) * Φ (S i).1 j =
          if i = i₀ then
            (spectralPred Φ W_S' (S' i₀).1 c - (S' i₀).2 c) * Φ (S' i₀).1 j -
              (spectralPred Φ W_S' (S i₀).1 c - (S i₀).2 c) * Φ (S i₀).1 j
          else 0 := by
        intro i
        by_cases hi : i = i₀
        · subst hi; simp
        · rw [hdiff i hi]; simp [hi]
      rw [Finset.sum_congr rfl fun i _ => hpt i]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hmul : (1 / (n : ℝ)) *
          (∑ i : Fin n, (spectralPred Φ W_S' (S' i).1 c - (S' i).2 c) * Φ (S' i).1 j) -
        (1 / (n : ℝ)) *
          (∑ i : Fin n, (spectralPred Φ W_S' (S i).1 c - (S i).2 c) * Φ (S i).1 j) =
        (1 / (n : ℝ)) *
          ((spectralPred Φ W_S' (S' i₀).1 c - (S' i₀).2 c) * Φ (S' i₀).1 j -
           (spectralPred Φ W_S' (S i₀).1 c - (S i₀).2 c) * Φ (S i₀).1 j) := by
      rw [← mul_sub, hsum_sub]
    linarith
  let U₁ : Y → J → ℝ := fun c j => (spectralPred Φ W_S' (S' i₀).1 c - (S' i₀).2 c) * Φ (S' i₀).1 j
  let U₂ : Y → J → ℝ := fun c j => (spectralPred Φ W_S' (S i₀).1 c - (S i₀).2 c) * Φ (S i₀).1 j
  have hU₁_bd : Real.sqrt (frobNormSq U₁) ≤ M_err * R := by
    have h1 := frobNormSq_outer (fun c => spectralPred Φ W_S' (S' i₀).1 c - (S' i₀).2 c) (Φ (S' i₀).1)
    change Real.sqrt (frobNormSq (fun c j =>
        (spectralPred Φ W_S' (S' i₀).1 c - (S' i₀).2 c) * Φ (S' i₀).1 j)) ≤ M_err * R
    rw [h1, Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact mul_le_mul (hres_bd (S' i₀).1 (S' i₀).2 (hS'_y i₀)) (Real.sqrt_le_sqrt (hΦ (S' i₀).1))
      (Real.sqrt_nonneg _) hM_nn
  have hU₂_bd : Real.sqrt (frobNormSq U₂) ≤ M_err * R := by
    have h1 := frobNormSq_outer (fun c => spectralPred Φ W_S' (S i₀).1 c - (S i₀).2 c) (Φ (S i₀).1)
    change Real.sqrt (frobNormSq (fun c j =>
        (spectralPred Φ W_S' (S i₀).1 c - (S i₀).2 c) * Φ (S i₀).1 j)) ≤ M_err * R
    rw [h1, Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact mul_le_mul (hres_bd (S i₀).1 (S i₀).2 (hS_y i₀)) (Real.sqrt_le_sqrt (hΦ (S i₀).1))
      (Real.sqrt_nonneg _) hM_nn
  have hD_norm : Real.sqrt (frobNormSq D) ≤ (2 * R * M_err) / (n : ℝ) := by
    have hD_fun : D = fun c j => (1 / (n : ℝ)) * (U₁ c j - U₂ c j) := by
      funext c j; exact hD_eq c j
    rw [hD_fun, frobNormSq_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hsub := sqrt_frobNormSq_sub_le U₁ U₂
    calc (1 / (n : ℝ)) * Real.sqrt (frobNormSq (fun c j => U₁ c j - U₂ c j))
        ≤ (1 / (n : ℝ)) * (Real.sqrt (frobNormSq U₁) + Real.sqrt (frobNormSq U₂)) :=
          mul_le_mul_of_nonneg_left hsub (by positivity)
      _ ≤ (1 / (n : ℝ)) * (M_err * R + M_err * R) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (2 * R * M_err) / (n : ℝ) := by ring
  have hstab_min :
      Real.sqrt (frobNormSq (fun c j => W_S c j - W_S' c j)) ≤
        (2 * R * M_err) / ((n : ℝ) * wd) := by
    have hmono := (empRidgeLoss_stronglyConvex_and_smooth hn Φ hwd hR hΦ S W_S' W_S).2.2.1
    have hg_swap : (fun c j => empRidgeGrad Φ wd S W_S c j - empRidgeGrad Φ wd S W_S' c j) = D := by
      funext c j; dsimp only [D]; rw [hopt c j, hopt' c j]
    rw [hg_swap] at hmono
    have hcs := frobInner_le_sqrt_mul_sqrt D (fun c j => W_S c j - W_S' c j)
    have hchain : wd * frobNormSq (fun c j => W_S c j - W_S' c j) ≤
        ((2 * R * M_err) / (n : ℝ)) * Real.sqrt (frobNormSq (fun c j => W_S c j - W_S' c j)) := by
      calc wd * frobNormSq (fun c j => W_S c j - W_S' c j)
          ≤ frobInner D (fun c j => W_S c j - W_S' c j) := hmono
        _ ≤ Real.sqrt (frobNormSq D) * Real.sqrt (frobNormSq (fun c j => W_S c j - W_S' c j)) := hcs
        _ ≤ ((2 * R * M_err) / (n : ℝ)) * Real.sqrt (frobNormSq (fun c j => W_S c j - W_S' c j)) :=
            mul_le_mul_of_nonneg_right hD_norm (Real.sqrt_nonneg _)
    set δ : ℝ := Real.sqrt (frobNormSq (fun c j => W_S c j - W_S' c j))
    have hδ_nn : 0 ≤ δ := Real.sqrt_nonneg _
    have hδ_sq : frobNormSq (fun c j => W_S c j - W_S' c j) = δ ^ 2 :=
      (Real.sq_sqrt (frobNormSq_nonneg _)).symm
    rw [hδ_sq] at hchain
    by_cases hδ0 : δ = 0
    · rw [hδ0]; positivity
    · have hδ_pos : 0 < δ := lt_of_le_of_ne hδ_nn (Ne.symm hδ0)
      have hwdδ : wd * δ ≤ (2 * R * M_err) / (n : ℝ) := by nlinarith
      rw [le_div_iff₀ (mul_pos hn_pos hwd)]
      have hmul := mul_le_mul_of_nonneg_left hwdδ (le_of_lt hn_pos)
      rw [mul_div_cancel₀ _ (ne_of_gt hn_pos)] at hmul
      linarith
  have hconv := empRidge_gd_exact_finiteSample_convergence hn Φ hwd hR hΦ hη0 hη_le S W₀ W_S hopt
  have hconv' := empRidge_gd_exact_finiteSample_convergence hn Φ hwd hR hΦ hη0 hη_le S' W₀ W_S' hopt'
  have hηwd_le1 : η * wd ≤ 1 := by
    have hL_pos : 0 < R_sq + wd := by linarith
    have hηL : η * (R_sq + wd) ≤ 1 := (le_div_iff₀ hL_pos).mp hη_le
    nlinarith
  have h1m_nn : 0 ≤ 1 - η * wd := by linarith
  have hstab_T : ∀ T : ℕ,
      Real.sqrt (frobNormSq (fun c j =>
        empRidgeGDTrajectory Φ η wd S W₀ T c j - empRidgeGDTrajectory Φ η wd S' W₀ T c j)) ≤
      (2 * R * M_err) / ((n : ℝ) * wd) +
        2 * Real.sqrt ((1 - η * wd) ^ T) * (Real.sqrt (frobNormSq W₀) + B_y / Real.sqrt wd) := by
    intro T
    set W_T := empRidgeGDTrajectory Φ η wd S W₀ T
    set W'_T := empRidgeGDTrajectory Φ η wd S' W₀ T
    have htri1 := sqrt_frobNormSq_triangle W_T W_S W'_T
    have htri2 := sqrt_frobNormSq_triangle W_S W_S' W'_T
    have hsym' : frobNormSq (fun c j => W_S' c j - W'_T c j) =
        frobNormSq (fun c j => W'_T c j - W_S' c j) := by
      unfold frobNormSq
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => by ring
    have hopt_T : Real.sqrt (frobNormSq (fun c j => W_T c j - W_S c j)) ≤
        Real.sqrt ((1 - η * wd) ^ T) * (Real.sqrt (frobNormSq W₀) + B_y / Real.sqrt wd) := by
      calc Real.sqrt (frobNormSq (fun c j => W_T c j - W_S c j))
          ≤ Real.sqrt ((1 - η * wd) ^ T * frobNormSq (fun c j => W₀ c j - W_S c j)) :=
            Real.sqrt_le_sqrt (hconv.2.1 T)
        _ = Real.sqrt ((1 - η * wd) ^ T) * Real.sqrt (frobNormSq (fun c j => W₀ c j - W_S c j)) :=
            Real.sqrt_mul (pow_nonneg h1m_nn T) _
        _ ≤ Real.sqrt ((1 - η * wd) ^ T) * (Real.sqrt (frobNormSq W₀) + Real.sqrt (frobNormSq W_S)) :=
            mul_le_mul_of_nonneg_left (sqrt_frobNormSq_sub_le W₀ W_S) (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt ((1 - η * wd) ^ T) * (Real.sqrt (frobNormSq W₀) + B_y / Real.sqrt wd) :=
            mul_le_mul_of_nonneg_left (by linarith [hW_bd.2]) (Real.sqrt_nonneg _)
    have hopt'_T : Real.sqrt (frobNormSq (fun c j => W_S' c j - W'_T c j)) ≤
        Real.sqrt ((1 - η * wd) ^ T) * (Real.sqrt (frobNormSq W₀) + B_y / Real.sqrt wd) := by
      rw [hsym']
      calc Real.sqrt (frobNormSq (fun c j => W'_T c j - W_S' c j))
          ≤ Real.sqrt ((1 - η * wd) ^ T * frobNormSq (fun c j => W₀ c j - W_S' c j)) :=
            Real.sqrt_le_sqrt (hconv'.2.1 T)
        _ = Real.sqrt ((1 - η * wd) ^ T) * Real.sqrt (frobNormSq (fun c j => W₀ c j - W_S' c j)) :=
            Real.sqrt_mul (pow_nonneg h1m_nn T) _
        _ ≤ Real.sqrt ((1 - η * wd) ^ T) * (Real.sqrt (frobNormSq W₀) + Real.sqrt (frobNormSq W_S')) :=
            mul_le_mul_of_nonneg_left (sqrt_frobNormSq_sub_le W₀ W_S') (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt ((1 - η * wd) ^ T) * (Real.sqrt (frobNormSq W₀) + B_y / Real.sqrt wd) :=
            mul_le_mul_of_nonneg_left (by linarith [hW'_bd.2]) (Real.sqrt_nonneg _)
    linarith
  refine ⟨hstab_min, hstab_T, ?_⟩
  intro T x c
  have hsub_pred :
      spectralPred Φ (empRidgeGDTrajectory Φ η wd S W₀ T) x c -
      spectralPred Φ (empRidgeGDTrajectory Φ η wd S' W₀ T) x c =
      spectralPred Φ (fun c' j =>
        empRidgeGDTrajectory Φ η wd S W₀ T c' j - empRidgeGDTrajectory Φ η wd S' W₀ T c' j) x c := by
    unfold spectralPred
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsub_pred]
  exact le_trans (abs_spectralPred_le Φ _ x c hR (hΦ x)) (mul_le_mul_of_nonneg_left (hstab_T T) hR_nn)

/-- **Stage 2 Grounding of Empirical Ridge Stability onto `Assumptions.Joint.UniformReplaceOneStable`
and `Assumptions.Joint.ReplaceOneNeighbor`:**
over bounded target vectors `Z_B = {z : X × (Y → ℝ) // ‖z.2‖² ≤ B_y²}`, BOTH the exact empirical
ridge minimizer `empRidgeMinimizer` and the `T`-step finite-sample GD learner satisfy
`Assumptions.Joint.UniformReplaceOneStable` (equivalently `UniformLossStable ReplaceOneNeighbor`)
for every coordinatewise residual loss `(W, z) ↦ |⟨W c, Φ z.1⟩ - z.2 c|`. -/
theorem empRidge_assumptionsJoint_uniformReplaceOneStable {n : ℕ} (hn : 1 ≤ n)
    (Φ : X → J → ℝ) {wd R_sq B_y η : ℝ} (hwd : 0 < wd) (hR : 0 ≤ R_sq) (hBy : 0 ≤ B_y)
    (hΦ : ∀ x : X, ∑ j : J, (Φ x j) ^ 2 ≤ R_sq)
    (hη0 : 0 < η) (hη_le : η ≤ 1 / (R_sq + wd)) (W₀ : Y → J → ℝ) (T : ℕ) (c : Y) :
    UniformReplaceOneStable
      (fun d : Fin n → {z : X × (Y → ℝ) // ∑ c' : Y, (z.2 c') ^ 2 ≤ B_y ^ 2} =>
        empRidgeMinimizer hn Φ hwd (fun i => (d i).1))
      (fun (W : Y → J → ℝ) (z : {z : X × (Y → ℝ) // ∑ c' : Y, (z.2 c') ^ 2 ≤ B_y ^ 2}) =>
        |spectralPred Φ W z.1.1 c - z.1.2 c|)
      (Real.sqrt R_sq *
        ((2 * Real.sqrt R_sq * (B_y + Real.sqrt R_sq * (B_y / Real.sqrt wd))) / ((n : ℝ) * wd))) ∧
    UniformReplaceOneStable
      (fun d : Fin n → {z : X × (Y → ℝ) // ∑ c' : Y, (z.2 c') ^ 2 ≤ B_y ^ 2} =>
        empRidgeGDTrajectory Φ η wd (fun i => (d i).1) W₀ T)
      (fun (W : Y → J → ℝ) (z : {z : X × (Y → ℝ) // ∑ c' : Y, (z.2 c') ^ 2 ≤ B_y ^ 2}) =>
        |spectralPred Φ W z.1.1 c - z.1.2 c|)
      (Real.sqrt R_sq *
        ((2 * Real.sqrt R_sq * (B_y + Real.sqrt R_sq * (B_y / Real.sqrt wd))) / ((n : ℝ) * wd) +
          2 * Real.sqrt ((1 - η * wd) ^ T) * (Real.sqrt (frobNormSq W₀) + B_y / Real.sqrt wd))) ∧
    UniformLossStable ReplaceOneNeighbor
      (fun d : Fin n → {z : X × (Y → ℝ) // ∑ c' : Y, (z.2 c') ^ 2 ≤ B_y ^ 2} =>
        empRidgeGDTrajectory Φ η wd (fun i => (d i).1) W₀ T)
      (fun (W : Y → J → ℝ) (z : {z : X × (Y → ℝ) // ∑ c' : Y, (z.2 c') ^ 2 ≤ B_y ^ 2}) =>
        |spectralPred Φ W z.1.1 c - z.1.2 c|)
      (Real.sqrt R_sq *
        ((2 * Real.sqrt R_sq * (B_y + Real.sqrt R_sq * (B_y / Real.sqrt wd))) / ((n : ℝ) * wd) +
          2 * Real.sqrt ((1 - η * wd) ^ T) * (Real.sqrt (frobNormSq W₀) + B_y / Real.sqrt wd))) := by
  have hmin_stab :
      UniformReplaceOneStable
        (fun d : Fin n → {z : X × (Y → ℝ) // ∑ c' : Y, (z.2 c') ^ 2 ≤ B_y ^ 2} =>
          empRidgeMinimizer hn Φ hwd (fun i => (d i).1))
        (fun (W : Y → J → ℝ) (z : {z : X × (Y → ℝ) // ∑ c' : Y, (z.2 c') ^ 2 ≤ B_y ^ 2}) =>
          |spectralPred Φ W z.1.1 c - z.1.2 c|)
        (Real.sqrt R_sq *
          ((2 * Real.sqrt R_sq * (B_y + Real.sqrt R_sq * (B_y / Real.sqrt wd))) / ((n : ℝ) * wd))) := by
    intro d i₀ z' z
    let S : Fin n → X × (Y → ℝ) := fun i => (d i).1
    let S' : Fin n → X × (Y → ℝ) := fun i => (Function.update d i₀ z' i).1
    have hdiff : ∀ i : Fin n, i ≠ i₀ → S i = S' i := fun i hi => by
      simp [S, S', Function.update, hi]
    have hstab := (empRidge_uniform_replaceOne_stability hn Φ hwd hR hBy hΦ hη0 hη_le S S' i₀
      hdiff (fun i => (d i).2) (fun i => (Function.update d i₀ z' i).2)
      (empRidgeMinimizer hn Φ hwd S) (empRidgeMinimizer hn Φ hwd S') W₀
      (empRidgeMinimizer_grad_zero hn Φ hwd S) (empRidgeMinimizer_grad_zero hn Φ hwd S')).1
    have htri : abs (|spectralPred Φ (empRidgeMinimizer hn Φ hwd S) z.1.1 c - z.1.2 c| -
        |spectralPred Φ (empRidgeMinimizer hn Φ hwd S') z.1.1 c - z.1.2 c|) ≤
        |spectralPred Φ (empRidgeMinimizer hn Φ hwd S) z.1.1 c -
          spectralPred Φ (empRidgeMinimizer hn Φ hwd S') z.1.1 c| := by
      simpa [sub_sub_sub_cancel_right] using
        abs_abs_sub_abs_le_abs_sub
          (spectralPred Φ (empRidgeMinimizer hn Φ hwd S) z.1.1 c - z.1.2 c)
          (spectralPred Φ (empRidgeMinimizer hn Φ hwd S') z.1.1 c - z.1.2 c)
    have hsub_pred :
        spectralPred Φ (empRidgeMinimizer hn Φ hwd S) z.1.1 c -
        spectralPred Φ (empRidgeMinimizer hn Φ hwd S') z.1.1 c =
        spectralPred Φ (fun c' j =>
          empRidgeMinimizer hn Φ hwd S c' j - empRidgeMinimizer hn Φ hwd S' c' j) z.1.1 c := by
      unfold spectralPred
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    refine le_trans htri ?_
    rw [hsub_pred]
    exact le_trans (abs_spectralPred_le Φ _ z.1.1 c hR (hΦ z.1.1))
      (mul_le_mul_of_nonneg_left hstab (Real.sqrt_nonneg _))
  have hgd_stab :
      UniformReplaceOneStable
        (fun d : Fin n → {z : X × (Y → ℝ) // ∑ c' : Y, (z.2 c') ^ 2 ≤ B_y ^ 2} =>
          empRidgeGDTrajectory Φ η wd (fun i => (d i).1) W₀ T)
        (fun (W : Y → J → ℝ) (z : {z : X × (Y → ℝ) // ∑ c' : Y, (z.2 c') ^ 2 ≤ B_y ^ 2}) =>
          |spectralPred Φ W z.1.1 c - z.1.2 c|)
        (Real.sqrt R_sq *
          ((2 * Real.sqrt R_sq * (B_y + Real.sqrt R_sq * (B_y / Real.sqrt wd))) / ((n : ℝ) * wd) +
            2 * Real.sqrt ((1 - η * wd) ^ T) * (Real.sqrt (frobNormSq W₀) + B_y / Real.sqrt wd))) := by
    intro d i₀ z' z
    let S : Fin n → X × (Y → ℝ) := fun i => (d i).1
    let S' : Fin n → X × (Y → ℝ) := fun i => (Function.update d i₀ z' i).1
    have hdiff : ∀ i : Fin n, i ≠ i₀ → S i = S' i := fun i hi => by
      simp [S, S', Function.update, hi]
    have hstab := (empRidge_uniform_replaceOne_stability hn Φ hwd hR hBy hΦ hη0 hη_le S S' i₀
      hdiff (fun i => (d i).2) (fun i => (Function.update d i₀ z' i).2)
      (empRidgeMinimizer hn Φ hwd S) (empRidgeMinimizer hn Φ hwd S') W₀
      (empRidgeMinimizer_grad_zero hn Φ hwd S) (empRidgeMinimizer_grad_zero hn Φ hwd S')).2.2 T
      z.1.1 c
    have htri : abs (|spectralPred Φ (empRidgeGDTrajectory Φ η wd S W₀ T) z.1.1 c - z.1.2 c| -
        |spectralPred Φ (empRidgeGDTrajectory Φ η wd S' W₀ T) z.1.1 c - z.1.2 c|) ≤
        |spectralPred Φ (empRidgeGDTrajectory Φ η wd S W₀ T) z.1.1 c -
          spectralPred Φ (empRidgeGDTrajectory Φ η wd S' W₀ T) z.1.1 c| := by
      simpa [sub_sub_sub_cancel_right] using
        abs_abs_sub_abs_le_abs_sub
          (spectralPred Φ (empRidgeGDTrajectory Φ η wd S W₀ T) z.1.1 c - z.1.2 c)
          (spectralPred Φ (empRidgeGDTrajectory Φ η wd S' W₀ T) z.1.1 c - z.1.2 c)
    exact le_trans htri hstab
  exact ⟨hmin_stab, hgd_stab, (uniformReplaceOneStable_iff_uniformLossStable _ _ _).mp hgd_stab⟩

/-- Exact population risk formula under `SpectralProjGram Φ P α`:
`popSqRisk Φ T W = (α / 2) * ‖P(W - W*)‖_F² ≤ (α / 2) * ‖W - W*‖_F²` for every `W`. -/
theorem popSqRisk_le_spectral_sqDist [Fintype X] {Φ : X → J → ℝ} {P : (J → ℝ) → (J → ℝ)} {α : ℝ}
    (hG : SpectralProjGram Φ P α)
    {T : X → Y → ℝ} {W_star : Y → J → ℝ}
    (hreal : ∀ x y, T x y = spectralPred Φ W_star x y) (W : Y → J → ℝ) :
    popSqRisk Φ T W_star = 0 ∧
    popSqRisk Φ T W ≤ (α / 2) * frobNormSq (fun y j => W y j - W_star y j) := by
  have hzero : popSqRisk Φ T W_star = 0 := by
    unfold popSqRisk
    have hsum0 : (∑ x : X, ∑ y : Y, (spectralPred Φ W_star x y - T x y) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by rw [hreal x y]; ring
    rw [hsum0, mul_zero]
  refine ⟨hzero, ?_⟩
  have hP_norm_le : ∀ v : J → ℝ, (∑ j : J, (P v j) ^ 2) ≤ ∑ j : J, (v j) ^ 2 := by
    intro v
    have hgram_self : ∀ u : J → ℝ,
        (1 / (Fintype.card X : ℝ)) * (∑ x : X, (∑ j : J, v j * Φ x j) * (∑ j' : J, u j' * Φ x j')) =
        α * ∑ j' : J, P v j' * u j' := by
      intro u
      have hswap :
          (∑ x : X, (∑ j : J, v j * Φ x j) * (∑ j' : J, u j' * Φ x j')) =
          ∑ j' : J, u j' * (∑ x : X, (∑ j : J, v j * Φ x j) * Φ x j') := by
        calc (∑ x : X, (∑ j : J, v j * Φ x j) * (∑ j' : J, u j' * Φ x j'))
            = ∑ x : X, ∑ j' : J, u j' * ((∑ j : J, v j * Φ x j) * Φ x j') := by
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j' _ => by ring
          _ = ∑ j' : J, ∑ x : X, u j' * ((∑ j : J, v j * Φ x j) * Φ x j') := Finset.sum_comm
          _ = ∑ j' : J, u j' * (∑ x : X, (∑ j : J, v j * Φ x j) * Φ x j') :=
                Finset.sum_congr rfl fun j' _ => (Finset.mul_sum _ _ _).symm
      rw [hswap, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j' _ => ?_
      have hg := hG.gram_eq v j'
      calc (1 / (Fintype.card X : ℝ)) * (u j' * ∑ x : X, (∑ j : J, v j * Φ x j) * Φ x j')
          = u j' * ((1 / (Fintype.card X : ℝ)) * ∑ x : X, (∑ j : J, v j * Φ x j) * Φ x j') := by
            ring
        _ = u j' * (α * P v j') := by rw [hg]
        _ = α * (P v j' * u j') := by ring
    have heq1 := hgram_self v
    have heq2 := hgram_self (P v)
    have hpred_eq :
        (∑ x : X, (∑ j : J, v j * Φ x j) * (∑ j' : J, P v j' * Φ x j')) =
        ∑ x : X, (∑ j : J, v j * Φ x j) * (∑ j' : J, v j' * Φ x j') := by
      refine Finset.sum_congr rfl fun x _ => by rw [hG.pred_proj v x]
    rw [hpred_eq, heq1] at heq2
    have hα_ne : α ≠ 0 := ne_of_gt hG.alpha_pos
    have hinner_eq : (∑ j : J, P v j * v j) = ∑ j : J, (P v j) ^ 2 := by
      have hmul := mul_left_cancel₀ hα_ne heq2
      simpa [sq] using hmul
    have hdiff_nn : 0 ≤ ∑ j : J, (v j - P v j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : (∑ j : J, (v j - P v j) ^ 2) =
        (∑ j : J, (v j) ^ 2) - 2 * (∑ j : J, P v j * v j) + (∑ j : J, (P v j) ^ 2) := by
      have hpt : ∀ j : J, (v j - P v j) ^ 2 = (v j) ^ 2 - 2 * (P v j * v j) + (P v j) ^ 2 :=
        fun _ => by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith
  let Δ : Y → J → ℝ := fun y j => W y j - W_star y j
  have hpop_eq : popSqRisk Φ T W = (α / 2) * ∑ y : Y, ∑ j : J, (P (Δ y) j) ^ 2 := by
    unfold popSqRisk
    have hdiff : ∀ x y, spectralPred Φ W x y - T x y = spectralPred Φ Δ x y := by
      intro x y
      rw [hreal x y]
      unfold spectralPred
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by dsimp only [Δ]; ring
    simp_rw [hdiff]
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hsq : (∑ x : X, (spectralPred Φ Δ x y) ^ 2) =
        ∑ x : X, (∑ j : J, Δ y j * Φ x j) * (∑ j' : J, P (Δ y) j' * Φ x j') := by
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold spectralPred
      rw [hG.pred_proj (Δ y) x, sq]
    have hswap :
        (∑ x : X, (∑ j : J, Δ y j * Φ x j) * (∑ j' : J, P (Δ y) j' * Φ x j')) =
        ∑ j' : J, P (Δ y) j' * (∑ x : X, (∑ j : J, Δ y j * Φ x j) * Φ x j') := by
      calc (∑ x : X, (∑ j : J, Δ y j * Φ x j) * (∑ j' : J, P (Δ y) j' * Φ x j'))
          = ∑ x : X, ∑ j' : J, P (Δ y) j' * ((∑ j : J, Δ y j * Φ x j) * Φ x j') := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j' _ => by ring
        _ = ∑ j' : J, ∑ x : X, P (Δ y) j' * ((∑ j : J, Δ y j * Φ x j) * Φ x j') := Finset.sum_comm
        _ = ∑ j' : J, P (Δ y) j' * (∑ x : X, (∑ j : J, Δ y j * Φ x j) * Φ x j') :=
              Finset.sum_congr rfl fun j' _ => (Finset.mul_sum _ _ _).symm
    rw [hsq, hswap]
    have hterm : (1 / (Fintype.card X : ℝ)) *
        (∑ j' : J, P (Δ y) j' * (∑ x : X, (∑ j : J, Δ y j * Φ x j) * Φ x j')) =
        α * ∑ j' : J, (P (Δ y) j') ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j' _ => ?_
      have hg := hG.gram_eq (Δ y) j'
      calc (1 / (Fintype.card X : ℝ)) * (P (Δ y) j' * ∑ x : X, (∑ j : J, Δ y j * Φ x j) * Φ x j')
          = P (Δ y) j' * ((1 / (Fintype.card X : ℝ)) * ∑ x : X, (∑ j : J, Δ y j * Φ x j) * Φ x j') := by
            ring
        _ = P (Δ y) j' * (α * P (Δ y) j') := by rw [hg]
        _ = α * (P (Δ y) j') ^ 2 := by ring
    calc (1 / (2 * (Fintype.card X : ℝ))) *
          (∑ j' : J, P (Δ y) j' * (∑ x : X, (∑ j : J, Δ y j * Φ x j) * Φ x j'))
        = (1 / 2 : ℝ) * ((1 / (Fintype.card X : ℝ)) *
            ∑ j' : J, P (Δ y) j' * (∑ x : X, (∑ j : J, Δ y j * Φ x j) * Φ x j')) := by ring
      _ = (1 / 2 : ℝ) * (α * ∑ j' : J, (P (Δ y) j') ^ 2) := by rw [hterm]
      _ = (α / 2) * ∑ j' : J, (P (Δ y) j') ^ 2 := by ring
  rw [hpop_eq]
  unfold frobNormSq
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hP_norm_le (Δ y))
    (by linarith [hG.alpha_pos])

/-- **Deterministic 3-Term Optimization-Plus-Estimation Population Excess-Risk Decomposition
(`finiteSample_gd_endToEnd_popRisk_decomposition`):**
separates finite-sample optimization error `O((1 - η wd)^t)`, explicit empirical-to-population
ridge estimation gap `frobNormSq (W_S - W_wd*)` (controlled by gradient deviation at `W_wd*`),
and weight-decay regularization bias `O(wd²)`. -/
theorem finiteSample_gd_endToEnd_popRisk_decomposition [Fintype X] {n : ℕ} (hn : 1 ≤ n)
    {Φ : X → J → ℝ} {P : (J → ℝ) → (J → ℝ)} {α : ℝ}
    (hG : SpectralProjGram Φ P α)
    {T : X → Y → ℝ} {W_star : Y → J → ℝ}
    (hWstar_P : ∀ y : Y, P (W_star y) = W_star y)
    (hreal : ∀ x y, T x y = spectralPred Φ W_star x y)
    {wd R_sq η : ℝ} (hwd : 0 < wd) (hR : 0 ≤ R_sq)
    (hΦ : ∀ x : X, ∑ j : J, (Φ x j) ^ 2 ≤ R_sq)
    (hη0 : 0 < η) (hη_le : η ≤ 1 / (R_sq + wd))
    (S : Fin n → X × (Y → ℝ)) (W₀ W_S : Y → J → ℝ)
    (hopt : ∀ c j, empRidgeGrad Φ wd S W_S c j = 0) :
    popSqRisk Φ T W_star = 0 ∧
    (∀ t : ℕ,
      popSqRisk Φ T (empRidgeGDTrajectory Φ η wd S W₀ t) - popSqRisk Φ T W_star ≤
        (3 * α / 2) *
          ((1 - η * wd) ^ t * frobNormSq (fun c j => W₀ c j - W_S c j) +
           frobNormSq (fun c j => W_S c j - (α / (α + wd)) * W_star c j) +
           (wd / (α + wd)) ^ 2 * frobNormSq W_star)) ∧
    (frobNormSq (fun c j => W_S c j - (α / (α + wd)) * W_star c j) ≤
      (1 / wd ^ 2) *
        frobNormSq (fun c j =>
          empRidgeGrad Φ wd S (fun y k => (α / (α + wd)) * W_star y k) c j -
          spectralGrad Φ T wd (fun y k => (α / (α + wd)) * W_star y k) c j)) := by
  have hα_pos : 0 < α := hG.alpha_pos
  have hαwd_pos : 0 < α + wd := by linarith
  have hαwd_ne : α + wd ≠ 0 := ne_of_gt hαwd_pos
  let W_wd : Y → J → ℝ := fun y j => (α / (α + wd)) * W_star y j
  have hpop0 := (popSqRisk_le_spectral_sqDist hG hreal W_star).1
  have hconv := empRidge_gd_exact_finiteSample_convergence hn Φ hwd hR hΦ hη0 hη_le S W₀ W_S hopt
  have hbias : frobNormSq (fun c j => W_wd c j - W_star c j) =
      (wd / (α + wd)) ^ 2 * frobNormSq W_star := by
    have hfun : (fun c j => W_wd c j - W_star c j) = fun c j => (-(wd / (α + wd))) * W_star c j := by
      funext c j
      dsimp only [W_wd]
      field_simp [hαwd_ne]
      ring
    rw [hfun, frobNormSq_smul, neg_sq]
  have hpop_grad0 : ∀ c j, spectralGrad Φ T wd W_wd c j = 0 := by
    intro c j
    rw [spectralGrad_eq_proj hG hWstar_P hreal wd W_wd c j]
    have hP_wd : P (W_wd c) = W_wd c := by
      have h1 := hG.proj_linear (α / (α + wd)) 0 (W_star c) (W_star c)
      have harg : (fun k => (α / (α + wd)) * W_star c k + 0 * W_star c k) = W_wd c := by
        funext k; dsimp only [W_wd]; ring
      rw [harg, hWstar_P c] at h1
      funext k
      have hk := congrFun h1 k
      dsimp only [W_wd]
      linarith
    rw [hP_wd]
    dsimp only [W_wd]
    field_simp [hαwd_ne]
    ring
  have hgap : frobNormSq (fun c j => W_S c j - W_wd c j) ≤
      (1 / wd ^ 2) *
        frobNormSq (fun c j => empRidgeGrad Φ wd S W_wd c j - spectralGrad Φ T wd W_wd c j) := by
    have hmono := (empRidgeLoss_stronglyConvex_and_smooth hn Φ hwd hR hΦ S W_S W_wd).2.2.1
    have hsym_norm : frobNormSq (fun c j => W_wd c j - W_S c j) =
        frobNormSq (fun c j => W_S c j - W_wd c j) := by
      unfold frobNormSq
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => by ring
    have hg_eq : (fun c j => empRidgeGrad Φ wd S W_wd c j - empRidgeGrad Φ wd S W_S c j) =
        fun c j => empRidgeGrad Φ wd S W_wd c j - spectralGrad Φ T wd W_wd c j := by
      funext c j; rw [hopt c j, hpop_grad0 c j]
    rw [hsym_norm, hg_eq] at hmono
    have hcs := frobInner_le_sqrt_mul_sqrt
      (fun c j => empRidgeGrad Φ wd S W_wd c j - spectralGrad Φ T wd W_wd c j)
      (fun c j => W_wd c j - W_S c j)
    rw [hsym_norm] at hcs
    set g_diff : Y → J → ℝ := fun c j => empRidgeGrad Φ wd S W_wd c j - spectralGrad Φ T wd W_wd c j
    set δ : ℝ := Real.sqrt (frobNormSq (fun c j => W_S c j - W_wd c j))
    have hδ_nn : 0 ≤ δ := Real.sqrt_nonneg _
    have hδ_sq : frobNormSq (fun c j => W_S c j - W_wd c j) = δ ^ 2 :=
      (Real.sq_sqrt (frobNormSq_nonneg _)).symm
    have hchain : wd * δ ^ 2 ≤ Real.sqrt (frobNormSq g_diff) * δ := by
      rw [← hδ_sq]; exact le_trans hmono hcs
    have hwd_δ : wd * δ ≤ Real.sqrt (frobNormSq g_diff) := by
      by_cases hδ0 : δ = 0
      · rw [hδ0, mul_zero]; exact Real.sqrt_nonneg _
      · have hδ_pos : 0 < δ := lt_of_le_of_ne hδ_nn (Ne.symm hδ0)
        nlinarith
    have hsq_le : (wd * δ) ^ 2 ≤ frobNormSq g_diff := by
      calc (wd * δ) ^ 2 ≤ (Real.sqrt (frobNormSq g_diff)) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (le_of_lt hwd) hδ_nn) hwd_δ 2
        _ = frobNormSq g_diff := Real.sq_sqrt (frobNormSq_nonneg _)
    rw [hδ_sq]
    have hwd2_pos : 0 < wd ^ 2 := sq_pos_of_pos hwd
    calc δ ^ 2 = (1 / wd ^ 2) * (wd * δ) ^ 2 := by field_simp [ne_of_gt hwd]
      _ ≤ (1 / wd ^ 2) * frobNormSq g_diff := mul_le_mul_of_nonneg_left hsq_le (by positivity)
  refine ⟨hpop0, ?_, hgap⟩
  intro t
  set W_t := empRidgeGDTrajectory Φ η wd S W₀ t
  have hpop_le := (popSqRisk_le_spectral_sqDist hG hreal W_t).2
  have hsplit : (fun c j => W_t c j - W_star c j) =
      fun c j => (W_t c j - W_S c j) + (W_S c j - W_wd c j) + (W_wd c j - W_star c j) := by
    funext c j; ring
  have h3 := frobNormSq_three_add_le
    (fun c j => W_t c j - W_S c j)
    (fun c j => W_S c j - W_wd c j)
    (fun c j => W_wd c j - W_star c j)
  rw [← hsplit, hbias] at h3
  have hopt_t := hconv.2.1 t
  rw [hpop0, sub_zero]
  calc popSqRisk Φ T W_t
      ≤ (α / 2) * frobNormSq (fun c j => W_t c j - W_star c j) := hpop_le
    _ ≤ (α / 2) * (3 * (frobNormSq (fun c j => W_t c j - W_S c j) +
          frobNormSq (fun c j => W_S c j - W_wd c j) +
          (wd / (α + wd)) ^ 2 * frobNormSq W_star)) :=
        mul_le_mul_of_nonneg_left h3 (by linarith)
    _ ≤ (α / 2) * (3 * ((1 - η * wd) ^ t * frobNormSq (fun c j => W₀ c j - W_S c j) +
          frobNormSq (fun c j => W_S c j - W_wd c j) +
          (wd / (α + wd)) ^ 2 * frobNormSq W_star)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) (by linarith)
    _ = (3 * α / 2) * ((1 - η * wd) ^ t * frobNormSq (fun c j => W₀ c j - W_S c j) +
          frobNormSq (fun c j => W_S c j - W_wd c j) +
          (wd / (α + wd)) ^ 2 * frobNormSq W_star) := by ring

end FiniteSampleRidgeGD

/-! ## Section 5: Learning-Rate & Weight-Decay Predictive Phase Diagrams -/

section PhaseDiagrams

/-- **Learning-Rate Stability, Critical Oscillation & Divergence Phase Diagram (`lr_phase_diagram`):**
characterizes spectral GD across all three learning-rate regimes (`0 < η < 2/μ`, `η = 2/μ`,
and `η > 2/μ`). -/
theorem lr_phase_diagram {X Y J : Type*} [Fintype X] [Fintype Y] [Fintype J]
    {Φ : X → J → ℝ} {P : (J → ℝ) → (J → ℝ)} {α : ℝ}
    (hG : SpectralProjGram Φ P α)
    {T : X → Y → ℝ} {W_star : Y → J → ℝ}
    (hWstar_P : ∀ y : Y, P (W_star y) = W_star y)
    (hreal : ∀ x y, T x y = spectralPred Φ W_star x y)
    {wd : ℝ} (hwd : 0 ≤ wd) (W₀ : Y → J → ℝ) :
    (∀ η : ℝ, 0 < η → η < 2 / (α + wd) →
      |1 - η * (α + wd)| < 1 ∧
      (∀ (t : ℕ) (y : Y) (j : J),
        |P (spectralGDTrajectory Φ T η wd W₀ t y) j - (α / (α + wd)) * W_star y j| =
          |1 - η * (α + wd)| ^ t * |P (W₀ y) j - (α / (α + wd)) * W_star y j|) ∧
      (∀ (y : Y) (j : J),
        Filter.Tendsto
          (fun t : ℕ => |P (spectralGDTrajectory Φ T η wd W₀ t y) j - (α / (α + wd)) * W_star y j|)
          Filter.atTop (nhds 0))) ∧
    (∀ (t : ℕ) (y : Y) (j : J),
      |P (spectralGDTrajectory Φ T (2 / (α + wd)) wd W₀ t y) j - (α / (α + wd)) * W_star y j| =
        |P (W₀ y) j - (α / (α + wd)) * W_star y j| ∧
      (P (W₀ y) j ≠ (α / (α + wd)) * W_star y j →
        ¬ Filter.Tendsto
          (fun k : ℕ =>
            |P (spectralGDTrajectory Φ T (2 / (α + wd)) wd W₀ k y) j - (α / (α + wd)) * W_star y j|)
          Filter.atTop (nhds 0))) ∧
    (∀ η : ℝ, 2 / (α + wd) < η →
      1 < |1 - η * (α + wd)| ∧
      (∀ (y : Y) (j : J), P (W₀ y) j ≠ (α / (α + wd)) * W_star y j →
        Filter.Tendsto
          (fun t : ℕ => |P (spectralGDTrajectory Φ T η wd W₀ t y) j - (α / (α + wd)) * W_star y j|)
          Filter.atTop Filter.atTop)) := by
  have hμ_pos : 0 < α + wd := by linarith [hG.alpha_pos]
  have hμ_ne : α + wd ≠ 0 := ne_of_gt hμ_pos
  have herr_abs : ∀ (η : ℝ) (t : ℕ) (y : Y) (j : J),
      |P (spectralGDTrajectory Φ T η wd W₀ t y) j - (α / (α + wd)) * W_star y j| =
        |1 - η * (α + wd)| ^ t * |P (W₀ y) j - (α / (α + wd)) * W_star y j| := by
    intro η t y j
    have htraj := (spectral_gd_exact_trajectory hG hWstar_P hreal (η := η) hwd W₀ t).1 y j
    rw [htraj, abs_mul, abs_pow]
  refine ⟨?_, ?_, ?_⟩
  · intro η hη0 hη_lt
    have hημ_pos : 0 < η * (α + wd) := mul_pos hη0 hμ_pos
    have hημ_lt2 : η * (α + wd) < 2 := (lt_div_iff₀ hμ_pos).mp hη_lt
    have hr_lt1 : |1 - η * (α + wd)| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    refine ⟨hr_lt1, fun t y j => herr_abs η t y j, ?_⟩
    intro y j
    have hfun : (fun t : ℕ =>
        |P (spectralGDTrajectory Φ T η wd W₀ t y) j - (α / (α + wd)) * W_star y j|) =
        fun t : ℕ => |1 - η * (α + wd)| ^ t * |P (W₀ y) j - (α / (α + wd)) * W_star y j| :=
      funext fun t => herr_abs η t y j
    rw [hfun]
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg (1 - η * (α + wd))) hr_lt1
    simpa [zero_mul] using hpow.mul_const |P (W₀ y) j - (α / (α + wd)) * W_star y j|
  · have hcrit : 1 - (2 / (α + wd)) * (α + wd) = -1 := by
      rw [div_mul_cancel₀ _ hμ_ne]; norm_num
    have habs_crit : |1 - (2 / (α + wd)) * (α + wd)| = 1 := by rw [hcrit]; norm_num
    intro t y j
    have hconst : ∀ k : ℕ,
        |P (spectralGDTrajectory Φ T (2 / (α + wd)) wd W₀ k y) j - (α / (α + wd)) * W_star y j| =
          |P (W₀ y) j - (α / (α + wd)) * W_star y j| := by
      intro k
      rw [herr_abs (2 / (α + wd)) k y j, habs_crit, one_pow, one_mul]
    refine ⟨hconst t, ?_⟩
    intro hne htend
    have hfun : (fun k : ℕ =>
        |P (spectralGDTrajectory Φ T (2 / (α + wd)) wd W₀ k y) j - (α / (α + wd)) * W_star y j|) =
        fun _ : ℕ => |P (W₀ y) j - (α / (α + wd)) * W_star y j| := funext hconst
    rw [hfun, tendsto_const_nhds_iff] at htend
    exact hne (sub_eq_zero.mp (abs_eq_zero.mp htend))
  · intro η hη_gt
    have hημ_gt2 : 2 < η * (α + wd) := (div_lt_iff₀ hμ_pos).mp hη_gt
    have hr_gt1 : 1 < |1 - η * (α + wd)| := by
      rw [abs_of_neg (by linarith)]; linarith
    refine ⟨hr_gt1, ?_⟩
    intro y j hne
    have hfun : (fun t : ℕ =>
        |P (spectralGDTrajectory Φ T η wd W₀ t y) j - (α / (α + wd)) * W_star y j|) =
        fun t : ℕ => |1 - η * (α + wd)| ^ t * |P (W₀ y) j - (α / (α + wd)) * W_star y j| :=
      funext fun t => herr_abs η t y j
    rw [hfun]
    have he0_pos : 0 < |P (W₀ y) j - (α / (α + wd)) * W_star y j| :=
      abs_pos.mpr (sub_ne_zero.mpr hne)
    exact (tendsto_pow_atTop_atTop_of_one_lt hr_gt1).atTop_mul_const he0_pos

/-- **Fine-Grained Learning-Rate Sub-Regimes (`lr_phase_monotone_vs_oscillatory`):**
monotone decay (`0 < η ≤ 1/μ`), oscillatory convergence (`1/μ < η < 2/μ`), period-2 oscillation
(`η = 2/μ`), and explicit divergence (`η > 2/μ`). -/
theorem lr_phase_monotone_vs_oscillatory {X Y J : Type*} [Fintype X] [Fintype Y] [Fintype J]
    {Φ : X → J → ℝ} {P : (J → ℝ) → (J → ℝ)} {α : ℝ}
    (hG : SpectralProjGram Φ P α)
    {T : X → Y → ℝ} {W_star : Y → J → ℝ}
    (hWstar_P : ∀ y : Y, P (W_star y) = W_star y)
    (hreal : ∀ x y, T x y = spectralPred Φ W_star x y)
    {wd : ℝ} (hwd : 0 ≤ wd) (W₀ : Y → J → ℝ) :
    (∀ η : ℝ, 0 < η → η ≤ 1 / (α + wd) → ∀ (t : ℕ) (y : Y) (j : J),
      0 ≤ (P (spectralGDTrajectory Φ T η wd W₀ t y) j - (α / (α + wd)) * W_star y j) *
        (P (W₀ y) j - (α / (α + wd)) * W_star y j)) ∧
    (∀ η : ℝ, 1 / (α + wd) < η → η < 2 / (α + wd) → ∀ (t : ℕ) (y : Y) (j : J),
      (P (spectralGDTrajectory Φ T η wd W₀ (t + 1) y) j - (α / (α + wd)) * W_star y j) *
        (P (spectralGDTrajectory Φ T η wd W₀ t y) j - (α / (α + wd)) * W_star y j) ≤ 0) ∧
    (∀ (t : ℕ) (y : Y) (j : J),
      P (spectralGDTrajectory Φ T (2 / (α + wd)) wd W₀ (t + 2) y) j =
        P (spectralGDTrajectory Φ T (2 / (α + wd)) wd W₀ t y) j) ∧
    (∀ η : ℝ, 2 / (α + wd) < η → ∀ (y : Y) (j : J),
      P (W₀ y) j ≠ (α / (α + wd)) * W_star y j →
      ∀ M : ℝ, ∃ N : ℕ, ∀ t : ℕ, N ≤ t →
        M ≤ |P (spectralGDTrajectory Φ T η wd W₀ t y) j - (α / (α + wd)) * W_star y j|) := by
  have hμ_pos : 0 < α + wd := by linarith [hG.alpha_pos]
  have hμ_ne : α + wd ≠ 0 := ne_of_gt hμ_pos
  have hpd := lr_phase_diagram hG hWstar_P hreal hwd W₀
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro η _ hη_le t y j
    have hημ_le : η * (α + wd) ≤ 1 := (le_div_iff₀ hμ_pos).mp hη_le
    have htraj := (spectral_gd_exact_trajectory hG hWstar_P hreal (η := η) hwd W₀ t).1 y j
    rw [htraj]
    have hsq : ((1 - η * (α + wd)) ^ t * (P (W₀ y) j - (α / (α + wd)) * W_star y j)) *
        (P (W₀ y) j - (α / (α + wd)) * W_star y j) =
        (1 - η * (α + wd)) ^ t * (P (W₀ y) j - (α / (α + wd)) * W_star y j) ^ 2 := by ring
    rw [hsq]
    exact mul_nonneg (pow_nonneg (by linarith) t) (sq_nonneg _)
  · intro η hη_gt _ t y j
    have hημ_gt : 1 < η * (α + wd) := (div_lt_iff₀ hμ_pos).mp hη_gt
    have ht1 := (spectral_gd_exact_trajectory hG hWstar_P hreal (η := η) hwd W₀ (t + 1)).1 y j
    have ht0 := (spectral_gd_exact_trajectory hG hWstar_P hreal (η := η) hwd W₀ t).1 y j
    rw [ht1, ht0, pow_succ']
    have hfac : ((1 - η * (α + wd)) * (1 - η * (α + wd)) ^ t *
          (P (W₀ y) j - (α / (α + wd)) * W_star y j)) *
        ((1 - η * (α + wd)) ^ t * (P (W₀ y) j - (α / (α + wd)) * W_star y j)) =
        (1 - η * (α + wd)) *
          (((1 - η * (α + wd)) ^ t * (P (W₀ y) j - (α / (α + wd)) * W_star y j)) ^ 2) := by ring
    rw [hfac]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  · intro t y j
    have ht2 := (spectral_gd_exact_trajectory hG hWstar_P hreal (η := 2 / (α + wd)) hwd W₀ (t + 2)).1 y j
    have ht0 := (spectral_gd_exact_trajectory hG hWstar_P hreal (η := 2 / (α + wd)) hwd W₀ t).1 y j
    have hcrit : 1 - (2 / (α + wd)) * (α + wd) = -1 := by rw [div_mul_cancel₀ _ hμ_ne]; norm_num
    rw [hcrit] at ht2 ht0
    have hpow2 : (-1 : ℝ) ^ (t + 2) = (-1 : ℝ) ^ t := by rw [pow_add]; norm_num
    rw [hpow2] at ht2
    linarith
  · intro η hη_gt y j hne M
    have htend := (hpd.2.2 η hη_gt).2 y j hne
    exact Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp htend M)

/-- **Single-Purpose Learning-Rate Stability Convergence Theorem (`spectral_gd_converges_of_lr_stable`):**
for `0 < η < 2 / (α + wd)`, every projected spectral GD coordinate converges to the ridge fixed
point `(α / (α + wd)) * W_star`. -/
theorem spectral_gd_converges_of_lr_stable {X Y J : Type*} [Fintype X] [Fintype Y] [Fintype J]
    {Φ : X → J → ℝ} {P : (J → ℝ) → (J → ℝ)} {α : ℝ}
    (hG : SpectralProjGram Φ P α)
    {T : X → Y → ℝ} {W_star : Y → J → ℝ}
    (hWstar_P : ∀ y : Y, P (W_star y) = W_star y)
    (hreal : ∀ x y, T x y = spectralPred Φ W_star x y)
    {wd η : ℝ} (hwd : 0 ≤ wd) (hη0 : 0 < η) (hη_lt : η < 2 / (α + wd))
    (W₀ : Y → J → ℝ) (y : Y) (j : J) :
    Filter.Tendsto
      (fun t : ℕ =>
        |P (spectralGDTrajectory Φ T η wd W₀ t y) j - (α / (α + wd)) * W_star y j|)
      Filter.atTop (nhds 0) :=
  ((lr_phase_diagram hG hWstar_P hreal hwd W₀).1 η hη0 hη_lt).2.2 y j

/-- **Single-Purpose Learning-Rate Instability Divergence Theorem (`spectral_gd_diverges_of_lr_unstable`):**
for `2 / (α + wd) < η` and nonzero initial projected error, projected error diverges to `+∞`. -/
theorem spectral_gd_diverges_of_lr_unstable {X Y J : Type*} [Fintype X] [Fintype Y] [Fintype J]
    {Φ : X → J → ℝ} {P : (J → ℝ) → (J → ℝ)} {α : ℝ}
    (hG : SpectralProjGram Φ P α)
    {T : X → Y → ℝ} {W_star : Y → J → ℝ}
    (hWstar_P : ∀ y : Y, P (W_star y) = W_star y)
    (hreal : ∀ x y, T x y = spectralPred Φ W_star x y)
    {wd η : ℝ} (hwd : 0 ≤ wd) (hη_gt : 2 / (α + wd) < η)
    (W₀ : Y → J → ℝ) (y : Y) (j : J)
    (hne : P (W₀ y) j ≠ (α / (α + wd)) * W_star y j) :
    Filter.Tendsto
      (fun t : ℕ =>
        |P (spectralGDTrajectory Φ T η wd W₀ t y) j - (α / (α + wd)) * W_star y j|)
      Filter.atTop Filter.atTop :=
  ((lr_phase_diagram hG hWstar_P hreal hwd W₀).2.2 η hη_gt).2 y j hne

/-- **Weight-Decay 3-Regime Phase Diagram (`wd_three_regime_phase_diagram`):**
proves under-regularized persistence (`wd = 0`), Goldilocks signal retention + null-space decay
(`0 < wd < α`), and over-regularized signal-amplitude collapse (`wd → ∞`). -/
theorem wd_three_regime_phase_diagram {X Y J : Type*} [Fintype X] [Fintype Y] [Fintype J]
    {Φ : X → J → ℝ} {P : (J → ℝ) → (J → ℝ)} {α : ℝ}
    (hG : SpectralProjGram Φ P α)
    {T : X → Y → ℝ} {W_star : Y → J → ℝ}
    (hWstar_P : ∀ y : Y, P (W_star y) = W_star y)
    (hreal : ∀ x y, T x y = spectralPred Φ W_star x y) :
    (∀ (η : ℝ) (W₀ : Y → J → ℝ) (t : ℕ) (y : Y) (j : J),
      spectralGDTrajectory Φ T η 0 W₀ t y j - P (spectralGDTrajectory Φ T η 0 W₀ t y) j =
        W₀ y j - P (W₀ y) j) ∧
    (∀ (η β₁ β₂ ε : ℝ) (grad : ℕ → (J → ℝ) → (J → ℝ)) (ast₀ : VecAdamState J) (j : J),
      (∀ t w, grad t w j = 0) → ast₀.m1 j = 0 → ast₀.v2 j = 0 → ∀ t : ℕ,
      (vecAdamTrajectory η β₁ β₂ ε grad ast₀ t).params j = ast₀.params j) ∧
    (∀ wd : ℝ, 0 < wd → wd < α →
      (1 / 2 : ℝ) < α / (α + wd) ∧
      (∀ (η : ℝ) (W₀ : Y → J → ℝ), 0 < η → η * (α + wd) < 1 → ∀ (y : Y) (j : J),
        Filter.Tendsto
          (fun t : ℕ =>
            |spectralGDTrajectory Φ T η wd W₀ t y j - P (spectralGDTrajectory Φ T η wd W₀ t y) j|)
          Filter.atTop (nhds 0))) ∧
    (∀ τ wd : ℝ, 0 < τ → τ < 1 → α * (1 / τ - 1) < wd →
      α / (α + wd) < τ ∧
      frobNormSq (fun y j => (α / (α + wd)) * W_star y j) ≤ τ ^ 2 * frobNormSq W_star) ∧
    Filter.Tendsto (fun wd : ℝ => α / (α + wd)) Filter.atTop (nhds 0) := by
  have hα_pos : 0 < α := hG.alpha_pos
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro η W₀ t y j
    have hnull := (spectral_gd_exact_trajectory hG hWstar_P hreal (η := η) (le_refl 0) W₀ t).2.1 y j
    simpa using hnull
  · intro η β₁ β₂ ε grad ast₀ j hzg hm0 hv0 t
    exact adam_spurious_mode_persistence η β₁ β₂ ε grad ast₀ j hzg hm0 hv0 t
  · intro wd hwd0 hwd_lt
    have hαwd_pos : 0 < α + wd := by linarith
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ hαwd_pos]; linarith
    · intro η W₀ hη0 hη_lt y j
      have hηwd_pos : 0 < η * wd := mul_pos hη0 hwd0
      have hηwd_lt1 : η * wd < 1 := by nlinarith
      have h1m_nn : 0 ≤ 1 - η * wd := by linarith
      have h1m_lt1 : 1 - η * wd < 1 := by linarith
      have hfun : (fun t : ℕ =>
          |spectralGDTrajectory Φ T η wd W₀ t y j - P (spectralGDTrajectory Φ T η wd W₀ t y) j|) =
          fun t : ℕ => (1 - η * wd) ^ t * |W₀ y j - P (W₀ y) j| := by
        funext t
        have hnull := (spectral_gd_exact_trajectory hG hWstar_P hreal (η := η) (le_of_lt hwd0) W₀ t).2.1 y j
        rw [hnull, abs_mul, abs_of_nonneg (pow_nonneg h1m_nn t)]
      rw [hfun]
      have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one h1m_nn h1m_lt1
      simpa [zero_mul] using hpow.mul_const |W₀ y j - P (W₀ y) j|
  · intro τ wd hτ0 hτ1 hwd_gt
    have h1τ_pos : 0 < 1 / τ - 1 := by
      have hgt1 : 1 < 1 / τ := (lt_div_iff₀ hτ0).mpr (by linarith)
      linarith
    have hwd_pos : 0 < wd := lt_trans (mul_pos hα_pos h1τ_pos) hwd_gt
    have hαwd_pos : 0 < α + wd := by linarith
    have hratio : α / (α + wd) < τ := by
      rw [div_lt_iff₀ hαwd_pos]
      have hmul : α * (1 - τ) < τ * wd := by
        have h1 := mul_lt_mul_of_pos_left hwd_gt hτ0
        have h2 : τ * (α * (1 / τ - 1)) = α * (1 - τ) := by field_simp [ne_of_gt hτ0]
        linarith
      linarith
    refine ⟨hratio, ?_⟩
    rw [frobNormSq_smul]
    have hsq : (α / (α + wd)) ^ 2 ≤ τ ^ 2 :=
      pow_le_pow_left₀ (div_nonneg (le_of_lt hα_pos) (le_of_lt hαwd_pos)) (le_of_lt hratio) 2
    exact mul_le_mul_of_nonneg_right hsq (frobNormSq_nonneg W_star)
  · have hadd : Filter.Tendsto (fun wd : ℝ => α + wd) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_left Filter.atTop α Filter.tendsto_id
    have hinv : Filter.Tendsto (fun wd : ℝ => (α + wd)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hadd
    have hmul : Filter.Tendsto (fun wd : ℝ => α * (α + wd)⁻¹) Filter.atTop (nhds (α * 0)) :=
      hinv.const_mul α
    simpa [div_eq_mul_inv] using hmul

/-- **Single-Purpose Weight-Decay Null-Space Decay Theorem (`spectral_gd_nullspace_decays_of_wd_pos`):**
under `0 < wd` and `0 < η`, `η * (α + wd) < 1`, every spurious null-space component decays
exponentially to `0`. -/
theorem spectral_gd_nullspace_decays_of_wd_pos {X Y J : Type*} [Fintype X] [Fintype Y] [Fintype J]
    {Φ : X → J → ℝ} {P : (J → ℝ) → (J → ℝ)} {α : ℝ}
    (hG : SpectralProjGram Φ P α)
    {T : X → Y → ℝ} {W_star : Y → J → ℝ}
    (hWstar_P : ∀ y : Y, P (W_star y) = W_star y)
    (hreal : ∀ x y, T x y = spectralPred Φ W_star x y)
    {wd η : ℝ} (hwd : 0 < wd) (hη0 : 0 < η) (hη_lt : η * (α + wd) < 1)
    (W₀ : Y → J → ℝ) (y : Y) (j : J) :
    Filter.Tendsto
      (fun t : ℕ =>
        |spectralGDTrajectory Φ T η wd W₀ t y j - P (spectralGDTrajectory Φ T η wd W₀ t y) j|)
      Filter.atTop (nhds 0) := by
  have hα_pos : 0 < α := hG.alpha_pos
  have hηwd_pos : 0 < η * wd := mul_pos hη0 hwd
  have hηwd_lt1 : η * wd < 1 := by nlinarith
  have h1m_nn : 0 ≤ 1 - η * wd := by linarith
  have h1m_lt1 : 1 - η * wd < 1 := by linarith
  have hfun : (fun t : ℕ =>
      |spectralGDTrajectory Φ T η wd W₀ t y j - P (spectralGDTrajectory Φ T η wd W₀ t y) j|) =
      fun t : ℕ => (1 - η * wd) ^ t * |W₀ y j - P (W₀ y) j| := by
    funext t
    have hnull := (spectral_gd_exact_trajectory hG hWstar_P hreal (η := η) (le_of_lt hwd) W₀ t).2.1 y j
    rw [hnull, abs_mul, abs_of_nonneg (pow_nonneg h1m_nn t)]
  rw [hfun]
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one h1m_nn h1m_lt1
  simpa [zero_mul] using hpow.mul_const |W₀ y j - P (W₀ y) j|

/-- **Single-Purpose Large Weight-Decay Logit-Margin / Signal-Amplitude Collapse Theorem
(`wd_signal_margin_collapses_of_large_wd`):**
for `0 < τ < 1` and `wd > α * (1 / τ - 1)`, signal amplitude collapses below `τ` with
`α / (α + wd) → 0` as `wd → ∞`. -/
theorem wd_signal_margin_collapses_of_large_wd {X Y J : Type*} [Fintype X] [Fintype Y] [Fintype J]
    {Φ : X → J → ℝ} {P : (J → ℝ) → (J → ℝ)} {α : ℝ}
    (hG : SpectralProjGram Φ P α)
    {T : X → Y → ℝ} {W_star : Y → J → ℝ}
    (hWstar_P : ∀ y : Y, P (W_star y) = W_star y)
    (hreal : ∀ x y, T x y = spectralPred Φ W_star x y)
    {τ wd : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hwd_gt : α * (1 / τ - 1) < wd) :
    α / (α + wd) < τ ∧
    frobNormSq (fun y j => (α / (α + wd)) * W_star y j) ≤ τ ^ 2 * frobNormSq W_star ∧
    Filter.Tendsto (fun wd' : ℝ => α / (α + wd')) Filter.atTop (nhds 0) := by
  have h3 := wd_three_regime_phase_diagram hG hWstar_P hreal
  have hcol := h3.2.2.2.1 τ wd hτ0 hτ1 hwd_gt
  exact ⟨hcol.1, hcol.2, h3.2.2.2.2⟩

end PhaseDiagrams

/-! ## Section 6: Coupled 2-Layer Matrix Factorization Dynamics & `LayerBalanced` Conservation -/

section CoupledMatrixFactorization

open scoped Matrix.Norms.Elementwise

/-- Coupled 2-layer matrix factorization squared loss `(1 / 2) * ‖A * B - M_star‖_F²`, directly
reusing `Foundations.LinearAlgebra.frobNormSq`. -/
def matrixFactorLoss {d₁ r d₂ : ℕ} (M_star : Matrix (Fin d₁) (Fin d₂) ℝ)
    (A : Matrix (Fin d₁) (Fin r) ℝ) (B : Matrix (Fin r) (Fin d₂) ℝ) : ℝ :=
  (1 / 2 : ℝ) * frobNormSq ((A * B - M_star : Matrix (Fin d₁) (Fin d₂) ℝ) : Fin d₁ → Fin d₂ → ℝ)

/-- One coupled 2-layer matrix factorization gradient-descent step on `matrixFactorLoss M_star`:
`A_{t+1} = A_t - η • ((A_t * B_t - M_star) * B_tᵀ)`,
`B_{t+1} = B_t - η • (A_tᵀ * (A_t * B_t - M_star))`. -/
def matrixFactorGDStep {d₁ r d₂ : ℕ} (η : ℝ) (M_star : Matrix (Fin d₁) (Fin d₂) ℝ)
    (AB : Matrix (Fin d₁) (Fin r) ℝ × Matrix (Fin r) (Fin d₂) ℝ) :
    Matrix (Fin d₁) (Fin r) ℝ × Matrix (Fin r) (Fin d₂) ℝ :=
  let R := AB.1 * AB.2 - M_star
  (AB.1 - η • (R * AB.2ᵀ), AB.2 - η • (AB.1ᵀ * R))

/-- Multi-step coupled 2-layer matrix factorization GD trajectory. -/
def matrixFactorGDTrajectory {d₁ r d₂ : ℕ} (η : ℝ) (M_star : Matrix (Fin d₁) (Fin d₂) ℝ)
    (AB₀ : Matrix (Fin d₁) (Fin r) ℝ × Matrix (Fin r) (Fin d₂) ℝ) :
    ℕ → Matrix (Fin d₁) (Fin r) ℝ × Matrix (Fin r) (Fin d₂) ℝ
  | 0 => AB₀
  | t + 1 => matrixFactorGDStep η M_star (matrixFactorGDTrajectory η M_star AB₀ t)

/-- **Genuine Calculus Partial Derivative of `matrixFactorLoss` w.r.t. `A i₀ s₀`:**
equals `((A * B - M_star) * Bᵀ) i₀ s₀` (using `Foundations.LinearAlgebra.updateEntry`). -/
theorem matrixFactorLoss_hasDerivAt_A {d₁ r d₂ : ℕ} (M_star : Matrix (Fin d₁) (Fin d₂) ℝ)
    (A : Matrix (Fin d₁) (Fin r) ℝ) (B : Matrix (Fin r) (Fin d₂) ℝ)
    (i₀ : Fin d₁) (s₀ : Fin r) :
    HasDerivAt
      (fun x : ℝ => matrixFactorLoss M_star (updateEntry A i₀ s₀ x) B)
      (((A * B - M_star) * Bᵀ) i₀ s₀)
      (A i₀ s₀) := by
  let A_of : ℝ → Matrix (Fin d₁) (Fin r) ℝ := fun x => updateEntry A i₀ s₀ x
  have hA_eq : A_of (A i₀ s₀) = A := updateEntry_self A i₀ s₀
  have hmul_deriv : ∀ (i : Fin d₁) (k : Fin d₂),
      HasDerivAt (fun x : ℝ => (A_of x * B - M_star) i k)
        (if i = i₀ then B s₀ k else 0) (A i₀ s₀) := by
    intro i k
    have hfun : (fun x : ℝ => (A_of x * B - M_star) i k) =
        fun x : ℝ => (∑ s : Fin r, A_of x i s * B s k) - M_star i k := by
      funext x; simp [Matrix.mul_apply]
    rw [hfun]
    have hterm : ∀ s ∈ (Finset.univ : Finset (Fin r)),
        HasDerivAt (fun x : ℝ => A_of x i s * B s k)
          ((if i = i₀ ∧ s = s₀ then (1 : ℝ) else 0) * B s k) (A i₀ s₀) := by
      intro s _
      by_cases h : i = i₀ ∧ s = s₀
      · rcases h with ⟨rfl, rfl⟩
        simp only [A_of, updateEntry, Matrix.of_apply, and_self, ↓reduceIte, one_mul]
        simpa using (hasDerivAt_id (A i s)).mul_const (B s k)
      · simp only [A_of, updateEntry, Matrix.of_apply, h, ↓reduceIte, zero_mul]
        exact hasDerivAt_const (A i₀ s₀) (A i s * B s k)
    have hsum := (HasDerivAt.fun_sum hterm).sub_const (M_star i k)
    have hval : (∑ s : Fin r, (if i = i₀ ∧ s = s₀ then (1 : ℝ) else 0) * B s k) =
        if i = i₀ then B s₀ k else 0 := by
      by_cases hi : i = i₀ <;> simp [hi]
    rwa [hval] at hsum
  have hrow_deriv : ∀ i ∈ (Finset.univ : Finset (Fin d₁)),
      HasDerivAt (fun x : ℝ => ∑ k : Fin d₂, ((A_of x * B - M_star) i k) ^ 2)
        (if i = i₀ then 2 * (((A * B - M_star) * Bᵀ) i₀ s₀) else 0) (A i₀ s₀) := by
    intro i _
    have hk : ∀ k ∈ (Finset.univ : Finset (Fin d₂)),
        HasDerivAt (fun x : ℝ => ((A_of x * B - M_star) i k) ^ 2)
          (2 * (A * B - M_star) i k * (if i = i₀ then B s₀ k else 0)) (A i₀ s₀) := by
      intro k _
      have hp := (hmul_deriv i k).fun_pow 2
      have hv : (A_of (A i₀ s₀) * B - M_star) i k = (A * B - M_star) i k := by rw [hA_eq]
      rw [hv] at hp
      simpa [Nat.cast_ofNat, pow_one, mul_assoc] using hp
    have hsum := HasDerivAt.fun_sum hk
    have hval : (∑ k : Fin d₂, 2 * (A * B - M_star) i k * (if i = i₀ then B s₀ k else 0)) =
        if i = i₀ then 2 * (((A * B - M_star) * Bᵀ) i₀ s₀) else 0 := by
      by_cases hi : i = i₀
      · subst hi
        simp only [↓reduceIte, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      · simp [hi]
    rwa [hval] at hsum
  unfold matrixFactorLoss frobNormSq
  have htot := (HasDerivAt.fun_sum hrow_deriv).const_mul (1 / 2 : ℝ)
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at htot
  have hhalf : (1 / 2 : ℝ) * (2 * (((A * B - M_star) * Bᵀ) i₀ s₀)) =
      ((A * B - M_star) * Bᵀ) i₀ s₀ := by ring
  rwa [hhalf] at htot

/-- **Genuine Calculus Partial Derivative of `matrixFactorLoss` w.r.t. `B s₀ k₀`:**
equals `(Aᵀ * (A * B - M_star)) s₀ k₀` (using `Foundations.LinearAlgebra.updateEntry`). -/
theorem matrixFactorLoss_hasDerivAt_B {d₁ r d₂ : ℕ} (M_star : Matrix (Fin d₁) (Fin d₂) ℝ)
    (A : Matrix (Fin d₁) (Fin r) ℝ) (B : Matrix (Fin r) (Fin d₂) ℝ)
    (s₀ : Fin r) (k₀ : Fin d₂) :
    HasDerivAt
      (fun x : ℝ => matrixFactorLoss M_star A (updateEntry B s₀ k₀ x))
      ((Aᵀ * (A * B - M_star)) s₀ k₀)
      (B s₀ k₀) := by
  let B_of : ℝ → Matrix (Fin r) (Fin d₂) ℝ := fun x => updateEntry B s₀ k₀ x
  have hB_eq : B_of (B s₀ k₀) = B := updateEntry_self B s₀ k₀
  have hmul_deriv : ∀ (i : Fin d₁) (k : Fin d₂),
      HasDerivAt (fun x : ℝ => (A * B_of x - M_star) i k)
        (if k = k₀ then A i s₀ else 0) (B s₀ k₀) := by
    intro i k
    have hfun : (fun x : ℝ => (A * B_of x - M_star) i k) =
        fun x : ℝ => (∑ s : Fin r, A i s * B_of x s k) - M_star i k := by
      funext x; simp [Matrix.mul_apply]
    rw [hfun]
    have hterm : ∀ s ∈ (Finset.univ : Finset (Fin r)),
        HasDerivAt (fun x : ℝ => A i s * B_of x s k)
          (A i s * (if s = s₀ ∧ k = k₀ then (1 : ℝ) else 0)) (B s₀ k₀) := by
      intro s _
      by_cases h : s = s₀ ∧ k = k₀
      · rcases h with ⟨rfl, rfl⟩
        simp only [B_of, updateEntry, Matrix.of_apply, and_self, ↓reduceIte, mul_one]
        simpa using (hasDerivAt_id (B s k)).const_mul (A i s)
      · simp only [B_of, updateEntry, Matrix.of_apply, h, ↓reduceIte, mul_zero]
        exact hasDerivAt_const (B s₀ k₀) (A i s * B s k)
    have hsum := (HasDerivAt.fun_sum hterm).sub_const (M_star i k)
    have hval : (∑ s : Fin r, A i s * (if s = s₀ ∧ k = k₀ then (1 : ℝ) else 0)) =
        if k = k₀ then A i s₀ else 0 := by
      by_cases hk : k = k₀ <;> simp [hk]
    rwa [hval] at hsum
  have hrow_deriv : ∀ i ∈ (Finset.univ : Finset (Fin d₁)),
      HasDerivAt (fun x : ℝ => ∑ k : Fin d₂, ((A * B_of x - M_star) i k) ^ 2)
        (2 * A i s₀ * (A * B - M_star) i k₀) (B s₀ k₀) := by
    intro i _
    have hk : ∀ k ∈ (Finset.univ : Finset (Fin d₂)),
        HasDerivAt (fun x : ℝ => ((A * B_of x - M_star) i k) ^ 2)
          (2 * (A * B - M_star) i k * (if k = k₀ then A i s₀ else 0)) (B s₀ k₀) := by
      intro k _
      have hp := (hmul_deriv i k).fun_pow 2
      have hv : (A * B_of (B s₀ k₀) - M_star) i k = (A * B - M_star) i k := by rw [hB_eq]
      rw [hv] at hp
      simpa [Nat.cast_ofNat, pow_one, mul_assoc] using hp
    have hsum := HasDerivAt.fun_sum hk
    have hval : (∑ k : Fin d₂, 2 * (A * B - M_star) i k * (if k = k₀ then A i s₀ else 0)) =
        2 * A i s₀ * (A * B - M_star) i k₀ := by
      have hpt : ∀ k : Fin d₂,
          2 * (A * B - M_star) i k * (if k = k₀ then A i s₀ else 0) =
            if k = k₀ then 2 * A i s₀ * (A * B - M_star) i k₀ else 0 := by
        intro k; by_cases hk0 : k = k₀ <;> simp [hk0]; ring
      simp_rw [hpt]
      simp
    rwa [hval] at hsum
  unfold matrixFactorLoss frobNormSq
  have htot := (HasDerivAt.fun_sum hrow_deriv).const_mul (1 / 2 : ℝ)
  have hval : (1 / 2 : ℝ) * (∑ i : Fin d₁, 2 * A i s₀ * (A * B - M_star) i k₀) =
      (Aᵀ * (A * B - M_star)) s₀ k₀ := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rwa [hval] at htot

/-- **Exact Noether Conservation Law for Continuous Coupled 2-Layer Gradient Flow
(`matrixFactor_balance_deriv_zero`):**
along the coupled gradient flow ODE, `G(t) = (A t)ᵀ * A t - B t * (B t)ᵀ` has identically zero
derivative. -/
theorem matrixFactor_balance_deriv_zero {d₁ r d₂ : ℕ}
    (M_star : Matrix (Fin d₁) (Fin d₂) ℝ)
    (A : ℝ → Matrix (Fin d₁) (Fin r) ℝ)
    (B : ℝ → Matrix (Fin r) (Fin d₂) ℝ) (t : ℝ)
    (hA : ∀ i : Fin d₁, ∀ j : Fin r,
      HasDerivAt (fun s => A s i j) (-((A t * B t - M_star) * (B t)ᵀ) i j) t)
    (hB : ∀ j : Fin r, ∀ k : Fin d₂,
      HasDerivAt (fun s => B s j k) (-((A t)ᵀ * (A t * B t - M_star)) j k) t) :
    HasDerivAt (fun s => (A s)ᵀ * A s - B s * (B s)ᵀ) 0 t ∧
    deriv (fun s => (A s)ᵀ * A s - B s * (B s)ᵀ) t = 0 ∧
    (∀ j k : Fin r, deriv (fun s => ((A s)ᵀ * A s - B s * (B s)ᵀ) j k) t = 0) := by
  set R : Matrix (Fin d₁) (Fin d₂) ℝ := A t * B t - M_star
  have hentry : ∀ j k : Fin r,
      HasDerivAt (fun s => ((A s)ᵀ * A s - B s * (B s)ᵀ) j k) 0 t := by
    intro j k
    have hfun : (fun s => ((A s)ᵀ * A s - B s * (B s)ᵀ) j k) =
        fun s => (∑ i : Fin d₁, A s i j * A s i k) - (∑ l : Fin d₂, B s j l * B s k l) := by
      funext s
      simp [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [hfun]
    have h1 : HasDerivAt (fun s => ∑ i : Fin d₁, A s i j * A s i k)
        (∑ i : Fin d₁, (-(R * (B t)ᵀ) i j * A t i k + A t i j * (-(R * (B t)ᵀ) i k))) t :=
      HasDerivAt.fun_sum fun i _ => (hA i j).mul (hA i k)
    have h2 : HasDerivAt (fun s => ∑ l : Fin d₂, B s j l * B s k l)
        (∑ l : Fin d₂, (-((A t)ᵀ * R) j l * B t k l + B t j l * (-((A t)ᵀ * R) k l))) t :=
      HasDerivAt.fun_sum fun l _ => (hB j l).mul (hB k l)
    have hsub := h1.sub h2
    have hsum1_eq :
        (∑ i : Fin d₁, (-(R * (B t)ᵀ) i j * A t i k + A t i j * (-(R * (B t)ᵀ) i k))) =
        -(∑ l : Fin d₂, ∑ i : Fin d₁, R i l * B t j l * A t i k) -
        (∑ l : Fin d₂, ∑ i : Fin d₁, A t i j * R i l * B t k l) := by
      rw [Finset.sum_add_distrib]
      have ha : (∑ i : Fin d₁, -(R * (B t)ᵀ) i j * A t i k) =
          -(∑ l : Fin d₂, ∑ i : Fin d₁, R i l * B t j l * A t i k) := by
        have hpt : ∀ i : Fin d₁, -(R * (B t)ᵀ) i j * A t i k =
            -(∑ l : Fin d₂, R i l * B t j l * A t i k) := by
          intro i
          simp only [Matrix.mul_apply, Matrix.transpose_apply, neg_mul, Finset.sum_mul]
        simp_rw [hpt, Finset.sum_neg_distrib]
        congr 1
        exact Finset.sum_comm
      have hb : (∑ i : Fin d₁, A t i j * (-(R * (B t)ᵀ) i k)) =
          -(∑ l : Fin d₂, ∑ i : Fin d₁, A t i j * R i l * B t k l) := by
        have hpt : ∀ i : Fin d₁, A t i j * (-(R * (B t)ᵀ) i k) =
            -(∑ l : Fin d₂, A t i j * R i l * B t k l) := by
          intro i
          simp only [Matrix.mul_apply, Matrix.transpose_apply, mul_neg, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun l _ => by ring
        simp_rw [hpt, Finset.sum_neg_distrib]
        congr 1
        exact Finset.sum_comm
      rw [ha, hb]; ring
    have hsum2_eq :
        (∑ l : Fin d₂, (-((A t)ᵀ * R) j l * B t k l + B t j l * (-((A t)ᵀ * R) k l))) =
        -(∑ l : Fin d₂, ∑ i : Fin d₁, A t i j * R i l * B t k l) -
        (∑ l : Fin d₂, ∑ i : Fin d₁, R i l * B t j l * A t i k) := by
      rw [Finset.sum_add_distrib]
      have ha : (∑ l : Fin d₂, -((A t)ᵀ * R) j l * B t k l) =
          -(∑ l : Fin d₂, ∑ i : Fin d₁, A t i j * R i l * B t k l) := by
        have hpt : ∀ l : Fin d₂, -((A t)ᵀ * R) j l * B t k l =
            -(∑ i : Fin d₁, A t i j * R i l * B t k l) := by
          intro l
          simp only [Matrix.mul_apply, Matrix.transpose_apply, neg_mul, Finset.sum_mul]
        simp_rw [hpt, Finset.sum_neg_distrib]
      have hb : (∑ l : Fin d₂, B t j l * (-((A t)ᵀ * R) k l)) =
          -(∑ l : Fin d₂, ∑ i : Fin d₁, R i l * B t j l * A t i k) := by
        have hpt : ∀ l : Fin d₂, B t j l * (-((A t)ᵀ * R) k l) =
            -(∑ i : Fin d₁, R i l * B t j l * A t i k) := by
          intro l
          simp only [Matrix.mul_apply, Matrix.transpose_apply, mul_neg, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ => by ring
        simp_rw [hpt, Finset.sum_neg_distrib]
      rw [ha, hb]; ring
    have hzero :
        (∑ i : Fin d₁, (-(R * (B t)ᵀ) i j * A t i k + A t i j * (-(R * (B t)ᵀ) i k))) -
        (∑ l : Fin d₂, (-((A t)ᵀ * R) j l * B t k l + B t j l * (-((A t)ᵀ * R) k l))) = 0 := by
      rw [hsum1_eq, hsum2_eq]; ring
    rwa [hzero] at hsub
  have hmat : HasDerivAt (fun s => (A s)ᵀ * A s - B s * (B s)ᵀ) 0 t := by
    exact hasDerivAt_pi.mpr fun j => hasDerivAt_pi.mpr fun k => hentry j k
  exact ⟨hmat, hmat.deriv, fun j k => (hentry j k).deriv⟩

/-- **Global Noether Conservation of Gram Balance (`matrixFactor_balance_conserved`):**
if `(A, B)` solves the coupled 2-layer gradient flow ODE for all `t : ℝ`, then
`(A t)ᵀ * A t - B t * (B t)ᵀ = (A 0)ᵀ * A 0 - B 0 * (B 0)ᵀ` identically for every `t : ℝ`. -/
theorem matrixFactor_balance_conserved {d₁ r d₂ : ℕ}
    (M_star : Matrix (Fin d₁) (Fin d₂) ℝ)
    (A : ℝ → Matrix (Fin d₁) (Fin r) ℝ)
    (B : ℝ → Matrix (Fin r) (Fin d₂) ℝ)
    (hA : ∀ t : ℝ, ∀ i : Fin d₁, ∀ j : Fin r,
      HasDerivAt (fun s => A s i j) (-((A t * B t - M_star) * (B t)ᵀ) i j) t)
    (hB : ∀ t : ℝ, ∀ j : Fin r, ∀ k : Fin d₂,
      HasDerivAt (fun s => B s j k) (-((A t)ᵀ * (A t * B t - M_star)) j k) t)
    (t : ℝ) :
    (A t)ᵀ * A t - B t * (B t)ᵀ = (A 0)ᵀ * A 0 - B 0 * (B 0)ᵀ := by
  have hdiff : Differentiable ℝ (fun s => (A s)ᵀ * A s - B s * (B s)ᵀ) := fun s =>
    (matrixFactor_balance_deriv_zero M_star A B s (hA s) (hB s)).1.differentiableAt
  have hderiv : ∀ s : ℝ, deriv (fun u => (A u)ᵀ * A u - B u * (B u)ᵀ) s = 0 := fun s =>
    (matrixFactor_balance_deriv_zero M_star A B s (hA s) (hB s)).2.1
  exact is_const_of_deriv_eq_zero hdiff hderiv t 0

/-- **Stage 2 Grounding of Continuous Noether Balance onto `Assumptions.Learner.Optimizer.LayerBalanced`:**
any balanced initialization `Optimizer.LayerBalanced (B 0) (A 0)` (`B 0 * (B 0)ᵀ = (A 0)ᵀ * A 0`)
remains `Optimizer.LayerBalanced (B t) (A t)` for ALL `t : ℝ` along coupled 2-layer gradient flow. -/
theorem matrixFactor_layerBalanced_conserved {d₁ r d₂ : ℕ}
    (M_star : Matrix (Fin d₁) (Fin d₂) ℝ)
    (A : ℝ → Matrix (Fin d₁) (Fin r) ℝ)
    (B : ℝ → Matrix (Fin r) (Fin d₂) ℝ)
    (hA : ∀ t : ℝ, ∀ i : Fin d₁, ∀ j : Fin r,
      HasDerivAt (fun s => A s i j) (-((A t * B t - M_star) * (B t)ᵀ) i j) t)
    (hB : ∀ t : ℝ, ∀ j : Fin r, ∀ k : Fin d₂,
      HasDerivAt (fun s => B s j k) (-((A t)ᵀ * (A t * B t - M_star)) j k) t)
    (hbal0 : Optimizer.LayerBalanced (B 0) (A 0)) (t : ℝ) :
    Optimizer.LayerBalanced (B t) (A t) := by
  have hcons := matrixFactor_balance_conserved M_star A B hA hB t
  have h0 : (A 0)ᵀ * A 0 - B 0 * (B 0)ᵀ = 0 := by
    rw [show B 0 * (B 0)ᵀ = (A 0)ᵀ * A 0 from hbal0, sub_self]
  rw [h0] at hcons
  exact (sub_eq_zero.mp hcons).symm

/-- **Exact Coupled Matrix-GD Singular-Value Decoupling, Frobenius Isometry & `LayerBalanced`
Preservation (`matrixFactor_svd_exact_decoupling`):**
for target `M_star = U * diagonal σ_star * Vᵀ` with orthonormal factors and SVD-aligned
initialization, full coupled matrix GD decouples mode-by-mode, satisfies exact Frobenius error
isometry via `Foundations.LinearAlgebra.frobNormSq_matrix_eq_trace`, and preserves
`Optimizer.LayerBalanced` under balanced init. -/
theorem matrixFactor_svd_exact_decoupling {d₁ r d₂ : ℕ}
    (U : Matrix (Fin d₁) (Fin r) ℝ) (V : Matrix (Fin d₂) (Fin r) ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (σ_star : Fin r → ℝ) (η : ℝ) (st₀ : TwoLayerFactorState (Fin r)) (t : ℕ) :
    (matrixFactorGDTrajectory η (U * Matrix.diagonal σ_star * Vᵀ)
        (U * Matrix.diagonal st₀.a, Matrix.diagonal st₀.b * Vᵀ) t =
      (U * Matrix.diagonal (twoLayerFactorGDTrajectory η σ_star st₀ t).a,
       Matrix.diagonal (twoLayerFactorGDTrajectory η σ_star st₀ t).b * Vᵀ)) ∧
    (frobNormSq
        (((matrixFactorGDTrajectory η (U * Matrix.diagonal σ_star * Vᵀ)
            (U * Matrix.diagonal st₀.a, Matrix.diagonal st₀.b * Vᵀ) t).1 *
          (matrixFactorGDTrajectory η (U * Matrix.diagonal σ_star * Vᵀ)
            (U * Matrix.diagonal st₀.a, Matrix.diagonal st₀.b * Vᵀ) t).2 -
          U * Matrix.diagonal σ_star * Vᵀ : Matrix (Fin d₁) (Fin d₂) ℝ) : Fin d₁ → Fin d₂ → ℝ) =
      ∑ k : Fin r,
        ((twoLayerFactorGDTrajectory η σ_star st₀ t).a k *
          (twoLayerFactorGDTrajectory η σ_star st₀ t).b k - σ_star k) ^ 2) ∧
    ((∀ k : Fin r, st₀.a k = st₀.b k) →
      Optimizer.LayerBalanced
        (matrixFactorGDTrajectory η (U * Matrix.diagonal σ_star * Vᵀ)
          (U * Matrix.diagonal st₀.a, Matrix.diagonal st₀.b * Vᵀ) t).2
        (matrixFactorGDTrajectory η (U * Matrix.diagonal σ_star * Vᵀ)
          (U * Matrix.diagonal st₀.a, Matrix.diagonal st₀.b * Vᵀ) t).1 ∧
      ∀ k : Fin r,
        (twoLayerFactorGDTrajectory η σ_star st₀ (t + 1)).a k =
          (twoLayerFactorGDTrajectory η σ_star st₀ t).a k +
            η * (twoLayerFactorGDTrajectory η σ_star st₀ t).a k *
              (σ_star k - ((twoLayerFactorGDTrajectory η σ_star st₀ t).a k) ^ 2)) := by
  set M_star : Matrix (Fin d₁) (Fin d₂) ℝ := U * Matrix.diagonal σ_star * Vᵀ
  have hstep : ∀ st : TwoLayerFactorState (Fin r),
      matrixFactorGDStep η M_star (U * Matrix.diagonal st.a, Matrix.diagonal st.b * Vᵀ) =
        (U * Matrix.diagonal (twoLayerFactorGDStep η σ_star st).a,
         Matrix.diagonal (twoLayerFactorGDStep η σ_star st).b * Vᵀ) := by
    intro st
    have hAB : (U * Matrix.diagonal st.a) * (Matrix.diagonal st.b * Vᵀ) =
        U * Matrix.diagonal (fun k => st.a k * st.b k) * Vᵀ := by
      rw [Matrix.mul_assoc U (Matrix.diagonal st.a), ← Matrix.mul_assoc (Matrix.diagonal st.a),
        Matrix.diagonal_mul_diagonal, Matrix.mul_assoc]
    have hR : (U * Matrix.diagonal st.a) * (Matrix.diagonal st.b * Vᵀ) - M_star =
        U * Matrix.diagonal (fun k => st.a k * st.b k - σ_star k) * Vᵀ := by
      rw [hAB]
      dsimp only [M_star]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
    have hRBt : ((U * Matrix.diagonal st.a) * (Matrix.diagonal st.b * Vᵀ) - M_star) *
        (Matrix.diagonal st.b * Vᵀ)ᵀ =
        U * Matrix.diagonal (fun k => (st.a k * st.b k - σ_star k) * st.b k) := by
      rw [hR, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose]
      calc (U * Matrix.diagonal (fun k => st.a k * st.b k - σ_star k) * Vᵀ) *
              (V * Matrix.diagonal st.b)
          = U * Matrix.diagonal (fun k => st.a k * st.b k - σ_star k) * (Vᵀ * V) *
              Matrix.diagonal st.b := by simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun k => st.a k * st.b k - σ_star k) * Matrix.diagonal st.b) := by
              rw [hV, Matrix.mul_one, Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun k => (st.a k * st.b k - σ_star k) * st.b k) := by
              rw [Matrix.diagonal_mul_diagonal]
    have hAtR : (U * Matrix.diagonal st.a)ᵀ *
        ((U * Matrix.diagonal st.a) * (Matrix.diagonal st.b * Vᵀ) - M_star) =
        Matrix.diagonal (fun k => (st.a k * st.b k - σ_star k) * st.a k) * Vᵀ := by
      rw [hR, Matrix.transpose_mul, Matrix.diagonal_transpose]
      calc (Matrix.diagonal st.a * Uᵀ) *
              (U * Matrix.diagonal (fun k => st.a k * st.b k - σ_star k) * Vᵀ)
          = Matrix.diagonal st.a * (Uᵀ * U) *
              Matrix.diagonal (fun k => st.a k * st.b k - σ_star k) * Vᵀ := by
              simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal st.a * Matrix.diagonal (fun k => st.a k * st.b k - σ_star k)) * Vᵀ := by
              rw [hU, Matrix.mul_one]
        _ = Matrix.diagonal (fun k => (st.a k * st.b k - σ_star k) * st.a k) * Vᵀ := by
              rw [Matrix.diagonal_mul_diagonal]
              congr 1; ext i j
              by_cases h : i = j <;> simp [h, mul_comm]
    unfold matrixFactorGDStep
    dsimp only
    rw [hRBt, hAtR]
    ext i j
    · simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal,
        twoLayerFactorGDStep]
      ring
    · simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_mul,
        twoLayerFactorGDStep]
      ring
  have hdec : ∀ k : ℕ,
      matrixFactorGDTrajectory η M_star (U * Matrix.diagonal st₀.a, Matrix.diagonal st₀.b * Vᵀ) k =
        (U * Matrix.diagonal (twoLayerFactorGDTrajectory η σ_star st₀ k).a,
         Matrix.diagonal (twoLayerFactorGDTrajectory η σ_star st₀ k).b * Vᵀ) := by
    intro k
    induction k with
    | zero => rfl
    | succ m ih =>
      simp only [matrixFactorGDTrajectory, twoLayerFactorGDTrajectory, ih]
      exact hstep _
  have hdt := hdec t
  refine ⟨hdt, ?_, ?_⟩
  · rw [hdt]
    set st := twoLayerFactorGDTrajectory η σ_star st₀ t
    set d : Fin r → ℝ := fun k => st.a k * st.b k - σ_star k
    have hR : (U * Matrix.diagonal st.a) * (Matrix.diagonal st.b * Vᵀ) - M_star =
        U * Matrix.diagonal d * Vᵀ := by
      have hAB : (U * Matrix.diagonal st.a) * (Matrix.diagonal st.b * Vᵀ) =
          U * Matrix.diagonal (fun k => st.a k * st.b k) * Vᵀ := by
        rw [Matrix.mul_assoc U (Matrix.diagonal st.a), ← Matrix.mul_assoc (Matrix.diagonal st.a),
          Matrix.diagonal_mul_diagonal, Matrix.mul_assoc]
      rw [hAB]
      dsimp only [M_star, d]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
    rw [hR, frobNormSq_matrix_eq_trace]
    have hGram : (U * Matrix.diagonal d * Vᵀ)ᵀ * (U * Matrix.diagonal d * Vᵀ) =
        V * Matrix.diagonal (fun k => (d k) ^ 2) * Vᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.diagonal_transpose]
      calc (V * (Matrix.diagonal d * Uᵀ)) * (U * Matrix.diagonal d * Vᵀ)
          = V * Matrix.diagonal d * (Uᵀ * U) * Matrix.diagonal d * Vᵀ := by
              simp only [Matrix.mul_assoc]
        _ = V * (Matrix.diagonal d * Matrix.diagonal d) * Vᵀ := by
              rw [hU, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
        _ = V * Matrix.diagonal (fun k => (d k) ^ 2) * Vᵀ := by
              rw [Matrix.diagonal_mul_diagonal]
              simp only [sq]
    rw [hGram, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul, Matrix.trace_diagonal]
  · intro hbal
    rw [hdt]
    set st := twoLayerFactorGDTrajectory η σ_star st₀ t
    have hab : ∀ k : Fin r, st.a k = st.b k := fun k =>
      (balanced_init_preserved η σ_star st₀ k (hbal k) t).1
    have hAtA : (U * Matrix.diagonal st.a)ᵀ * (U * Matrix.diagonal st.a) =
        Matrix.diagonal (fun k => (st.a k) ^ 2) := by
      rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
      calc (Matrix.diagonal st.a * Uᵀ) * (U * Matrix.diagonal st.a)
          = Matrix.diagonal st.a * (Uᵀ * U) * Matrix.diagonal st.a := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal st.a * Matrix.diagonal st.a := by rw [hU, Matrix.mul_one]
        _ = Matrix.diagonal (fun k => (st.a k) ^ 2) := by
              rw [Matrix.diagonal_mul_diagonal]; simp only [sq]
    have hBBt : (Matrix.diagonal st.b * Vᵀ) * (Matrix.diagonal st.b * Vᵀ)ᵀ =
        Matrix.diagonal (fun k => (st.b k) ^ 2) := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose]
      calc (Matrix.diagonal st.b * Vᵀ) * (V * Matrix.diagonal st.b)
          = Matrix.diagonal st.b * (Vᵀ * V) * Matrix.diagonal st.b := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal st.b * Matrix.diagonal st.b := by rw [hV, Matrix.mul_one]
        _ = Matrix.diagonal (fun k => (st.b k) ^ 2) := by
              rw [Matrix.diagonal_mul_diagonal]; simp only [sq]
    have hdiag_eq : Matrix.diagonal (fun k => (st.b k) ^ 2) =
        Matrix.diagonal (fun k => (st.a k) ^ 2) := by
      congr 1; funext k; rw [hab k]
    refine ⟨?_, fun k => (balanced_init_preserved η σ_star st₀ k (hbal k) t).2⟩
    unfold Optimizer.LayerBalanced
    rw [hBBt, hAtA, hdiag_eq]

/-- **Discrete Coupled 2-Layer Matrix Factorization Convergence in `T₁ + T₂` Steps under SVD-Aligned
Initialization (`coupled_svd_factor_gd_convergence`):**
proves exact discrete `Optimizer.LayerBalanced` preservation for all `t`, saddle-escape plateau
delay lower bound, and full matrix convergence `‖A(t) B(t) - M*‖_F² ≤ ε` in `T₁ + T₂` steps. -/
theorem coupled_svd_factor_gd_convergence {d₁ r d₂ : ℕ} (hr : 1 ≤ r)
    (U : Matrix (Fin d₁) (Fin r) ℝ) (V : Matrix (Fin d₂) (Fin r) ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (σ_star : Fin r → ℝ) {η ε : ℝ} (st₀ : TwoLayerFactorState (Fin r))
    (hbal : ∀ k : Fin r, st₀.a k = st₀.b k)
    (hσ : ∀ k : Fin r, 0 < σ_star k)
    (hη : 0 < η) (hησ : ∀ k : Fin r, η * σ_star k ≤ 1 / 2)
    (ha0_pos : ∀ k : Fin r, 0 < st₀.a k)
    (ha0_small : ∀ k : Fin r, (st₀.a k) ^ 2 < σ_star k / 2)
    (hε : 0 < ε) :
    (∀ t : ℕ,
      Optimizer.LayerBalanced
        (matrixFactorGDTrajectory η (U * Matrix.diagonal σ_star * Vᵀ)
          (U * Matrix.diagonal st₀.a, Matrix.diagonal st₀.b * Vᵀ) t).2
        (matrixFactorGDTrajectory η (U * Matrix.diagonal σ_star * Vᵀ)
          (U * Matrix.diagonal st₀.a, Matrix.diagonal st₀.b * Vᵀ) t).1) ∧
    (∀ (k : Fin r) (t : ℕ),
      (t : ℝ) < Real.log (Real.sqrt (σ_star k / 2) / st₀.a k) / (η * σ_star k) →
      (σ_star k / 2) ^ 2 ≤
        frobNormSq
          (((matrixFactorGDTrajectory η (U * Matrix.diagonal σ_star * Vᵀ)
              (U * Matrix.diagonal st₀.a, Matrix.diagonal st₀.b * Vᵀ) t).1 *
            (matrixFactorGDTrajectory η (U * Matrix.diagonal σ_star * Vᵀ)
              (U * Matrix.diagonal st₀.a, Matrix.diagonal st₀.b * Vᵀ) t).2 -
            U * Matrix.diagonal σ_star * Vᵀ : Matrix (Fin d₁) (Fin d₂) ℝ) : Fin d₁ → Fin d₂ → ℝ)) ∧
    (∀ t : ℕ,
      (Finset.univ.sup fun k : Fin r =>
        Nat.ceil (Real.log (Real.sqrt (σ_star k / 2) / st₀.a k) /
          Real.log (1 + η * σ_star k / 2)) + 1) +
      (Finset.univ.sup fun k : Fin r =>
        Nat.ceil (Real.log (σ_star k / (2 * Real.sqrt (ε / (r : ℝ)))) / (η * σ_star k))) ≤ t →
      frobNormSq
          (((matrixFactorGDTrajectory η (U * Matrix.diagonal σ_star * Vᵀ)
              (U * Matrix.diagonal st₀.a, Matrix.diagonal st₀.b * Vᵀ) t).1 *
            (matrixFactorGDTrajectory η (U * Matrix.diagonal σ_star * Vᵀ)
              (U * Matrix.diagonal st₀.a, Matrix.diagonal st₀.b * Vᵀ) t).2 -
            U * Matrix.diagonal σ_star * Vᵀ : Matrix (Fin d₁) (Fin d₂) ℝ) : Fin d₁ → Fin d₂ → ℝ) ≤ ε ∧
      matrixFactorLoss (U * Matrix.diagonal σ_star * Vᵀ)
          (matrixFactorGDTrajectory η (U * Matrix.diagonal σ_star * Vᵀ)
            (U * Matrix.diagonal st₀.a, Matrix.diagonal st₀.b * Vᵀ) t).1
          (matrixFactorGDTrajectory η (U * Matrix.diagonal σ_star * Vᵀ)
            (U * Matrix.diagonal st₀.a, Matrix.diagonal st₀.b * Vᵀ) t).2 ≤ ε / 2) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hr
  have hεr_pos : 0 < ε / (r : ℝ) := div_pos hε hr_pos
  have hδ_pos : 0 < Real.sqrt (ε / (r : ℝ)) := Real.sqrt_pos.mpr hεr_pos
  refine ⟨?_, ?_, ?_⟩
  · intro t
    exact ((matrixFactor_svd_exact_decoupling U V hU hV σ_star η st₀ t).2.2 hbal).1
  · intro k t ht
    have hdec := matrixFactor_svd_exact_decoupling U V hU hV σ_star η st₀ t
    rw [hdec.2.1]
    have hcore := balanced_twoLayer_escape_and_convergence_time st₀ k (hbal k) (hσ k) hη (hησ k)
      (ha0_pos k) (ha0_small k) hδ_pos
    have hlt := hcore.1 t ht
    have hbal_t := (balanced_init_preserved η σ_star st₀ k (hbal k) t).1
    have hterm_ge : (σ_star k / 2) ^ 2 ≤
        ((twoLayerFactorGDTrajectory η σ_star st₀ t).a k *
          (twoLayerFactorGDTrajectory η σ_star st₀ t).b k - σ_star k) ^ 2 := by
      rw [← hbal_t, ← sq]
      have hgap : σ_star k / 2 < σ_star k - ((twoLayerFactorGDTrajectory η σ_star st₀ t).a k) ^ 2 := by
        linarith
      have hpos : 0 < σ_star k / 2 := by linarith [hσ k]
      nlinarith
    exact le_trans hterm_ge
      (Finset.single_le_sum
        (f := fun j : Fin r =>
          ((twoLayerFactorGDTrajectory η σ_star st₀ t).a j *
            (twoLayerFactorGDTrajectory η σ_star st₀ t).b j - σ_star j) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ k))
  · intro t ht
    have hdec := matrixFactor_svd_exact_decoupling U V hU hV σ_star η st₀ t
    have hmode_sq : ∀ k : Fin r,
        ((twoLayerFactorGDTrajectory η σ_star st₀ t).a k *
          (twoLayerFactorGDTrajectory η σ_star st₀ t).b k - σ_star k) ^ 2 ≤ ε / (r : ℝ) := by
      intro k
      have hcore := balanced_twoLayer_escape_and_convergence_time st₀ k (hbal k) (hσ k) hη (hησ k)
        (ha0_pos k) (ha0_small k) hδ_pos
      have hle1 : Nat.ceil (Real.log (Real.sqrt (σ_star k / 2) / st₀.a k) /
            Real.log (1 + η * σ_star k / 2)) + 1 ≤
          Finset.univ.sup (fun j : Fin r =>
            Nat.ceil (Real.log (Real.sqrt (σ_star j / 2) / st₀.a j) /
              Real.log (1 + η * σ_star j / 2)) + 1) :=
        Finset.le_sup
          (f := fun j : Fin r =>
            Nat.ceil (Real.log (Real.sqrt (σ_star j / 2) / st₀.a j) /
              Real.log (1 + η * σ_star j / 2)) + 1)
          (Finset.mem_univ k)
      have hle2 : Nat.ceil (Real.log (σ_star k / (2 * Real.sqrt (ε / (r : ℝ)))) / (η * σ_star k)) ≤
          Finset.univ.sup (fun j : Fin r =>
            Nat.ceil (Real.log (σ_star j / (2 * Real.sqrt (ε / (r : ℝ)))) / (η * σ_star j))) :=
        Finset.le_sup
          (f := fun j : Fin r =>
            Nat.ceil (Real.log (σ_star j / (2 * Real.sqrt (ε / (r : ℝ)))) / (η * σ_star j)))
          (Finset.mem_univ k)
      have habs := hcore.2.2.2 t (by omega)
      calc ((twoLayerFactorGDTrajectory η σ_star st₀ t).a k *
              (twoLayerFactorGDTrajectory η σ_star st₀ t).b k - σ_star k) ^ 2
          = |(twoLayerFactorGDTrajectory η σ_star st₀ t).a k *
              (twoLayerFactorGDTrajectory η σ_star st₀ t).b k - σ_star k| ^ 2 := (sq_abs _).symm
        _ ≤ (Real.sqrt (ε / (r : ℝ))) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = ε / (r : ℝ) := Real.sq_sqrt (le_of_lt hεr_pos)
    have hfrob_le :
        frobNormSq
          (((matrixFactorGDTrajectory η (U * Matrix.diagonal σ_star * Vᵀ)
              (U * Matrix.diagonal st₀.a, Matrix.diagonal st₀.b * Vᵀ) t).1 *
            (matrixFactorGDTrajectory η (U * Matrix.diagonal σ_star * Vᵀ)
              (U * Matrix.diagonal st₀.a, Matrix.diagonal st₀.b * Vᵀ) t).2 -
            U * Matrix.diagonal σ_star * Vᵀ : Matrix (Fin d₁) (Fin d₂) ℝ) : Fin d₁ → Fin d₂ → ℝ) ≤ ε := by
      rw [hdec.2.1]
      calc (∑ k : Fin r,
              ((twoLayerFactorGDTrajectory η σ_star st₀ t).a k *
                (twoLayerFactorGDTrajectory η σ_star st₀ t).b k - σ_star k) ^ 2)
          ≤ ∑ _k : Fin r, (ε / (r : ℝ)) := Finset.sum_le_sum fun k _ => hmode_sq k
        _ = (r : ℝ) * (ε / (r : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ε := mul_div_cancel₀ ε (ne_of_gt hr_pos)
    refine ⟨hfrob_le, ?_⟩
    unfold matrixFactorLoss
    linarith

/-- **Joint Continuous Noether Balance & Discrete Coupled Convergence
(`coupled_matrix_factor_balance_and_convergence`):**
combines continuous-time Noether conservation of Gram balance (valid for arbitrary initializations)
and discrete-time SVD-aligned coupled convergence preserving `Optimizer.LayerBalanced`. -/
theorem coupled_matrix_factor_balance_and_convergence {d₁ r d₂ : ℕ} (hr : 1 ≤ r)
    (U : Matrix (Fin d₁) (Fin r) ℝ) (V : Matrix (Fin d₂) (Fin r) ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (σ_star : Fin r → ℝ) {η ε : ℝ} (st₀ : TwoLayerFactorState (Fin r))
    (hbal : ∀ k : Fin r, st₀.a k = st₀.b k)
    (hσ : ∀ k : Fin r, 0 < σ_star k)
    (hη : 0 < η) (hησ : ∀ k : Fin r, η * σ_star k ≤ 1 / 2)
    (ha0_pos : ∀ k : Fin r, 0 < st₀.a k)
    (ha0_small : ∀ k : Fin r, (st₀.a k) ^ 2 < σ_star k / 2)
    (hε : 0 < ε)
    (A_flow : ℝ → Matrix (Fin d₁) (Fin r) ℝ)
    (B_flow : ℝ → Matrix (Fin r) (Fin d₂) ℝ)
    (hA_flow : ∀ t : ℝ, ∀ i : Fin d₁, ∀ j : Fin r,
      HasDerivAt (fun s => A_flow s i j)
        (-((A_flow t * B_flow t - U * Matrix.diagonal σ_star * Vᵀ) * (B_flow t)ᵀ) i j) t)
    (hB_flow : ∀ t : ℝ, ∀ j : Fin r, ∀ k : Fin d₂,
      HasDerivAt (fun s => B_flow s j k)
        (-((A_flow t)ᵀ * (A_flow t * B_flow t - U * Matrix.diagonal σ_star * Vᵀ)) j k) t) :
    (∀ t : ℝ, deriv (fun s => (A_flow s)ᵀ * A_flow s - B_flow s * (B_flow s)ᵀ) t = 0) ∧
    (∀ t : ℝ, (A_flow t)ᵀ * A_flow t - B_flow t * (B_flow t)ᵀ =
      (A_flow 0)ᵀ * A_flow 0 - B_flow 0 * (B_flow 0)ᵀ) ∧
    (∀ t : ℕ,
      Optimizer.LayerBalanced
        (matrixFactorGDTrajectory η (U * Matrix.diagonal σ_star * Vᵀ)
          (U * Matrix.diagonal st₀.a, Matrix.diagonal st₀.b * Vᵀ) t).2
        (matrixFactorGDTrajectory η (U * Matrix.diagonal σ_star * Vᵀ)
          (U * Matrix.diagonal st₀.a, Matrix.diagonal st₀.b * Vᵀ) t).1) ∧
    (∀ t : ℕ,
      (Finset.univ.sup fun k : Fin r =>
        Nat.ceil (Real.log (Real.sqrt (σ_star k / 2) / st₀.a k) /
          Real.log (1 + η * σ_star k / 2)) + 1) +
      (Finset.univ.sup fun k : Fin r =>
        Nat.ceil (Real.log (σ_star k / (2 * Real.sqrt (ε / (r : ℝ)))) / (η * σ_star k))) ≤ t →
      frobNormSq
          (((matrixFactorGDTrajectory η (U * Matrix.diagonal σ_star * Vᵀ)
              (U * Matrix.diagonal st₀.a, Matrix.diagonal st₀.b * Vᵀ) t).1 *
            (matrixFactorGDTrajectory η (U * Matrix.diagonal σ_star * Vᵀ)
              (U * Matrix.diagonal st₀.a, Matrix.diagonal st₀.b * Vᵀ) t).2 -
            U * Matrix.diagonal σ_star * Vᵀ : Matrix (Fin d₁) (Fin d₂) ℝ) : Fin d₁ → Fin d₂ → ℝ) ≤ ε) := by
  have hconv := coupled_svd_factor_gd_convergence hr U V hU hV σ_star st₀ hbal hσ hη hησ
    ha0_pos ha0_small hε
  exact ⟨fun t => (matrixFactor_balance_deriv_zero _ A_flow B_flow t (hA_flow t) (hB_flow t)).2.1,
    fun t => matrixFactor_balance_conserved _ A_flow B_flow hA_flow hB_flow t,
    hconv.1, fun t ht => (hconv.2.2 t ht).1⟩

end CoupledMatrixFactorization

/-! ## Section 7: Stage 2 Spine Grounding Across All Six Dynamics Engines -/

section Stage2Grounding

/-! ### 7.1 Canonical `OptimizerSpec` Recipes & Exact Multi-Step Trajectory Bridges -/

/-- Canonical full-batch constant-LR `UpdateConfig .gd ps`. -/
def fullBatchGDCfg (ps : List Shape) (η : ℝ) : UpdateConfig .gd ps where
  lr := η
  lrPack := none
  trainableMask := PackMask.allTrue ps

/-- Canonical full-batch deterministic Momentum-SGD `OptimizerSpec`. -/
def fullBatchMomentumSpec (steps : ℕ) (init : InitSpec := .deterministic) : OptimizerSpec where
  init := init
  batch := .fullBatch
  update := .momentumSgd
  schedule := .constant
  modifier := .none
  horizon := .fixedSteps steps

/-- Canonical constant-LR `UpdateConfig .momentumSgd ps`. -/
def fullBatchMomentumCfg (ps : List Shape) (η β : ℝ) : UpdateConfig .momentumSgd ps where
  lr := η
  lrPack := none
  trainableMask := PackMask.allTrue ps
  momentum := β

/-- Canonical full-batch deterministic AdamW `OptimizerSpec` with decoupled weight decay `wd`. -/
def fullBatchAdamWSpec (steps : ℕ) (wd : ℝ) (init : InitSpec := .deterministic) : OptimizerSpec where
  init := init
  batch := .fullBatch
  update := .adamW
  schedule := .constant
  modifier := .weightDecay wd
  horizon := .fixedSteps steps

/-- Canonical full-batch deterministic Adam (`wd = 0`) `OptimizerSpec`. -/
def fullBatchAdamSpec (steps : ℕ) (init : InitSpec := .deterministic) : OptimizerSpec where
  init := init
  batch := .fullBatch
  update := .adam
  schedule := .constant
  modifier := .none
  horizon := .fixedSteps steps

/-- Canonical full-batch deterministic SignGD + decoupled weight decay (`Sign-AdamW`) `OptimizerSpec`. -/
def fullBatchSignAdamWSpec (steps : ℕ) (wd : ℝ) (init : InitSpec := .deterministic) :
    OptimizerSpec where
  init := init
  batch := .fullBatch
  update := .signGD
  schedule := .constant
  modifier := .weightDecay wd
  horizon := .fixedSteps steps

/-- White-box semantic certification of the full-batch Momentum-SGD, AdamW, Adam, and Sign-AdamW
`OptimizerSpec` recipes against `Assumptions.Learner.Optimizer`. -/
theorem fullBatch_optimizer_recipes_certified {Z : Type*} {n : ℕ} {ps : List Shape}
    (steps : ℕ) (η β wd : ℝ)
    (initParamLaw : Measure (TensorPack ℝ ps))
    (fullGrad : (Fin n → Z) → TensorPack ℝ ps → TensorPack ℝ ps)
    (perExGrad : Z → TensorPack ℝ ps → TensorPack ℝ ps)
    [MeasurableSpace ((fullBatchMomentumSpec steps).StateType ps)]
    [MeasurableSpace ((fullBatchAdamWSpec steps wd).StateType ps)]
    [MeasurableSpace ((fullBatchAdamSpec steps).StateType ps)]
    [MeasurableSpace ((fullBatchSignAdamWSpec steps wd).StateType ps)]
    (cfgW : UpdateConfig .adamW ps) (cfgA : UpdateConfig .adam ps)
    (cfgS : UpdateConfig .signGD ps) :
    Optimizer.UsesMomentum (fullBatchMomentumSpec steps) (by simp [fullBatchMomentumSpec])
      (fullBatchMomentumCfg ps η β)
      ((fullBatchMomentumSpec steps).evalDiscrete (by simp [fullBatchMomentumSpec])
        (fullBatchMomentumCfg ps η β) initParamLaw fullGrad perExGrad) ∧
    Optimizer.UsesMomentum (fullBatchAdamWSpec steps wd) (by simp [fullBatchAdamWSpec]) cfgW
      ((fullBatchAdamWSpec steps wd).evalDiscrete (by simp [fullBatchAdamWSpec])
        cfgW initParamLaw fullGrad perExGrad) ∧
    Optimizer.UsesAdaptivePrecond (fullBatchAdamWSpec steps wd) (by simp [fullBatchAdamWSpec]) cfgW
      ((fullBatchAdamWSpec steps wd).evalDiscrete (by simp [fullBatchAdamWSpec])
        cfgW initParamLaw fullGrad perExGrad) ∧
    Optimizer.UsesWeightDecay (fullBatchAdamWSpec steps wd) (by simp [fullBatchAdamWSpec]) cfgW
      ((fullBatchAdamWSpec steps wd).evalDiscrete (by simp [fullBatchAdamWSpec])
        cfgW initParamLaw fullGrad perExGrad) ∧
    Optimizer.UsesAdaptivePrecond (fullBatchAdamSpec steps) (by simp [fullBatchAdamSpec]) cfgA
      ((fullBatchAdamSpec steps).evalDiscrete (by simp [fullBatchAdamSpec])
        cfgA initParamLaw fullGrad perExGrad) ∧
    Optimizer.UsesAdaptivePrecond (fullBatchSignAdamWSpec steps wd)
      (by simp [fullBatchSignAdamWSpec]) cfgS
      ((fullBatchSignAdamWSpec steps wd).evalDiscrete (by simp [fullBatchSignAdamWSpec])
        cfgS initParamLaw fullGrad perExGrad) ∧
    Optimizer.UsesWeightDecay (fullBatchSignAdamWSpec steps wd)
      (by simp [fullBatchSignAdamWSpec]) cfgS
      ((fullBatchSignAdamWSpec steps wd).evalDiscrete (by simp [fullBatchSignAdamWSpec])
        cfgS initParamLaw fullGrad perExGrad) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Optimizer.UsesMomentum.of_check ⟨initParamLaw, fullGrad, perExGrad, rfl⟩ rfl
  · exact Optimizer.UsesMomentum.of_check ⟨initParamLaw, fullGrad, perExGrad, rfl⟩ rfl
  · exact Optimizer.UsesAdaptivePrecond.of_check ⟨initParamLaw, fullGrad, perExGrad, rfl⟩ rfl
  · exact Optimizer.UsesWeightDecay.of_check ⟨initParamLaw, fullGrad, perExGrad, rfl⟩ rfl
  · exact Optimizer.UsesAdaptivePrecond.of_check ⟨initParamLaw, fullGrad, perExGrad, rfl⟩ rfl
  · exact Optimizer.UsesAdaptivePrecond.of_check ⟨initParamLaw, fullGrad, perExGrad, rfl⟩ rfl
  · exact Optimizer.UsesWeightDecay.of_check ⟨initParamLaw, fullGrad, perExGrad, rfl⟩ rfl

/-- Parameter iterate produced by running `OptimizerSpec.fullBatchGD` deterministically for `t`
steps on gradient field `grad`. -/
def fullBatchGDPackIter {D : Type*} {ps : List Shape} (steps : ℕ) (η : ℝ)
    (grad : D → TensorPack ℝ ps → TensorPack ℝ ps) (d : D)
    (p₀ : TensorPack ℝ ps) (t : ℕ) : TensorPack ℝ ps :=
  (DiscreteAlgorithm.detIterate
    (fun k d' u => applyOneStep (OptimizerSpec.fullBatchGD steps .deterministic)
      (fullBatchGDCfg ps η) k u (grad d' u.2))
    d
    ((OptimizerSpec.fullBatchGD steps .deterministic).initState (fullBatchGDCfg ps η) p₀) t).2

/-- Generic multi-step Hilbert-space correspondence for `OptimizerSpec.fullBatchGD`:
`fullBatchGDPackIter` tracks `p ↦ p - η • grad d p` identically at every step `t : ℕ`. -/
theorem evalDiscrete_fullBatchGD_detIterate_eq {D : Type*} {ps : List Shape}
    (steps : ℕ) (η : ℝ) (grad : D → TensorPack ℝ ps → TensorPack ℝ ps)
    (d : D) (p₀ : TensorPack ℝ ps) (t : ℕ) :
    fullBatchGDPackIter steps η grad d p₀ t =
    DiscreteAlgorithm.detIterate (fun _ d' p => p - η • grad d' p) d p₀ t := by
  unfold fullBatchGDPackIter
  induction t with
  | zero =>
    rfl
  | succ k ih =>
    simp only [DiscreteAlgorithm.detIterate]
    set u_k := DiscreteAlgorithm.detIterate
      (fun k' d' u => applyOneStep (OptimizerSpec.fullBatchGD steps .deterministic)
        (fullBatchGDCfg ps η) k' u (grad d' u.2))
      d
      ((OptimizerSpec.fullBatchGD steps .deterministic).initState (fullBatchGDCfg ps η) p₀) k
    have hstep := evalDiscrete_gd_eq_hilbert_step .deterministic .fullBatch (.fixedSteps steps)
      (fullBatchGDCfg ps η) rfl rfl k u_k (grad d u_k.2)
    have hih : u_k.2 = DiscreteAlgorithm.detIterate (fun _ d' p => p - η • grad d' p) d p₀ k := ih
    exact hstep.trans (by dsimp only [Optim.GD.step]; rw [hih]; rfl)

/-! ### 7.2 Engine 1 Grounded: Spectral GD on `OptimizerSpec.fullBatchGD` & `LossAtom.argmaxZeroOne` -/

/-- Packed spectral gradient field on `TensorPack ℝ [[k, d]]`. -/
def spectralGradPack {X D : Type*} [Fintype X] {k d : ℕ}
    (Φ : X → Fin d → ℝ) (T : X → Fin k → ℝ) (wd : ℝ) :
    D → TensorPack ℝ [[k, d]] → TensorPack ℝ [[k, d]] :=
  fun _ p => matToPack (spectralGrad Φ T wd (packToMat p))

/-- Exact multi-step equivalence between `OptimizerSpec.fullBatchGD` on `TensorPack ℝ [[k, d]]`
and `spectralGDTrajectory`. -/
theorem evalDiscrete_spectralGD_eq_trajectory {X D : Type*} [Fintype X] {k d : ℕ}
    (steps : ℕ) (Φ : X → Fin d → ℝ) (T : X → Fin k → ℝ) (η wd : ℝ)
    (dat : D) (p₀ : TensorPack ℝ [[k, d]]) (t : ℕ) :
    packToMat (fullBatchGDPackIter steps η (spectralGradPack Φ T wd) dat p₀ t) =
    spectralGDTrajectory Φ T η wd (packToMat p₀) t := by
  rw [evalDiscrete_fullBatchGD_detIterate_eq steps η (spectralGradPack Φ T wd) dat p₀ t]
  induction t with
  | zero => rfl
  | succ m ih =>
    simp only [DiscreteAlgorithm.detIterate, spectralGradPack, spectralGDTrajectory, packToMat_sub,
      packToMat_smul, packToMat_matToPack]
    have ihm : packToMat (DiscreteAlgorithm.detIterate
        (fun _ _ p => p - η • matToPack (spectralGrad Φ T wd (packToMat p))) dat p₀ m) =
        spectralGDTrajectory Φ T η wd (packToMat p₀) m := ih
    rw [ihm]
    rfl

/-- **Stage 2 Grounding of Engine 1 (`spectralGD_argmaxZeroOne_ennRisk_zero`):**
on ANY `Setup X (Fin k) (Tensor ℝ [k]) (TensorPack ℝ [[k, d]]) U T D` equipped with the linear
spectral readout model `p, x ↦ vecToTensor (spectralPred Φ (packToMat p) x)`, Mathlib/Stage 2
`LossAtom.argmaxZeroOne k hk`, and deterministic task `target : X → Fin k`, for every step `t`
past `T_cls = log(2 B₀ (α + wd) / α) / (η (α + wd))`, the `OptimizerSpec.fullBatchGD` iterate
achieves:
1. Pointwise deterministic zero loss `DetBound (fun x => pointLossENN s W_t (x, target x)) 0`, AND
2. Exact zero population 0-1 classification risk `ennRisk s W_t = 0`. -/
theorem spectralGD_argmaxZeroOne_ennRisk_zero {X U T D : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] [Zero T] [MeasurableSpace U] [MeasurableSpace D]
    {k d : ℕ} (hk : 0 < k) (steps : ℕ)
    {Φ : X → Fin d → ℝ} {P : (Fin d → ℝ) → (Fin d → ℝ)} {α : ℝ}
    (hG : SpectralProjGram Φ P α)
    (target : X → Fin k) {W_star : Fin k → Fin d → ℝ}
    (hWstar_P : ∀ y : Fin k, P (W_star y) = W_star y)
    (hreal : ∀ x y, (if y = target x then (1 : ℝ) else 0) = spectralPred Φ W_star x y)
    {η wd B₀ : ℝ} (hwd : 0 ≤ wd) (hr0 : 0 < η * (α + wd)) (hr1 : η * (α + wd) < 1)
    (hB₀ : 0 ≤ B₀) (p₀ : TensorPack ℝ [[k, d]])
    (hinit : ∀ x y,
      |spectralPred Φ (packToMat p₀) x y -
        (α / (α + wd)) * (if y = target x then (1 : ℝ) else 0)| ≤ B₀)
    (s : Setup X (Fin k) (Tensor ℝ [k]) (TensorPack ℝ [[k, d]]) U T D)
    (htask : ∀ x, s.world.task x = Measure.dirac (target x))
    (hmodel : ∀ p x, s.model p x = vecToTensor (spectralPred Φ (packToMat p) x))
    (hloss : s.loss = (LossAtom.argmaxZeroOne k hk).evalEReal)
    (dat : D) (t : ℕ)
    (ht : Real.log (2 * B₀ * (α + wd) / α) / (η * (α + wd)) < (t : ℝ)) :
    DetBound
      (fun x : X =>
        pointLossENN s
          (fullBatchGDPackIter steps η
            (spectralGradPack Φ (fun x y => if y = target x then 1 else 0) wd) dat p₀ t)
          (x, target x)) 0 ∧
    ennRisk s
      (fullBatchGDPackIter steps η
        (spectralGradPack Φ (fun x y => if y = target x then 1 else 0) wd) dat p₀ t) = 0 := by
  set W_t : TensorPack ℝ [[k, d]] :=
    fullBatchGDPackIter steps η
      (spectralGradPack Φ (fun x y => if y = target x then 1 else 0) wd) dat p₀ t
  have hW_eq : packToMat W_t =
      spectralGDTrajectory Φ (fun x y => if y = target x then 1 else 0) η wd (packToMat p₀) t :=
    evalDiscrete_spectralGD_eq_trajectory steps Φ (fun x y => if y = target x then 1 else 0) η wd
      dat p₀ t
  have hmargin := spectral_gd_zero_class_error_after_T hG target hWstar_P hreal hwd hr0 hr1 hB₀
    (packToMat p₀) hinit t ht
  have hpt0 : ∀ x : X, pointLossENN s W_t (x, target x) = 0 := by
    intro x
    unfold pointLossENN pointLoss
    rw [hloss, hmodel W_t x]
    have hx : ∀ c : Fin k, c ≠ target x →
        Tensor.getScalar (vecToTensor (spectralPred Φ (packToMat W_t) x)) c <
        Tensor.getScalar (vecToTensor (spectralPred Φ (packToMat W_t) x)) (target x) := by
      intro c hc
      rw [getScalar_vecToTensor, getScalar_vecToTensor, hW_eq]
      exact hmargin x c hc
    change (((if ∀ c : Fin k, c ≠ target x →
        Tensor.getScalar (vecToTensor (spectralPred Φ (packToMat W_t) x)) c <
        Tensor.getScalar (vecToTensor (spectralPred Φ (packToMat W_t) x)) (target x)
      then (0 : ℝ) else 1 : ℝ) : EReal)).toENNReal = 0
    split_ifs
    simp
  refine ⟨fun x => (hpt0 x).le, ?_⟩
  have : IsMarkovKernel s.world.task := ⟨fun x => by rw [htask x]; infer_instance⟩
  unfold ennRisk dataLaw World.dataLaw
  have hmeas_pl : Measurable (pointLossENN s W_t) := Measurable.of_discrete
  rw [Measure.lintegral_compProd hmeas_pl]
  have hinner : ∀ x : X, ∫⁻ y, pointLossENN s W_t (x, y) ∂(s.world.task x) = 0 := by
    intro x
    rw [htask x, lintegral_dirac' (target x) Measurable.of_discrete, hpt0 x]
  simp_rw [hinner, lintegral_zero]

/-! ### 7.3 Engine 2 Grounded: Momentum-SGD, AdamW vs. Adam Separation & Sign-AdamW on `OptimizerSpec` -/

/-- State-and-parameter iterate of `fullBatchMomentumSpec` running deterministically on the
spectral gradient field. -/
def fullBatchMomentumPackState {X D : Type*} [Fintype X] {k d : ℕ}
    (steps : ℕ) (Φ : X → Fin d → ℝ) (T : X → Fin k → ℝ) (η β wd : ℝ)
    (dat : D) (p₀ : TensorPack ℝ [[k, d]]) (t : ℕ) :
    (fullBatchMomentumSpec steps).StateType [[k, d]] :=
  DiscreteAlgorithm.detIterate
    (fun j _ u => applyOneStep (fullBatchMomentumSpec steps)
      (fullBatchMomentumCfg [[k, d]] η β) j u
      (matToPack (spectralGrad Φ T wd (packToMat u.2))))
    dat
    ((fullBatchMomentumSpec steps).initState (fullBatchMomentumCfg [[k, d]] η β) p₀) t

private theorem initState_fullBatchMomentum {ps : List Shape} (steps : ℕ)
    (cfg : UpdateConfig .momentumSgd ps) (p₀ : TensorPack ℝ ps) :
    (fullBatchMomentumSpec steps).initState cfg p₀ = (cfg.initPackState p₀, p₀) := by
  unfold fullBatchMomentumSpec OptimizerSpec.initState
  dsimp only
  exact eq_of_heq (cast_heq _ _)

private theorem applyOneStep_fullBatchMomentum {ps : List Shape} (steps : ℕ)
    (cfg : UpdateConfig .momentumSgd ps) (k : ℕ)
    (u : PackStep (Optim.MomentumSGD.State ℝ) ps) (g : TensorPack ℝ ps) :
    applyOneStep (fullBatchMomentumSpec steps) cfg k u g =
      applyMaskedAtomStep .momentumSgd cfg (effectiveLrPack (fullBatchMomentumSpec steps) cfg k) u g := by
  unfold applyOneStep
  dsimp only [fullBatchMomentumSpec]
  exact (eq_of_heq (cast_heq _ _)).trans
    (congrArg (fun x => applyMaskedAtomStep .momentumSgd cfg
      (effectiveLrPack (fullBatchMomentumSpec steps) cfg k) x g) (eq_of_heq (cast_heq _ u)))

private theorem applyOneStep_fullBatchAdamW {ps : List Shape} (steps : ℕ) (wd : ℝ)
    (cfg : UpdateConfig .adamW ps) (k : ℕ)
    (u : PackStep (Optim.AdamW.State ℝ) ps) (g : TensorPack ℝ ps) :
    applyOneStep (fullBatchAdamWSpec steps wd) cfg k u g =
      applyWeightDecayAtomStep .adamW cfg (effectiveLrPack (fullBatchAdamWSpec steps wd) cfg k) wd u g := by
  unfold applyOneStep
  dsimp only [fullBatchAdamWSpec]
  exact (eq_of_heq (cast_heq _ _)).trans
    (congrArg (fun x => applyWeightDecayAtomStep .adamW cfg
      (effectiveLrPack (fullBatchAdamWSpec steps wd) cfg k) wd x g) (eq_of_heq (cast_heq _ u)))

private theorem applyOneStep_fullBatchAdam {ps : List Shape} (steps : ℕ)
    (cfg : UpdateConfig .adam ps) (k : ℕ)
    (u : PackStep (Optim.Adam.State ℝ) ps) (g : TensorPack ℝ ps) :
    applyOneStep (fullBatchAdamSpec steps) cfg k u g =
      applyMaskedAtomStep .adam cfg (effectiveLrPack (fullBatchAdamSpec steps) cfg k) u g := by
  unfold applyOneStep
  dsimp only [fullBatchAdamSpec]
  exact (eq_of_heq (cast_heq _ _)).trans
    (congrArg (fun x => applyMaskedAtomStep .adam cfg
      (effectiveLrPack (fullBatchAdamSpec steps) cfg k) x g) (eq_of_heq (cast_heq _ u)))

private theorem applyOneStep_fullBatchSignAdamW {ps : List Shape} (steps : ℕ) (wd : ℝ)
    (cfg : UpdateConfig .signGD ps) (k : ℕ)
    (u : PackStep (fun _ => Unit) ps) (g : TensorPack ℝ ps) :
    applyOneStep (fullBatchSignAdamWSpec steps wd) cfg k u g =
      applyWeightDecayAtomStep .signGD cfg (effectiveLrPack (fullBatchSignAdamWSpec steps wd) cfg k) wd u g := by
  unfold applyOneStep
  dsimp only [fullBatchSignAdamWSpec]
  exact (eq_of_heq (cast_heq _ _)).trans
    (congrArg (fun x => applyWeightDecayAtomStep .signGD cfg
      (effectiveLrPack (fullBatchSignAdamWSpec steps wd) cfg k) wd x g) (eq_of_heq (cast_heq _ u)))

/-- Exact multi-step equivalence between `fullBatchMomentumSpec.evalDiscrete` (`UpdateAtom.momentumSgd`)
and `spectralMomentumTrajectory` from zero initial momentum buffer (`V₀ = 0`). -/
theorem evalDiscrete_momentumSgd_eq_spectralMomentumTrajectory {X D : Type*} [Fintype X] {k d : ℕ}
    (steps : ℕ) (Φ : X → Fin d → ℝ) (T : X → Fin k → ℝ) (η β wd : ℝ)
    (dat : D) (p₀ : TensorPack ℝ [[k, d]]) (t : ℕ) :
    packToMat (fullBatchMomentumPackState steps Φ T η β wd dat p₀ t).2 =
      (spectralMomentumTrajectory Φ T η β wd (packToMat p₀) 0 t).1 ∧
    packToMat (UpdateAtom.extractMomentumPack .momentumSgd rfl
        (fullBatchMomentumPackState steps Φ T η β wd dat p₀ t).1) =
      (spectralMomentumTrajectory Φ T η β wd (packToMat p₀) 0 t).2 := by
  have hinv : ∀ m : ℕ,
      packToMat (fullBatchMomentumPackState steps Φ T η β wd dat p₀ m).2 =
        (spectralMomentumTrajectory Φ T η β wd (packToMat p₀) 0 m).1 ∧
      packToMat (UpdateAtom.extractMomentumPack .momentumSgd rfl
          (fullBatchMomentumPackState steps Φ T η β wd dat p₀ m).1) =
        (spectralMomentumTrajectory Φ T η β wd (packToMat p₀) 0 m).2 ∧
      ((fullBatchMomentumPackState steps Φ T η β wd dat p₀ m).1.get
        ⟨0, Nat.zero_lt_succ 0⟩).momentum = β := by
    intro m
    induction m with
    | zero =>
      have h0 : fullBatchMomentumPackState steps Φ T η β wd dat p₀ 0 =
          ((fullBatchMomentumCfg [[k, d]] η β).initPackState p₀, p₀) :=
        initState_fullBatchMomentum steps (fullBatchMomentumCfg [[k, d]] η β) p₀
      rw [h0]
      cases p₀ with
      | cons t0 rest =>
        cases rest
        refine ⟨rfl, ?_, rfl⟩
        funext i j
        exact TorchLean.Tensor.full_apply [k, d] 0 (i, (j, ()))
    | succ r ih =>
      rcases ih with ⟨hp, hv, hβ⟩
      set u_r : PackStep (Optim.MomentumSGD.State ℝ) [[k, d]] :=
        fullBatchMomentumPackState steps Φ T η β wd dat p₀ r
      rcases hu_r : u_r with ⟨st, par⟩
      cases st with
      | cons s0 ss0 =>
        cases ss0 with
        | nil =>
          cases par with
          | cons t0 ts0 =>
            cases ts0 with
            | nil =>
              have hβ0 : s0.momentum = β := by
                rw [hu_r] at hβ; exact hβ
              have hv0 : tensorToMat s0.momentumBuffer =
                  (spectralMomentumTrajectory Φ T η β wd (packToMat p₀) 0 r).2 := by
                rw [hu_r] at hv; exact hv
              have hp0 : tensorToMat t0 =
                  (spectralMomentumTrajectory Φ T η β wd (packToMat p₀) 0 r).1 := by
                rw [hu_r] at hp; exact hp
              have hstep_eq :
                  applyOneStep (fullBatchMomentumSpec steps) (fullBatchMomentumCfg [[k, d]] η β) r
                    u_r (matToPack (spectralGrad Φ T wd (packToMat u_r.2))) =
                  (PackState.cons
                    (Optim.MomentumSGD.update { s0 with learningRate := η } t0
                      (matToTensor (spectralGrad Φ T wd (tensorToMat t0)))).optimizerState
                    PackState.nil,
                   TensorPack.cons
                    (Optim.MomentumSGD.update { s0 with learningRate := η } t0
                      (matToTensor (spectralGrad Φ T wd (tensorToMat t0)))).parameters
                    TensorPack.nil) := by
                refine (applyOneStep_fullBatchMomentum steps (fullBatchMomentumCfg [[k, d]] η β) r
                  u_r (matToPack (spectralGrad Φ T wd (packToMat u_r.2)))).trans ?_
                have hlrs : effectiveLrPack (fullBatchMomentumSpec steps)
                    (fullBatchMomentumCfg [[k, d]] η β) r = PackScalars.const [[k, d]] η :=
                  effectiveLrPack_constant_none (fullBatchMomentumSpec steps) rfl
                    (fullBatchMomentumCfg [[k, d]] η β) rfl r
                rw [hlrs, hu_r]
                simp only [fullBatchMomentumCfg, applyMaskedAtomStep, PackScalars.const,
                  applyPackMask_allTrue, blendByPackMask_allTrue, stepAtomPack,
                  UpdateAtom.setPackLr, UpdateAtom.setTensorLr, liftPackUpdate,
                  Optim.TensorOptimizer.momentumSGD, packToMat, matToPack]
                rfl
              have hbuf_eq : ∀ i j,
                  (Optim.updateMomentumBuffer s0.momentumBuffer s0.momentum
                    (matToTensor (spectralGrad Φ T wd (tensorToMat t0)))) (i, (j, ())) =
                  (spectralMomentumTrajectory Φ T η β wd (packToMat p₀) 0 (r + 1)).2 i j := by
                intro i j
                simp only [Optim.updateMomentumBuffer, Tensor.addSpec, Tensor.scaleSpec, Tensor.map,
                  TorchLean.Tensor.map2Spec_apply, TorchLean.Tensor.Internal.Rep.map_apply,
                  matToTensor, TorchLean.Tensor.Internal.Rep.get_ofFn, hβ0,
                  spectralMomentumTrajectory, spectralMomentumStep]
                have hv_ij : s0.momentumBuffer (i, (j, ())) =
                    (spectralMomentumTrajectory Φ T η β wd (packToMat p₀) 0 r).2 i j :=
                  congrFun (congrFun hv0 i) j
                rw [hv_ij, hp0]
                ring
              have hpar_eq : ∀ i j,
                  (Tensor.subSpec t0
                    (Tensor.scaleSpec
                      (Optim.updateMomentumBuffer s0.momentumBuffer s0.momentum
                        (matToTensor (spectralGrad Φ T wd (tensorToMat t0)))) η)) (i, (j, ())) =
                  (spectralMomentumTrajectory Φ T η β wd (packToMat p₀) 0 (r + 1)).1 i j := by
                intro i j
                simp only [Tensor.subSpec, Tensor.scaleSpec, Tensor.map,
                  TorchLean.Tensor.map2Spec_apply, TorchLean.Tensor.Internal.Rep.map_apply]
                rw [hbuf_eq i j]
                have hp_ij : t0 (i, (j, ())) =
                    (spectralMomentumTrajectory Φ T η β wd (packToMat p₀) 0 r).1 i j :=
                  congrFun (congrFun hp0 i) j
                simp only [spectralMomentumTrajectory, spectralMomentumStep, hp_ij]
                ring
              have hnext : fullBatchMomentumPackState steps Φ T η β wd dat p₀ (r + 1) =
                  applyOneStep (fullBatchMomentumSpec steps) (fullBatchMomentumCfg [[k, d]] η β) r
                    u_r (matToPack (spectralGrad Φ T wd (packToMat u_r.2))) := rfl
              rw [hnext, hstep_eq]
              refine ⟨?_, ?_, ?_⟩
              · funext i j
                exact hpar_eq i j
              · funext i j
                exact hbuf_eq i j
              · exact hβ0
  exact ⟨(hinv t).1, (hinv t).2.1⟩

/-- Helper: single-coordinate zero-gradient Adam step preserves `firstMoment c = 0`,
`secondMoment c = 0`, and leaves `parameters c` unchanged. -/
private theorem adam_update_coord_zero_grad {s : Shape} (st : Optim.Adam.State ℝ s)
    (p g : Tensor ℝ s) (c : TorchLean.Tensor.Internal.Coord s)
    (hm : st.firstMoment c = 0) (hv : st.secondMoment c = 0) (hg : g c = 0) :
    (Optim.Adam.update st p g).parameters c = p c ∧
    (Optim.Adam.update st p g).optimizerState.firstMoment c = 0 ∧
    (Optim.Adam.update st p g).optimizerState.secondMoment c = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Optim.Adam.update, Tensor.subSpec, Tensor.mulSpec, Tensor.addSpec,
      Tensor.scaleSpec, Tensor.map, TorchLean.Tensor.map2Spec_apply,
      TorchLean.Tensor.Internal.Rep.map_apply, hm, hg, zero_mul, add_zero, mul_zero, sub_zero]
  · simp only [Optim.Adam.update, Tensor.addSpec, Tensor.scaleSpec, Tensor.map,
      TorchLean.Tensor.map2Spec_apply, TorchLean.Tensor.Internal.Rep.map_apply, hm, hg, zero_mul,
      add_zero]
  · simp only [Optim.Adam.update, Tensor.addSpec, Tensor.scaleSpec, Tensor.squareSpec, Tensor.map,
      TorchLean.Tensor.map2Spec_apply, TorchLean.Tensor.Internal.Rep.map_apply, hv, hg, zero_mul,
      add_zero]

/-- Helper: single-coordinate zero-gradient AdamW step decays `parameters c` by `(1 - lr * wd)`
while keeping `firstMoment c = 0` and `secondMoment c = 0`. -/
private theorem adamW_update_coord_zero_grad {s : Shape} (st : Optim.AdamW.State ℝ s)
    (p g : Tensor ℝ s) (c : TorchLean.Tensor.Internal.Coord s)
    (hm : st.firstMoment c = 0) (hv : st.secondMoment c = 0) (hg : g c = 0) :
    (Optim.AdamW.update st p g).parameters c = (1 - st.learningRate * st.weightDecay) * p c ∧
    (Optim.AdamW.update st p g).optimizerState.firstMoment c = 0 ∧
    (Optim.AdamW.update st p g).optimizerState.secondMoment c = 0 := by
  unfold Optim.AdamW.update
  have h := adam_update_coord_zero_grad
    { learningRate := st.learningRate
      beta1 := st.beta1
      beta2 := st.beta2
      epsilon := st.epsilon
      firstMoment := st.firstMoment
      secondMoment := st.secondMoment
      stepCount := st.stepCount
      powers := st.powers }
    (Tensor.subSpec p (Tensor.scaleSpec p (st.learningRate * st.weightDecay))) g c hm hv hg
  refine ⟨?_, h.2.1, h.2.2⟩
  rw [h.1]
  simp only [Tensor.subSpec, Tensor.scaleSpec, Tensor.map, TorchLean.Tensor.map2Spec_apply,
    TorchLean.Tensor.Internal.Rep.map_apply]
  ring

private def adamWStepRes {ps : List Shape} (lrs : PackScalars ps) (wd : ℝ)
    (sts : PackState (Optim.AdamW.State ℝ) ps) (p g : TensorPack ℝ ps) :
    PackState (Optim.AdamW.State ℝ) ps × TensorPack ℝ ps :=
  liftPackUpdate (Optim.TensorOptimizer.adamw 0 0 0 0 0)
    (UpdateAtom.setPackLr .adamW lrs (UpdateAtom.setAdamWPackWeightDecay wd sts)) p g

private def adamStepRes {ps : List Shape} (lrs : PackScalars ps)
    (sts : PackState (Optim.Adam.State ℝ) ps) (p g : TensorPack ℝ ps) :
    PackState (Optim.Adam.State ℝ) ps × TensorPack ℝ ps :=
  liftPackUpdate (Optim.TensorOptimizer.adam 0 0 0 0)
    (UpdateAtom.setPackLr .adam lrs sts) p g

private theorem liftPackUpdate_adamW_coord_zero_grad {ps : List Shape}
    (lrs : PackScalars ps) (wd : ℝ)
    (sts : PackState (Optim.AdamW.State ℝ) ps) (p g : TensorPack ℝ ps) (c : PackCoord ps)
    (hm : packCoordGet (UpdateAtom.extractMomentumPack .adamW rfl sts) c = 0)
    (hv : packCoordGet (UpdateAtom.extractSecondMomentPack .adamW rfl sts) c = 0)
    (hg : packCoordGet g c = 0) :
    packCoordGet (adamWStepRes lrs wd sts p g).2 c = (1 - lrs.getCoord c * wd) * packCoordGet p c ∧
    packCoordGet (UpdateAtom.extractMomentumPack .adamW rfl (adamWStepRes lrs wd sts p g).1) c = 0 ∧
    packCoordGet (UpdateAtom.extractSecondMomentPack .adamW rfl (adamWStepRes lrs wd sts p g).1) c = 0 := by
  unfold adamWStepRes
  induction ps with
  | nil => exact Empty.elim c
  | cons _ _ ih =>
    cases lrs; cases sts; cases p; cases g
    cases c with
    | inl c0 =>
      exact adamW_update_coord_zero_grad _ _ _ c0 hm hv hg
    | inr c' =>
      exact ih _ _ _ _ c' hm hv hg

private theorem liftPackUpdate_adam_coord_zero_grad {ps : List Shape}
    (lrs : PackScalars ps)
    (sts : PackState (Optim.Adam.State ℝ) ps) (p g : TensorPack ℝ ps) (c : PackCoord ps)
    (hm : packCoordGet (UpdateAtom.extractMomentumPack .adam rfl sts) c = 0)
    (hv : packCoordGet (UpdateAtom.extractSecondMomentPack .adam rfl sts) c = 0)
    (hg : packCoordGet g c = 0) :
    packCoordGet (adamStepRes lrs sts p g).2 c = packCoordGet p c ∧
    packCoordGet (UpdateAtom.extractMomentumPack .adam rfl (adamStepRes lrs sts p g).1) c = 0 ∧
    packCoordGet (UpdateAtom.extractSecondMomentPack .adam rfl (adamStepRes lrs sts p g).1) c = 0 := by
  unfold adamStepRes
  induction ps with
  | nil => exact Empty.elim c
  | cons _ _ ih =>
    cases lrs; cases sts; cases p; cases g
    cases c with
    | inl c0 =>
      exact adam_update_coord_zero_grad _ _ _ c0 hm hv hg
    | inr c' =>
      exact ih _ _ _ _ c' hm hv hg

private theorem initPackStateAux_adamW_moments_zero {ps : List Shape}
    (mom β₁ β₂ eps wd rho : ℝ)
    (lrs : PackScalars ps)
    (orths : PackState (Optim.Muon.Orthogonalizer ℝ) ps)
    (projs : PackState (fun s => Optim.GaLore.Projector ℝ s s) ps)
    (p₀ : TensorPack ℝ ps) (c : PackCoord ps) :
    packCoordGet (UpdateAtom.extractMomentumPack .adamW rfl
      (UpdateConfig.initPackStateAux .adamW mom β₁ β₂ eps wd rho lrs orths projs p₀)) c = 0 ∧
    packCoordGet (UpdateAtom.extractSecondMomentPack .adamW rfl
      (UpdateConfig.initPackStateAux .adamW mom β₁ β₂ eps wd rho lrs orths projs p₀)) c = 0 := by
  induction ps with
  | nil => exact Empty.elim c
  | cons s _ ih =>
    cases lrs; cases orths; cases projs; cases p₀
    cases c with
    | inl c0 =>
      exact ⟨TorchLean.Tensor.full_apply s 0 c0, TorchLean.Tensor.full_apply s 0 c0⟩
    | inr c' =>
      exact ih _ _ _ _ c'

private theorem initPackStateAux_adam_moments_zero {ps : List Shape}
    (mom β₁ β₂ eps wd rho : ℝ)
    (lrs : PackScalars ps)
    (orths : PackState (Optim.Muon.Orthogonalizer ℝ) ps)
    (projs : PackState (fun s => Optim.GaLore.Projector ℝ s s) ps)
    (p₀ : TensorPack ℝ ps) (c : PackCoord ps) :
    packCoordGet (UpdateAtom.extractMomentumPack .adam rfl
      (UpdateConfig.initPackStateAux .adam mom β₁ β₂ eps wd rho lrs orths projs p₀)) c = 0 ∧
    packCoordGet (UpdateAtom.extractSecondMomentPack .adam rfl
      (UpdateConfig.initPackStateAux .adam mom β₁ β₂ eps wd rho lrs orths projs p₀)) c = 0 := by
  induction ps with
  | nil => exact Empty.elim c
  | cons s _ ih =>
    cases lrs; cases orths; cases projs; cases p₀
    cases c with
    | inl c0 =>
      exact ⟨TorchLean.Tensor.full_apply s 0 c0, TorchLean.Tensor.full_apply s 0 c0⟩
    | inr c' =>
      exact ih _ _ _ _ c'

private theorem initPackState_adamW_moments_zero {ps : List Shape}
    (cfg : UpdateConfig .adamW ps) (p₀ : TensorPack ℝ ps) (c : PackCoord ps) :
    packCoordGet (UpdateAtom.extractMomentumPack .adamW rfl (cfg.initPackState p₀)) c = 0 ∧
    packCoordGet (UpdateAtom.extractSecondMomentPack .adamW rfl (cfg.initPackState p₀)) c = 0 :=
  initPackStateAux_adamW_moments_zero cfg.momentum cfg.beta1 cfg.beta2 cfg.eps cfg.weightDecay
    cfg.rho cfg.baseLrPack cfg.orthogonalizers cfg.projectors p₀ c

private theorem initPackState_adam_moments_zero {ps : List Shape}
    (cfg : UpdateConfig .adam ps) (p₀ : TensorPack ℝ ps) (c : PackCoord ps) :
    packCoordGet (UpdateAtom.extractMomentumPack .adam rfl (cfg.initPackState p₀)) c = 0 ∧
    packCoordGet (UpdateAtom.extractSecondMomentPack .adam rfl (cfg.initPackState p₀)) c = 0 :=
  initPackStateAux_adam_moments_zero cfg.momentum cfg.beta1 cfg.beta2 cfg.eps cfg.weightDecay
    cfg.rho cfg.baseLrPack cfg.orthogonalizers cfg.projectors p₀ c

/-- Parameter iterate of `fullBatchAdamWSpec` running deterministically on gradient field `grad`. -/
def fullBatchAdamWPackIter {D : Type*} {ps : List Shape} (steps : ℕ) (wd : ℝ)
    (cfg : UpdateConfig .adamW ps) (grad : D → TensorPack ℝ ps → TensorPack ℝ ps)
    (d : D) (p₀ : TensorPack ℝ ps) (t : ℕ) : TensorPack ℝ ps :=
  (DiscreteAlgorithm.detIterate
    (fun k d' u => applyOneStep (fullBatchAdamWSpec steps wd) cfg k u (grad d' u.2))
    d ((fullBatchAdamWSpec steps wd).initState cfg p₀) t).2

/-- Parameter iterate of `fullBatchAdamSpec` running deterministically on gradient field `grad`. -/
def fullBatchAdamPackIter {D : Type*} {ps : List Shape} (steps : ℕ)
    (cfg : UpdateConfig .adam ps) (grad : D → TensorPack ℝ ps → TensorPack ℝ ps)
    (d : D) (p₀ : TensorPack ℝ ps) (t : ℕ) : TensorPack ℝ ps :=
  (DiscreteAlgorithm.detIterate
    (fun k d' u => applyOneStep (fullBatchAdamSpec steps) cfg k u (grad d' u.2))
    d ((fullBatchAdamSpec steps).initState cfg p₀) t).2

/-- Parameter iterate of `fullBatchSignAdamWSpec` running deterministically on gradient field `grad`. -/
def fullBatchSignAdamWPackIter {D : Type*} {ps : List Shape} (steps : ℕ) (wd : ℝ)
    (cfg : UpdateConfig .signGD ps) (grad : D → TensorPack ℝ ps → TensorPack ℝ ps)
    (d : D) (p₀ : TensorPack ℝ ps) (t : ℕ) : TensorPack ℝ ps :=
  (DiscreteAlgorithm.detIterate
    (fun k d' u => applyOneStep (fullBatchSignAdamWSpec steps wd) cfg k u (grad d' u.2))
    d ((fullBatchSignAdamWSpec steps wd).initState cfg p₀) t).2

/-- **Stage 2 Grounding of AdamW Spurious-Mode Exponential Decay on Arbitrary `TensorPack ℝ ps`:**
for ANY tensor-pack architecture `ps : List Shape`, running `fullBatchAdamWSpec` (`UpdateAtom.adamW`
with `ParamModifier.weightDecay wd`) on ANY gradient field whose `c`-th coordinate vanishes
(`∀ p, packCoordGet (grad d p) c = 0`, while all other coordinates may carry arbitrary nonzero
gradients) exponentially decays coordinate `c` as `(1 - η * wd)^t * p₀[c] → 0`. -/
theorem evalDiscrete_adamW_spurious_coord_decay {D : Type*} {ps : List Shape}
    (steps : ℕ) (wd : ℝ) (cfg : UpdateConfig .adamW ps)
    (hlr : cfg.lrPack = none) (hmask : cfg.trainableMask = PackMask.allTrue ps)
    (hr0 : 0 < cfg.lr * wd) (hr1 : cfg.lr * wd < 1)
    (grad : D → TensorPack ℝ ps → TensorPack ℝ ps) (d : D) (p₀ : TensorPack ℝ ps)
    (c : PackCoord ps) (hzero_grad : ∀ p, packCoordGet (grad d p) c = 0) :
    (∀ t : ℕ,
      packCoordGet (fullBatchAdamWPackIter steps wd cfg grad d p₀ t) c =
        (1 - cfg.lr * wd) ^ t * packCoordGet p₀ c ∧
      |packCoordGet (fullBatchAdamWPackIter steps wd cfg grad d p₀ t) c| =
        (1 - cfg.lr * wd) ^ t * |packCoordGet p₀ c|) ∧
    (∀ (δ : ℝ) (t : ℕ), 0 < δ →
      Real.log (|packCoordGet p₀ c| / δ) / (cfg.lr * wd) ≤ (t : ℝ) →
      |packCoordGet (fullBatchAdamWPackIter steps wd cfg grad d p₀ t) c| ≤ δ) := by
  set iter := fun t =>
    DiscreteAlgorithm.detIterate
      (fun k d' u => applyOneStep (fullBatchAdamWSpec steps wd) cfg k u (grad d' u.2))
      d ((fullBatchAdamWSpec steps wd).initState cfg p₀) t
  have hinv : ∀ t : ℕ,
      packCoordGet (iter t).2 c = (1 - cfg.lr * wd) ^ t * packCoordGet p₀ c ∧
      packCoordGet (UpdateAtom.extractMomentumPack .adamW rfl (iter t).1) c = 0 ∧
      packCoordGet (UpdateAtom.extractSecondMomentPack .adamW rfl (iter t).1) c = 0 := by
    intro t
    induction t with
    | zero =>
      have h0 := initPackState_adamW_moments_zero cfg p₀ c
      refine ⟨?_, h0.1, h0.2⟩
      change packCoordGet p₀ c = (1 - cfg.lr * wd) ^ 0 * packCoordGet p₀ c
      rw [pow_zero, one_mul]
    | succ k ih =>
      rcases ih with ⟨hp, hm, hv⟩
      have hlrs : effectiveLrPack (fullBatchAdamWSpec steps wd) cfg k =
          PackScalars.const ps cfg.lr :=
        effectiveLrPack_constant_none (fullBatchAdamWSpec steps wd) rfl cfg hlr k
      have hstep := liftPackUpdate_adamW_coord_zero_grad
        (effectiveLrPack (fullBatchAdamWSpec steps wd) cfg k) wd (iter k).1 (iter k).2
        (grad d (iter k).2) c hm hv (hzero_grad (iter k).2)
      rw [hlrs, PackScalars.getCoord_const] at hstep
      unfold adamWStepRes at hstep
      have hnext : iter (k + 1) =
          liftPackUpdate (Optim.TensorOptimizer.adamw 0 0 0 0 0)
            (UpdateAtom.setPackLr .adamW (effectiveLrPack (fullBatchAdamWSpec steps wd) cfg k)
              (UpdateAtom.setAdamWPackWeightDecay wd (iter k).1))
            (iter k).2 (grad d (iter k).2) := by
        refine (applyOneStep_fullBatchAdamW steps wd cfg k (iter k) (grad d (iter k).2)).trans ?_
        simp only [applyWeightDecayAtomStep, applyMaskedAtomStep, hmask, applyPackMask_allTrue,
          blendByPackMask_allTrue, stepAtomPack]
        rfl
      rw [hnext, hlrs]
      refine ⟨?_, hstep.2.1, hstep.2.2⟩
      rw [hstep.1, hp, pow_succ', mul_assoc]
  have h1m_nn : 0 ≤ 1 - cfg.lr * wd := by linarith
  have hexact : ∀ t : ℕ,
      packCoordGet (fullBatchAdamWPackIter steps wd cfg grad d p₀ t) c =
        (1 - cfg.lr * wd) ^ t * packCoordGet p₀ c ∧
      |packCoordGet (fullBatchAdamWPackIter steps wd cfg grad d p₀ t) c| =
        (1 - cfg.lr * wd) ^ t * |packCoordGet p₀ c| := by
    intro t
    change packCoordGet (iter t).2 c = _ ∧ |packCoordGet (iter t).2 c| = _
    refine ⟨(hinv t).1, ?_⟩
    rw [(hinv t).1, abs_mul, abs_of_nonneg (pow_nonneg h1m_nn t)]
  refine ⟨hexact, ?_⟩
  intro δ t hδ ht
  rw [(hexact t).2]
  exact one_sub_pow_mul_le_of_log hr0 hr1 (abs_nonneg _) hδ ht

/-- **Stage 2 Grounding of Adam Spurious-Mode Persistence on Arbitrary `TensorPack ℝ ps`:**
under the exact same per-coordinate zero-gradient hypothesis, `fullBatchAdamSpec`
(`UpdateAtom.adam`, `wd = 0`) NEVER decays coordinate `c`: `params_t[c] = p₀[c]` for ALL `t : ℕ`. -/
theorem evalDiscrete_adam_spurious_coord_persistence {D : Type*} {ps : List Shape}
    (steps : ℕ) (cfg : UpdateConfig .adam ps)
    (hmask : cfg.trainableMask = PackMask.allTrue ps)
    (grad : D → TensorPack ℝ ps → TensorPack ℝ ps) (d : D) (p₀ : TensorPack ℝ ps)
    (c : PackCoord ps) (hzero_grad : ∀ p, packCoordGet (grad d p) c = 0) (t : ℕ) :
    packCoordGet (fullBatchAdamPackIter steps cfg grad d p₀ t) c =
    packCoordGet p₀ c := by
  set iter := fun m =>
    DiscreteAlgorithm.detIterate
      (fun k d' u => applyOneStep (fullBatchAdamSpec steps) cfg k u (grad d' u.2))
      d ((fullBatchAdamSpec steps).initState cfg p₀) m
  have hinv : ∀ m : ℕ,
      packCoordGet (iter m).2 c = packCoordGet p₀ c ∧
      packCoordGet (UpdateAtom.extractMomentumPack .adam rfl (iter m).1) c = 0 ∧
      packCoordGet (UpdateAtom.extractSecondMomentPack .adam rfl (iter m).1) c = 0 := by
    intro m
    induction m with
    | zero =>
      have h0 := initPackState_adam_moments_zero cfg p₀ c
      exact ⟨rfl, h0.1, h0.2⟩
    | succ k ih =>
      rcases ih with ⟨hp, hm, hv⟩
      have hstep := liftPackUpdate_adam_coord_zero_grad
        (effectiveLrPack (fullBatchAdamSpec steps) cfg k) (iter k).1 (iter k).2
        (grad d (iter k).2) c hm hv (hzero_grad (iter k).2)
      unfold adamStepRes at hstep
      have hnext : iter (k + 1) =
          liftPackUpdate (Optim.TensorOptimizer.adam 0 0 0 0)
            (UpdateAtom.setPackLr .adam (effectiveLrPack (fullBatchAdamSpec steps) cfg k) (iter k).1)
            (iter k).2 (grad d (iter k).2) := by
        refine (applyOneStep_fullBatchAdam steps cfg k (iter k) (grad d (iter k).2)).trans ?_
        simp only [applyMaskedAtomStep, hmask, applyPackMask_allTrue, blendByPackMask_allTrue,
          stepAtomPack]
        rfl
      rw [hnext]
      exact ⟨by rw [hstep.1, hp], hstep.2.1, hstep.2.2⟩
  exact (hinv t).1

/-- **Stage 2 Grounding of Decoupled Sign-AdamW on `OptimizerSpec` (`UpdateAtom.signGD` +
`ParamModifier.weightDecay wd`):**
for any gradient field positively sign-aligned with `p - w_star`, `fullBatchSignAdamWSpec` tracks
`adamWSignTrajectory` identically coordinate-by-coordinate for all `t : ℕ`, entering and remaining
trapped in the `(1 + δ) * η`-ball. -/
theorem evalDiscrete_signAdamW_eq_trajectory {D : Type*} {d : ℕ}
    (steps : ℕ) (wd : ℝ) (cfg : UpdateConfig .signGD [[d]])
    (hlr : cfg.lrPack = none) (hmask : cfg.trainableMask = PackMask.allTrue [[d]])
    (w_star : Fin d → ℝ) (grad : D → TensorPack ℝ [[d]] → TensorPack ℝ [[d]])
    (dat : D) (hsign : ∀ p i, realSign (packToVec (grad dat p) i) = realSign (packToVec p i - w_star i))
    (p₀ : TensorPack ℝ [[d]]) (t : ℕ) :
    packToVec (fullBatchSignAdamWPackIter steps wd cfg grad dat p₀ t) =
    adamWSignTrajectory cfg.lr wd w_star (packToVec p₀) t := by
  unfold fullBatchSignAdamWPackIter
  induction t with
  | zero => rfl
  | succ k ih =>
    set u_k :=
      DiscreteAlgorithm.detIterate
        (fun j d' u => applyOneStep (fullBatchSignAdamWSpec steps wd) cfg j u (grad d' u.2))
        dat ((fullBatchSignAdamWSpec steps wd).initState cfg p₀) k
    have hlrs : effectiveLrPack (fullBatchSignAdamWSpec steps wd) cfg k =
        PackScalars.const [[d]] cfg.lr :=
      effectiveLrPack_constant_none (fullBatchSignAdamWSpec steps wd) rfl cfg hlr k
    funext i
    have hstep := applyOneStep_fullBatchSignAdamW steps wd cfg k u_k (grad dat u_k.2)
    have hnext :
        (DiscreteAlgorithm.detIterate
          (fun j d' u => applyOneStep (fullBatchSignAdamWSpec steps wd) cfg j u (grad d' u.2))
          dat ((fullBatchSignAdamWSpec steps wd).initState cfg p₀) (k + 1)).2 =
        (applyWeightDecayAtomStep .signGD cfg
          (effectiveLrPack (fullBatchSignAdamWSpec steps wd) cfg k) wd u_k (grad dat u_k.2)).2 :=
      congrArg Prod.snd hstep
    rw [hnext, ← packCoordGet_eq_packToVec]
    simp only [applyWeightDecayAtomStep, applyMaskedAtomStep, hmask, applyPackMask_allTrue,
      blendByPackMask_allTrue, stepAtomPack, packCoordGet_applyDecoupledWeightDecay, hlrs,
      PackScalars.getCoord_const]
    set p_k : TensorPack ℝ [[d]] := u_k.2
    have heval := packCoordGet_packOfCoord (ps := [[d]])
      (fun c => (1 - cfg.lr * wd) * packCoordGet p_k c -
        cfg.lr * realSign (packCoordGet (grad dat p_k) c))
      (.inl (i, ()))
    rw [heval, packCoordGet_eq_packToVec p_k i, packCoordGet_eq_packToVec (grad dat p_k) i,
      hsign p_k i, ih]
    rfl

/-! ### 7.4 Engine 3 Grounded: Nonlinear Balanced 2-Layer Factor Dynamics on `OptimizerSpec.fullBatchGD` -/

/-- Exact analytical gradient of `factorModeLoss` packed onto `TensorPack ℝ [[r], [r]]`. -/
def factorGradPack {r : ℕ} (s_star : Fin r → ℝ) (p : TensorPack ℝ [[r], [r]]) :
    TensorPack ℝ [[r], [r]] :=
  let ab := packToFactor p
  factorToPack
    (fun k => (ab.1 k * ab.2 k - s_star k) * ab.2 k)
    (fun k => (ab.1 k * ab.2 k - s_star k) * ab.1 k)

/-- Parameter iterate of `OptimizerSpec.fullBatchGD` on the 2-layer factorized loss. -/
def twoLayerFactorGDPackIter {D : Type*} {r : ℕ} (steps : ℕ) (η : ℝ) (s_star : Fin r → ℝ)
    (dat : D) (st₀ : TwoLayerFactorState (Fin r)) (t : ℕ) : TensorPack ℝ [[r], [r]] :=
  fullBatchGDPackIter steps η (fun (_ : D) p => factorGradPack s_star p) dat
    (factorToPack st₀.a st₀.b) t

/-- Exact multi-step equivalence between `OptimizerSpec.fullBatchGD` on `TensorPack ℝ [[r], [r]]`
and `twoLayerFactorGDTrajectory`, certifying `Assumptions.Learner.Optimizer.LayerBalanced` on the
diagonal factor matrices. -/
theorem evalDiscrete_twoLayerFactor_eq_trajectory {D : Type*} {r : ℕ}
    (steps : ℕ) (η : ℝ) (s_star : Fin r → ℝ) (dat : D)
    (st₀ : TwoLayerFactorState (Fin r)) (t : ℕ) :
    packToFactor (twoLayerFactorGDPackIter steps η s_star dat st₀ t) =
      ((twoLayerFactorGDTrajectory η s_star st₀ t).a,
       (twoLayerFactorGDTrajectory η s_star st₀ t).b) ∧
    ((∀ k, st₀.a k = st₀.b k) →
      Optimizer.LayerBalanced
        (Matrix.diagonal (packToFactor (twoLayerFactorGDPackIter steps η s_star dat st₀ t)).2)
        (Matrix.diagonal (packToFactor (twoLayerFactorGDPackIter steps η s_star dat st₀ t)).1)) := by
  have hdec : packToFactor (twoLayerFactorGDPackIter steps η s_star dat st₀ t) =
      ((twoLayerFactorGDTrajectory η s_star st₀ t).a,
       (twoLayerFactorGDTrajectory η s_star st₀ t).b) := by
    unfold twoLayerFactorGDPackIter
    rw [evalDiscrete_fullBatchGD_detIterate_eq steps η
      (fun (_ : D) p => factorGradPack s_star p) dat (factorToPack st₀.a st₀.b) t]
    induction t with
    | zero =>
      simp [DiscreteAlgorithm.detIterate, twoLayerFactorGDTrajectory]
    | succ m ih =>
      simp only [DiscreteAlgorithm.detIterate, twoLayerFactorGDTrajectory]
      set q := DiscreteAlgorithm.detIterate
        (fun (_ : ℕ) (_ : D) p => p - η • factorGradPack s_star p) dat
        (factorToPack st₀.a st₀.b) m
      apply Prod.ext
      · funext i
        have hc := packCoordGet_sub q (η • factorGradPack s_star q) (.inl (i, ()))
        rw [packCoordGet_smul η (factorGradPack s_star q) (.inl (i, ()))] at hc
        have h1 : packCoordGet (q - η • factorGradPack s_star q) (.inl (i, ())) =
            (packToFactor (q - η • factorGradPack s_star q)).1 i := by
          cases h : q - η • factorGradPack s_star q with
          | cons ta rest =>
            cases rest with
            | cons tb rest' => cases rest'; rfl
        have h2 : packCoordGet q (.inl (i, ())) = (packToFactor q).1 i := by
          cases h : q with
          | cons ta rest =>
            cases rest with
            | cons tb rest' => cases rest'; rfl
        have h3 : packCoordGet (factorGradPack s_star q) (.inl (i, ())) =
            ((packToFactor q).1 i * (packToFactor q).2 i - s_star i) * (packToFactor q).2 i :=
          packCoordGet_factorToPack_fst _ _ i
        rw [← h1, hc, h2, h3, ih]
        rfl
      · funext i
        have hc := packCoordGet_sub q (η • factorGradPack s_star q) (.inr (.inl (i, ())))
        rw [packCoordGet_smul η (factorGradPack s_star q) (.inr (.inl (i, ())))] at hc
        have h1 : packCoordGet (q - η • factorGradPack s_star q) (.inr (.inl (i, ()))) =
            (packToFactor (q - η • factorGradPack s_star q)).2 i := by
          cases h : q - η • factorGradPack s_star q with
          | cons ta rest =>
            cases rest with
            | cons tb rest' => cases rest'; rfl
        have h2 : packCoordGet q (.inr (.inl (i, ()))) = (packToFactor q).2 i := by
          cases h : q with
          | cons ta rest =>
            cases rest with
            | cons tb rest' => cases rest'; rfl
        have h3 : packCoordGet (factorGradPack s_star q) (.inr (.inl (i, ()))) =
            ((packToFactor q).1 i * (packToFactor q).2 i - s_star i) * (packToFactor q).1 i :=
          packCoordGet_factorToPack_snd _ _ i
        rw [← h1, hc, h2, h3, ih]
        rfl
  refine ⟨hdec, ?_⟩
  intro hbal
  rw [hdec]
  unfold Optimizer.LayerBalanced
  have heq : (twoLayerFactorGDTrajectory η s_star st₀ t).a =
      (twoLayerFactorGDTrajectory η s_star st₀ t).b :=
    funext fun k => (balanced_init_preserved η s_star st₀ k (hbal k) t).1
  rw [heq, Matrix.diagonal_transpose]

/-! ### 7.5 Engine 4 Grounded: `BatchSetup`, `EmpLossSmooth`, `EmpLossStronglyConvex`,
`inSampleDenoisingMSE`, `ennEmpRisk`, `ennRisk`, `TrainsTo` & `ennExcessRisk` -/

/-- `EReal`-valued empirical ridge objective on `TensorPack ℝ [[k, d]]`. -/
def empRidgeObjPack {X : Type*} {n k d : ℕ} (Φ : X → Fin d → ℝ) (wd : ℝ)
    (S : Fin n → X × (Fin k → ℝ)) (p : TensorPack ℝ [[k, d]]) : EReal :=
  (empRidgeLoss Φ wd S (packToMat p) : EReal)

/-- Exact Fréchet gradient of `empRidgeLoss` on Euclidean `TensorPack ℝ [[k, d]]`, deduced
directly from the exact quadratic Taylor identity without tedious coordinate-wise calculus glue. -/
theorem empRidgeLoss_hasGradientAt_pack {X : Type*} {n k d : ℕ} (hn : 1 ≤ n)
    (Φ : X → Fin d → ℝ) {wd R_sq : ℝ} (hwd : 0 < wd) (hR : 0 ≤ R_sq)
    (hΦ : ∀ x : X, ∑ j : Fin d, (Φ x j) ^ 2 ≤ R_sq)
    (S : Fin n → X × (Fin k → ℝ)) (p : TensorPack ℝ [[k, d]]) :
    HasGradientAt (fun q : TensorPack ℝ [[k, d]] => empRidgeLoss Φ wd S (packToMat q))
      (matToPack (empRidgeGrad Φ wd S (packToMat p))) p := by
  rw [hasGradientAt_iff_isLittleO]
  have hL_pos : 0 < R_sq + wd := by linarith
  have hrem : ∀ q : TensorPack ℝ [[k, d]],
      ‖empRidgeLoss Φ wd S (packToMat q) - empRidgeLoss Φ wd S (packToMat p) -
          ⟪matToPack (empRidgeGrad Φ wd S (packToMat p)), q - p⟫‖ ≤
        ((R_sq + wd) / 2) * ‖q - p‖ ^ 2 := by
    intro q
    have hscs := empRidgeLoss_stronglyConvex_and_smooth hn Φ hwd hR hΦ S (packToMat p) (packToMat q)
    have hinner_eq : ⟪matToPack (empRidgeGrad Φ wd S (packToMat p)), q - p⟫ =
        frobInner (empRidgeGrad Φ wd S (packToMat p)) (fun c j => packToMat q c j - packToMat p c j) := by
      rw [inner_eq_frobInner_packToMat, packToMat_matToPack, packToMat_sub]
    have hnorm_eq : ‖q - p‖ ^ 2 = frobNormSq (fun c j => packToMat q c j - packToMat p c j) := by
      rw [norm_sq_eq_frobNormSq_packToMat, packToMat_sub]
    rw [hinner_eq, hnorm_eq, Real.norm_eq_abs, abs_of_nonneg]
    · exact hscs.2.1
    · exact le_trans (mul_nonneg (by linarith) (frobNormSq_nonneg _)) hscs.1
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hrad_pos : 0 < c / ((R_sq + wd) / 2) := div_pos hc (by linarith)
  filter_upwards [Metric.ball_mem_nhds p hrad_pos] with q hq
  have hdist : ‖q - p‖ < c / ((R_sq + wd) / 2) := by
    simpa [Metric.mem_ball, dist_eq_norm] using hq
  have hcoeff : ((R_sq + wd) / 2) * ‖q - p‖ ≤ c := by
    have h1 := (lt_div_iff₀ (show (0 : ℝ) < (R_sq + wd) / 2 by linarith)).mp hdist
    linarith
  calc ‖empRidgeLoss Φ wd S (packToMat q) - empRidgeLoss Φ wd S (packToMat p) -
          ⟪matToPack (empRidgeGrad Φ wd S (packToMat p)), q - p⟫‖
      ≤ ((R_sq + wd) / 2) * ‖q - p‖ ^ 2 := hrem q
    _ = (((R_sq + wd) / 2) * ‖q - p‖) * ‖q - p‖ := by ring
    _ ≤ c * ‖q - p‖ := mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)

/-- Canonical `Objective.LSmooth` and `Objective.StronglyConvex` certification for `empRidgeObjPack`
on `TensorPack ℝ [[k, d]]`. -/
theorem empRidgeLoss_lsmooth_and_stronglyConvex_pack {X : Type*} {n k d : ℕ} (hn : 1 ≤ n)
    (Φ : X → Fin d → ℝ) {wd R_sq : ℝ} (hwd : 0 < wd) (hR : 0 ≤ R_sq)
    (hΦ : ∀ x : X, ∑ j : Fin d, (Φ x j) ^ 2 ≤ R_sq)
    (S : Fin n → X × (Fin k → ℝ)) :
    Objective.LSmooth ⟨R_sq + wd, by linarith⟩ (empRidgeObjPack Φ wd S) ∧
    Objective.StronglyConvex wd (empRidgeObjPack Φ wd S) := by
  have hfin : Objective.ObjFinite (empRidgeObjPack Φ wd S) :=
    fun p => ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
  have hreal_eq : Objective.objReal (empRidgeObjPack Φ wd S) =
      fun p => empRidgeLoss Φ wd S (packToMat p) := by
    funext p; exact EReal.toReal_coe _
  have hgrad : ∀ p, HasGradientAt (Objective.objReal (empRidgeObjPack Φ wd S))
      (matToPack (empRidgeGrad Φ wd S (packToMat p))) p := by
    intro p; rw [hreal_eq]; exact empRidgeLoss_hasGradientAt_pack hn Φ hwd hR hΦ S p
  have hdiff : Differentiable ℝ (Objective.objReal (empRidgeObjPack Φ wd S)) :=
    fun p => (hgrad p).differentiableAt
  have hgrad_eq : ∀ p, gradient (Objective.objReal (empRidgeObjPack Φ wd S)) p =
      matToPack (empRidgeGrad Φ wd S (packToMat p)) := fun p => (hgrad p).gradient
  have hL_pos : 0 < R_sq + wd := by linarith
  have hlip : LipschitzWith ⟨R_sq + wd, by linarith⟩
      (gradient (Objective.objReal (empRidgeObjPack Φ wd S))) := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    rw [dist_eq_norm, dist_eq_norm, hgrad_eq p, hgrad_eq q]
    set gp := matToPack (empRidgeGrad Φ wd S (packToMat p))
    set gq := matToPack (empRidgeGrad Φ wd S (packToMat q))
    have hcoco := (empRidgeLoss_stronglyConvex_and_smooth hn Φ hwd hR hΦ S (packToMat q) (packToMat p)).2.2.2
    have hng : ‖gp - gq‖ ^ 2 =
        frobNormSq (fun c j => empRidgeGrad Φ wd S (packToMat p) c j -
          empRidgeGrad Φ wd S (packToMat q) c j) := by
      rw [norm_sq_eq_frobNormSq_packToMat, packToMat_sub, packToMat_matToPack, packToMat_matToPack]
    have hin : ⟪gp - gq, p - q⟫ =
        frobInner (fun c j => empRidgeGrad Φ wd S (packToMat p) c j -
          empRidgeGrad Φ wd S (packToMat q) c j) (fun c j => packToMat p c j - packToMat q c j) := by
      rw [inner_eq_frobInner_packToMat, packToMat_sub, packToMat_sub, packToMat_matToPack,
        packToMat_matToPack]
    have hcs : ⟪gp - gq, p - q⟫ ≤ ‖gp - gq‖ * ‖p - q‖ := real_inner_le_norm _ _
    have hsq : ‖gp - gq‖ ^ 2 ≤ (R_sq + wd) * (‖gp - gq‖ * ‖p - q‖) := by
      have h1 : (1 / (R_sq + wd)) * ‖gp - gq‖ ^ 2 ≤ ‖gp - gq‖ * ‖p - q‖ := by
        rw [← hng, ← hin] at hcoco
        exact le_trans hcoco hcs
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hL_pos)
      rwa [← mul_assoc, mul_one_div_cancel (ne_of_gt hL_pos), one_mul] at h2
    by_cases h0 : ‖gp - gq‖ = 0
    · rw [h0]; exact mul_nonneg (by linarith) (norm_nonneg _)
    · have hpos : 0 < ‖gp - gq‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      change ‖gp - gq‖ ≤ (R_sq + wd) * ‖p - q‖
      nlinarith
  have hsc : StrongConvexOn Set.univ wd (Objective.objReal (empRidgeObjPack Φ wd S)) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    set z : TensorPack ℝ [[k, d]] := a • x + b • y
    have h1 := (empRidgeLoss_stronglyConvex_and_smooth hn Φ hwd hR hΦ S (packToMat z) (packToMat x)).1
    have h2 := (empRidgeLoss_stronglyConvex_and_smooth hn Φ hwd hR hΦ S (packToMat z) (packToMat y)).1
    have hnx : frobNormSq (fun c j => packToMat x c j - packToMat z c j) = ‖x - z‖ ^ 2 := by
      rw [norm_sq_eq_frobNormSq_packToMat, packToMat_sub]
    have hny : frobNormSq (fun c j => packToMat y c j - packToMat z c j) = ‖y - z‖ ^ 2 := by
      rw [norm_sq_eq_frobNormSq_packToMat, packToMat_sub]
    have hix : frobInner (empRidgeGrad Φ wd S (packToMat z))
        (fun c j => packToMat x c j - packToMat z c j) =
        ⟪matToPack (empRidgeGrad Φ wd S (packToMat z)), x - z⟫ := by
      rw [inner_eq_frobInner_packToMat, packToMat_matToPack, packToMat_sub]
    have hiy : frobInner (empRidgeGrad Φ wd S (packToMat z))
        (fun c j => packToMat y c j - packToMat z c j) =
        ⟪matToPack (empRidgeGrad Φ wd S (packToMat z)), y - z⟫ := by
      rw [inner_eq_frobInner_packToMat, packToMat_matToPack, packToMat_sub]
    rw [hnx, hix] at h1
    rw [hny, hiy] at h2
    have hxz : x - z = b • (x - y) := by
      dsimp only [z]
      have ha_eq : a = 1 - b := by linarith
      rw [ha_eq, sub_smul, one_smul, smul_sub]
      abel
    have hyz : y - z = (-a) • (x - y) := by
      dsimp only [z]
      have hb_eq : b = 1 - a := by linarith
      rw [hb_eq, sub_smul, one_smul, neg_smul, smul_sub]
      abel
    have hcomb0 : a * ⟪matToPack (empRidgeGrad Φ wd S (packToMat z)), x - z⟫ +
        b * ⟪matToPack (empRidgeGrad Φ wd S (packToMat z)), y - z⟫ = 0 := by
      rw [hxz, hyz, real_inner_smul_right, real_inner_smul_right]
      ring
    have hnorm_comb : a * ((wd / 2) * ‖x - z‖ ^ 2) + b * ((wd / 2) * ‖y - z‖ ^ 2) =
        (wd / 2) * (a * b) * ‖x - y‖ ^ 2 := by
      rw [hxz, hyz, norm_smul, norm_smul, Real.norm_of_nonneg hb, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg ha]
      have hfactor : a * ((wd / 2) * (b * ‖x - y‖) ^ 2) + b * ((wd / 2) * (a * ‖x - y‖) ^ 2) =
          (a + b) * ((wd / 2) * (a * b) * ‖x - y‖ ^ 2) := by ring
      rw [hfactor, hab, one_mul]
    rw [hreal_eq]
    simp only [smul_eq_mul]
    have h1a := mul_le_mul_of_nonneg_left h1 ha
    have h2b := mul_le_mul_of_nonneg_left h2 hb
    have hfz : a * empRidgeLoss Φ wd S (packToMat z) + b * empRidgeLoss Φ wd S (packToMat z) =
        empRidgeLoss Φ wd S (packToMat z) := by
      rw [← add_mul, hab, one_mul]
    have hnorm_ab : (wd / 2) * (a * b) * ‖x - y‖ ^ 2 = a * b * (wd / 2) * ‖x - y‖ ^ 2 := by ring
    linarith
  exact ⟨⟨hfin, hdiff, hlip⟩, ⟨hfin, hsc⟩⟩

/-- Canonical **regularized empirical-ridge `BatchSetup`** on `TensorPack ℝ [[k, d]]`, realizing
`realEmpRisk s S p = empRidgeLoss Φ wd S (packToMat p)` and driven by `OptimizerSpec.fullBatchGD`. -/
def empRidgeRegSetup {X : Type*} [MeasurableSpace X] {n k d : ℕ}
    (world : World X (Fin k → ℝ))
    (sampling : Measure (Fin n → X × (Fin k → ℝ)))
    (Φ : X → Fin d → ℝ) (η wd : ℝ) (steps : ℕ)
    (p₀ : TensorPack ℝ [[k, d]])
    [MeasurableSpace ((OptimizerSpec.fullBatchGD steps .deterministic).StateType [[k, d]])] :
    BatchSetup X (Fin k → ℝ) ((Fin k → ℝ) × TensorPack ℝ [[k, d]])
      (TensorPack ℝ [[k, d]])
      ((OptimizerSpec.fullBatchGD steps .deterministic).StateType [[k, d]]) n where
  world := world
  sampling := sampling
  model := fun p x => (spectralPred Φ (packToMat p) x, p)
  algorithm :=
    ((OptimizerSpec.fullBatchGD steps .deterministic).evalDiscrete
      (by simp [OptimizerSpec.fullBatchGD])
      (fullBatchGDCfg [[k, d]] η)
      (Measure.dirac p₀)
      (fun S p => matToPack (empRidgeGrad Φ wd S (packToMat p)))
      (fun _ _ => 0)).toAlgorithm
  loss := fun op y =>
    (((1 / 2 : ℝ) * (∑ c : Fin k, (op.1 c - y c) ^ 2) + (wd / 2) * ‖op.2‖ ^ 2 : ℝ) : EReal)

/-- Canonical **unregularized linear-readout `BatchSetup`** on `TensorPack ℝ [[k, d]]`, realizing
`realRisk s p = popSqRisk Φ T (packToMat p)` and `2 * realEmpRisk s S p = ∑ c, inSampleDenoisingMSE`. -/
def empRidgePredSetup {X : Type*} [MeasurableSpace X] {n k d : ℕ}
    (world : World X (Fin k → ℝ))
    (sampling : Measure (Fin n → X × (Fin k → ℝ)))
    (Φ : X → Fin d → ℝ) (η wd : ℝ) (steps : ℕ)
    (p₀ : TensorPack ℝ [[k, d]])
    [MeasurableSpace ((OptimizerSpec.fullBatchGD steps .deterministic).StateType [[k, d]])] :
    BatchSetup X (Fin k → ℝ) (Fin k → ℝ)
      (TensorPack ℝ [[k, d]])
      ((OptimizerSpec.fullBatchGD steps .deterministic).StateType [[k, d]]) n where
  world := world
  sampling := sampling
  model := fun p x => spectralPred Φ (packToMat p) x
  algorithm :=
    ((OptimizerSpec.fullBatchGD steps .deterministic).evalDiscrete
      (by simp [OptimizerSpec.fullBatchGD])
      (fullBatchGDCfg [[k, d]] η)
      (Measure.dirac p₀)
      (fun S p => matToPack (empRidgeGrad Φ wd S (packToMat p)))
      (fun _ _ => 0)).toAlgorithm
  loss := fun o y => (((1 / 2 : ℝ) * ∑ c : Fin k, (o c - y c) ^ 2 : ℝ) : EReal)

/-- Exact identity: `realEmpRisk (empRidgeRegSetup ...) S p = empRidgeLoss Φ wd S (packToMat p)`
for all `n ≥ 1`. -/
theorem realEmpRisk_empRidgeRegSetup {X : Type*} [MeasurableSpace X] {n k d : ℕ} (hn : 1 ≤ n)
    (world : World X (Fin k → ℝ))
    (sampling : Measure (Fin n → X × (Fin k → ℝ)))
    (Φ : X → Fin d → ℝ) (η wd : ℝ) (steps : ℕ) (p₀ : TensorPack ℝ [[k, d]])
    [MeasurableSpace ((OptimizerSpec.fullBatchGD steps .deterministic).StateType [[k, d]])]
    (S : Fin n → X × (Fin k → ℝ)) (p : TensorPack ℝ [[k, d]]) :
    realEmpRisk (empRidgeRegSetup world sampling Φ η wd steps p₀) S p =
      empRidgeLoss Φ wd S (packToMat p) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  unfold realEmpRisk StatLean.StatisticalLearning.empRisk pointLossReal pointLoss empRidgeRegSetup
    empRidgeLoss
  simp only [EReal.toReal_coe, norm_sq_eq_frobNormSq_packToMat]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, mul_add]
  have h1 : (n : ℝ)⁻¹ * ((1 / 2 : ℝ) * ∑ i : Fin n, ∑ c : Fin k,
      (spectralPred Φ (packToMat p) (S i).1 c - (S i).2 c) ^ 2) =
      (1 / (2 * (n : ℝ))) * ∑ i : Fin n, ∑ c : Fin k,
        (spectralPred Φ (packToMat p) (S i).1 c - (S i).2 c) ^ 2 := by
    field_simp [hn_ne]
  have h2 : (n : ℝ)⁻¹ * ((n : ℝ) * ((wd / 2) * frobNormSq (packToMat p))) =
      (wd / 2) * frobNormSq (packToMat p) := by
    field_simp [hn_ne]
  rw [h1, h2]

/-- Exact `ennEmpRisk` bridge for `empRidgeRegSetup` (`wd ≥ 0`, `n ≥ 1`). -/
theorem ennEmpRisk_empRidgeRegSetup {X : Type*} [MeasurableSpace X] {n k d : ℕ} (hn : 1 ≤ n)
    (world : World X (Fin k → ℝ))
    (sampling : Measure (Fin n → X × (Fin k → ℝ)))
    (Φ : X → Fin d → ℝ) (η : ℝ) {wd : ℝ} (hwd : 0 ≤ wd) (steps : ℕ) (p₀ : TensorPack ℝ [[k, d]])
    [MeasurableSpace ((OptimizerSpec.fullBatchGD steps .deterministic).StateType [[k, d]])]
    (S : Fin n → X × (Fin k → ℝ)) (p : TensorPack ℝ [[k, d]]) :
    ennEmpRisk (empRidgeRegSetup world sampling Φ η wd steps p₀) S p =
      ENNReal.ofReal (empRidgeLoss Φ wd S (packToMat p)) := by
  rw [ennEmpRisk_eq_ofReal_realEmpRisk, realEmpRisk_empRidgeRegSetup hn]
  · intro i
    unfold pointLoss empRidgeRegSetup
    simp only
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
    exact add_nonneg
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (mul_nonneg (by linarith) (sq_nonneg _))
  · intro i
    unfold pointLoss empRidgeRegSetup
    exact EReal.coe_ne_top _

/-- **Stage 2 Grounding of `empRidgeRegSetup` onto `Assumptions.Joint.EmpLossSmooth`,
`Assumptions.Joint.EmpLossStronglyConvex`, and `Assumptions.Joint.EmpLossPL`!** -/
theorem empRidgeRegSetup_joint_smooth_stronglyConvex_pl {X : Type*} [MeasurableSpace X]
    {n k d : ℕ} (hn : 1 ≤ n)
    (world : World X (Fin k → ℝ))
    (sampling : Measure (Fin n → X × (Fin k → ℝ)))
    (Φ : X → Fin d → ℝ) {wd R_sq : ℝ} (η : ℝ) (hwd : 0 < wd) (hR : 0 ≤ R_sq)
    (hΦ : ∀ x : X, ∑ j : Fin d, (Φ x j) ^ 2 ≤ R_sq)
    (steps : ℕ) (p₀ : TensorPack ℝ [[k, d]])
    [MeasurableSpace ((OptimizerSpec.fullBatchGD steps .deterministic).StateType [[k, d]])]
    (S : Fin n → X × (Fin k → ℝ)) :
    EmpLossSmooth ⟨R_sq + wd, by linarith⟩ (empRidgeRegSetup world sampling Φ η wd steps p₀) S ∧
    EmpLossStronglyConvex wd (empRidgeRegSetup world sampling Φ η wd steps p₀) S ∧
    EmpLossPL wd (empRidgeRegSetup world sampling Φ η wd steps p₀) S := by
  have hobj : empObj (empRidgeRegSetup world sampling Φ η wd steps p₀) S =
      empRidgeObjPack Φ wd S := by
    funext p
    unfold empObj empRidgeObjPack
    rw [realEmpRisk_empRidgeRegSetup hn]
  have hboth := empRidgeLoss_lsmooth_and_stronglyConvex_pack hn Φ hwd hR hΦ S
  have hsm : EmpLossSmooth ⟨R_sq + wd, by linarith⟩
      (empRidgeRegSetup world sampling Φ η wd steps p₀) S := by
    unfold EmpLossSmooth; rw [hobj]; exact hboth.1
  have hsc : EmpLossStronglyConvex wd (empRidgeRegSetup world sampling Φ η wd steps p₀) S := by
    unfold EmpLossStronglyConvex; rw [hobj]; exact hboth.2
  have hdiff : Differentiable ℝ (realEmpRisk (empRidgeRegSetup world sampling Φ η wd steps p₀) S) := by
    have hfn : realEmpRisk (empRidgeRegSetup world sampling Φ η wd steps p₀) S =
        Objective.objReal (empObj (empRidgeRegSetup world sampling Φ η wd steps p₀) S) := by
      funext p; exact (objReal_empObj _ S p).symm
    rw [hfn]
    exact hsm.differentiable
  exact ⟨hsm, hsc, hsc.plCondition hwd hdiff⟩

/-- Exact multi-step equivalence between `OptimizerSpec.fullBatchGD` inside `empRidgeRegSetup` and
`empRidgeGDTrajectory`. -/
theorem evalDiscrete_empRidgeGD_eq_trajectory {X : Type*} {n k d : ℕ}
    (steps : ℕ) (Φ : X → Fin d → ℝ) (η wd : ℝ)
    (S : Fin n → X × (Fin k → ℝ)) (p₀ : TensorPack ℝ [[k, d]]) (t : ℕ) :
    packToMat
      (fullBatchGDPackIter steps η
        (fun d' p => matToPack (empRidgeGrad Φ wd d' (packToMat p))) S p₀ t) =
    empRidgeGDTrajectory Φ η wd S (packToMat p₀) t := by
  rw [evalDiscrete_fullBatchGD_detIterate_eq steps η
    (fun d' p => matToPack (empRidgeGrad Φ wd d' (packToMat p))) S p₀ t]
  induction t with
  | zero => rfl
  | succ m ih =>
    simp only [DiscreteAlgorithm.detIterate, empRidgeGDTrajectory, packToMat_sub, packToMat_smul,
      packToMat_matToPack, ih]
    rfl

/-- Continuity of `matToPack` as an isometric linear equivalence between `Fin k → Fin d → ℝ` and
`TensorPack ℝ [[k, d]]`, used to prove measurability of finite-sample GD trajectories. -/
private theorem continuous_matToPack {k d : ℕ} :
    Continuous (fun W : Fin k → Fin d → ℝ => matToPack W) := by
  have hlin : (fun W : Fin k → Fin d → ℝ => matToPack W) =
      (LinearMap.mk
        (AddHom.mk (fun W : Fin k → Fin d → ℝ => matToPack W)
          (fun W₁ W₂ => by
            apply packToMat_injective
            rw [packToMat_add, packToMat_matToPack, packToMat_matToPack, packToMat_matToPack]
            rfl))
        (fun a W => by
          apply packToMat_injective
          rw [packToMat_smul, packToMat_matToPack, packToMat_matToPack]
          rfl) :
        (Fin k → Fin d → ℝ) →ₗ[ℝ] TensorPack ℝ [[k, d]]) := rfl
  rw [hlin]
  exact LinearMap.continuous_of_finiteDimensional _

/-- Measurability of the `t`-step finite-sample empirical ridge GD iterate `S ↦ matToPack (W_S(t))`
whenever the feature map `Φ : X → Fin d → ℝ` is measurable. -/
theorem measurable_empRidgeGDTrajectory_pack {X : Type*} [MeasurableSpace X] {n k d : ℕ}
    {Φ : X → Fin d → ℝ} (hΦ_meas : Measurable Φ) (η wd : ℝ)
    (W₀ : Fin k → Fin d → ℝ) (t : ℕ) :
    Measurable (fun S : Fin n → X × (Fin k → ℝ) =>
      matToPack (empRidgeGDTrajectory Φ η wd S W₀ t)) := by
  have hmat : ∀ m : ℕ, Measurable (fun S : Fin n → X × (Fin k → ℝ) =>
      empRidgeGDTrajectory Φ η wd S W₀ m) := by
    intro m
    induction m with
    | zero =>
      exact measurable_const
    | succ r ih =>
      refine Measurable.of_eval fun c => Measurable.of_eval fun j => ?_
      change Measurable (fun S : Fin n → X × (Fin k → ℝ) =>
        empRidgeGDTrajectory Φ η wd S W₀ r c j -
          η * ((1 / (n : ℝ)) *
            (∑ i : Fin n,
              ((∑ j' : Fin d, empRidgeGDTrajectory Φ η wd S W₀ r c j' * Φ (S i).1 j') - (S i).2 c) *
                Φ (S i).1 j) +
            wd * empRidgeGDTrajectory Φ η wd S W₀ r c j))
      have hcoord : ∀ c' j', Measurable (fun S : Fin n → X × (Fin k → ℝ) =>
          empRidgeGDTrajectory Φ η wd S W₀ r c' j') := fun c' j' =>
        (measurable_pi_apply j').comp ((measurable_pi_apply c').comp ih)
      have hΦ_i : ∀ (i : Fin n) (j' : Fin d), Measurable (fun S : Fin n → X × (Fin k → ℝ) =>
          Φ (S i).1 j') := fun i j' =>
        (measurable_pi_apply j').comp (hΦ_meas.comp (measurable_fst.comp (measurable_pi_apply i)))
      have hy_i : ∀ (i : Fin n), Measurable (fun S : Fin n → X × (Fin k → ℝ) => (S i).2 c) :=
        fun i => (measurable_pi_apply c).comp (measurable_snd.comp (measurable_pi_apply i))
      have hsum : Measurable (fun S : Fin n → X × (Fin k → ℝ) =>
          ∑ i : Fin n,
            ((∑ j' : Fin d, empRidgeGDTrajectory Φ η wd S W₀ r c j' * Φ (S i).1 j') - (S i).2 c) *
              Φ (S i).1 j) :=
        Finset.measurable_sum Finset.univ fun i _ =>
          ((Finset.measurable_sum Finset.univ fun j' _ =>
              (hcoord c j').mul (hΦ_i i j')).sub (hy_i i)).mul (hΦ_i i j)
      exact (hcoord c j).sub (measurable_const.mul
        ((measurable_const.mul hsum).add (measurable_const.mul (hcoord c j))))
  exact continuous_matToPack.measurable.comp (hmat t)

/-- **Stage 2 Grounding of Finite-Sample Empirical Ridge GD onto `Problems.TrainsTo` & `DetBound`:**
when `s = empRidgeRegSetup ...` runs deterministic `OptimizerSpec.fullBatchGD` with measurable
feature map `Φ` and discrete optimizer state space, if every sample `S` satisfies
`t ≥ log(‖W₀ - W_S*‖_F² / ε) / (η wd)`, then BOTH:
1. Pointwise deterministic optimization error `DetBound (fun S => ennOptError s S (W_S(t))) ...`, AND
2. Exact zero-failure **`Problems.TrainsTo s t (ENNReal.ofReal (((R_sq + wd) / 2) * ε)) 0`**. -/
theorem empRidgeRegSetup_trainsTo_zero_failure {X : Type*} [MeasurableSpace X]
    {n k d : ℕ} (hn : 1 ≤ n)
    (world : World X (Fin k → ℝ))
    (sampling : Measure (Fin n → X × (Fin k → ℝ)))
    (Φ : X → Fin d → ℝ) (hΦ_meas : Measurable Φ)
    {wd R_sq η ε : ℝ} (hwd : 0 < wd) (hR : 0 ≤ R_sq)
    (hΦ : ∀ x : X, ∑ j : Fin d, (Φ x j) ^ 2 ≤ R_sq)
    (hη0 : 0 < η) (hη_le : η ≤ 1 / (R_sq + wd)) (hε : 0 < ε)
    (steps t : ℕ) (p₀ : TensorPack ℝ [[k, d]])
    [MeasurableSpace ((OptimizerSpec.fullBatchGD steps .deterministic).StateType [[k, d]])]
    [DiscreteMeasurableSpace ((OptimizerSpec.fullBatchGD steps .deterministic).StateType [[k, d]])]
    (ht : ∀ S : Fin n → X × (Fin k → ℝ),
      Real.log (frobNormSq (fun c j => packToMat p₀ c j - empRidgeMinimizer hn Φ hwd S c j) / ε) /
        (η * wd) ≤ (t : ℝ)) :
    DetBound
      (fun S : Fin n → X × (Fin k → ℝ) =>
        ennOptError (empRidgeRegSetup world sampling Φ η wd steps p₀) S
          (matToPack (empRidgeGDTrajectory Φ η wd S (packToMat p₀) t)))
      (ENNReal.ofReal (((R_sq + wd) / 2) * ε)) ∧
    TrainsTo (empRidgeRegSetup world sampling Φ η wd steps p₀) t
      (ENNReal.ofReal (((R_sq + wd) / 2) * ε)) 0 := by
  set s := empRidgeRegSetup world sampling Φ η wd steps p₀
  have hopt_bound : ∀ S : Fin n → X × (Fin k → ℝ),
      ennOptError s S (matToPack (empRidgeGDTrajectory Φ η wd S (packToMat p₀) t)) ≤
        ENNReal.ofReal (((R_sq + wd) / 2) * ε) := by
    intro S
    set W_star := empRidgeMinimizer hn Φ hwd S
    have hconv := (empRidge_gd_exact_finiteSample_convergence hn Φ hwd hR hΦ hη0 hη_le S
      (packToMat p₀) W_star (empRidgeMinimizer_grad_zero hn Φ hwd S)).2.2 ε t hε (ht S)
    have hinf_eq : (⨅ q : TensorPack ℝ [[k, d]], ennEmpRisk s S q) =
        ENNReal.ofReal (empRidgeLoss Φ wd S W_star) := by
      apply le_antisymm
      · calc (⨅ q : TensorPack ℝ [[k, d]], ennEmpRisk s S q)
            ≤ ennEmpRisk s S (matToPack W_star) := iInf_le _ (matToPack W_star)
          _ = ENNReal.ofReal (empRidgeLoss Φ wd S W_star) := by
              rw [ennEmpRisk_empRidgeRegSetup hn world sampling Φ η (le_of_lt hwd), packToMat_matToPack]
      · refine le_iInf fun q => ?_
        rw [ennEmpRisk_empRidgeRegSetup hn world sampling Φ η (le_of_lt hwd)]
        exact ENNReal.ofReal_le_ofReal (empRidgeMinimizer_isMin hn Φ hwd S (packToMat q))
    unfold ennOptError
    rw [ennEmpRisk_empRidgeRegSetup hn world sampling Φ η (le_of_lt hwd), packToMat_matToPack,
      hinf_eq, ← ENNReal.ofReal_sub _ (by
        unfold empRidgeLoss
        exact add_nonneg
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
          (mul_nonneg (by linarith) (frobNormSq_nonneg _)))]
    exact ENNReal.ofReal_le_ofReal hconv.2
  refine ⟨hopt_bound, ?_⟩
  unfold TrainsTo ProbBound learningLaw
  set F : (Fin n → X × (Fin k → ℝ)) → TensorPack ℝ [[k, d]] :=
    fun S => matToPack (empRidgeGDTrajectory Φ η wd S (packToMat p₀) t)
  have hF_meas : Measurable F := measurable_empRidgeGDTrajectory_pack hΦ_meas η wd (packToMat p₀) t
  have hparamLaw : ∀ S : Fin n → X × (Fin k → ℝ),
      s.algorithm.paramLaw S t = Measure.dirac (F S) := by
    intro S
    have hmeas_step : ∀ j, Measurable
        (((OptimizerSpec.fullBatchGD steps .deterministic).evalDiscrete
          (by simp [OptimizerSpec.fullBatchGD]) (fullBatchGDCfg [[k, d]] η) (Measure.dirac p₀)
          (fun d' p => matToPack (empRidgeGrad Φ wd d' (packToMat p))) (fun _ _ => 0)).step j S) :=
      fun _ => Measurable.of_discrete
    have hst := evalDiscrete_stateLaw_eq_dirac_of_isDeterministic
      (OptimizerSpec.fullBatchGD steps .deterministic) (by simp [OptimizerSpec.fullBatchGD]) rfl
      (fullBatchGDCfg [[k, d]] η) p₀
      (fun d' p => matToPack (empRidgeGrad Φ wd d' (packToMat p))) (fun _ _ => 0)
      S hmeas_step t
    change (((OptimizerSpec.fullBatchGD steps .deterministic).evalDiscrete _ _ _ _ _).stateLaw S t).map
      (OptimizerSpec.fullBatchGD steps .deterministic).extractParams = Measure.dirac (F S)
    rw [hst, map_dirac_any]
    congr 1
    have htraj := evalDiscrete_empRidgeGD_eq_trajectory steps Φ η wd S p₀ t
    change fullBatchGDPackIter steps η
      (fun d' p => matToPack (empRidgeGrad Φ wd d' (packToMat p))) S p₀ t = F S
    dsimp only [F]
    rw [← htraj]
    exact (matToPack_packToMat _).symm
  have hfiber_eq : (fun S : Fin n → X × (Fin k → ℝ) =>
      (s.algorithm.paramLaw S t).map (Prod.mk S)) =
      fun S => Measure.dirac (S, F S) := by
    funext S
    rw [hparamLaw S, map_dirac_any]
  have hmeas_fiber : AEMeasurable
      (fun S : Fin n → X × (Fin k → ℝ) => (s.algorithm.paramLaw S t).map (Prod.mk S))
      s.sampling := by
    rw [hfiber_eq]
    exact (Measure.measurable_dirac.comp (measurable_id.prodMk hF_meas)).aemeasurable
  set E : Set ((Fin n → X × (Fin k → ℝ)) × TensorPack ℝ [[k, d]]) :=
    {p | ENNReal.ofReal (((R_sq + wd) / 2) * ε) < ennOptError s p.1 p.2}
  set E' : Set ((Fin n → X × (Fin k → ℝ)) × TensorPack ℝ [[k, d]]) :=
    {p | p.2 ≠ F p.1}
  have hsub : E ⊆ E' := by
    intro p hp heq
    have hle : ennOptError s p.1 (F p.1) ≤ ENNReal.ofReal (((R_sq + wd) / 2) * ε) := hopt_bound p.1
    rw [← heq] at hle
    exact (not_lt.mpr hle) hp
  have hE'_meas : MeasurableSet E' := by
    have hpre : E' = (fun p : (Fin n → X × (Fin k → ℝ)) × TensorPack ℝ [[k, d]] => (p.2, F p.1)) ⁻¹'
        (Set.diagonal (TensorPack ℝ [[k, d]]))ᶜ := by
      ext p; simp [E', Set.diagonal]
    rw [hpre]
    exact isClosed_diagonal.measurableSet.compl.preimage (measurable_snd.prodMk (hF_meas.comp measurable_fst))
  calc (s.sampling.bind fun d => (s.algorithm.paramLaw d t).map (Prod.mk d)) E
      ≤ (s.sampling.bind fun d => (s.algorithm.paramLaw d t).map (Prod.mk d)) E' :=
        measure_mono hsub
    _ = ∫⁻ S, ((s.algorithm.paramLaw S t).map (Prod.mk S)) E' ∂s.sampling :=
        Measure.bind_apply hE'_meas hmeas_fiber
    _ = ∫⁻ S, (Measure.dirac (S, F S)) E' ∂s.sampling :=
        lintegral_congr fun S => by rw [hparamLaw S, map_dirac_any]
    _ = ∫⁻ _S, (0 : ℝ≥0∞) ∂s.sampling := by
        refine lintegral_congr fun S => ?_
        rw [Measure.dirac_apply' _ hE'_meas]
        exact Set.indicator_of_notMem (by simp [E']) _
    _ = 0 := lintegral_zero

/-- Exact bridge between `empRidgePredSetup` and `Objects.Derived.inSampleDenoisingMSE`:
for any noiseless finite dataset `(S i).2 = T (S i).1` (`n ≥ 1`), twice the empirical squared risk
equals the sum of coordinatewise `inSampleDenoisingMSE`. -/
theorem two_mul_realEmpRisk_empRidgePredSetup_eq_inSampleDenoisingMSE {X : Type*}
    [MeasurableSpace X] {n k d : ℕ} (hn : 1 ≤ n)
    (world : World X (Fin k → ℝ))
    (sampling : Measure (Fin n → X × (Fin k → ℝ)))
    (Φ : X → Fin d → ℝ) (η wd : ℝ) (steps : ℕ) (p₀ : TensorPack ℝ [[k, d]])
    [MeasurableSpace ((OptimizerSpec.fullBatchGD steps .deterministic).StateType [[k, d]])]
    (T : X → Fin k → ℝ) (S : Fin n → X × (Fin k → ℝ))
    (hclean : ∀ i : Fin n, (S i).2 = T (S i).1) (p : TensorPack ℝ [[k, d]]) :
    2 * realEmpRisk (empRidgePredSetup world sampling Φ η wd steps p₀) S p =
      ∑ c : Fin k,
        inSampleDenoisingMSE (fun i => (S i).1) (fun x => T x c)
          (fun x => spectralPred Φ (packToMat p) x c) := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  unfold realEmpRisk StatLean.StatisticalLearning.empRisk pointLossReal pointLoss
    empRidgePredSetup inSampleDenoisingMSE
  simp only [EReal.toReal_coe, hn0, ↓reduceIte, hclean]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hmul : 2 * ((n : ℝ)⁻¹ * ((1 / 2 : ℝ) * ∑ c : Fin k, ∑ i : Fin n,
      (spectralPred Φ (packToMat p) (S i).1 c - T (S i).1 c) ^ 2)) =
      (n : ℝ)⁻¹ * ∑ c : Fin k, ∑ i : Fin n,
        (spectralPred Φ (packToMat p) (S i).1 c - T (S i).1 c) ^ 2 := by ring
  rw [← Finset.mul_sum, hmul, Finset.mul_sum]

/-- Uniform-input deterministic-target `World` on a finite discrete input space `X`. -/
def uniformDetWorld {X : Type*} [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    {k : ℕ} (T : X → Fin k → ℝ) : World X (Fin k → ℝ) where
  population := uniformOn (Set.univ : Set X)
  task := Kernel.deterministic T Measurable.of_discrete

/-- Exact population-risk & excess-risk bridge for `empRidgePredSetup` under `uniformDetWorld T`:
`ennRisk s p = ENNReal.ofReal (popSqRisk Φ T (packToMat p))`, `ennBayesRisk s = 0`, and
`finiteSample_gd_endToEnd_popRisk_decomposition` bounds `ennExcessRisk s`. -/
theorem empRidgePredSetup_ennExcessRisk_decomposition {X : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X]
    {n k d : ℕ} (hn : 1 ≤ n)
    (sampling : Measure (Fin n → X × (Fin k → ℝ)))
    {Φ : X → Fin d → ℝ} {P : (Fin d → ℝ) → (Fin d → ℝ)} {α : ℝ}
    (hG : SpectralProjGram Φ P α)
    {T : X → Fin k → ℝ} {W_star : Fin k → Fin d → ℝ}
    (hWstar_P : ∀ y : Fin k, P (W_star y) = W_star y)
    (hreal : ∀ x y, T x y = spectralPred Φ W_star x y)
    {wd R_sq η : ℝ} (hwd : 0 < wd) (hR : 0 ≤ R_sq)
    (hΦ : ∀ x : X, ∑ j : Fin d, (Φ x j) ^ 2 ≤ R_sq)
    (hη0 : 0 < η) (hη_le : η ≤ 1 / (R_sq + wd))
    (steps : ℕ) (p₀ : TensorPack ℝ [[k, d]])
    [MeasurableSpace ((OptimizerSpec.fullBatchGD steps .deterministic).StateType [[k, d]])]
    (S : Fin n → X × (Fin k → ℝ)) (t : ℕ) :
    ennRisk (empRidgePredSetup (uniformDetWorld T) sampling Φ η wd steps p₀)
        (matToPack (empRidgeGDTrajectory Φ η wd S (packToMat p₀) t)) =
      ENNReal.ofReal (popSqRisk Φ T (empRidgeGDTrajectory Φ η wd S (packToMat p₀) t)) ∧
    ennBayesRisk (empRidgePredSetup (uniformDetWorld T) sampling Φ η wd steps p₀) = 0 ∧
    ennExcessRisk (empRidgePredSetup (uniformDetWorld T) sampling Φ η wd steps p₀)
        (matToPack (empRidgeGDTrajectory Φ η wd S (packToMat p₀) t)) ≤
      ENNReal.ofReal ((3 * α / 2) *
        ((1 - η * wd) ^ t *
          frobNormSq (fun c j => packToMat p₀ c j - empRidgeMinimizer hn Φ hwd S c j) +
         frobNormSq (fun c j =>
          empRidgeMinimizer hn Φ hwd S c j - (α / (α + wd)) * W_star c j) +
         (wd / (α + wd)) ^ 2 * frobNormSq W_star)) := by
  set s := empRidgePredSetup (uniformDetWorld T) sampling Φ η wd steps p₀
  have hcard_pos : (0 : ℝ) < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos (α := X)
  have hcard_ne : (Fintype.card X : ℝ) ≠ 0 := ne_of_gt hcard_pos
  have henn : ∀ p : TensorPack ℝ [[k, d]],
      ennRisk s p = ENNReal.ofReal (popSqRisk Φ T (packToMat p)) := by
    intro p
    have hmeas_pl : Measurable (pointLossENN s p) := by
      have hfn : pointLossENN s p = fun z : X × (Fin k → ℝ) =>
          ENNReal.ofReal ((1 / 2 : ℝ) * ∑ c : Fin k, (spectralPred Φ (packToMat p) z.1 c - z.2 c) ^ 2) := by
        funext z
        unfold pointLossENN pointLoss s empRidgePredSetup
        simp only [EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
      rw [hfn]
      refine ENNReal.measurable_ofReal.comp (measurable_const.mul ?_)
      refine Finset.measurable_sum Finset.univ fun c _ => ?_
      have hpred_m : Measurable (fun z : X × (Fin k → ℝ) => spectralPred Φ (packToMat p) z.1 c) :=
        (Measurable.of_discrete (f := fun x : X => spectralPred Φ (packToMat p) x c)).comp measurable_fst
      have hy_m : Measurable (fun z : X × (Fin k → ℝ) => z.2 c) :=
        (measurable_pi_apply c).comp measurable_snd
      exact (hpred_m.sub hy_m).pow_const 2
    have : IsMarkovKernel s.world.task := by
      unfold s empRidgePredSetup uniformDetWorld
      infer_instance
    unfold ennRisk dataLaw World.dataLaw
    rw [Measure.lintegral_compProd hmeas_pl]
    have hinner : ∀ x : X,
        ∫⁻ y, pointLossENN s p (x, y) ∂(s.world.task x) =
        ENNReal.ofReal ((1 / 2 : ℝ) * ∑ c : Fin k, (spectralPred Φ (packToMat p) x c - T x c) ^ 2) := by
      intro x
      have hx_m : Measurable (fun y : Fin k → ℝ => pointLossENN s p (x, y)) :=
        hmeas_pl.comp measurable_prodMk_left
      change ∫⁻ y, pointLossENN s p (x, y) ∂(Kernel.deterministic T Measurable.of_discrete x) = _
      rw [Kernel.deterministic_apply, lintegral_dirac' (T x) hx_m]
      unfold pointLossENN pointLoss s empRidgePredSetup
      simp only [EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
    simp_rw [hinner]
    change ∫⁻ x, ENNReal.ofReal ((1 / 2 : ℝ) * ∑ c : Fin k, (spectralPred Φ (packToMat p) x c - T x c) ^ 2)
        ∂(uniformOn (Set.univ : Set X)) = ENNReal.ofReal (popSqRisk Φ T (packToMat p))
    rw [lintegral_fintype]
    have hsing : ∀ x : X, (uniformOn (Set.univ : Set X)) {x} =
        ENNReal.ofReal (1 / (Fintype.card X : ℝ)) := by
      intro x
      rw [uniformOn_univ, Measure.count_singleton' MeasurableSet.of_discrete, one_div, one_div,
        ENNReal.ofReal_inv_of_pos hcard_pos, ENNReal.ofReal_natCast]
    have hterm : ∀ x : X,
        ENNReal.ofReal ((1 / 2 : ℝ) * ∑ c : Fin k, (spectralPred Φ (packToMat p) x c - T x c) ^ 2) *
          (uniformOn (Set.univ : Set X)) {x} =
        ENNReal.ofReal (((1 / 2 : ℝ) * ∑ c : Fin k, (spectralPred Φ (packToMat p) x c - T x c) ^ 2) *
          (1 / (Fintype.card X : ℝ))) := by
      intro x
      rw [hsing x, ← ENNReal.ofReal_mul
        (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ =>
      mul_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by positivity))]
    congr 1
    unfold popSqRisk
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    field_simp [hcard_ne]
  have hbayes : ennBayesRisk s = 0 := by
    apply le_antisymm _ bot_le
    calc ennBayesRisk s
        ≤ ennRisk s (matToPack W_star) := ennBayesRisk_le_ennRisk s (matToPack W_star) Measurable.of_discrete
      _ = ENNReal.ofReal (popSqRisk Φ T W_star) := by rw [henn, packToMat_matToPack]
      _ = ENNReal.ofReal 0 := by
          congr 1
          unfold popSqRisk
          have h0 : ∀ x : X, ∀ c : Fin k, (spectralPred Φ W_star x c - T x c) ^ 2 = 0 := by
            intro x c; rw [hreal x c]; ring
          simp [h0]
      _ = 0 := ENNReal.ofReal_zero
  have hW_risk : ennRisk s (matToPack (empRidgeGDTrajectory Φ η wd S (packToMat p₀) t)) =
      ENNReal.ofReal (popSqRisk Φ T (empRidgeGDTrajectory Φ η wd S (packToMat p₀) t)) := by
    rw [henn, packToMat_matToPack]
  refine ⟨hW_risk, hbayes, ?_⟩
  unfold ennExcessRisk
  rw [hbayes, tsub_zero, hW_risk]
  have hdec := finiteSample_gd_endToEnd_popRisk_decomposition hn hG hWstar_P hreal hwd hR hΦ hη0 hη_le
    S (packToMat p₀) (empRidgeMinimizer hn Φ hwd S) (empRidgeMinimizer_grad_zero hn Φ hwd S)
  have hle := hdec.2.1 t
  rw [hdec.1, sub_zero] at hle
  exact ENNReal.ofReal_le_ofReal hle


/-! ### 7.6 Engine 5 Grounded: Formal `Problems.Separation` for AdamW vs. Adam, LR Phase Boundary & WD Null-Space Decay -/

/-- Parameter bundle for a spurious-coordinate AdamW run on arbitrary `TensorPack ℝ ps`. -/
structure AdamWSpuriousCase (D : Type*) (ps : List Shape) where
  steps : ℕ
  wd : ℝ
  cfg : UpdateConfig .adamW ps
  grad : D → TensorPack ℝ ps → TensorPack ℝ ps
  dat : D
  p₀ : TensorPack ℝ ps
  coord : PackCoord ps

/-- Parameter bundle for a spurious-coordinate Adam (`wd = 0`) run on arbitrary `TensorPack ℝ ps`. -/
structure AdamSpuriousCase (D : Type*) (ps : List Shape) where
  steps : ℕ
  cfg : UpdateConfig .adam ps
  grad : D → TensorPack ℝ ps → TensorPack ℝ ps
  dat : D
  p₀ : TensorPack ℝ ps
  coord : PackCoord ps

/-- Admissible region of `AdamWSpuriousCase` instances where decoupled weight decay is strictly
contractive (`0 < lr * wd < 1`) and coordinate `coord` has identically zero gradient. -/
def adamWSpuriousRegion (D : Type*) (ps : List Shape) : Set (AdamWSpuriousCase D ps) :=
  {c | c.cfg.lrPack = none ∧ c.cfg.trainableMask = PackMask.allTrue ps ∧
    0 < c.cfg.lr * c.wd ∧ c.cfg.lr * c.wd < 1 ∧
    ∀ p, packCoordGet (c.grad c.dat p) c.coord = 0}

/-- Admissible region of `AdamSpuriousCase` instances with nonzero initial spurious coordinate
and identically zero gradient along `coord`. -/
def adamSpuriousRegion (D : Type*) (ps : List Shape) : Set (AdamSpuriousCase D ps) :=
  {c | c.cfg.trainableMask = PackMask.allTrue ps ∧
    packCoordGet c.p₀ c.coord ≠ 0 ∧
    ∀ p, packCoordGet (c.grad c.dat p) c.coord = 0}

/-- **Stage 2 Formal `Problems.Separation` between `UpdateAtom.adamW` and `UpdateAtom.adam`:**
on ANY nonempty `TensorPack ℝ ps` architecture (`Nonempty (PackCoord ps)`), `fullBatchAdamWSpec`
exponentially drives every zero-gradient spurious coordinate below any tolerance `δ > 0`, whereas
`fullBatchAdamSpec` (`wd = 0`) cannot shrink a nonzero spurious coordinate at ANY finite step `t`. -/
theorem optimizerSpec_adamW_vs_adam_separation {D : Type*} [Nonempty D] {ps : List Shape}
    (hcoord : Nonempty (PackCoord ps)) :
    Separation
      (adamWSpuriousRegion D ps)
      (adamSpuriousRegion D ps)
      (fun c => ∀ (δ : ℝ) (t : ℕ), 0 < δ →
        Real.log (|packCoordGet c.p₀ c.coord| / δ) / (c.cfg.lr * c.wd) ≤ (t : ℝ) →
        |packCoordGet (fullBatchAdamWPackIter c.steps c.wd c.cfg c.grad c.dat c.p₀ t) c.coord| ≤ δ)
      (fun R => NoGo R fun c =>
        ∃ t : ℕ,
          |packCoordGet (fullBatchAdamPackIter c.steps c.cfg c.grad c.dat c.p₀ t) c.coord| <
            |packCoordGet c.p₀ c.coord|) := by
  refine ⟨?_, ?_⟩
  · intro c hc
    rcases hc with ⟨hlr, hmask, hr0, hr1, hzg⟩
    exact (evalDiscrete_adamW_spurious_coord_decay c.steps c.wd c.cfg hlr hmask hr0 hr1
      c.grad c.dat c.p₀ c.coord hzg).2
  · obtain ⟨d₀⟩ := ‹Nonempty D›
    obtain ⟨c₀⟩ := hcoord
    let w : AdamSpuriousCase D ps := {
      steps := 1
      cfg := { lr := 1 / 2, lrPack := none, trainableMask := PackMask.allTrue ps }
      grad := fun _ _ => 0
      dat := d₀
      p₀ := packOfCoord (fun _ => (1 : ℝ))
      coord := c₀
    }
    refine NoGo.of_counterexample (s := w) ?_ ?_
    · refine ⟨rfl, ?_, fun _ => ?_⟩
      · rw [packCoordGet_packOfCoord]; norm_num
      · exact packCoordGet_zero c₀
    · rintro ⟨t, hlt⟩
      have hpers := evalDiscrete_adam_spurious_coord_persistence w.steps w.cfg rfl w.grad w.dat
        w.p₀ w.coord (fun _ => packCoordGet_zero c₀) t
      rw [hpers] at hlt
      exact lt_irrefl _ hlt

/-- Parameter bundle for learning-rate phase-diagram analysis of `OptimizerSpec.fullBatchGD`. -/
structure LRPhaseConfig (X : Type*) [Fintype X] (k d : ℕ) where
  steps : ℕ
  Φ : X → Fin d → ℝ
  P : (Fin d → ℝ) → (Fin d → ℝ)
  α : ℝ
  T : X → Fin k → ℝ
  W_star : Fin k → Fin d → ℝ
  η : ℝ
  wd : ℝ
  p₀ : TensorPack ℝ [[k, d]]
  y₀ : Fin k
  j₀ : Fin d

/-- Shared spectral-projection realizability predicates on `LRPhaseConfig`. -/
def lrPhaseBaseRegion (X : Type*) [Fintype X] (k d : ℕ) : Set (LRPhaseConfig X k d) :=
  {c | SpectralProjGram c.Φ c.P c.α ∧ (∀ y, c.P (c.W_star y) = c.W_star y) ∧
    (∀ x y, c.T x y = spectralPred c.Φ c.W_star x y) ∧ 0 ≤ c.wd}

/-- Stable learning-rate region `0 < η < 2 / (α + wd)`. -/
def lrStableRegion (X : Type*) [Fintype X] (k d : ℕ) : Set (LRPhaseConfig X k d) :=
  {c | c ∈ lrPhaseBaseRegion X k d ∧ 0 < c.η ∧ c.η < 2 / (c.α + c.wd)}

/-- Unstable learning-rate region `η > 2 / (α + wd)` with nonzero initial projected error. -/
def lrUnstableRegion (X : Type*) [Fintype X] (k d : ℕ) : Set (LRPhaseConfig X k d) :=
  {c | c ∈ lrPhaseBaseRegion X k d ∧ 2 / (c.α + c.wd) < c.η ∧
    c.P (packToMat c.p₀ c.y₀) c.j₀ ≠ (c.α / (c.α + c.wd)) * c.W_star c.y₀ c.j₀}

/-- Single-coordinate orthonormal projection Gram witness on any finite nonempty `X` and `0 < d`. -/
private theorem singleCoord_spectralProjGram {X : Type*} [Fintype X] [Nonempty X] {d : ℕ}
    (hd : 0 < d) :
    SpectralProjGram
      (fun (_ : X) (j : Fin d) => if j = ⟨0, hd⟩ then (1 : ℝ) else 0)
      (fun (w : Fin d → ℝ) (j : Fin d) => if j = ⟨0, hd⟩ then w j else 0)
      1 where
  alpha_pos := one_pos
  proj_idem := by
    intro u; funext j; by_cases hj : j = ⟨0, hd⟩ <;> simp [hj]
  proj_linear := by
    intro a b u v; funext j; by_cases hj : j = ⟨0, hd⟩ <;> simp [hj]
  gram_eq := by
    intro w j
    have hcard_pos : (0 : ℝ) < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos (α := X)
    have hcard_ne : (Fintype.card X : ℝ) ≠ 0 := ne_of_gt hcard_pos
    have hpred : (∑ l : Fin d, w l * (if l = ⟨0, hd⟩ then (1 : ℝ) else 0)) = w ⟨0, hd⟩ := by
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp_rw [hpred]
    by_cases hj : j = ⟨0, hd⟩
    · subst hj
      simp only [↓reduceIte, mul_one, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hcard_ne]
    · simp [hj]
  pred_proj := by
    intro v x
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = ⟨0, hd⟩ <;> simp [hj]

/-- **Stage 2 Formal `Problems.Separation` across the Learning-Rate Stability Boundary `η = 2/(α+wd)`:**
for ANY finite nonempty `X` and dimensions `k, d ≥ 1`, `OptimizerSpec.fullBatchGD` converges to
`(α/(α+wd)) * W_star` everywhere on `lrStableRegion`, whereas convergence is impossible (`NoGo`) on
`lrUnstableRegion` (where projected error diverges to `+∞`). -/
theorem optimizerSpec_lr_phase_separation {X : Type*} [Fintype X] [Nonempty X] {k d : ℕ}
    (hk : 0 < k) (hd : 0 < d) :
    Separation
      (lrStableRegion X k d)
      (lrUnstableRegion X k d)
      (fun c =>
        Filter.Tendsto
          (fun t : ℕ =>
            |c.P (packToMat (fullBatchGDPackIter c.steps c.η
                (spectralGradPack c.Φ c.T c.wd) () c.p₀ t) c.y₀) c.j₀ -
              (c.α / (c.α + c.wd)) * c.W_star c.y₀ c.j₀|)
          Filter.atTop (nhds 0))
      (fun R => NoGo R fun c =>
        Filter.Tendsto
          (fun t : ℕ =>
            |c.P (packToMat (fullBatchGDPackIter c.steps c.η
                (spectralGradPack c.Φ c.T c.wd) () c.p₀ t) c.y₀) c.j₀ -
              (c.α / (c.α + c.wd)) * c.W_star c.y₀ c.j₀|)
          Filter.atTop (nhds 0)) := by
  refine ⟨?_, ?_⟩
  · intro c hc
    rcases hc with ⟨⟨hG, hWP, hreal, hwd⟩, hη0, hη_lt⟩
    have hfun : (fun t : ℕ =>
        |c.P (packToMat (fullBatchGDPackIter c.steps c.η
            (spectralGradPack c.Φ c.T c.wd) () c.p₀ t) c.y₀) c.j₀ -
          (c.α / (c.α + c.wd)) * c.W_star c.y₀ c.j₀|) =
        fun t : ℕ =>
          |c.P (spectralGDTrajectory c.Φ c.T c.η c.wd (packToMat c.p₀) t c.y₀) c.j₀ -
            (c.α / (c.α + c.wd)) * c.W_star c.y₀ c.j₀| := by
      funext t
      rw [evalDiscrete_spectralGD_eq_trajectory]
    rw [hfun]
    exact spectral_gd_converges_of_lr_stable hG hWP hreal hwd hη0 hη_lt (packToMat c.p₀) c.y₀ c.j₀
  · let w : LRPhaseConfig X k d := {
      steps := 1
      Φ := fun _ j => if j = ⟨0, hd⟩ then 1 else 0
      P := fun u j => if j = ⟨0, hd⟩ then u j else 0
      α := 1
      T := fun _ _ => 0
      W_star := fun _ _ => 0
      η := 3
      wd := 0
      p₀ := matToPack (fun _ _ => 1)
      y₀ := ⟨0, hk⟩
      j₀ := ⟨0, hd⟩
    }
    have hG : SpectralProjGram w.Φ w.P w.α := singleCoord_spectralProjGram hd
    have hw_mem : w ∈ lrUnstableRegion X k d := by
      refine ⟨⟨hG, ?_, ?_, le_refl 0⟩, ?_, ?_⟩
      · intro y; funext j; simp [w]
      · intro x y; simp [w, spectralPred]
      · change 2 / ((1 : ℝ) + 0) < 3; norm_num
      · simp [w, packToMat_matToPack]
    refine NoGo.of_counterexample hw_mem ?_
    intro htend
    have hfun : (fun t : ℕ =>
        |w.P (packToMat (fullBatchGDPackIter w.steps w.η
            (spectralGradPack w.Φ w.T w.wd) () w.p₀ t) w.y₀) w.j₀ -
          (w.α / (w.α + w.wd)) * w.W_star w.y₀ w.j₀|) =
        fun t : ℕ =>
          |w.P (spectralGDTrajectory w.Φ w.T w.η w.wd (packToMat w.p₀) t w.y₀) w.j₀ -
            (w.α / (w.α + w.wd)) * w.W_star w.y₀ w.j₀| := by
      funext t
      rw [evalDiscrete_spectralGD_eq_trajectory]
    rw [hfun] at htend
    have hdiv := spectral_gd_diverges_of_lr_unstable hG hw_mem.1.2.1 hw_mem.1.2.2.1 hw_mem.1.2.2.2
      hw_mem.2.1 (packToMat w.p₀) w.y₀ w.j₀ hw_mem.2.2
    have hge1 : ∀ᶠ t : ℕ in Filter.atTop,
        (1 : ℝ) ≤ |w.P (spectralGDTrajectory w.Φ w.T w.η w.wd (packToMat w.p₀) t w.y₀) w.j₀ -
          (w.α / (w.α + w.wd)) * w.W_star w.y₀ w.j₀| :=
      Filter.tendsto_atTop.mp hdiv 1
    have hlt1 : ∀ᶠ t : ℕ in Filter.atTop,
        |w.P (spectralGDTrajectory w.Φ w.T w.η w.wd (packToMat w.p₀) t w.y₀) w.j₀ -
          (w.α / (w.α + w.wd)) * w.W_star w.y₀ w.j₀| < 1 :=
      htend.eventually (gt_mem_nhds one_pos)
    obtain ⟨t, h1, h2⟩ := (hge1.and hlt1).exists
    linarith

/-- Parameter bundle for weight-decay null-space phase-diagram analysis of `OptimizerSpec.fullBatchGD`. -/
structure WDPhaseConfig (X : Type*) [Fintype X] (k d : ℕ) where
  steps : ℕ
  Φ : X → Fin d → ℝ
  P : (Fin d → ℝ) → (Fin d → ℝ)
  α : ℝ
  T : X → Fin k → ℝ
  W_star : Fin k → Fin d → ℝ
  η : ℝ
  wd : ℝ
  p₀ : TensorPack ℝ [[k, d]]
  y₀ : Fin k
  j₀ : Fin d

/-- Shared spectral-projection realizability predicates on `WDPhaseConfig`. -/
def wdPhaseBaseRegion (X : Type*) [Fintype X] (k d : ℕ) : Set (WDPhaseConfig X k d) :=
  {c | SpectralProjGram c.Φ c.P c.α ∧ (∀ y, c.P (c.W_star y) = c.W_star y) ∧
    (∀ x y, c.T x y = spectralPred c.Φ c.W_star x y)}

/-- Positive-weight-decay contractive region (`0 < wd < α`, `0 < η`, `η * (α + wd) < 1`). -/
def wdPosDecayRegion (X : Type*) [Fintype X] (k d : ℕ) : Set (WDPhaseConfig X k d) :=
  {c | c ∈ wdPhaseBaseRegion X k d ∧ 0 < c.wd ∧ c.wd < c.α ∧ 0 < c.η ∧ c.η * (c.α + c.wd) < 1}

/-- Zero-weight-decay region (`wd = 0`) with nonzero initial null-space component. -/
def wdZeroPersistRegion (X : Type*) [Fintype X] (k d : ℕ) : Set (WDPhaseConfig X k d) :=
  {c | c ∈ wdPhaseBaseRegion X k d ∧ c.wd = 0 ∧
    packToMat c.p₀ c.y₀ c.j₀ - c.P (packToMat c.p₀ c.y₀) c.j₀ ≠ 0}

/-- **Stage 2 Formal `Problems.Separation` for Weight-Decay Null-Space Decay (`wd > 0` vs. `wd = 0`):**
for ANY finite nonempty `X` and `k ≥ 1, d ≥ 2`, `OptimizerSpec.fullBatchGD` drives every null-space
component to `0` across `wdPosDecayRegion`, whereas null-space convergence is impossible (`NoGo`) on
`wdZeroPersistRegion`. -/
theorem optimizerSpec_wd_nullspace_separation {X : Type*} [Fintype X] [Nonempty X] {k d : ℕ}
    (hk : 0 < k) (hd : 2 ≤ d) :
    Separation
      (wdPosDecayRegion X k d)
      (wdZeroPersistRegion X k d)
      (fun c =>
        Filter.Tendsto
          (fun t : ℕ =>
            |packToMat (fullBatchGDPackIter c.steps c.η (spectralGradPack c.Φ c.T c.wd) () c.p₀ t)
                c.y₀ c.j₀ -
              c.P (packToMat (fullBatchGDPackIter c.steps c.η
                (spectralGradPack c.Φ c.T c.wd) () c.p₀ t) c.y₀) c.j₀|)
          Filter.atTop (nhds 0))
      (fun R => NoGo R fun c =>
        Filter.Tendsto
          (fun t : ℕ =>
            |packToMat (fullBatchGDPackIter c.steps c.η (spectralGradPack c.Φ c.T c.wd) () c.p₀ t)
                c.y₀ c.j₀ -
              c.P (packToMat (fullBatchGDPackIter c.steps c.η
                (spectralGradPack c.Φ c.T c.wd) () c.p₀ t) c.y₀) c.j₀|)
          Filter.atTop (nhds 0)) := by
  refine ⟨?_, ?_⟩
  · intro c hc
    rcases hc with ⟨⟨hG, hWP, hreal⟩, hwd0, _, hη0, hη_lt⟩
    have hfun : (fun t : ℕ =>
        |packToMat (fullBatchGDPackIter c.steps c.η (spectralGradPack c.Φ c.T c.wd) () c.p₀ t)
            c.y₀ c.j₀ -
          c.P (packToMat (fullBatchGDPackIter c.steps c.η
            (spectralGradPack c.Φ c.T c.wd) () c.p₀ t) c.y₀) c.j₀|) =
        fun t : ℕ =>
          |spectralGDTrajectory c.Φ c.T c.η c.wd (packToMat c.p₀) t c.y₀ c.j₀ -
            c.P (spectralGDTrajectory c.Φ c.T c.η c.wd (packToMat c.p₀) t c.y₀) c.j₀| := by
      funext t
      rw [evalDiscrete_spectralGD_eq_trajectory]
    rw [hfun]
    exact spectral_gd_nullspace_decays_of_wd_pos hG hWP hreal hwd0 hη0 hη_lt (packToMat c.p₀) c.y₀ c.j₀
  · have hd0 : 0 < d := by omega
    have hd1 : 1 < d := by omega
    let w : WDPhaseConfig X k d := {
      steps := 1
      Φ := fun _ j => if j = ⟨0, hd0⟩ then 1 else 0
      P := fun u j => if j = ⟨0, hd0⟩ then u j else 0
      α := 1
      T := fun _ _ => 0
      W_star := fun _ _ => 0
      η := 1 / 2
      wd := 0
      p₀ := matToPack (fun _ j => if j = ⟨1, hd1⟩ then 1 else 0)
      y₀ := ⟨0, hk⟩
      j₀ := ⟨1, hd1⟩
    }
    have hG : SpectralProjGram w.Φ w.P w.α := singleCoord_spectralProjGram hd0
    have hw_mem : w ∈ wdZeroPersistRegion X k d := by
      refine ⟨⟨hG, ?_, ?_⟩, rfl, ?_⟩
      · intro y; funext j; simp [w]
      · intro x y; simp [w, spectralPred]
      · simp [w, packToMat_matToPack]
    refine NoGo.of_counterexample hw_mem ?_
    intro htend
    have hconst : (fun t : ℕ =>
        |packToMat (fullBatchGDPackIter w.steps w.η (spectralGradPack w.Φ w.T w.wd) () w.p₀ t)
            w.y₀ w.j₀ -
          w.P (packToMat (fullBatchGDPackIter w.steps w.η
            (spectralGradPack w.Φ w.T w.wd) () w.p₀ t) w.y₀) w.j₀|) =
        fun _ : ℕ => (1 : ℝ) := by
      funext t
      rw [evalDiscrete_spectralGD_eq_trajectory]
      have hpers := (wd_three_regime_phase_diagram hG hw_mem.1.2.1 hw_mem.1.2.2).1 w.η
        (packToMat w.p₀) t w.y₀ w.j₀
      change |spectralGDTrajectory w.Φ w.T w.η 0 (packToMat w.p₀) t w.y₀ w.j₀ -
        w.P (spectralGDTrajectory w.Φ w.T w.η 0 (packToMat w.p₀) t w.y₀) w.j₀| = 1
      rw [hpers]
      simp [w, packToMat_matToPack]
    rw [hconst, tendsto_const_nhds_iff] at htend
    norm_num at htend

/-! ### 7.7 Engine 6 Grounded: Coupled Matrix Factorization via `OptimizerSpec.evalContinuous` /
`FlowAlgorithm` & `OptimizerSpec.fullBatchGD.evalDiscrete` -/

/-- Exact coupled matrix-factorization gradient field packed onto `TensorPack ℝ [[d₁, r], [r, d₂]]`. -/
def matrixFactorGradPack {d₁ r d₂ : ℕ} (M_star : Matrix (Fin d₁) (Fin d₂) ℝ)
    (p : TensorPack ℝ [[d₁, r], [r, d₂]]) : TensorPack ℝ [[d₁, r], [r, d₂]] :=
  let AB := packToMatPair p
  matPairToPack
    ((AB.1 * AB.2 - M_star) * AB.2ᵀ)
    (AB.1ᵀ * (AB.1 * AB.2 - M_star))

/-- Parameter iterate of `OptimizerSpec.fullBatchGD` on coupled 2-layer matrix factorization. -/
def matrixFactorGDPackIter {D : Type*} {d₁ r d₂ : ℕ} (steps : ℕ) (η : ℝ)
    (M_star : Matrix (Fin d₁) (Fin d₂) ℝ) (dat : D)
    (A₀ : Matrix (Fin d₁) (Fin r) ℝ) (B₀ : Matrix (Fin r) (Fin d₂) ℝ) (t : ℕ) :
    TensorPack ℝ [[d₁, r], [r, d₂]] :=
  fullBatchGDPackIter steps η (fun (_ : D) p => matrixFactorGradPack M_star p) dat
    (matPairToPack A₀ B₀) t

/-- Stage 2 `FlowAlgorithm` realizing coupled 2-layer matrix-factorization gradient flow via
`OptimizerSpec.gradientFlow.evalContinuous`. -/
def matrixFactorFlowAlg {D : Type*} {d₁ r d₂ : ℕ} (init : InitSpec := .smallInit 1)
    (initParamLaw : Measure (TensorPack ℝ [[d₁, r], [r, d₂]]))
    (flow : D → ℝ≥0 → TensorPack ℝ [[d₁, r], [r, d₂]] → TensorPack ℝ [[d₁, r], [r, d₂]])
    (hflow0 : ∀ d p, flow d 0 p = p) :
    FlowAlgorithm D (TensorPack ℝ [[d₁, r], [r, d₂]]) (TensorPack ℝ [[d₁, r], [r, d₂]]) :=
  (OptimizerSpec.gradientFlow init).evalContinuous rfl initParamLaw flow hflow0

/-- **Stage 2 Continuous-Time Grounding of Engine 6 (`coupledMatrixFactor_evalContinuous_layerBalanced`):**
any continuous gradient-flow solution `(A_flow, B_flow)` of the coupled matrix-factorization ODE
lifted into `matrixFactorFlowAlg` (`OptimizerSpec.gradientFlow.evalContinuous`) satisfies:
1. `Assumptions.Learner.Optimizer.OptimizerIsContinuous` and `Optimizer.IsContinuousTime`,
2. Global Noether conservation of `A(t)ᵀ A(t) - B(t) B(t)ᵀ` along the `FlowAlgorithm` trajectory
   for all `t : ℝ≥0`, AND
3. Exact preservation of `Assumptions.Learner.Optimizer.LayerBalanced` for all `t : ℝ≥0`. -/
theorem coupledMatrixFactor_evalContinuous_layerBalanced {D : Type*} {d₁ r d₂ : ℕ}
    (init : InitSpec) (M_star : Matrix (Fin d₁) (Fin d₂) ℝ)
    (initParamLaw : Measure (TensorPack ℝ [[d₁, r], [r, d₂]]))
    (flow : D → ℝ≥0 → TensorPack ℝ [[d₁, r], [r, d₂]] → TensorPack ℝ [[d₁, r], [r, d₂]])
    (hflow0 : ∀ d p, flow d 0 p = p)
    (dat : D) (p₀ : TensorPack ℝ [[d₁, r], [r, d₂]])
    (A_flow : ℝ → Matrix (Fin d₁) (Fin r) ℝ)
    (B_flow : ℝ → Matrix (Fin r) (Fin d₂) ℝ)
    (hflow_eq : ∀ t : ℝ≥0,
      packToMatPair ((matrixFactorFlowAlg init initParamLaw flow hflow0).traj dat t p₀) =
        (A_flow (t : ℝ), B_flow (t : ℝ)))
    (hA : ∀ t : ℝ, ∀ i : Fin d₁, ∀ j : Fin r,
      HasDerivAt (fun s => A_flow s i j) (-((A_flow t * B_flow t - M_star) * (B_flow t)ᵀ) i j) t)
    (hB : ∀ t : ℝ, ∀ j : Fin r, ∀ k : Fin d₂,
      HasDerivAt (fun s => B_flow s j k) (-((A_flow t)ᵀ * (A_flow t * B_flow t - M_star)) j k) t) :
    Optimizer.OptimizerIsContinuous (OptimizerSpec.gradientFlow init) rfl
      (matrixFactorFlowAlg init initParamLaw flow hflow0).toAlgorithm ∧
    Optimizer.IsContinuousTime (matrixFactorFlowAlg init initParamLaw flow hflow0).toAlgorithm ∧
    (∀ t : ℝ≥0,
      (packToMatPair ((matrixFactorFlowAlg init initParamLaw flow hflow0).traj dat t p₀)).1ᵀ *
        (packToMatPair ((matrixFactorFlowAlg init initParamLaw flow hflow0).traj dat t p₀)).1 -
      (packToMatPair ((matrixFactorFlowAlg init initParamLaw flow hflow0).traj dat t p₀)).2 *
        (packToMatPair ((matrixFactorFlowAlg init initParamLaw flow hflow0).traj dat t p₀)).2ᵀ =
      (packToMatPair p₀).1ᵀ * (packToMatPair p₀).1 -
      (packToMatPair p₀).2 * (packToMatPair p₀).2ᵀ) ∧
    (Optimizer.LayerBalanced (packToMatPair p₀).2 (packToMatPair p₀).1 →
      ∀ t : ℝ≥0,
        Optimizer.LayerBalanced
          (packToMatPair ((matrixFactorFlowAlg init initParamLaw flow hflow0).traj dat t p₀)).2
          (packToMatPair ((matrixFactorFlowAlg init initParamLaw flow hflow0).traj dat t p₀)).1) := by
  have hcont : Optimizer.OptimizerIsContinuous (OptimizerSpec.gradientFlow init) rfl
      (matrixFactorFlowAlg init initParamLaw flow hflow0).toAlgorithm :=
    ⟨initParamLaw, flow, hflow0, rfl⟩
  have h0 : packToMatPair p₀ = (A_flow 0, B_flow 0) := by
    have h := hflow_eq 0
    have hz : (matrixFactorFlowAlg init initParamLaw flow hflow0).traj dat 0 p₀ = p₀ := hflow0 dat p₀
    rw [hz] at h
    exact h
  have hcons : ∀ t : ℝ≥0,
      (packToMatPair ((matrixFactorFlowAlg init initParamLaw flow hflow0).traj dat t p₀)).1ᵀ *
        (packToMatPair ((matrixFactorFlowAlg init initParamLaw flow hflow0).traj dat t p₀)).1 -
      (packToMatPair ((matrixFactorFlowAlg init initParamLaw flow hflow0).traj dat t p₀)).2 *
        (packToMatPair ((matrixFactorFlowAlg init initParamLaw flow hflow0).traj dat t p₀)).2ᵀ =
      (packToMatPair p₀).1ᵀ * (packToMatPair p₀).1 -
      (packToMatPair p₀).2 * (packToMatPair p₀).2ᵀ := by
    intro t
    rw [hflow_eq t, h0]
    exact matrixFactor_balance_conserved M_star A_flow B_flow hA hB (t : ℝ)
  refine ⟨hcont, (Optimizer.OptimizerIsContinuous.isContinuousTime hcont).1, hcons, ?_⟩
  intro hbal0 t
  rw [hflow_eq t]
  have hbal0' : Optimizer.LayerBalanced (B_flow 0) (A_flow 0) := by
    simpa [h0] using hbal0
  exact matrixFactor_layerBalanced_conserved M_star A_flow B_flow hA hB hbal0' (t : ℝ)

/-- Exact multi-step equivalence between `OptimizerSpec.fullBatchGD.evalDiscrete` on
`TensorPack ℝ [[d₁, r], [r, d₂]]` and `matrixFactorGDTrajectory`. -/
theorem evalDiscrete_matrixFactor_eq_trajectory {D : Type*} {d₁ r d₂ : ℕ}
    (steps : ℕ) (η : ℝ) (M_star : Matrix (Fin d₁) (Fin d₂) ℝ) (dat : D)
    (A₀ : Matrix (Fin d₁) (Fin r) ℝ) (B₀ : Matrix (Fin r) (Fin d₂) ℝ) (t : ℕ) :
    packToMatPair (matrixFactorGDPackIter steps η M_star dat A₀ B₀ t) =
      matrixFactorGDTrajectory η M_star (A₀, B₀) t := by
  unfold matrixFactorGDPackIter
  rw [evalDiscrete_fullBatchGD_detIterate_eq steps η
    (fun (_ : D) p => matrixFactorGradPack M_star p) dat (matPairToPack A₀ B₀) t]
  induction t with
  | zero =>
    simp [DiscreteAlgorithm.detIterate, matrixFactorGDTrajectory]
  | succ m ih =>
    simp only [DiscreteAlgorithm.detIterate, matrixFactorGDTrajectory]
    set q := DiscreteAlgorithm.detIterate
      (fun (_ : ℕ) (_ : D) p => p - η • matrixFactorGradPack M_star p) dat
      (matPairToPack A₀ B₀) m
    apply Prod.ext
    · ext i j
      have hc := packCoordGet_sub q (η • matrixFactorGradPack M_star q) (.inl (i, (j, ())))
      rw [packCoordGet_smul η (matrixFactorGradPack M_star q) (.inl (i, (j, ())))] at hc
      have h1 : packCoordGet (q - η • matrixFactorGradPack M_star q) (.inl (i, (j, ()))) =
          (packToMatPair (q - η • matrixFactorGradPack M_star q)).1 i j := by
        cases h : q - η • matrixFactorGradPack M_star q with
        | cons tA rest =>
          cases rest with
          | cons tB rest' => cases rest'; rfl
      have h2 : packCoordGet q (.inl (i, (j, ()))) = (packToMatPair q).1 i j := by
        cases h : q with
        | cons tA rest =>
          cases rest with
          | cons tB rest' => cases rest'; rfl
      have h3 : packCoordGet (matrixFactorGradPack M_star q) (.inl (i, (j, ()))) =
          (((packToMatPair q).1 * (packToMatPair q).2 - M_star) * (packToMatPair q).2ᵀ) i j :=
        packCoordGet_matPairToPack_fst _ _ i j
      rw [← h1, hc, h2, h3, ih]
      rfl
    · ext j k
      have hc := packCoordGet_sub q (η • matrixFactorGradPack M_star q) (.inr (.inl (j, (k, ()))))
      rw [packCoordGet_smul η (matrixFactorGradPack M_star q) (.inr (.inl (j, (k, ()))))] at hc
      have h1 : packCoordGet (q - η • matrixFactorGradPack M_star q) (.inr (.inl (j, (k, ())))) =
          (packToMatPair (q - η • matrixFactorGradPack M_star q)).2 j k := by
        cases h : q - η • matrixFactorGradPack M_star q with
        | cons tA rest =>
          cases rest with
          | cons tB rest' => cases rest'; rfl
      have h2 : packCoordGet q (.inr (.inl (j, (k, ())))) = (packToMatPair q).2 j k := by
        cases h : q with
        | cons tA rest =>
          cases rest with
          | cons tB rest' => cases rest'; rfl
      have h3 : packCoordGet (matrixFactorGradPack M_star q) (.inr (.inl (j, (k, ())))) =
          ((packToMatPair q).1ᵀ * ((packToMatPair q).1 * (packToMatPair q).2 - M_star)) j k :=
        packCoordGet_matPairToPack_snd _ _ j k
      rw [← h1, hc, h2, h3, ih]
      rfl

/-- **Stage 2 Discrete Grounding of Engine 6 (`optimizerSpec_coupledMatrixFactor_balanced_convergence`):**
running `OptimizerSpec.fullBatchGD` (`matrixFactorGDPackIter`) on `TensorPack ℝ [[d₁, r], [r, d₂]]`
under SVD-aligned balanced initialization preserves `Optimizer.LayerBalanced` at every step `t : ℕ`,
exhibits the exact saddle-escape plateau delay, and converges to `matrixFactorLoss ≤ ε / 2` in
`T₁ + T₂` steps. -/
theorem optimizerSpec_coupledMatrixFactor_balanced_convergence {D : Type*} {d₁ r d₂ : ℕ}
    (hr : 1 ≤ r) (steps : ℕ) (dat : D)
    (U : Matrix (Fin d₁) (Fin r) ℝ) (V : Matrix (Fin d₂) (Fin r) ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (σ_star : Fin r → ℝ) {η ε : ℝ} (st₀ : TwoLayerFactorState (Fin r))
    (hbal : ∀ k : Fin r, st₀.a k = st₀.b k)
    (hσ : ∀ k : Fin r, 0 < σ_star k)
    (hη : 0 < η) (hησ : ∀ k : Fin r, η * σ_star k ≤ 1 / 2)
    (ha0_pos : ∀ k : Fin r, 0 < st₀.a k)
    (ha0_small : ∀ k : Fin r, (st₀.a k) ^ 2 < σ_star k / 2)
    (hε : 0 < ε) :
    (∀ t : ℕ,
      Optimizer.LayerBalanced
        (packToMatPair (matrixFactorGDPackIter steps η (U * Matrix.diagonal σ_star * Vᵀ) dat
          (U * Matrix.diagonal st₀.a) (Matrix.diagonal st₀.b * Vᵀ) t)).2
        (packToMatPair (matrixFactorGDPackIter steps η (U * Matrix.diagonal σ_star * Vᵀ) dat
          (U * Matrix.diagonal st₀.a) (Matrix.diagonal st₀.b * Vᵀ) t)).1) ∧
    (∀ (k : Fin r) (t : ℕ),
      (t : ℝ) < Real.log (Real.sqrt (σ_star k / 2) / st₀.a k) / (η * σ_star k) →
      (σ_star k / 2) ^ 2 ≤
        frobNormSq
          (((packToMatPair (matrixFactorGDPackIter steps η (U * Matrix.diagonal σ_star * Vᵀ) dat
              (U * Matrix.diagonal st₀.a) (Matrix.diagonal st₀.b * Vᵀ) t)).1 *
            (packToMatPair (matrixFactorGDPackIter steps η (U * Matrix.diagonal σ_star * Vᵀ) dat
              (U * Matrix.diagonal st₀.a) (Matrix.diagonal st₀.b * Vᵀ) t)).2 -
            U * Matrix.diagonal σ_star * Vᵀ : Matrix (Fin d₁) (Fin d₂) ℝ) : Fin d₁ → Fin d₂ → ℝ)) ∧
    (∀ t : ℕ,
      (Finset.univ.sup fun k : Fin r =>
        Nat.ceil (Real.log (Real.sqrt (σ_star k / 2) / st₀.a k) /
          Real.log (1 + η * σ_star k / 2)) + 1) +
      (Finset.univ.sup fun k : Fin r =>
        Nat.ceil (Real.log (σ_star k / (2 * Real.sqrt (ε / (r : ℝ)))) / (η * σ_star k))) ≤ t →
      matrixFactorLoss (U * Matrix.diagonal σ_star * Vᵀ)
        (packToMatPair (matrixFactorGDPackIter steps η (U * Matrix.diagonal σ_star * Vᵀ) dat
          (U * Matrix.diagonal st₀.a) (Matrix.diagonal st₀.b * Vᵀ) t)).1
        (packToMatPair (matrixFactorGDPackIter steps η (U * Matrix.diagonal σ_star * Vᵀ) dat
          (U * Matrix.diagonal st₀.a) (Matrix.diagonal st₀.b * Vᵀ) t)).2 ≤ ε / 2) := by
  have hconv := coupled_svd_factor_gd_convergence hr U V hU hV σ_star st₀ hbal hσ hη hησ
    ha0_pos ha0_small hε
  refine ⟨?_, ?_, ?_⟩
  · intro t
    rw [evalDiscrete_matrixFactor_eq_trajectory]
    exact hconv.1 t
  · intro k t ht
    rw [evalDiscrete_matrixFactor_eq_trajectory]
    exact hconv.2.1 k t ht
  · intro t ht
    rw [evalDiscrete_matrixFactor_eq_trajectory]
    exact (hconv.2.2 t ht).2

end Stage2Grounding

/-! ## Section 8: First-Class `Problems.TheoremFamily` Exports & Kernel-Checked `Dominates` Edges -/

section TheoremFamiliesAndDominance

/-! ### 8.1 Engine 1 `TheoremFamily` Exports (Spectral GD Convergence & Zero 0-1 Risk) -/

/-- Configuration space for Engine 1 spectral GD convergence `TheoremFamily`. -/
structure SpectralGDConfig (X : Type*) [Fintype X] (k d : ℕ) where
  steps : ℕ
  Φ : X → Fin d → ℝ
  P : (Fin d → ℝ) → (Fin d → ℝ)
  α : ℝ
  T : X → Fin k → ℝ
  W_star : Fin k → Fin d → ℝ
  η : ℝ
  wd : ℝ
  p₀ : TensorPack ℝ [[k, d]]
  ε : ℝ

/-- **`Problems.TheoremFamily` (Engine 1a — Spectral GD Convergence Time on `OptimizerSpec.fullBatchGD`):**
exponential convergence of both squared parameter distance and excess `spectralLoss`. -/
def spectralGD_convergence_theoremFamily (X : Type*) [Fintype X] (k d : ℕ) :
    TheoremFamily (SpectralGDConfig X k d) where
  region := {c |
    SpectralProjGram c.Φ c.P c.α ∧ (∀ y, c.P (c.W_star y) = c.W_star y) ∧
    (∀ x y, c.T x y = spectralPred c.Φ c.W_star x y) ∧
    0 ≤ c.wd ∧ 0 < c.η * (c.α + c.wd) ∧ c.η * (c.α + c.wd) < 1 ∧ 0 < c.ε ∧
    ∀ y, c.P (packToMat c.p₀ y) = packToMat c.p₀ y}
  conclusion := fun c => ∀ t : ℕ,
    Real.log (frobNormSq (fun y j => packToMat c.p₀ y j - (c.α / (c.α + c.wd)) * c.W_star y j) / c.ε) /
      (2 * c.η * (c.α + c.wd)) ≤ (t : ℝ) →
    frobNormSq (fun y j =>
      packToMat (fullBatchGDPackIter c.steps c.η (spectralGradPack c.Φ c.T c.wd) () c.p₀ t) y j -
        (c.α / (c.α + c.wd)) * c.W_star y j) ≤ c.ε ∧
    spectralLoss c.Φ c.T c.wd
        (packToMat (fullBatchGDPackIter c.steps c.η (spectralGradPack c.Φ c.T c.wd) () c.p₀ t)) -
      spectralLoss c.Φ c.T c.wd (fun y j => (c.α / (c.α + c.wd)) * c.W_star y j) ≤
      ((c.α + c.wd) / 2) * c.ε
  family := .optimization
  signature := {
    observable := .optimization
    operator := .valueBound
    quantifier := .deterministic
    modality := .upper
  }
  proved := by
    intro c hc t ht
    rcases hc with ⟨hG, hWP, hreal, hwd, hr0, hr1, hε, hW₀_P⟩
    rw [evalDiscrete_spectralGD_eq_trajectory]
    exact spectral_gd_convergence_time hG hWP hreal hwd hr0 hr1 hε (packToMat c.p₀) hW₀_P t ht

/-- Configuration space for Engine 1 zero 0-1 population classification risk `TheoremFamily`. -/
structure SpectralGDClassConfig (X U T D : Type*) [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] [Zero T] [MeasurableSpace U] [MeasurableSpace D] (k d : ℕ) where
  hk : 0 < k
  steps : ℕ
  Φ : X → Fin d → ℝ
  P : (Fin d → ℝ) → (Fin d → ℝ)
  α : ℝ
  target : X → Fin k
  W_star : Fin k → Fin d → ℝ
  η : ℝ
  wd : ℝ
  B₀ : ℝ
  p₀ : TensorPack ℝ [[k, d]]
  setup : Setup X (Fin k) (Tensor ℝ [k]) (TensorPack ℝ [[k, d]]) U T D
  dat : D

/-- **`Problems.TheoremFamily` (Engine 1b — Zero 0-1 Population Classification Risk on `Setup` +
`LossAtom.argmaxZeroOne`):** after `T_cls`, `OptimizerSpec.fullBatchGD` attains exact `ennRisk = 0`. -/
def spectralGD_zeroClassError_theoremFamily (X U T D : Type*) [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] [Zero T] [MeasurableSpace U] [MeasurableSpace D] (k d : ℕ) :
    TheoremFamily (SpectralGDClassConfig X U T D k d) where
  region := {c |
    SpectralProjGram c.Φ c.P c.α ∧ (∀ y, c.P (c.W_star y) = c.W_star y) ∧
    (∀ x y, (if y = c.target x then (1 : ℝ) else 0) = spectralPred c.Φ c.W_star x y) ∧
    0 ≤ c.wd ∧ 0 < c.η * (c.α + c.wd) ∧ c.η * (c.α + c.wd) < 1 ∧ 0 ≤ c.B₀ ∧
    (∀ x y, |spectralPred c.Φ (packToMat c.p₀) x y -
      (c.α / (c.α + c.wd)) * (if y = c.target x then (1 : ℝ) else 0)| ≤ c.B₀) ∧
    (∀ x, c.setup.world.task x = Measure.dirac (c.target x)) ∧
    (∀ p x, c.setup.model p x = vecToTensor (spectralPred c.Φ (packToMat p) x)) ∧
    c.setup.loss = (LossAtom.argmaxZeroOne k c.hk).evalEReal}
  conclusion := fun c => ∀ t : ℕ,
    Real.log (2 * c.B₀ * (c.α + c.wd) / c.α) / (c.η * (c.α + c.wd)) < (t : ℝ) →
    ennRisk c.setup
      (fullBatchGDPackIter c.steps c.η
        (spectralGradPack c.Φ (fun x y => if y = c.target x then 1 else 0) c.wd) c.dat c.p₀ t) = 0
  family := .generalization
  signature := {
    observable := .populationRisk
    operator := .valueBound
    quantifier := .deterministic
    modality := .exact
  }
  proved := by
    intro c hc t ht
    rcases hc with ⟨hG, hWP, hreal, hwd, hr0, hr1, hB₀, hinit, htask, hmodel, hloss⟩
    exact (spectralGD_argmaxZeroOne_ennRisk_zero c.hk c.steps hG c.target hWP hreal hwd hr0 hr1
      hB₀ c.p₀ hinit c.setup htask hmodel hloss c.dat t ht).2

/-! ### 8.2 Engine 2 `TheoremFamily` Exports (Momentum-SGD, AdamW Spurious Decay & Sign-AdamW) -/

/-- Configuration space for Engine 2a Momentum-SGD spectral convergence `TheoremFamily`. -/
structure MomentumSpectralConfig (X : Type*) [Fintype X] (k d : ℕ) where
  steps : ℕ
  Φ : X → Fin d → ℝ
  P : (Fin d → ℝ) → (Fin d → ℝ)
  α : ℝ
  T : X → Fin k → ℝ
  W_star : Fin k → Fin d → ℝ
  η : ℝ
  β : ℝ
  wd : ℝ
  p₀ : TensorPack ℝ [[k, d]]
  y₀ : Fin k
  j₀ : Fin d

/-- **`Problems.TheoremFamily` (Engine 2a — Momentum-SGD Multi-Step Convergence on
`fullBatchMomentumSpec`):** exact companion-matrix contraction on projected spectral coordinates. -/
def momentumSGD_convergence_theoremFamily (X : Type*) [Fintype X] (k d : ℕ) :
    TheoremFamily (MomentumSpectralConfig X k d) where
  region := {c |
    SpectralProjGram c.Φ c.P c.α ∧ (∀ y, c.P (c.W_star y) = c.W_star y) ∧
    (∀ x y, c.T x y = spectralPred c.Φ c.W_star x y) ∧
    0 ≤ c.wd ∧ 0 < c.η ∧ 0 ≤ c.β ∧ c.β < 1 ∧ c.η * (c.α + c.wd) < (1 - c.β) ^ 2 / 4 ∧
    ∀ y, c.P (packToMat c.p₀ y) = packToMat c.p₀ y}
  conclusion := fun c =>
    ∃ C : Fin k → Fin d → ℝ, (∀ y j, 0 ≤ C y j) ∧
      ∀ (t : ℕ) (y : Fin k) (j : Fin d),
        |packToMat (fullBatchMomentumPackState c.steps c.Φ c.T c.η c.β c.wd () c.p₀ t).2 y j -
          (c.α / (c.α + c.wd)) * c.W_star y j| ≤
          C y j * (1 - c.η * (c.α + c.wd) / 2) ^ t ∧
        c.η * |packToMat (UpdateAtom.extractMomentumPack .momentumSgd rfl
            (fullBatchMomentumPackState c.steps c.Φ c.T c.η c.β c.wd () c.p₀ t).1) y j| ≤
          C y j * (1 - c.η * (c.α + c.wd) / 2) ^ t
  family := .optimization
  signature := {
    observable := .optimization
    operator := .valueBound
    quantifier := .deterministic
    modality := .upper
  }
  proved := by
    intro c hc
    rcases hc with ⟨hG, hWP, hreal, hwd, hη, hβ0, hβ1, hsmall, hW₀_P⟩
    have hV₀_P : ∀ y : Fin k, c.P ((0 : Fin k → Fin d → ℝ) y) = (0 : Fin k → Fin d → ℝ) y := by
      intro y
      have hlin := hG.proj_linear 0 0 0 0
      change c.P (fun _ => 0) = fun _ => 0
      simpa using hlin
    obtain ⟨C, hC_nn, hC_bd⟩ := spectral_momentum_multiStep_convergence hG hWP hreal hwd hη hβ0
      hβ1 hsmall (packToMat c.p₀) 0 hW₀_P hV₀_P
    refine ⟨C, hC_nn, fun t y j => ?_⟩
    have heq := evalDiscrete_momentumSgd_eq_spectralMomentumTrajectory c.steps c.Φ c.T c.η c.β c.wd
      () c.p₀ t
    rw [heq.1, heq.2]
    exact hC_bd t y j

/-- **`Problems.TheoremFamily` (Engine 2b — AdamW Spurious-Coordinate Decay on Arbitrary
`TensorPack ℝ ps`):** decoupled weight decay drives every zero-gradient coordinate below `δ`. -/
def adamW_spuriousDecay_theoremFamily (D : Type*) (ps : List Shape) :
    TheoremFamily (AdamWSpuriousCase D ps) where
  region := adamWSpuriousRegion D ps
  conclusion := fun c => ∀ (δ : ℝ) (t : ℕ), 0 < δ →
    Real.log (|packCoordGet c.p₀ c.coord| / δ) / (c.cfg.lr * c.wd) ≤ (t : ℝ) →
    |packCoordGet (fullBatchAdamWPackIter c.steps c.wd c.cfg c.grad c.dat c.p₀ t) c.coord| ≤ δ
  family := .optimization
  signature := {
    observable := .implicitBias
    operator := .limitEndpoint
    quantifier := .deterministic
    modality := .upper
  }
  proved := by
    intro c hc
    rcases hc with ⟨hlr, hmask, hr0, hr1, hzg⟩
    exact (evalDiscrete_adamW_spurious_coord_decay c.steps c.wd c.cfg hlr hmask hr0 hr1
      c.grad c.dat c.p₀ c.coord hzg).2

/-- Configuration space for Engine 2c decoupled Sign-AdamW finite-time convergence `TheoremFamily`. -/
structure SignAdamWConfig (D : Type*) (d : ℕ) where
  steps : ℕ
  wd : ℝ
  cfg : UpdateConfig .signGD [[d]]
  w_star : Fin d → ℝ
  grad : D → TensorPack ℝ [[d]] → TensorPack ℝ [[d]]
  dat : D
  p₀ : TensorPack ℝ [[d]]
  δ : ℝ
  i₀ : Fin d

/-- **`Problems.TheoremFamily` (Engine 2c — Decoupled Sign-AdamW Finite-Time Ball-Trapping on
`fullBatchSignAdamWSpec`):** enters and stays trapped inside the `(1 + δ) * η`-ball around `w_star`. -/
def signAdamW_convergence_theoremFamily (D : Type*) (d : ℕ) :
    TheoremFamily (SignAdamWConfig D d) where
  region := {c |
    c.cfg.lrPack = none ∧ c.cfg.trainableMask = PackMask.allTrue [[d]] ∧
    (∀ p i, realSign (packToVec (c.grad c.dat p) i) = realSign (packToVec p i - c.w_star i)) ∧
    0 < c.cfg.lr ∧ 0 ≤ c.wd ∧ c.cfg.lr * c.wd < 1 ∧ 0 < c.δ ∧ c.δ < 1 ∧
    c.wd * |c.w_star c.i₀| ≤ c.δ}
  conclusion := fun c => ∀ t : ℕ,
    Nat.ceil (|packToVec c.p₀ c.i₀ - c.w_star c.i₀| / ((1 - c.δ) * c.cfg.lr)) ≤ t →
    |packToVec (fullBatchSignAdamWPackIter c.steps c.wd c.cfg c.grad c.dat c.p₀ t) c.i₀ -
      c.w_star c.i₀| ≤ (1 + c.δ) * c.cfg.lr
  family := .optimization
  signature := {
    observable := .optimization
    operator := .valueBound
    quantifier := .deterministic
    modality := .upper
  }
  proved := by
    intro c hc t ht
    rcases hc with ⟨hlr, hmask, hsign, hη, hwd, hηwd, hδ0, hδ1, hdrift⟩
    rw [evalDiscrete_signAdamW_eq_trajectory c.steps c.wd c.cfg hlr hmask c.w_star c.grad c.dat
      hsign c.p₀ t]
    exact (adamW_sign_finite_time_convergence hη hwd hηwd (le_of_lt hδ0) hδ1 c.w_star
      (packToVec c.p₀) c.i₀ hdrift).2 t
      (le_trans (Nat.le_ceil _) (Nat.cast_le.mpr ht))

/-! ### 8.3 Engine 3 `TheoremFamily` Export (Nonlinear Balanced 2-Layer Factor Emergence) -/

/-- Configuration space for Engine 3 nonlinear balanced 2-layer factor dynamics `TheoremFamily`. -/
structure TwoLayerFactorConfig (r : ℕ) where
  steps : ℕ
  σ_star : Fin r → ℝ
  η : ℝ
  ε : ℝ
  st₀ : TwoLayerFactorState (Fin r)

/-- **`Problems.TheoremFamily` (Engine 3 — Nonlinear Balanced 2-Layer Factor Emergence on
`OptimizerSpec.fullBatchGD`):** preserves `Optimizer.LayerBalanced` identically and converges to
`factorModeLoss ≤ ε / 2` in `T₁ + T₂` steps. -/
def twoLayerFactor_emergence_theoremFamily (r : ℕ) :
    TheoremFamily (TwoLayerFactorConfig r) where
  region := {c |
    1 ≤ r ∧ (∀ k, c.st₀.a k = c.st₀.b k) ∧ (∀ k, 0 < c.σ_star k) ∧
    0 < c.η ∧ (∀ k, c.η * c.σ_star k ≤ 1 / 2) ∧
    (∀ k, 0 < c.st₀.a k) ∧ (∀ k, (c.st₀.a k) ^ 2 < c.σ_star k / 2) ∧ 0 < c.ε}
  conclusion := fun c =>
    (∀ t : ℕ,
      Optimizer.LayerBalanced
        (Matrix.diagonal (packToFactor (twoLayerFactorGDPackIter c.steps c.η c.σ_star () c.st₀ t)).2)
        (Matrix.diagonal (packToFactor (twoLayerFactorGDPackIter c.steps c.η c.σ_star () c.st₀ t)).1)) ∧
    (∀ t : ℕ,
      (Finset.univ.sup fun k : Fin r =>
        Nat.ceil (Real.log (Real.sqrt (c.σ_star k / 2) / c.st₀.a k) /
          Real.log (1 + c.η * c.σ_star k / 2)) + 1) +
      (Finset.univ.sup fun k : Fin r =>
        Nat.ceil (Real.log (c.σ_star k / (2 * Real.sqrt (c.ε / (r : ℝ)))) / (c.η * c.σ_star k))) ≤ t →
      factorModeLoss c.σ_star (twoLayerFactorGDTrajectory c.η c.σ_star c.st₀ t) ≤ c.ε / 2)
  family := .representation
  signature := {
    observable := .representation
    operator := .valueBound
    quantifier := .deterministic
    modality := .upper
  }
  proved := by
    intro c hc
    rcases hc with ⟨hr, hbal, hσ, hη, hησ, ha0_pos, ha0_small, hε⟩
    refine ⟨fun t => (evalDiscrete_twoLayerFactor_eq_trajectory c.steps c.η c.σ_star () c.st₀ t).2 hbal,
      ?_⟩
    intro t ht
    have hconv := (coupled_svd_factor_gd_convergence hr (1 : Matrix (Fin r) (Fin r) ℝ)
      (1 : Matrix (Fin r) (Fin r) ℝ) (by simp) (by simp) c.σ_star c.st₀ hbal hσ hη hησ
      ha0_pos ha0_small hε).2.2 t ht
    have hdec := matrixFactor_svd_exact_decoupling (1 : Matrix (Fin r) (Fin r) ℝ)
      (1 : Matrix (Fin r) (Fin r) ℝ) (by simp) (by simp) c.σ_star c.η c.st₀ t
    have hloss_eq : factorModeLoss c.σ_star (twoLayerFactorGDTrajectory c.η c.σ_star c.st₀ t) =
        matrixFactorLoss ((1 : Matrix (Fin r) (Fin r) ℝ) * Matrix.diagonal c.σ_star *
          (1 : Matrix (Fin r) (Fin r) ℝ)ᵀ)
          (matrixFactorGDTrajectory c.η
            ((1 : Matrix (Fin r) (Fin r) ℝ) * Matrix.diagonal c.σ_star *
              (1 : Matrix (Fin r) (Fin r) ℝ)ᵀ)
            ((1 : Matrix (Fin r) (Fin r) ℝ) * Matrix.diagonal c.st₀.a,
              Matrix.diagonal c.st₀.b * (1 : Matrix (Fin r) (Fin r) ℝ)ᵀ) t).1
          (matrixFactorGDTrajectory c.η
            ((1 : Matrix (Fin r) (Fin r) ℝ) * Matrix.diagonal c.σ_star *
              (1 : Matrix (Fin r) (Fin r) ℝ)ᵀ)
            ((1 : Matrix (Fin r) (Fin r) ℝ) * Matrix.diagonal c.st₀.a,
              Matrix.diagonal c.st₀.b * (1 : Matrix (Fin r) (Fin r) ℝ)ᵀ) t).2 := by
      unfold factorModeLoss matrixFactorLoss
      rw [hdec.2.1]
    rw [hloss_eq]
    exact hconv.2

/-! ### 8.4 Engine 4 `TheoremFamily` Exports (Empirical Ridge Landscape, `TrainsTo`, Stability & Population Excess Risk) -/

/-- Configuration space for Engine 4 finite-sample empirical ridge `BatchSetup` theorems. -/
structure EmpRidgeSetupConfig (X : Type*) [MeasurableSpace X] (n k d steps : ℕ)
    [MeasurableSpace ((OptimizerSpec.fullBatchGD steps .deterministic).StateType [[k, d]])] where
  world : World X (Fin k → ℝ)
  sampling : Measure (Fin n → X × (Fin k → ℝ))
  Φ : X → Fin d → ℝ
  wd : ℝ
  R_sq : ℝ
  B_y : ℝ
  η : ℝ
  p₀ : TensorPack ℝ [[k, d]]
  t : ℕ
  c₀ : Fin k

/-- **`Problems.TheoremFamily` (Engine 4a — Empirical Ridge Smoothness, Strong Convexity & PL on
`BatchSetup`):** certifies `EmpLossSmooth`, `EmpLossStronglyConvex`, and `EmpLossPL` uniformly
across all finite samples `S`. -/
def empRidge_smoothStrongConvex_theoremFamily (X : Type*) [MeasurableSpace X] (n k d steps : ℕ)
    [MeasurableSpace ((OptimizerSpec.fullBatchGD steps .deterministic).StateType [[k, d]])] :
    TheoremFamily (EmpRidgeSetupConfig X n k d steps) where
  region := {c |
    1 ≤ n ∧ 0 < c.wd ∧ 0 ≤ c.R_sq ∧ (∀ x : X, ∑ j : Fin d, (c.Φ x j) ^ 2 ≤ c.R_sq)}
  conclusion := fun c => ∀ S : Fin n → X × (Fin k → ℝ),
    EmpLossSmooth (Real.toNNReal (c.R_sq + c.wd))
      (empRidgeRegSetup c.world c.sampling c.Φ c.η c.wd steps c.p₀) S ∧
    EmpLossStronglyConvex c.wd (empRidgeRegSetup c.world c.sampling c.Φ c.η c.wd steps c.p₀) S ∧
    EmpLossPL c.wd (empRidgeRegSetup c.world c.sampling c.Φ c.η c.wd steps c.p₀) S
  family := .landscape
  signature := {
    observable := .landscapeGeometry
    operator := .valueBound
    quantifier := .deterministic
    modality := .upper
  }
  proved := by
    intro c hc S
    rcases hc with ⟨hn, hwd, hR, hΦ⟩
    have hnn : Real.toNNReal (c.R_sq + c.wd) = ⟨c.R_sq + c.wd, by linarith⟩ := by
      ext; exact Real.coe_toNNReal _ (by linarith)
    rw [hnn]
    exact empRidgeRegSetup_joint_smooth_stronglyConvex_pl hn c.world c.sampling c.Φ c.η hwd hR hΦ
      steps c.p₀ S

/-- **`Problems.TheoremFamily` (Engine 4b — Zero-Failure `Problems.TrainsTo` for Finite-Sample
Empirical Ridge GD):** parameterized by target tolerance `ε > 0` so `Dominates` in `ε₁ ≤ ε₂` is
kernel-certified below. -/
def empRidge_gd_trainsTo_theoremFamily (X : Type*) [MeasurableSpace X] (n k d steps : ℕ)
    [MeasurableSpace ((OptimizerSpec.fullBatchGD steps .deterministic).StateType [[k, d]])]
    [DiscreteMeasurableSpace ((OptimizerSpec.fullBatchGD steps .deterministic).StateType [[k, d]])]
    (ε : ℝ) (hε : 0 < ε) :
    TheoremFamily (EmpRidgeSetupConfig X n k d steps) where
  region := {c |
    ∃ (hn : 1 ≤ n) (hwd : 0 < c.wd),
      Measurable c.Φ ∧ 0 ≤ c.R_sq ∧ (∀ x : X, ∑ j : Fin d, (c.Φ x j) ^ 2 ≤ c.R_sq) ∧
      0 < c.η ∧ c.η ≤ 1 / (c.R_sq + c.wd) ∧
      ∀ S : Fin n → X × (Fin k → ℝ),
        Real.log (frobNormSq (fun r j => packToMat c.p₀ r j - empRidgeMinimizer hn c.Φ hwd S r j) / ε) /
          (c.η * c.wd) ≤ (c.t : ℝ)}
  conclusion := fun c =>
    TrainsTo (empRidgeRegSetup c.world c.sampling c.Φ c.η c.wd steps c.p₀) c.t
      (ENNReal.ofReal (((c.R_sq + c.wd) / 2) * ε)) 0
  family := .optimization
  signature := {
    observable := .optimization
    operator := .valueBound
    quantifier := .highProb
    modality := .upper
  }
  proved := by
    intro c hc
    rcases hc with ⟨hn, hwd, hΦ_meas, hR, hΦ, hη0, hη_le, ht⟩
    exact (empRidgeRegSetup_trainsTo_zero_failure hn c.world c.sampling c.Φ hΦ_meas hwd hR hΦ
      hη0 hη_le hε steps c.t c.p₀ ht).2

/-- **`Problems.TheoremFamily` (Engine 4c — Uniform Replace-One Stability on
`Assumptions.Joint.UniformReplaceOneStable`):** certifies exact `O(1 / (n * wd))` + optimization
decay algorithmic stability for `t`-step empirical ridge GD. -/
def empRidge_replaceOne_stability_theoremFamily (X : Type*) [MeasurableSpace X] (n k d steps : ℕ)
    [MeasurableSpace ((OptimizerSpec.fullBatchGD steps .deterministic).StateType [[k, d]])] :
    TheoremFamily (EmpRidgeSetupConfig X n k d steps) where
  region := {c |
    1 ≤ n ∧ 0 < c.wd ∧ 0 ≤ c.R_sq ∧ 0 ≤ c.B_y ∧
    (∀ x : X, ∑ j : Fin d, (c.Φ x j) ^ 2 ≤ c.R_sq) ∧
    0 < c.η ∧ c.η ≤ 1 / (c.R_sq + c.wd)}
  conclusion := fun c =>
    UniformReplaceOneStable
      (fun d' : Fin n → {z : X × (Fin k → ℝ) // ∑ r : Fin k, (z.2 r) ^ 2 ≤ c.B_y ^ 2} =>
        empRidgeGDTrajectory c.Φ c.η c.wd (fun i => (d' i).1) (packToMat c.p₀) c.t)
      (fun (W : Fin k → Fin d → ℝ)
          (z : {z : X × (Fin k → ℝ) // ∑ r : Fin k, (z.2 r) ^ 2 ≤ c.B_y ^ 2}) =>
        |spectralPred c.Φ W z.1.1 c.c₀ - z.1.2 c.c₀|)
      (Real.sqrt c.R_sq *
        ((2 * Real.sqrt c.R_sq * (c.B_y + Real.sqrt c.R_sq * (c.B_y / Real.sqrt c.wd))) /
            ((n : ℝ) * c.wd) +
          2 * Real.sqrt ((1 - c.η * c.wd) ^ c.t) *
            (Real.sqrt (frobNormSq (packToMat c.p₀)) + c.B_y / Real.sqrt c.wd)))
  family := .robustness
  signature := {
    observable := .stabilityOrPrivacy
    operator := .sensitivityShift
    quantifier := .deterministic
    modality := .upper
  }
  proved := by
    intro c hc
    rcases hc with ⟨hn, hwd, hR, hBy, hΦ, hη0, hη_le⟩
    exact (empRidge_assumptionsJoint_uniformReplaceOneStable hn c.Φ hwd hR hBy hΦ hη0 hη_le
      (packToMat c.p₀) c.t c.c₀).2.1

/-- Configuration space for Engine 4d end-to-end population `ennExcessRisk` decomposition. -/
structure EmpRidgePopConfig (X : Type*) [Fintype X] [Nonempty X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (n k d steps : ℕ)
    [MeasurableSpace ((OptimizerSpec.fullBatchGD steps .deterministic).StateType [[k, d]])] where
  sampling : Measure (Fin n → X × (Fin k → ℝ))
  Φ : X → Fin d → ℝ
  P : (Fin d → ℝ) → (Fin d → ℝ)
  α : ℝ
  T : X → Fin k → ℝ
  W_star : Fin k → Fin d → ℝ
  wd : ℝ
  R_sq : ℝ
  η : ℝ
  p₀ : TensorPack ℝ [[k, d]]
  S : Fin n → X × (Fin k → ℝ)
  t : ℕ

/-- **`Problems.TheoremFamily` (Engine 4d — End-to-End Finite-Sample Population `ennExcessRisk`
Decomposition on `empRidgePredSetup`):** splits excess risk into optimization decay + statistical
ridge estimation error + shrinkage bias. -/
def empRidge_popRisk_decomposition_theoremFamily (X : Type*) [Fintype X] [Nonempty X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] (n k d steps : ℕ)
    [MeasurableSpace ((OptimizerSpec.fullBatchGD steps .deterministic).StateType [[k, d]])] :
    TheoremFamily (EmpRidgePopConfig X n k d steps) where
  region := {c |
    ∃ (hn : 1 ≤ n) (hwd : 0 < c.wd),
      SpectralProjGram c.Φ c.P c.α ∧ (∀ y, c.P (c.W_star y) = c.W_star y) ∧
      (∀ x y, c.T x y = spectralPred c.Φ c.W_star x y) ∧
      0 ≤ c.R_sq ∧ (∀ x : X, ∑ j : Fin d, (c.Φ x j) ^ 2 ≤ c.R_sq) ∧
      0 < c.η ∧ c.η ≤ 1 / (c.R_sq + c.wd)}
  conclusion := fun c =>
    ∃ (hn : 1 ≤ n) (hwd : 0 < c.wd),
      ennBayesRisk (empRidgePredSetup (uniformDetWorld c.T) c.sampling c.Φ c.η c.wd steps c.p₀) = 0 ∧
      ennExcessRisk (empRidgePredSetup (uniformDetWorld c.T) c.sampling c.Φ c.η c.wd steps c.p₀)
          (matToPack (empRidgeGDTrajectory c.Φ c.η c.wd c.S (packToMat c.p₀) c.t)) ≤
        ENNReal.ofReal ((3 * c.α / 2) *
          ((1 - c.η * c.wd) ^ c.t *
            frobNormSq (fun r j => packToMat c.p₀ r j - empRidgeMinimizer hn c.Φ hwd c.S r j) +
           frobNormSq (fun r j =>
            empRidgeMinimizer hn c.Φ hwd c.S r j - (c.α / (c.α + c.wd)) * c.W_star r j) +
           (c.wd / (c.α + c.wd)) ^ 2 * frobNormSq c.W_star))
  family := .generalization
  signature := {
    observable := .populationRisk
    operator := .valueBound
    quantifier := .deterministic
    modality := .upper
  }
  proved := by
    intro c hc
    rcases hc with ⟨hn, hwd, hG, hWP, hreal, hR, hΦ, hη0, hη_le⟩
    have h := empRidgePredSetup_ennExcessRisk_decomposition hn c.sampling hG hWP hreal hwd hR hΦ
      hη0 hη_le steps c.p₀ c.S c.t
    exact ⟨hn, hwd, h.2.1, h.2.2⟩

/-! ### 8.5 Engine 5 `TheoremFamily` Exports (LR & WD Phase Diagrams + Subsumed Specializations) -/

/-- **`Problems.TheoremFamily` (Engine 5a — Complete 3-Regime Learning-Rate Phase Diagram on
`OptimizerSpec.fullBatchGD`):** stable convergence (`0 < η < 2/(α+wd)`), critical period-2
oscillation (`η = 2/(α+wd)`), and divergence (`η > 2/(α+wd)`). -/
def lr_phaseDiagram_theoremFamily (X : Type*) [Fintype X] (k d : ℕ) :
    TheoremFamily (LRPhaseConfig X k d) where
  region := lrPhaseBaseRegion X k d
  conclusion := fun c =>
    (∀ η' : ℝ, 0 < η' → η' < 2 / (c.α + c.wd) →
      Filter.Tendsto
        (fun t : ℕ =>
          |c.P (packToMat (fullBatchGDPackIter c.steps η'
              (spectralGradPack c.Φ c.T c.wd) () c.p₀ t) c.y₀) c.j₀ -
            (c.α / (c.α + c.wd)) * c.W_star c.y₀ c.j₀|)
        Filter.atTop (nhds 0)) ∧
    (∀ t : ℕ,
      |c.P (packToMat (fullBatchGDPackIter c.steps (2 / (c.α + c.wd))
          (spectralGradPack c.Φ c.T c.wd) () c.p₀ t) c.y₀) c.j₀ -
        (c.α / (c.α + c.wd)) * c.W_star c.y₀ c.j₀| =
      |c.P (packToMat c.p₀ c.y₀) c.j₀ - (c.α / (c.α + c.wd)) * c.W_star c.y₀ c.j₀|) ∧
    (∀ η' : ℝ, 2 / (c.α + c.wd) < η' →
      c.P (packToMat c.p₀ c.y₀) c.j₀ ≠ (c.α / (c.α + c.wd)) * c.W_star c.y₀ c.j₀ →
      Filter.Tendsto
        (fun t : ℕ =>
          |c.P (packToMat (fullBatchGDPackIter c.steps η'
              (spectralGradPack c.Φ c.T c.wd) () c.p₀ t) c.y₀) c.j₀ -
            (c.α / (c.α + c.wd)) * c.W_star c.y₀ c.j₀|)
        Filter.atTop Filter.atTop)
  family := .optimization
  signature := {
    observable := .trajectorySharpness
    operator := .sensitivityShift
    quantifier := .deterministic
    modality := .exact
  }
  proved := by
    intro c hc
    rcases hc with ⟨hG, hWP, hreal, hwd⟩
    have hpd := lr_phase_diagram hG hWP hreal hwd (packToMat c.p₀)
    refine ⟨?_, ?_, ?_⟩
    · intro η' hη0 hη_lt
      simpa only [evalDiscrete_spectralGD_eq_trajectory] using (hpd.1 η' hη0 hη_lt).2.2 c.y₀ c.j₀
    · intro t
      simpa only [evalDiscrete_spectralGD_eq_trajectory] using (hpd.2.1 t c.y₀ c.j₀).1
    · intro η' hη_gt hne
      simpa only [evalDiscrete_spectralGD_eq_trajectory] using
        (hpd.2.2 η' hη_gt).2 c.y₀ c.j₀ hne

/-- **`Problems.TheoremFamily` (Engine 5b — Stable Learning-Rate Convergence Specialization):**
dominated by `lr_phaseDiagram_theoremFamily` via `lr_phaseDiagram_dominates_lr_stable`. -/
def lr_stable_convergence_theoremFamily (X : Type*) [Fintype X] (k d : ℕ) :
    TheoremFamily (LRPhaseConfig X k d) where
  region := lrStableRegion X k d
  conclusion := fun c =>
    Filter.Tendsto
      (fun t : ℕ =>
        |c.P (packToMat (fullBatchGDPackIter c.steps c.η
            (spectralGradPack c.Φ c.T c.wd) () c.p₀ t) c.y₀) c.j₀ -
          (c.α / (c.α + c.wd)) * c.W_star c.y₀ c.j₀|)
      Filter.atTop (nhds 0)
  family := .optimization
  signature := {
    observable := .optimization
    operator := .valueBound
    quantifier := .deterministic
    modality := .upper
  }
  proved := by
    intro c hc
    rcases hc with ⟨hbase, hη0, hη_lt⟩
    exact (lr_phaseDiagram_theoremFamily X k d).proved c hbase |>.1 c.η hη0 hη_lt

/-- **`Problems.TheoremFamily` (Engine 5c — 3-Regime Weight-Decay Phase Diagram on
`OptimizerSpec.fullBatchGD`):** under-regularized persistence (`wd = 0`), Goldilocks signal
retention + null-space decay (`0 < wd < α`), and over-regularized amplitude collapse (`wd → ∞`). -/
def wd_threeRegime_theoremFamily (X : Type*) [Fintype X] (k d : ℕ) :
    TheoremFamily (WDPhaseConfig X k d) where
  region := wdPhaseBaseRegion X k d
  conclusion := fun c =>
    (∀ (η' : ℝ) (t : ℕ),
      packToMat (fullBatchGDPackIter c.steps η' (spectralGradPack c.Φ c.T 0) () c.p₀ t) c.y₀ c.j₀ -
        c.P (packToMat (fullBatchGDPackIter c.steps η'
          (spectralGradPack c.Φ c.T 0) () c.p₀ t) c.y₀) c.j₀ =
      packToMat c.p₀ c.y₀ c.j₀ - c.P (packToMat c.p₀ c.y₀) c.j₀) ∧
    (∀ wd' : ℝ, 0 < wd' → wd' < c.α →
      (1 / 2 : ℝ) < c.α / (c.α + wd') ∧
      (∀ η' : ℝ, 0 < η' → η' * (c.α + wd') < 1 →
        Filter.Tendsto
          (fun t : ℕ =>
            |packToMat (fullBatchGDPackIter c.steps η'
                (spectralGradPack c.Φ c.T wd') () c.p₀ t) c.y₀ c.j₀ -
              c.P (packToMat (fullBatchGDPackIter c.steps η'
                (spectralGradPack c.Φ c.T wd') () c.p₀ t) c.y₀) c.j₀|)
          Filter.atTop (nhds 0))) ∧
    Filter.Tendsto (fun wd' : ℝ => c.α / (c.α + wd')) Filter.atTop (nhds 0)
  family := .optimization
  signature := {
    observable := .implicitBias
    operator := .limitEndpoint
    quantifier := .deterministic
    modality := .exact
  }
  proved := by
    intro c hc
    rcases hc with ⟨hG, hWP, hreal⟩
    have h3 := wd_three_regime_phase_diagram hG hWP hreal
    refine ⟨?_, ?_, h3.2.2.2.2⟩
    · intro η' t
      simpa only [evalDiscrete_spectralGD_eq_trajectory] using
        h3.1 η' (packToMat c.p₀) t c.y₀ c.j₀
    · intro wd' hwd0 hwd_lt
      refine ⟨(h3.2.2.1 wd' hwd0 hwd_lt).1, ?_⟩
      intro η' hη0 hη_lt
      simpa only [evalDiscrete_spectralGD_eq_trajectory] using
        (h3.2.2.1 wd' hwd0 hwd_lt).2 η' (packToMat c.p₀) hη0 hη_lt c.y₀ c.j₀

/-- **`Problems.TheoremFamily` (Engine 5d — Positive Weight-Decay Null-Space Decay Specialization):**
dominated by `wd_threeRegime_theoremFamily` via `wd_threeRegime_dominates_wd_nullspace_decay`. -/
def wd_nullspace_decay_theoremFamily (X : Type*) [Fintype X] (k d : ℕ) :
    TheoremFamily (WDPhaseConfig X k d) where
  region := wdPosDecayRegion X k d
  conclusion := fun c =>
    Filter.Tendsto
      (fun t : ℕ =>
        |packToMat (fullBatchGDPackIter c.steps c.η (spectralGradPack c.Φ c.T c.wd) () c.p₀ t)
            c.y₀ c.j₀ -
          c.P (packToMat (fullBatchGDPackIter c.steps c.η
            (spectralGradPack c.Φ c.T c.wd) () c.p₀ t) c.y₀) c.j₀|)
      Filter.atTop (nhds 0)
  family := .optimization
  signature := {
    observable := .implicitBias
    operator := .limitEndpoint
    quantifier := .deterministic
    modality := .upper
  }
  proved := by
    intro c hc
    rcases hc with ⟨hbase, hwd0, hwd_lt, hη0, hη_lt⟩
    exact ((wd_threeRegime_theoremFamily X k d).proved c hbase).2.1 c.wd hwd0 hwd_lt |>.2 c.η hη0 hη_lt

/-! ### 8.6 Engine 6 `TheoremFamily` Exports (Continuous Noether Balance & Discrete Coupled Matrix GD) -/

/-- Configuration space for Engine 6a continuous-time coupled matrix-factorization `FlowAlgorithm`. -/
structure CoupledMatrixFlowConfig (D : Type*) (d₁ r d₂ : ℕ) where
  init : InitSpec
  M_star : Matrix (Fin d₁) (Fin d₂) ℝ
  initParamLaw : Measure (TensorPack ℝ [[d₁, r], [r, d₂]])
  flow : D → ℝ≥0 → TensorPack ℝ [[d₁, r], [r, d₂]] → TensorPack ℝ [[d₁, r], [r, d₂]]
  hflow0 : ∀ d p, flow d 0 p = p
  dat : D
  p₀ : TensorPack ℝ [[d₁, r], [r, d₂]]
  A_flow : ℝ → Matrix (Fin d₁) (Fin r) ℝ
  B_flow : ℝ → Matrix (Fin r) (Fin d₂) ℝ

/-- **`Problems.TheoremFamily` (Engine 6a — Continuous Gradient-Flow Noether Balance on
`OptimizerSpec.gradientFlow.evalContinuous`):** certifies `IsContinuousTime` and global
conservation of `Optimizer.LayerBalanced` for all `t : ℝ≥0`. -/
def coupledMatrixFactor_noetherBalance_theoremFamily (D : Type*) (d₁ r d₂ : ℕ) :
    TheoremFamily (CoupledMatrixFlowConfig D d₁ r d₂) where
  region := {c |
    (∀ t : ℝ≥0,
      packToMatPair ((matrixFactorFlowAlg c.init c.initParamLaw c.flow c.hflow0).traj c.dat t c.p₀) =
        (c.A_flow (t : ℝ), c.B_flow (t : ℝ))) ∧
    (∀ t : ℝ, ∀ i : Fin d₁, ∀ j : Fin r,
      HasDerivAt (fun s => c.A_flow s i j)
        (-((c.A_flow t * c.B_flow t - c.M_star) * (c.B_flow t)ᵀ) i j) t) ∧
    (∀ t : ℝ, ∀ j : Fin r, ∀ k : Fin d₂,
      HasDerivAt (fun s => c.B_flow s j k)
        (-((c.A_flow t)ᵀ * (c.A_flow t * c.B_flow t - c.M_star)) j k) t) ∧
    Optimizer.LayerBalanced (packToMatPair c.p₀).2 (packToMatPair c.p₀).1}
  conclusion := fun c =>
    Optimizer.IsContinuousTime (matrixFactorFlowAlg c.init c.initParamLaw c.flow c.hflow0).toAlgorithm ∧
    ∀ t : ℝ≥0,
      Optimizer.LayerBalanced
        (packToMatPair ((matrixFactorFlowAlg c.init c.initParamLaw c.flow c.hflow0).traj c.dat t c.p₀)).2
        (packToMatPair ((matrixFactorFlowAlg c.init c.initParamLaw c.flow c.hflow0).traj c.dat t c.p₀)).1
  family := .representation
  signature := {
    observable := .representation
    operator := .sensitivityShift
    quantifier := .deterministic
    modality := .exact
  }
  proved := by
    intro c hc
    rcases hc with ⟨hflow_eq, hA, hB, hbal0⟩
    have h := coupledMatrixFactor_evalContinuous_layerBalanced c.init c.M_star c.initParamLaw
      c.flow c.hflow0 c.dat c.p₀ c.A_flow c.B_flow hflow_eq hA hB
    exact ⟨h.2.1, h.2.2.2 hbal0⟩

/-- Configuration space for Engine 6b discrete SVD-aligned coupled matrix-factorization GD. -/
structure CoupledMatrixGDConfig (D : Type*) (d₁ r d₂ : ℕ) where
  steps : ℕ
  dat : D
  U : Matrix (Fin d₁) (Fin r) ℝ
  V : Matrix (Fin d₂) (Fin r) ℝ
  σ_star : Fin r → ℝ
  η : ℝ
  ε : ℝ
  st₀ : TwoLayerFactorState (Fin r)

/-- **`Problems.TheoremFamily` (Engine 6b — Discrete Coupled 2-Layer Matrix Factorization GD on
`OptimizerSpec.fullBatchGD`):** preserves `Optimizer.LayerBalanced` at every step `t : ℕ` and
converges to `matrixFactorLoss ≤ ε / 2` in `T₁ + T₂` steps. -/
def coupledMatrixFactor_discreteConvergence_theoremFamily (D : Type*) (d₁ r d₂ : ℕ) :
    TheoremFamily (CoupledMatrixGDConfig D d₁ r d₂) where
  region := {c |
    1 ≤ r ∧ c.Uᵀ * c.U = 1 ∧ c.Vᵀ * c.V = 1 ∧
    (∀ k, c.st₀.a k = c.st₀.b k) ∧ (∀ k, 0 < c.σ_star k) ∧
    0 < c.η ∧ (∀ k, c.η * c.σ_star k ≤ 1 / 2) ∧
    (∀ k, 0 < c.st₀.a k) ∧ (∀ k, (c.st₀.a k) ^ 2 < c.σ_star k / 2) ∧ 0 < c.ε}
  conclusion := fun c =>
    (∀ t : ℕ,
      Optimizer.LayerBalanced
        (packToMatPair (matrixFactorGDPackIter c.steps c.η (c.U * Matrix.diagonal c.σ_star * c.Vᵀ)
          c.dat (c.U * Matrix.diagonal c.st₀.a) (Matrix.diagonal c.st₀.b * c.Vᵀ) t)).2
        (packToMatPair (matrixFactorGDPackIter c.steps c.η (c.U * Matrix.diagonal c.σ_star * c.Vᵀ)
          c.dat (c.U * Matrix.diagonal c.st₀.a) (Matrix.diagonal c.st₀.b * c.Vᵀ) t)).1) ∧
    (∀ t : ℕ,
      (Finset.univ.sup fun k : Fin r =>
        Nat.ceil (Real.log (Real.sqrt (c.σ_star k / 2) / c.st₀.a k) /
          Real.log (1 + c.η * c.σ_star k / 2)) + 1) +
      (Finset.univ.sup fun k : Fin r =>
        Nat.ceil (Real.log (c.σ_star k / (2 * Real.sqrt (c.ε / (r : ℝ)))) / (c.η * c.σ_star k))) ≤ t →
      matrixFactorLoss (c.U * Matrix.diagonal c.σ_star * c.Vᵀ)
        (packToMatPair (matrixFactorGDPackIter c.steps c.η (c.U * Matrix.diagonal c.σ_star * c.Vᵀ)
          c.dat (c.U * Matrix.diagonal c.st₀.a) (Matrix.diagonal c.st₀.b * c.Vᵀ) t)).1
        (packToMatPair (matrixFactorGDPackIter c.steps c.η (c.U * Matrix.diagonal c.σ_star * c.Vᵀ)
          c.dat (c.U * Matrix.diagonal c.st₀.a) (Matrix.diagonal c.st₀.b * c.Vᵀ) t)).2 ≤ c.ε / 2)
  family := .optimization
  signature := {
    observable := .optimization
    operator := .valueBound
    quantifier := .deterministic
    modality := .upper
  }
  proved := by
    intro c hc
    rcases hc with ⟨hr, hU, hV, hbal, hσ, hη, hησ, ha0_pos, ha0_small, hε⟩
    have h := optimizerSpec_coupledMatrixFactor_balanced_convergence hr c.steps c.dat c.U c.V
      hU hV c.σ_star c.st₀ hbal hσ hη hησ ha0_pos ha0_small hε
    exact ⟨h.1, h.2.2⟩

/-! ### 8.7 Kernel-Checked `Problems.Dominates` & Cross-Type `Problems.DominatesVia` Edges -/

/-- **Kernel-checked `Dominates` edge 1 (tolerance monotonicity for `TrainsTo`):**
a tighter tolerance `ε₁ ≤ ε₂` requires more steps on the region and implies a strictly sharper
`TrainsTo` guarantee, so the `ε₂` family's region embeds when `ε₁ ≤ ε₂` in the reverse direction:
specifically, on the shared stricter-step region (`ε₁ ≤ ε₂`), `empRidge_gd_trainsTo_theoremFamily ε₁`
kernel-dominates any weakened tolerance `ε₂` via `ProbBound.mono`! -/
theorem empRidge_gd_trainsTo_dominates_of_eps_le {X : Type*} [MeasurableSpace X]
    {n k d steps : ℕ}
    [MeasurableSpace ((OptimizerSpec.fullBatchGD steps .deterministic).StateType [[k, d]])]
    [DiscreteMeasurableSpace ((OptimizerSpec.fullBatchGD steps .deterministic).StateType [[k, d]])]
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hle : ε₁ ≤ ε₂) :
    Dominates
      (empRidge_gd_trainsTo_theoremFamily X n k d steps ε₁ hε₁).toClaimSpec
      { (empRidge_gd_trainsTo_theoremFamily X n k d steps ε₂ hε₂).toClaimSpec with
        region := (empRidge_gd_trainsTo_theoremFamily X n k d steps ε₁ hε₁).region } := by
  refine ⟨Set.Subset.rfl, ?_⟩
  intro c hc h1
  rcases hc with ⟨_, hwd, _, hR, _, _, _, _⟩
  exact h1.mono (ENNReal.ofReal_le_ofReal (by nlinarith)) le_rfl

/-- **Kernel-checked `Dominates` edge 2:** the complete 3-regime learning-rate phase diagram
`lr_phaseDiagram_theoremFamily` strictly subsumes the stable-regime convergence family
`lr_stable_convergence_theoremFamily`. -/
theorem lr_phaseDiagram_dominates_lr_stable (X : Type*) [Fintype X] (k d : ℕ) :
    Dominates
      (lr_phaseDiagram_theoremFamily X k d).toClaimSpec
      (lr_stable_convergence_theoremFamily X k d).toClaimSpec := by
  refine ⟨fun c hc => hc.1, ?_⟩
  intro c hc h1
  exact h1.1 c.η hc.2.1 hc.2.2

/-- **Kernel-checked `Dominates` edge 3:** the 3-regime weight-decay phase diagram
`wd_threeRegime_theoremFamily` subsumes the positive-weight-decay null-space decay family
`wd_nullspace_decay_theoremFamily`. -/
theorem wd_threeRegime_dominates_wd_nullspace_decay (X : Type*) [Fintype X] (k d : ℕ) :
    Dominates
      (wd_threeRegime_theoremFamily X k d).toClaimSpec
      (wd_nullspace_decay_theoremFamily X k d).toClaimSpec := by
  refine ⟨fun c hc => hc.1, ?_⟩
  intro c hc h1
  exact (h1.2.1 c.wd hc.2.1 hc.2.2.1).2 c.η hc.2.2.2.1 hc.2.2.2.2

/-- Diagonal embedding of a decoupled 2-layer factor configuration into full coupled matrix
factorization with orthogonal factors `U = 1, V = 1`. -/
def embedTwoLayerToCoupledMatrix {r : ℕ} (c : TwoLayerFactorConfig r) :
    CoupledMatrixGDConfig Unit r r r where
  steps := c.steps
  dat := ()
  U := 1
  V := 1
  σ_star := c.σ_star
  η := c.η
  ε := c.ε
  st₀ := c.st₀

/-- **Kernel-checked cross-type pullback dominance (`Problems.DominatesVia`) edge 4:**
the coupled 2-layer matrix-factorization convergence family
`coupledMatrixFactor_discreteConvergence_theoremFamily` pulls back along `U = V = 1`
(`embedTwoLayerToCoupledMatrix`) to dominate the diagonal nonlinear 2-layer emergence family
`twoLayerFactor_emergence_theoremFamily`! -/
theorem coupledMatrixFactor_dominatesVia_twoLayerFactor (r : ℕ) :
    DominatesVia
      (embedTwoLayerToCoupledMatrix (r := r))
      (coupledMatrixFactor_discreteConvergence_theoremFamily Unit r r r).toClaimSpec
      (twoLayerFactor_emergence_theoremFamily r).toClaimSpec := by
  refine ⟨?_, ?_⟩
  · intro c hc
    rcases hc with ⟨hr, hbal, hσ, hη, hησ, ha0_pos, ha0_small, hε⟩
    exact ⟨hr, by simp [embedTwoLayerToCoupledMatrix], by simp [embedTwoLayerToCoupledMatrix],
      hbal, hσ, hη, hησ, ha0_pos, ha0_small, hε⟩
  · intro c hc h1
    rcases hc with ⟨_, _, _, _, _, _, _, _⟩
    refine ⟨?_, ?_⟩
    · intro t
      have hbal_t := h1.1 t
      rw [evalDiscrete_matrixFactor_eq_trajectory] at hbal_t
      have hdec := matrixFactor_svd_exact_decoupling (1 : Matrix (Fin r) (Fin r) ℝ)
        (1 : Matrix (Fin r) (Fin r) ℝ) (by simp) (by simp) c.σ_star c.η c.st₀ t
      have hfac := (evalDiscrete_twoLayerFactor_eq_trajectory c.steps c.η c.σ_star () c.st₀ t).1
      rw [hfac]
      change Optimizer.LayerBalanced
        (matrixFactorGDTrajectory c.η ((1 : Matrix (Fin r) (Fin r) ℝ) * Matrix.diagonal c.σ_star *
            (1 : Matrix (Fin r) (Fin r) ℝ)ᵀ)
          ((1 : Matrix (Fin r) (Fin r) ℝ) * Matrix.diagonal c.st₀.a,
            Matrix.diagonal c.st₀.b * (1 : Matrix (Fin r) (Fin r) ℝ)ᵀ) t).2
        (matrixFactorGDTrajectory c.η ((1 : Matrix (Fin r) (Fin r) ℝ) * Matrix.diagonal c.σ_star *
            (1 : Matrix (Fin r) (Fin r) ℝ)ᵀ)
          ((1 : Matrix (Fin r) (Fin r) ℝ) * Matrix.diagonal c.st₀.a,
            Matrix.diagonal c.st₀.b * (1 : Matrix (Fin r) (Fin r) ℝ)ᵀ) t).1 at hbal_t
      rw [hdec.1] at hbal_t
      simpa using hbal_t
    · intro t ht
      have hloss_t := h1.2 t ht
      rw [evalDiscrete_matrixFactor_eq_trajectory] at hloss_t
      have hdec := matrixFactor_svd_exact_decoupling (1 : Matrix (Fin r) (Fin r) ℝ)
        (1 : Matrix (Fin r) (Fin r) ℝ) (by simp) (by simp) c.σ_star c.η c.st₀ t
      unfold factorModeLoss
      unfold matrixFactorLoss at hloss_t
      change (1 / 2 : ℝ) * frobNormSq
        (((matrixFactorGDTrajectory c.η ((1 : Matrix (Fin r) (Fin r) ℝ) * Matrix.diagonal c.σ_star *
              (1 : Matrix (Fin r) (Fin r) ℝ)ᵀ)
            ((1 : Matrix (Fin r) (Fin r) ℝ) * Matrix.diagonal c.st₀.a,
              Matrix.diagonal c.st₀.b * (1 : Matrix (Fin r) (Fin r) ℝ)ᵀ) t).1 *
          (matrixFactorGDTrajectory c.η ((1 : Matrix (Fin r) (Fin r) ℝ) * Matrix.diagonal c.σ_star *
              (1 : Matrix (Fin r) (Fin r) ℝ)ᵀ)
            ((1 : Matrix (Fin r) (Fin r) ℝ) * Matrix.diagonal c.st₀.a,
              Matrix.diagonal c.st₀.b * (1 : Matrix (Fin r) (Fin r) ℝ)ᵀ) t).2 -
          (1 : Matrix (Fin r) (Fin r) ℝ) * Matrix.diagonal c.σ_star *
            (1 : Matrix (Fin r) (Fin r) ℝ)ᵀ : Matrix (Fin r) (Fin r) ℝ) : Fin r → Fin r → ℝ) ≤ c.ε / 2 at hloss_t
      rw [hdec.2.1] at hloss_t
      exact hloss_t

end TheoremFamiliesAndDominance

end OpenTheory.Theorems.Optimization.SpectralGDAndEmpiricalRidge
