import Assumptions.Learner.Optimizer
import Objects.Architecture.EuclideanPack
import Objects.Architecture.Feedforward
import Objects.Objective.LossAtom
import Objects.Optimizer.Spec
import Objects.Setup
import Problems.Dominance
import Problems.Guarantees
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring

/-!
# One-Step Feature Dynamics and Yang–Hu `abc`-Parameterization Dichotomy

This module grounds one-step first-layer gradient dynamics of a two-layer network onto the Stage 2/3
canonical vocabulary (`Objects.Optimizer.ABCParam`, `Assumptions.Learner.Optimizer.HasABCParam`,
`HasFrozenMask`, `Objects.Objective.LossAtom.mse`, and `Objects.Architecture.EuclideanPack`):

1. **Two-Layer `TensorPack` Bridge & Frozen-Readout Mask**:
   Packages `(W₁, w₂)` into `TensorPack ℝ [[m, d], [1, m]]` (`twoLayerShapes d m`) and proves that
   `Assumptions.Learner.Optimizer.HasFrozenMask (firstLayerOnlyMask d m)` keeps every readout weight
   invariant across an optimizer step.
2. **Exact First-Layer Gradient & Preactivation Displacement**:
   Under half-squared loss `(1 / 2) * LossAtom.mse.evalReal`, a simultaneous first-layer GD step
   produces the exact preactivation displacement
   `Δpre_i = -lr1 * (f(x) - y) * σ'(pre_i) * w₂_i * ‖x‖²`.
3. **Unified `ABCParam` Scaling Dichotomy (`abc_preactivation_step_le`)**:
   Reads the first-layer learning rate `abcFirstLr` and effective readout scale `abcReadoutScale`
   directly from `Objects.Optimizer.ABCParam`, unifying:
   - `ABCParam.ntk` (`IsNTKParam`): `O(baseLr / √m)` vanishing kernel-regime move;
   - `ABCParam.mup` (uniform-LR canonical `μP`): `O(baseLr / m)` vanishing move;
   - `ABCParam.mupAbsorbed` (`IsMuPParam`): `O(baseLr)` and `Ω(c³)` width-independent feature
     learning;
   - `ABCParam.meanField` (`IsMeanFieldParam`): `O(baseLr)` width-independent feature learning.
4. **Canonical `Problems.TheoremFamily` Exports & Dominance Edges**:
   Exports unified and per-regime `TheoremFamily` records grounded on `Objects.Setup` and
   `HasABCParam`/`HasFrozenMask`, with kernel-checked `Dominates` edges from the general `ABCParam`
   family to all four scaling regimes.
-/

noncomputable section

open scoped BigOperators
open Spec TorchLean
open OpenTheory.Objects OpenTheory.Objects.Architecture OpenTheory.Objects.Objective
open OpenTheory.Objects.Optimizer OpenTheory.Assumptions.Learner.Optimizer
open OpenTheory.Problems

namespace OpenTheory.Theorems.Representation

/-! ## Section 1: Two-Layer `TensorPack` Encoding, Frozen Readout Mask, and Half-MSE Loss -/

/-- Canonical parameter-pack ABI `[[m, d], [1, m]]` for a biasless two-layer scalar-output network
of input dimension `d` and hidden width `m`. -/
abbrev twoLayerShapes (d m : ℕ) : List Shape := [[m, d], [1, m]]

/-- Trainable-layer mask updating only the first-layer matrix `W₁` while freezing readout `w₂`. -/
def firstLayerOnlyMask (d m : ℕ) : PackMask (twoLayerShapes d m) :=
  PackState.cons true (PackState.cons false PackState.nil)

/-- Pack `(W₁, w₂)` into a concrete `TensorPack ℝ (twoLayerShapes d m)`. -/
def packTwoLayer {d m : ℕ} (W₁ : Matrix (Fin m) (Fin d) ℝ) (w₂ : Fin m → ℝ) :
    TensorPack ℝ (twoLayerShapes d m) :=
  TensorPack.cons (Torch.matrix W₁)
    (TensorPack.cons (Torch.matrix (Matrix.of fun (_ : Fin 1) i => w₂ i)) TensorPack.nil)

/-- Unpack the first-layer matrix `W₁ : Matrix (Fin m) (Fin d) ℝ` from a two-layer `TensorPack`. -/
def unpackW1 {d m : ℕ} (p : TensorPack ℝ (twoLayerShapes d m)) : Matrix (Fin m) (Fin d) ℝ :=
  match p with
  | .cons w₁ (.cons _ .nil) => fun i j => Tensor.get2 w₁ i j

/-- Unpack the scalar readout weights `w₂ : Fin m → ℝ` from a two-layer `TensorPack`. -/
def unpackW2 {d m : ℕ} (p : TensorPack ℝ (twoLayerShapes d m)) : Fin m → ℝ :=
  match p with
  | .cons _ (.cons w₂ .nil) => fun i => Tensor.get2 w₂ 0 i

@[simp]
theorem unpackW1_packTwoLayer {d m : ℕ} (W₁ : Matrix (Fin m) (Fin d) ℝ) (w₂ : Fin m → ℝ) :
    unpackW1 (packTwoLayer W₁ w₂) = W₁ := by
  ext i j
  exact Torch.get2_matrix W₁ i j

@[simp]
theorem unpackW2_packTwoLayer {d m : ℕ} (W₁ : Matrix (Fin m) (Fin d) ℝ) (w₂ : Fin m → ℝ) :
    unpackW2 (packTwoLayer W₁ w₂) = w₂ := by
  ext i
  exact Torch.get2_matrix (Matrix.of fun (_ : Fin 1) k => w₂ k) 0 i

/-- Soundness bridge to `Assumptions.Learner.Optimizer.HasFrozenMask`: any non-projection discrete
`OptimizerSpec` with mask `firstLayerOnlyMask d m` leaves every readout coordinate `unpackW2`
identically unchanged across an optimizer step. -/
theorem hasFrozenMask_preserves_readout {Z : Type*} {n d m : ℕ}
    {spec : OptimizerSpec} {hdisc : spec.update ≠ .gradientFlow}
    {cfg : UpdateConfig spec.update (twoLayerShapes d m)}
    [MeasurableSpace (spec.StateType (twoLayerShapes d m))]
    {A : DiscreteAlgorithm (Fin n → Z) (spec.StateType (twoLayerShapes d m))
      (TensorPack ℝ (twoLayerShapes d m))}
    (hmask : HasFrozenMask (firstLayerOnlyMask d m) spec hdisc cfg A)
    (hnonproj : ∀ ps' proj, spec.modifier ≠ .projection ps' proj)
    (t : ℕ) (u : spec.StateType (twoLayerShapes d m))
    (g : TensorPack ℝ (twoLayerShapes d m)) (i : Fin m) :
    unpackW2 (spec.activeStep (applyOneStep spec cfg t u g)).2 i =
      unpackW2 (spec.activeStep u).2 i := by
  let c : PackCoord (twoLayerShapes d m) := Sum.inr (Sum.inl (0, (i, ())))
  have hfrozen : (firstLayerOnlyMask d m).getCoord c = false := rfl
  have hpres := hmask.preserves_frozen_coord hnonproj t u g c hfrozen
  generalize h1 : (spec.activeStep (applyOneStep spec cfg t u g)).2 = p₁ at hpres ⊢
  generalize h2 : (spec.activeStep u).2 = p₂ at hpres ⊢
  cases p₁ with
  | cons a₁ rest₁ =>
    cases rest₁ with
    | cons b₁ nil₁ =>
      cases nil₁
      cases p₂ with
      | cons a₂ rest₂ =>
        cases rest₂ with
        | cons b₂ nil₂ =>
          cases nil₂
          change b₁ (0, i, ()) = b₂ (0, i, ()) at hpres
          simpa [unpackW2, get2_eq_apply] using hpres

/-! ## Section 2: Preactivations, Two-Layer Forward Pass, and Exact Entrywise Gradients -/

section Dynamics

variable {d m : ℕ}

/-- Hidden preactivation `pre_i(x) = ∑ j, W₁_{ij} x_j`. -/
def preactivation (W₁ : Matrix (Fin m) (Fin d) ℝ) (x : Fin d → ℝ) (i : Fin m) : ℝ :=
  ∑ j : Fin d, W₁ i j * x j

/-- Biasless two-layer scalar forward pass `f(x) = ∑ i, w₂_i σ(pre_i(x))`. -/
def twoLayerForward (W₁ : Matrix (Fin m) (Fin d) ℝ) (w₂ : Fin m → ℝ) (σ : ℝ → ℝ)
    (x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin m, w₂ i * σ (preactivation W₁ x i)

/-- Squared Euclidean input energy `‖x‖₂² = ∑ j, x_j²`. -/
def inputEnergy (x : Fin d → ℝ) : ℝ :=
  ∑ j : Fin d, x j ^ 2

/-- Prediction residual `f(x) - y`. -/
def outputResidual (W₁ : Matrix (Fin m) (Fin d) ℝ) (w₂ : Fin m → ℝ) (σ : ℝ → ℝ)
    (x : Fin d → ℝ) (y : ℝ) : ℝ :=
  twoLayerForward W₁ w₂ σ x - y

/-- Half-squared sample loss grounded on `Objects.Objective.LossAtom.mse`. -/
def halfSqLoss : ℝ → ℝ → ℝ :=
  fun prediction label => (1 / 2 : ℝ) * LossAtom.mse.evalReal prediction label

theorem halfSqLoss_eq (prediction label : ℝ) :
    halfSqLoss prediction label = (1 / 2 : ℝ) * (prediction - label) ^ 2 := by
  unfold halfSqLoss LossAtom.evalReal LossAtom.evalEReal
  simp only [EReal.toReal_coe]

/-- Replace a single entry `(i, j)` of `W₁` with `t`, used to name partial derivatives. -/
def replaceEntry (W₁ : Matrix (Fin m) (Fin d) ℝ) (i : Fin m) (j : Fin d) (t : ℝ) :
    Matrix (Fin m) (Fin d) ℝ :=
  fun a b => if a = i ∧ b = j then t else W₁ a b

theorem inputEnergy_nonneg (x : Fin d → ℝ) : 0 ≤ inputEnergy x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem replaceEntry_self (W₁ : Matrix (Fin m) (Fin d) ℝ) (i : Fin m) (j : Fin d) :
    replaceEntry W₁ i j (W₁ i j) = W₁ := by
  ext a b
  unfold replaceEntry
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rfl
  · rfl

theorem preactivation_replace (W₁ : Matrix (Fin m) (Fin d) ℝ) (x : Fin d → ℝ)
    (i : Fin m) (j : Fin d) (t : ℝ) :
    preactivation (replaceEntry W₁ i j t) x i =
      preactivation W₁ x i + (t - W₁ i j) * x j := by
  unfold preactivation replaceEntry
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
  have hsum := Finset.sum_eq_single (s := Finset.univ) j
    (f := fun b => (if i = i ∧ b = j then t else W₁ i b) * x b - W₁ i b * x b)
    (fun b _ hb => by
      rw [ite_eq_right (fun h => hb h.2)]
      ring)
    (fun h => absurd (Finset.mem_univ j) h)
  rw [hsum, ite_eq_left ⟨rfl, rfl⟩]
  ring

theorem preactivation_replace_other (W₁ : Matrix (Fin m) (Fin d) ℝ) (x : Fin d → ℝ)
    {i k : Fin m} (j : Fin d) (hk : k ≠ i) (t : ℝ) :
    preactivation (replaceEntry W₁ i j t) x k = preactivation W₁ x k := by
  unfold preactivation replaceEntry
  refine Finset.sum_congr rfl fun b _ => ?_
  have hk' : ¬ (k = i ∧ b = j) := fun h => hk h.1
  simp [hk']

theorem preactivation_hasDerivAt (W₁ : Matrix (Fin m) (Fin d) ℝ) (x : Fin d → ℝ)
    (i : Fin m) (j : Fin d) :
    HasDerivAt (fun t => preactivation (replaceEntry W₁ i j t) x i) (x j) (W₁ i j) := by
  have hfun : (fun t => preactivation (replaceEntry W₁ i j t) x i) =
      fun t => preactivation W₁ x i + (t - W₁ i j) * x j := by
    ext t
    exact preactivation_replace W₁ x i j t
  rw [hfun]
  have hsub : HasDerivAt (fun t => t - W₁ i j) 1 (W₁ i j) :=
    HasDerivAt.sub_const (W₁ i j) (hasDerivAt_id (W₁ i j))
  have hmul : HasDerivAt (fun t => (t - W₁ i j) * x j) (x j) (W₁ i j) := by
    simpa using HasDerivAt.mul_const hsub (x j)
  exact HasDerivAt.const_add (preactivation W₁ x i) hmul

/-- Partial derivative of `twoLayerForward` with respect to entry `(i, j)` of `W₁`. -/
theorem twoLayerForward_hasDerivAt_entry (W₁ : Matrix (Fin m) (Fin d) ℝ) (w₂ : Fin m → ℝ)
    (σ : ℝ → ℝ) (x : Fin d → ℝ) (i : Fin m) (j : Fin d)
    (hdiff : DifferentiableAt ℝ σ (preactivation W₁ x i)) :
    HasDerivAt (fun t => twoLayerForward (replaceEntry W₁ i j t) w₂ σ x)
      (w₂ i * deriv σ (preactivation W₁ x i) * x j) (W₁ i j) := by
  have hσ : HasDerivAt (fun t => σ (preactivation (replaceEntry W₁ i j t) x i))
      (deriv σ (preactivation W₁ x i) * x j) (W₁ i j) := by
    have hpre := preactivation_hasDerivAt W₁ x i j
    have hσat : HasDerivAt σ (deriv σ (preactivation W₁ x i))
        (preactivation (replaceEntry W₁ i j (W₁ i j)) x i) := by
      rw [replaceEntry_self]
      exact hdiff.hasDerivAt
    have hchain : HasDerivAt
        (σ ∘ fun t => preactivation (replaceEntry W₁ i j t) x i)
        (deriv σ (preactivation W₁ x i) * x j) (W₁ i j) :=
      HasDerivAt.comp_of_eq (W₁ i j) hσat hpre rfl
    simpa [Function.comp_def] using hchain
  have hsum : HasDerivAt
      (fun t => ∑ k : Fin m, w₂ k * σ (preactivation (replaceEntry W₁ i j t) x k))
      (w₂ i * deriv σ (preactivation W₁ x i) * x j) (W₁ i j) := by
    have hterm : ∀ k, HasDerivAt
        (fun t => w₂ k * σ (preactivation (replaceEntry W₁ i j t) x k))
        (if k = i then w₂ i * deriv σ (preactivation W₁ x i) * x j else 0) (W₁ i j) := by
      intro k
      by_cases hk : k = i
      · rw [hk]
        refine (HasDerivAt.const_mul (w₂ i) hσ).congr_deriv ?_
        rw [ite_eq_left rfl]
        ring
      · have hconst : (fun t => w₂ k * σ (preactivation (replaceEntry W₁ i j t) x k)) =
            fun _ => w₂ k * σ (preactivation W₁ x k) := by
          ext t
          rw [preactivation_replace_other W₁ x j hk t]
        rw [hconst]
        refine (hasDerivAt_const (W₁ i j) (w₂ k * σ (preactivation W₁ x k))).congr_deriv ?_
        rw [ite_eq_right hk]
    exact (HasDerivAt.fun_sum (fun k _ => hterm k)).congr_deriv (by
      rw [Finset.sum_ite_eq' (Finset.univ : Finset (Fin m)) i
        (fun _ => w₂ i * deriv σ (preactivation W₁ x i) * x j),
        ite_eq_left (Finset.mem_univ i)])
  exact hsum

theorem halfSqLoss_hasDerivAt (y f : ℝ) :
    HasDerivAt (fun z => halfSqLoss z y) (f - y) f := by
  have heq : (fun z => halfSqLoss z y) = fun z => (1 / 2 : ℝ) * (z - y) ^ 2 := by
    ext z
    exact halfSqLoss_eq z y
  rw [heq]
  have hsub : HasDerivAt (fun z => z - y) 1 f :=
    HasDerivAt.sub_const y (hasDerivAt_id f)
  have hsq : HasDerivAt (fun u => u ^ 2) ((2 : ℝ) * (f - y) ^ (1 : ℕ)) (f - y) :=
    hasDerivAt_pow 2 (f - y)
  have hchain : HasDerivAt (fun z => (z - y) ^ 2) ((2 : ℝ) * (f - y) ^ (1 : ℕ) * 1) f := by
    have hcomp := HasDerivAt.comp_of_eq f hsq hsub rfl
    simpa [Function.comp_def] using hcomp
  exact (HasDerivAt.const_mul ((1 : ℝ) / 2) hchain).congr_deriv (by ring)

/-- Partial derivative of the half-squared `LossAtom.mse` loss in entry `(i, j)` of `W₁`. -/
theorem loss_hasDerivAt_entry (W₁ : Matrix (Fin m) (Fin d) ℝ) (w₂ : Fin m → ℝ) (σ : ℝ → ℝ)
    (x : Fin d → ℝ) (y : ℝ) (i : Fin m) (j : Fin d)
    (hdiff : DifferentiableAt ℝ σ (preactivation W₁ x i)) :
    HasDerivAt (fun t => halfSqLoss (twoLayerForward (replaceEntry W₁ i j t) w₂ σ x) y)
      (outputResidual W₁ w₂ σ x y * w₂ i * deriv σ (preactivation W₁ x i) * x j) (W₁ i j) := by
  have hf := twoLayerForward_hasDerivAt_entry W₁ w₂ σ x i j hdiff
  have hpoint : twoLayerForward (replaceEntry W₁ i j (W₁ i j)) w₂ σ x =
      twoLayerForward W₁ w₂ σ x := by
    rw [replaceEntry_self]
  have hs : HasDerivAt (fun z => halfSqLoss z y) (outputResidual W₁ w₂ σ x y)
      (twoLayerForward W₁ w₂ σ x) := by
    simpa [outputResidual] using halfSqLoss_hasDerivAt y (twoLayerForward W₁ w₂ σ x)
  have hcomp := HasDerivAt.comp_of_eq (W₁ i j) hs hf hpoint.symm
  simpa [Function.comp_def, mul_assoc] using hcomp

/-- Simultaneous first-layer gradient descent step with learning rate `lr1` (readout `w₂` held
fixed under `firstLayerOnlyMask d m`). -/
def firstLayerStep (W₁ : Matrix (Fin m) (Fin d) ℝ) (w₂ : Fin m → ℝ) (σ : ℝ → ℝ)
    (x : Fin d → ℝ) (y lr1 : ℝ) : Matrix (Fin m) (Fin d) ℝ :=
  fun a b => W₁ a b - lr1 * outputResidual W₁ w₂ σ x y *
    deriv σ (preactivation W₁ x a) * w₂ a * x b

/-- Exact one-step preactivation displacement:
`Δpre_i = -lr1 * (f(x) - y) * σ'(pre_i) * w₂_i * ‖x‖₂²`. -/
theorem preactivation_step (W₁ : Matrix (Fin m) (Fin d) ℝ) (w₂ : Fin m → ℝ) (σ : ℝ → ℝ)
    (x : Fin d → ℝ) (y lr1 : ℝ) (i : Fin m) :
    preactivation (firstLayerStep W₁ w₂ σ x y lr1) x i =
      preactivation W₁ x i - lr1 * outputResidual W₁ w₂ σ x y *
        deriv σ (preactivation W₁ x i) * w₂ i * inputEnergy x := by
  unfold preactivation firstLayerStep inputEnergy
  have hrow : ∀ j,
      (W₁ i j - lr1 * outputResidual W₁ w₂ σ x y *
        deriv σ (preactivation W₁ x i) * w₂ i * x j) * x j =
      W₁ i j * x j - lr1 * outputResidual W₁ w₂ σ x y *
        deriv σ (preactivation W₁ x i) * w₂ i * (x j ^ 2) := by
    intro j
    ring
  simp_rw [hrow, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rfl

/-- Exact magnitude of the one-step preactivation displacement. -/
theorem abs_preactivation_step (W₁ : Matrix (Fin m) (Fin d) ℝ) (w₂ : Fin m → ℝ) (σ : ℝ → ℝ)
    (x : Fin d → ℝ) (y lr1 : ℝ) (i : Fin m) :
    |preactivation (firstLayerStep W₁ w₂ σ x y lr1) x i - preactivation W₁ x i| =
      |lr1| * |outputResidual W₁ w₂ σ x y| *
        |deriv σ (preactivation W₁ x i)| * |w₂ i| * inputEnergy x := by
  rw [preactivation_step]
  rw [show preactivation W₁ x i -
        lr1 * outputResidual W₁ w₂ σ x y * deriv σ (preactivation W₁ x i) *
          w₂ i * inputEnergy x -
        preactivation W₁ x i =
      -(lr1 * outputResidual W₁ w₂ σ x y * deriv σ (preactivation W₁ x i) *
          w₂ i * inputEnergy x) by ring]
  rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (inputEnergy_nonneg x)]

/-! ## Section 3: Unified `Objects.Optimizer.ABCParam` Scaling Dichotomy -/

/-- First-layer learning rate extracted from `Objects.Optimizer.ABCParam.lrPack`. -/
def abcFirstLr (abc : ABCParam (twoLayerShapes d m)) (baseLr : ℝ) : ℝ :=
  PackState.get (abc.lrPack baseLr (m : ℝ)) ⟨0, Nat.zero_lt_succ 1⟩

/-- Effective initial readout weight scale `m ^ (-(a₂ + b₂))` extracted from
`Objects.Optimizer.ABCParam.effectiveInitScalePack`. -/
def abcReadoutScale (abc : ABCParam (twoLayerShapes d m)) : ℝ :=
  PackState.get (abc.effectiveInitScalePack (m : ℝ)) ⟨1, Nat.succ_lt_succ Nat.zero_lt_one⟩

theorem abcReadoutScale_nonneg (abc : ABCParam (twoLayerShapes d m)) :
    0 ≤ abcReadoutScale abc := by
  cases abc with
  | mk a b c =>
    cases a with
    | cons a₁ rest_a =>
      cases rest_a with
      | cons a₂ nil_a =>
        cases nil_a
        cases b with
        | cons b₁ rest_b =>
          cases rest_b with
          | cons b₂ nil_b =>
            cases nil_b
            simp only [abcReadoutScale, ABCParam.effectiveInitScalePack, PackState.zipWith,
              PackState.get]
            exact Real.rpow_nonneg (Nat.cast_nonneg m) _

theorem abcFirstLr_ntk (baseLr : ℝ) :
    abcFirstLr (ABCParam.ntk (twoLayerShapes d m)) baseLr = baseLr := by
  simp [abcFirstLr, ABCParam.ntk, ABCParam.byLayerRole, PackScalars.byLayerRole,
    PackScalars.byLayerRoleAux, ABCParam.lrPack, PackState.map]
  rfl

theorem abcReadoutScale_ntk :
    abcReadoutScale (ABCParam.ntk (twoLayerShapes d m)) = 1 / Real.sqrt (m : ℝ) := by
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  simp only [abcReadoutScale, ABCParam.ntk, ABCParam.byLayerRole, PackScalars.byLayerRole,
    PackScalars.byLayerRoleAux, ABCParam.effectiveInitScalePack, PackState.zipWith, PackState.get,
    add_zero]
  rw [Real.rpow_neg hm0, ← Real.sqrt_eq_rpow, one_div]

theorem abcFirstLr_mup (baseLr : ℝ) :
    abcFirstLr (ABCParam.mup (twoLayerShapes d m)) baseLr = baseLr := by
  simp [abcFirstLr, ABCParam.mup, ABCParam.byLayerRole, PackScalars.byLayerRole,
    PackScalars.byLayerRoleAux, ABCParam.lrPack, PackState.map]
  rfl

theorem abcReadoutScale_mup :
    abcReadoutScale (ABCParam.mup (twoLayerShapes d m)) = 1 / (m : ℝ) := by
  simp only [abcReadoutScale, ABCParam.mup, ABCParam.byLayerRole, PackScalars.byLayerRole,
    PackScalars.byLayerRoleAux, ABCParam.effectiveInitScalePack, PackState.zipWith, PackState.get]
  rw [show -((1 / 2 : ℝ) + 1 / 2) = -1 by norm_num, Real.rpow_neg_one, one_div]

theorem abcFirstLr_mupAbsorbed (baseLr : ℝ) :
    abcFirstLr (ABCParam.mupAbsorbed (twoLayerShapes d m)) baseLr = baseLr * (m : ℝ) := by
  simp [abcFirstLr, ABCParam.mupAbsorbed, ABCParam.byLayerRole, PackScalars.byLayerRole,
    PackScalars.byLayerRoleAux, ABCParam.lrPack, PackState.map]
  rfl

theorem abcReadoutScale_mupAbsorbed :
    abcReadoutScale (ABCParam.mupAbsorbed (twoLayerShapes d m)) = 1 / (m : ℝ) := by
  simp only [abcReadoutScale, ABCParam.mupAbsorbed, ABCParam.byLayerRole, PackScalars.byLayerRole,
    PackScalars.byLayerRoleAux, ABCParam.effectiveInitScalePack, PackState.zipWith, PackState.get,
    zero_add, Real.rpow_neg_one, one_div]

theorem abcFirstLr_meanField (baseLr : ℝ) :
    abcFirstLr (ABCParam.meanField (twoLayerShapes d m)) baseLr = baseLr * (m : ℝ) := by
  simp [abcFirstLr, ABCParam.meanField, ABCParam.byLayerRole, PackScalars.byLayerRole,
    PackScalars.byLayerRoleAux, ABCParam.lrPack, PackState.map]
  rfl

theorem abcReadoutScale_meanField :
    abcReadoutScale (ABCParam.meanField (twoLayerShapes d m)) = 1 / (m : ℝ) := by
  simp only [abcReadoutScale, ABCParam.meanField, ABCParam.byLayerRole, PackScalars.byLayerRole,
    PackScalars.byLayerRoleAux, ABCParam.effectiveInitScalePack, PackState.zipWith, PackState.get,
    add_zero, Real.rpow_neg_one, one_div]

/-- Under `Assumptions.Learner.Optimizer.HasABCParam` and a constant LR schedule, the first-layer
effective learning rate of `effectiveLrPack spec cfg t` equals `abcFirstLr abc baseLr`. -/
theorem hasABCParam_firstLayer_effectiveLr {Z : Type*} {n : ℕ}
    {abc : ABCParam (twoLayerShapes d m)} {baseLr : ℝ}
    {spec : OptimizerSpec} {hdisc : spec.update ≠ .gradientFlow}
    {cfg : UpdateConfig spec.update (twoLayerShapes d m)}
    [MeasurableSpace (spec.StateType (twoLayerShapes d m))]
    {A : DiscreteAlgorithm (Fin n → Z) (spec.StateType (twoLayerShapes d m))
      (TensorPack ℝ (twoLayerShapes d m))}
    (h : HasABCParam abc baseLr (m : ℝ) spec hdisc cfg A)
    (hsched : spec.schedule = .constant) (t : ℕ) :
    PackState.get (effectiveLrPack spec cfg t) ⟨0, Nat.zero_lt_succ 1⟩ =
      abcFirstLr abc baseLr := by
  rw [h.effectiveLrPack_constant hsched t]
  rfl

/-- **Unified `ABCParam` One-Step Preactivation Upper Bound**:
for any `abc : ABCParam (twoLayerShapes d m)`, any base learning rate `baseLr`, and any readout
coordinate bounded by `abcReadoutScale abc`, the hidden preactivation displacement is bounded by
`(|abcFirstLr abc baseLr| * abcReadoutScale abc) * |res| * L * ‖x‖₂²`. -/
theorem abc_preactivation_step_le (abc : ABCParam (twoLayerShapes d m)) (baseLr : ℝ)
    (W₁ : Matrix (Fin m) (Fin d) ℝ) (w₂ : Fin m → ℝ) (σ : ℝ → ℝ)
    (x : Fin d → ℝ) (y : ℝ) (i : Fin m) {L : ℝ} (hL : 0 ≤ L)
    (hW : |w₂ i| ≤ abcReadoutScale abc) (hσ : |deriv σ (preactivation W₁ x i)| ≤ L) :
    |preactivation (firstLayerStep W₁ w₂ σ x y (abcFirstLr abc baseLr)) x i -
        preactivation W₁ x i| ≤
      (|abcFirstLr abc baseLr| * abcReadoutScale abc) *
        (|outputResidual W₁ w₂ σ x y| * L * inputEnergy x) := by
  rw [abs_preactivation_step]
  have hpair : |deriv σ (preactivation W₁ x i)| * |w₂ i| ≤ L * abcReadoutScale abc :=
    mul_le_mul hσ hW (abs_nonneg _) hL
  have hnonneg : 0 ≤ |abcFirstLr abc baseLr| * |outputResidual W₁ w₂ σ x y| * inputEnergy x :=
    mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (inputEnergy_nonneg x)
  calc
    |abcFirstLr abc baseLr| * |outputResidual W₁ w₂ σ x y| *
          |deriv σ (preactivation W₁ x i)| * |w₂ i| * inputEnergy x
      = (|abcFirstLr abc baseLr| * |outputResidual W₁ w₂ σ x y| * inputEnergy x) *
          (|deriv σ (preactivation W₁ x i)| * |w₂ i|) := by ring
    _ ≤ (|abcFirstLr abc baseLr| * |outputResidual W₁ w₂ σ x y| * inputEnergy x) *
          (L * abcReadoutScale abc) :=
        mul_le_mul_of_nonneg_left hpair hnonneg
    _ = (|abcFirstLr abc baseLr| * abcReadoutScale abc) *
          (|outputResidual W₁ w₂ σ x y| * L * inputEnergy x) := by ring

/-- **NTK Scaling (`ABCParam.ntk`)**: preactivation displacement vanishes at rate `O(baseLr / √m)`. -/
theorem ntk_preactivation_step_le {baseLr : ℝ} (hbase : 0 ≤ baseLr)
    (W₁ : Matrix (Fin m) (Fin d) ℝ) (w₂ : Fin m → ℝ) (σ : ℝ → ℝ)
    (x : Fin d → ℝ) (y : ℝ) (i : Fin m) {L : ℝ} (hL : 0 ≤ L)
    (hW : |w₂ i| ≤ abcReadoutScale (ABCParam.ntk (twoLayerShapes d m)))
    (hσ : |deriv σ (preactivation W₁ x i)| ≤ L) :
    |preactivation (firstLayerStep W₁ w₂ σ x y
          (abcFirstLr (ABCParam.ntk (twoLayerShapes d m)) baseLr)) x i -
        preactivation W₁ x i| ≤
      baseLr * |outputResidual W₁ w₂ σ x y| * L * inputEnergy x / Real.sqrt (m : ℝ) := by
  have h := abc_preactivation_step_le (ABCParam.ntk (twoLayerShapes d m)) baseLr W₁ w₂ σ x y i
    hL hW hσ
  rw [abcFirstLr_ntk, abcReadoutScale_ntk, abs_of_nonneg hbase] at h
  calc
    |preactivation (firstLayerStep W₁ w₂ σ x y
          (abcFirstLr (ABCParam.ntk (twoLayerShapes d m)) baseLr)) x i -
        preactivation W₁ x i|
      ≤ (baseLr * (1 / Real.sqrt (m : ℝ))) *
          (|outputResidual W₁ w₂ σ x y| * L * inputEnergy x) := by
        simpa [abcFirstLr_ntk] using h
    _ = baseLr * |outputResidual W₁ w₂ σ x y| * L * inputEnergy x / Real.sqrt (m : ℝ) := by ring

/-- **Canonical Uniform-LR `μP` Scaling (`ABCParam.mup`)**: with uniform learning rate `baseLr` and
effective readout scale `1 / m`, preactivation displacement vanishes at rate `O(baseLr / m)`. -/
theorem mup_uniformLR_preactivation_step_le {baseLr : ℝ} (hbase : 0 ≤ baseLr)
    (W₁ : Matrix (Fin m) (Fin d) ℝ) (w₂ : Fin m → ℝ) (σ : ℝ → ℝ)
    (x : Fin d → ℝ) (y : ℝ) (i : Fin m) {L : ℝ} (hL : 0 ≤ L)
    (hW : |w₂ i| ≤ abcReadoutScale (ABCParam.mup (twoLayerShapes d m)))
    (hσ : |deriv σ (preactivation W₁ x i)| ≤ L) :
    |preactivation (firstLayerStep W₁ w₂ σ x y
          (abcFirstLr (ABCParam.mup (twoLayerShapes d m)) baseLr)) x i -
        preactivation W₁ x i| ≤
      baseLr * |outputResidual W₁ w₂ σ x y| * L * inputEnergy x / (m : ℝ) := by
  have h := abc_preactivation_step_le (ABCParam.mup (twoLayerShapes d m)) baseLr W₁ w₂ σ x y i
    hL hW hσ
  rw [abcFirstLr_mup, abcReadoutScale_mup, abs_of_nonneg hbase] at h
  calc
    |preactivation (firstLayerStep W₁ w₂ σ x y
          (abcFirstLr (ABCParam.mup (twoLayerShapes d m)) baseLr)) x i -
        preactivation W₁ x i|
      ≤ (baseLr * (1 / (m : ℝ))) * (|outputResidual W₁ w₂ σ x y| * L * inputEnergy x) := by
        simpa [abcFirstLr_mup] using h
    _ = baseLr * |outputResidual W₁ w₂ σ x y| * L * inputEnergy x / (m : ℝ) := by ring

/-- **Absorbed Maximal-Update Scaling (`ABCParam.mupAbsorbed`)**: layerwise first-layer rate
`baseLr * m` cancels readout scale `1 / m`, giving a width-independent `O(baseLr)` feature move. -/
theorem mupAbsorbed_preactivation_step_le (hm : 0 < m) {baseLr : ℝ} (hbase : 0 ≤ baseLr)
    (W₁ : Matrix (Fin m) (Fin d) ℝ) (w₂ : Fin m → ℝ) (σ : ℝ → ℝ)
    (x : Fin d → ℝ) (y : ℝ) (i : Fin m) {L : ℝ} (hL : 0 ≤ L)
    (hW : |w₂ i| ≤ abcReadoutScale (ABCParam.mupAbsorbed (twoLayerShapes d m)))
    (hσ : |deriv σ (preactivation W₁ x i)| ≤ L) :
    |preactivation (firstLayerStep W₁ w₂ σ x y
          (abcFirstLr (ABCParam.mupAbsorbed (twoLayerShapes d m)) baseLr)) x i -
        preactivation W₁ x i| ≤
      baseLr * |outputResidual W₁ w₂ σ x y| * L * inputEnergy x := by
  have h := abc_preactivation_step_le (ABCParam.mupAbsorbed (twoLayerShapes d m)) baseLr
    W₁ w₂ σ x y i hL hW hσ
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hm)
  have hfac : |abcFirstLr (ABCParam.mupAbsorbed (twoLayerShapes d m)) baseLr| *
      abcReadoutScale (ABCParam.mupAbsorbed (twoLayerShapes d m)) = baseLr := by
    rw [abcFirstLr_mupAbsorbed, abcReadoutScale_mupAbsorbed,
      abs_of_nonneg (mul_nonneg hbase (Nat.cast_nonneg m)), one_div, mul_assoc,
      mul_inv_cancel₀ hm_ne, mul_one]
  rw [hfac] at h
  linarith

/-- **Mean-Field Scaling (`ABCParam.meanField`)**: `O(m)` learning rate and `1 / m` readout scale
also produce a width-independent `O(baseLr)` feature move. -/
theorem meanField_preactivation_step_le (hm : 0 < m) {baseLr : ℝ} (hbase : 0 ≤ baseLr)
    (W₁ : Matrix (Fin m) (Fin d) ℝ) (w₂ : Fin m → ℝ) (σ : ℝ → ℝ)
    (x : Fin d → ℝ) (y : ℝ) (i : Fin m) {L : ℝ} (hL : 0 ≤ L)
    (hW : |w₂ i| ≤ abcReadoutScale (ABCParam.meanField (twoLayerShapes d m)))
    (hσ : |deriv σ (preactivation W₁ x i)| ≤ L) :
    |preactivation (firstLayerStep W₁ w₂ σ x y
          (abcFirstLr (ABCParam.meanField (twoLayerShapes d m)) baseLr)) x i -
        preactivation W₁ x i| ≤
      baseLr * |outputResidual W₁ w₂ σ x y| * L * inputEnergy x := by
  have h := abc_preactivation_step_le (ABCParam.meanField (twoLayerShapes d m)) baseLr
    W₁ w₂ σ x y i hL hW hσ
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hm)
  have hfac : |abcFirstLr (ABCParam.meanField (twoLayerShapes d m)) baseLr| *
      abcReadoutScale (ABCParam.meanField (twoLayerShapes d m)) = baseLr := by
    rw [abcFirstLr_meanField, abcReadoutScale_meanField,
      abs_of_nonneg (mul_nonneg hbase (Nat.cast_nonneg m)), one_div, mul_assoc,
      mul_inv_cancel₀ hm_ne, mul_one]
  rw [hfac] at h
  linarith

/-- **Feature-Learning Lower Bound (`mupAbsorbed_preactivation_step_ge`)**:
under `ABCParam.mupAbsorbed` with readout coordinate `|w₂ i| ≥ 1 / m` and derivative, residual,
and input energy each at least `c ≥ 0`, one first-layer step moves the hidden preactivation by at
least `baseLr * c³` — width-independent `Ω(1)` feature movement. -/
theorem mupAbsorbed_preactivation_step_ge (hm : 0 < m) {baseLr c : ℝ}
    (hbase : 0 ≤ baseLr) (hc : 0 ≤ c)
    (W₁ : Matrix (Fin m) (Fin d) ℝ) (w₂ : Fin m → ℝ) (σ : ℝ → ℝ)
    (x : Fin d → ℝ) (y : ℝ) (i : Fin m)
    (hW : abcReadoutScale (ABCParam.mupAbsorbed (twoLayerShapes d m)) ≤ |w₂ i|)
    (hσ : c ≤ |deriv σ (preactivation W₁ x i)|)
    (hr : c ≤ |outputResidual W₁ w₂ σ x y|)
    (hx : c ≤ inputEnergy x) :
    baseLr * c ^ 3 ≤
      |preactivation (firstLayerStep W₁ w₂ σ x y
          (abcFirstLr (ABCParam.mupAbsorbed (twoLayerShapes d m)) baseLr)) x i -
        preactivation W₁ x i| := by
  rw [abs_preactivation_step, abcFirstLr_mupAbsorbed,
    abs_of_nonneg (mul_nonneg hbase (Nat.cast_nonneg m))]
  rw [abcReadoutScale_mupAbsorbed] at hW
  have hm0cast : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hm0 : (m : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hm)
  have hpair : c * (1 / (m : ℝ)) ≤ |deriv σ (preactivation W₁ x i)| * |w₂ i| :=
    mul_le_mul hσ hW (div_nonneg zero_le_one hm0cast) (le_trans hc hσ)
  have hre : c * c ≤ |outputResidual W₁ w₂ σ x y| * inputEnergy x :=
    mul_le_mul hr hx hc (le_trans hc hr)
  have hcancel : (m : ℝ) * (1 / (m : ℝ)) = 1 := by
    rw [one_div, mul_inv_cancel₀ hm0]
  have hscaled : (baseLr * (m : ℝ)) * (c * (1 / (m : ℝ))) ≤
      (baseLr * (m : ℝ)) * (|deriv σ (preactivation W₁ x i)| * |w₂ i|) :=
    mul_le_mul_of_nonneg_left hpair (mul_nonneg hbase hm0cast)
  have hmid :
      (baseLr * (m : ℝ)) * (c * (1 / (m : ℝ))) * (c * c) ≤
        (baseLr * (m : ℝ)) * (|deriv σ (preactivation W₁ x i)| * |w₂ i|) *
          (|outputResidual W₁ w₂ σ x y| * inputEnergy x) :=
    mul_le_mul hscaled hre (mul_nonneg hc hc)
      (mul_nonneg (mul_nonneg hbase hm0cast)
        (mul_nonneg (le_trans hc hσ) (le_trans (div_nonneg zero_le_one hm0cast) hW)))
  have hleft : baseLr * c ^ 3 = (baseLr * (m : ℝ)) * (c * (1 / (m : ℝ))) * (c * c) := by
    calc
      baseLr * c ^ 3 = baseLr * ((m : ℝ) * (1 / (m : ℝ))) * c * c * c := by
        rw [hcancel]; ring
      _ = (baseLr * (m : ℝ)) * (c * (1 / (m : ℝ))) * (c * c) := by ring
  have hright :
      (baseLr * (m : ℝ)) * (|deriv σ (preactivation W₁ x i)| * |w₂ i|) *
          (|outputResidual W₁ w₂ σ x y| * inputEnergy x) =
        baseLr * (m : ℝ) * |outputResidual W₁ w₂ σ x y| *
          |deriv σ (preactivation W₁ x i)| * |w₂ i| * inputEnergy x := by
    ring
  rw [hleft, ← hright]
  exact hmid

end Dynamics

/-! ## Section 4: Canonical `Problems.TheoremFamily` Exports & Dominance Edges -/

section TheoremFamilies

/-- Canonical `TheoremFamily`: unified `ABCParam` + `HasFrozenMask` one-step preactivation
upper bound on `Objects.Setup` driven by `OptimizerSpec.effectiveLrPack`. -/
def abcPreactivationStepFamily {d m n : ℕ}
    (abc : ABCParam (twoLayerShapes d m)) (baseLr : ℝ)
    (spec : OptimizerSpec) (hdisc : spec.update ≠ .gradientFlow) (hsched : spec.schedule = .constant)
    (cfg : UpdateConfig spec.update (twoLayerShapes d m))
    [MeasurableSpace (spec.StateType (twoLayerShapes d m))]
    (σ : ℝ → ℝ) (x : Fin d → ℝ) (y : ℝ) (i : Fin m) {L : ℝ} (hL : 0 ≤ L) :
    TheoremFamily
      (Setup (Fin d → ℝ) ℝ ℝ (TensorPack ℝ (twoLayerShapes d m))
        (spec.StateType (twoLayerShapes d m)) ℕ (Fin n → (Fin d → ℝ) × ℝ)) where
  region := {s | (∀ p, s.model p = twoLayerForward (unpackW1 p) (unpackW2 p) σ) ∧
      ∃ A : DiscreteAlgorithm (Fin n → (Fin d → ℝ) × ℝ)
          (spec.StateType (twoLayerShapes d m)) (TensorPack ℝ (twoLayerShapes d m)),
        s.algorithm = A.toAlgorithm ∧
        HasABCParam abc baseLr (m : ℝ) spec hdisc cfg A ∧
        HasFrozenMask (firstLayerOnlyMask d m) spec hdisc cfg A}
  conclusion := fun _ =>
    ∀ (p : TensorPack ℝ (twoLayerShapes d m)) (t : ℕ),
      |unpackW2 p i| ≤ abcReadoutScale abc →
      |deriv σ (preactivation (unpackW1 p) x i)| ≤ L →
      |preactivation
          (firstLayerStep (unpackW1 p) (unpackW2 p) σ x y
            (PackState.get (effectiveLrPack spec cfg t) ⟨0, Nat.zero_lt_succ 1⟩)) x i -
          preactivation (unpackW1 p) x i| ≤
        (|abcFirstLr abc baseLr| * abcReadoutScale abc) *
          (|outputResidual (unpackW1 p) (unpackW2 p) σ x y| * L * inputEnergy x)
  family := .representation
  signature := {
    observable := .representation
    operator := .sensitivityShift
    quantifier := .deterministic
    modality := .upper
  }
  proved := fun _ ⟨_, _, _, habc, _⟩ p t hW hσ => by
    rw [hasABCParam_firstLayer_effectiveLr habc hsched t]
    exact abc_preactivation_step_le abc baseLr (unpackW1 p) (unpackW2 p) σ x y i hL hW hσ

/-- Specialized `TheoremFamily` for `IsNTKParam` (`O(baseLr / √m)` vanishing feature step). -/
def ntkPreactivationStepFamily {d m n : ℕ} {baseLr : ℝ} (hbase : 0 ≤ baseLr)
    (spec : OptimizerSpec) (hdisc : spec.update ≠ .gradientFlow) (hsched : spec.schedule = .constant)
    (cfg : UpdateConfig spec.update (twoLayerShapes d m))
    [MeasurableSpace (spec.StateType (twoLayerShapes d m))]
    (σ : ℝ → ℝ) (x : Fin d → ℝ) (y : ℝ) (i : Fin m) {L : ℝ} (hL : 0 ≤ L) :
    TheoremFamily
      (Setup (Fin d → ℝ) ℝ ℝ (TensorPack ℝ (twoLayerShapes d m))
        (spec.StateType (twoLayerShapes d m)) ℕ (Fin n → (Fin d → ℝ) × ℝ)) where
  region := {s | (∀ p, s.model p = twoLayerForward (unpackW1 p) (unpackW2 p) σ) ∧
      ∃ A : DiscreteAlgorithm (Fin n → (Fin d → ℝ) × ℝ)
          (spec.StateType (twoLayerShapes d m)) (TensorPack ℝ (twoLayerShapes d m)),
        s.algorithm = A.toAlgorithm ∧
        IsNTKParam baseLr (m : ℝ) spec hdisc cfg A ∧
        HasFrozenMask (firstLayerOnlyMask d m) spec hdisc cfg A}
  conclusion := fun _ =>
    ∀ (p : TensorPack ℝ (twoLayerShapes d m)) (t : ℕ),
      |unpackW2 p i| ≤ abcReadoutScale (ABCParam.ntk (twoLayerShapes d m)) →
      |deriv σ (preactivation (unpackW1 p) x i)| ≤ L →
      |preactivation
          (firstLayerStep (unpackW1 p) (unpackW2 p) σ x y
            (PackState.get (effectiveLrPack spec cfg t) ⟨0, Nat.zero_lt_succ 1⟩)) x i -
          preactivation (unpackW1 p) x i| ≤
        baseLr * |outputResidual (unpackW1 p) (unpackW2 p) σ x y| * L * inputEnergy x /
          Real.sqrt (m : ℝ)
  family := .representation
  signature := {
    observable := .representation
    operator := .sensitivityShift
    quantifier := .deterministic
    modality := .upper
  }
  proved := fun _ ⟨_, _, _, habc, _⟩ p t hW hσ => by
    rw [hasABCParam_firstLayer_effectiveLr habc hsched t]
    exact ntk_preactivation_step_le hbase (unpackW1 p) (unpackW2 p) σ x y i hL hW hσ

/-- Specialized `TheoremFamily` for `IsMuPParam` (`ABCParam.mupAbsorbed`: width-independent
`O(baseLr)` feature step). -/
def mupAbsorbedPreactivationStepFamily {d m n : ℕ} (hm : 0 < m) {baseLr : ℝ} (hbase : 0 ≤ baseLr)
    (spec : OptimizerSpec) (hdisc : spec.update ≠ .gradientFlow) (hsched : spec.schedule = .constant)
    (cfg : UpdateConfig spec.update (twoLayerShapes d m))
    [MeasurableSpace (spec.StateType (twoLayerShapes d m))]
    (σ : ℝ → ℝ) (x : Fin d → ℝ) (y : ℝ) (i : Fin m) {L : ℝ} (hL : 0 ≤ L) :
    TheoremFamily
      (Setup (Fin d → ℝ) ℝ ℝ (TensorPack ℝ (twoLayerShapes d m))
        (spec.StateType (twoLayerShapes d m)) ℕ (Fin n → (Fin d → ℝ) × ℝ)) where
  region := {s | (∀ p, s.model p = twoLayerForward (unpackW1 p) (unpackW2 p) σ) ∧
      ∃ A : DiscreteAlgorithm (Fin n → (Fin d → ℝ) × ℝ)
          (spec.StateType (twoLayerShapes d m)) (TensorPack ℝ (twoLayerShapes d m)),
        s.algorithm = A.toAlgorithm ∧
        IsMuPParam baseLr (m : ℝ) spec hdisc cfg A ∧
        HasFrozenMask (firstLayerOnlyMask d m) spec hdisc cfg A}
  conclusion := fun _ =>
    ∀ (p : TensorPack ℝ (twoLayerShapes d m)) (t : ℕ),
      |unpackW2 p i| ≤ abcReadoutScale (ABCParam.mupAbsorbed (twoLayerShapes d m)) →
      |deriv σ (preactivation (unpackW1 p) x i)| ≤ L →
      |preactivation
          (firstLayerStep (unpackW1 p) (unpackW2 p) σ x y
            (PackState.get (effectiveLrPack spec cfg t) ⟨0, Nat.zero_lt_succ 1⟩)) x i -
          preactivation (unpackW1 p) x i| ≤
        baseLr * |outputResidual (unpackW1 p) (unpackW2 p) σ x y| * L * inputEnergy x
  family := .representation
  signature := {
    observable := .representation
    operator := .sensitivityShift
    quantifier := .deterministic
    modality := .upper
  }
  proved := fun _ ⟨_, _, _, habc, _⟩ p t hW hσ => by
    rw [hasABCParam_firstLayer_effectiveLr habc hsched t]
    exact mupAbsorbed_preactivation_step_le hm hbase (unpackW1 p) (unpackW2 p) σ x y i hL hW hσ

/-- Specialized lower-bound `TheoremFamily` for `IsMuPParam`: `baseLr * c³` width-independent
feature movement under `ABCParam.mupAbsorbed`. -/
def mupAbsorbedFeatureMovementLowerFamily {d m n : ℕ} (hm : 0 < m) {baseLr c : ℝ}
    (hbase : 0 ≤ baseLr) (hc : 0 ≤ c)
    (spec : OptimizerSpec) (hdisc : spec.update ≠ .gradientFlow) (hsched : spec.schedule = .constant)
    (cfg : UpdateConfig spec.update (twoLayerShapes d m))
    [MeasurableSpace (spec.StateType (twoLayerShapes d m))]
    (σ : ℝ → ℝ) (x : Fin d → ℝ) (y : ℝ) (i : Fin m) :
    TheoremFamily
      (Setup (Fin d → ℝ) ℝ ℝ (TensorPack ℝ (twoLayerShapes d m))
        (spec.StateType (twoLayerShapes d m)) ℕ (Fin n → (Fin d → ℝ) × ℝ)) where
  region := {s | (∀ p, s.model p = twoLayerForward (unpackW1 p) (unpackW2 p) σ) ∧
      ∃ A : DiscreteAlgorithm (Fin n → (Fin d → ℝ) × ℝ)
          (spec.StateType (twoLayerShapes d m)) (TensorPack ℝ (twoLayerShapes d m)),
        s.algorithm = A.toAlgorithm ∧
        IsMuPParam baseLr (m : ℝ) spec hdisc cfg A ∧
        HasFrozenMask (firstLayerOnlyMask d m) spec hdisc cfg A}
  conclusion := fun _ =>
    ∀ (p : TensorPack ℝ (twoLayerShapes d m)) (t : ℕ),
      abcReadoutScale (ABCParam.mupAbsorbed (twoLayerShapes d m)) ≤ |unpackW2 p i| →
      c ≤ |deriv σ (preactivation (unpackW1 p) x i)| →
      c ≤ |outputResidual (unpackW1 p) (unpackW2 p) σ x y| →
      c ≤ inputEnergy x →
      baseLr * c ^ 3 ≤
        |preactivation
            (firstLayerStep (unpackW1 p) (unpackW2 p) σ x y
              (PackState.get (effectiveLrPack spec cfg t) ⟨0, Nat.zero_lt_succ 1⟩)) x i -
            preactivation (unpackW1 p) x i|
  family := .representation
  signature := {
    observable := .representation
    operator := .sensitivityShift
    quantifier := .deterministic
    modality := .lower
  }
  proved := fun _ ⟨_, _, _, habc, _⟩ p t hW hσ hr hx => by
    rw [hasABCParam_firstLayer_effectiveLr habc hsched t]
    exact mupAbsorbed_preactivation_step_ge hm hbase hc (unpackW1 p) (unpackW2 p) σ x y i
      hW hσ hr hx

/-- Kernel-checked dominance edge: the unified `ABCParam` family instantiated at `ABCParam.ntk`
dominates `ntkPreactivationStepFamily`. -/
theorem abcPreactivation_dominates_ntk {d m n : ℕ} {baseLr : ℝ} (hbase : 0 ≤ baseLr)
    (spec : OptimizerSpec) (hdisc : spec.update ≠ .gradientFlow) (hsched : spec.schedule = .constant)
    (cfg : UpdateConfig spec.update (twoLayerShapes d m))
    [MeasurableSpace (spec.StateType (twoLayerShapes d m))]
    (σ : ℝ → ℝ) (x : Fin d → ℝ) (y : ℝ) (i : Fin m) {L : ℝ} (hL : 0 ≤ L) :
    Dominates
      (abcPreactivationStepFamily (n := n) (ABCParam.ntk (twoLayerShapes d m)) baseLr
        spec hdisc hsched cfg σ x y i hL).toClaimSpec
      (ntkPreactivationStepFamily (n := n) hbase spec hdisc hsched cfg σ x y i hL).toClaimSpec := by
  refine ⟨fun _ hs => hs, fun _ _ h p t hW hσ => ?_⟩
  have h1 := h p t hW hσ
  rw [abcFirstLr_ntk, abcReadoutScale_ntk, abs_of_nonneg hbase] at h1
  calc
    |preactivation
        (firstLayerStep (unpackW1 p) (unpackW2 p) σ x y
          (PackState.get (effectiveLrPack spec cfg t) ⟨0, Nat.zero_lt_succ 1⟩)) x i -
        preactivation (unpackW1 p) x i|
      ≤ baseLr * (1 / Real.sqrt (m : ℝ)) *
          (|outputResidual (unpackW1 p) (unpackW2 p) σ x y| * L * inputEnergy x) := h1
    _ = baseLr * |outputResidual (unpackW1 p) (unpackW2 p) σ x y| * L * inputEnergy x /
          Real.sqrt (m : ℝ) := by ring

/-- Kernel-checked dominance edge: the unified `ABCParam` family instantiated at
`ABCParam.mupAbsorbed` dominates `mupAbsorbedPreactivationStepFamily`. -/
theorem abcPreactivation_dominates_mupAbsorbed {d m n : ℕ} (hm : 0 < m)
    {baseLr : ℝ} (hbase : 0 ≤ baseLr)
    (spec : OptimizerSpec) (hdisc : spec.update ≠ .gradientFlow) (hsched : spec.schedule = .constant)
    (cfg : UpdateConfig spec.update (twoLayerShapes d m))
    [MeasurableSpace (spec.StateType (twoLayerShapes d m))]
    (σ : ℝ → ℝ) (x : Fin d → ℝ) (y : ℝ) (i : Fin m) {L : ℝ} (hL : 0 ≤ L) :
    Dominates
      (abcPreactivationStepFamily (n := n) (ABCParam.mupAbsorbed (twoLayerShapes d m)) baseLr
        spec hdisc hsched cfg σ x y i hL).toClaimSpec
      (mupAbsorbedPreactivationStepFamily (n := n) hm hbase
        spec hdisc hsched cfg σ x y i hL).toClaimSpec := by
  refine ⟨fun _ hs => hs, fun _ _ h p t hW hσ => ?_⟩
  have h1 := h p t hW hσ
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hm)
  have hfac : |abcFirstLr (ABCParam.mupAbsorbed (twoLayerShapes d m)) baseLr| *
      abcReadoutScale (ABCParam.mupAbsorbed (twoLayerShapes d m)) = baseLr := by
    rw [abcFirstLr_mupAbsorbed, abcReadoutScale_mupAbsorbed,
      abs_of_nonneg (mul_nonneg hbase (Nat.cast_nonneg m)), one_div, mul_assoc,
      mul_inv_cancel₀ hm_ne, mul_one]
  rw [hfac] at h1
  linarith

end TheoremFamilies

end OpenTheory.Theorems.Representation
